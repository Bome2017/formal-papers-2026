module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiseok Chae, Donghwan Kim, "Understanding
   Schedule-Free Methods in Nonconvex Optimization: Rate Guarantees and Escaping Saddles",
   arXiv:2607.09167 (v1), https://arxiv.org/abs/2607.09167. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Limiting ODE (`SF-ODE`) of Schedule-Free Methods

Formalization of Section 3 (`Continuous-Time Limiting ODE of Schedule-Free Methods`), Appendix C
(`Dynamics of the SF-ODE`), and Appendix I (`Regularity of SF-ODE near t = 0`) of Chae and Kim
(`arXiv:2607.09167v1`), proved in Lean under standard Lean axioms.

## Main declarations

Inside `namespace Papers.arxiv_2607_09167`:

* `IsSfOdeSolution`, `isSfOdeSolution_def`, `isSfOdeSolution_iff`, `IsSfOdeSolution.{pos, y_eq,
  hasDerivWithinAt_z, hasDerivWithinAt_x, hasDerivAt_z, hasDerivAt_x, of_hasDerivAt}`: solution
  predicate and derivative accessors on `(0, T]`.
* `IsSfOdeSolutionWithInit`, `isSfOdeSolutionWithInit_def`, `isSfOdeSolutionWithInit_iff`,
  `IsSfOdeSolutionWithInit.{continuousOn_x, continuousOn_y, continuousOn_z, x_zero, y_zero,
  z_zero, toIsSfOdeSolution}`: continuous extension to `[0, T]` with initial point `x₀`.
* `sfOdeOpI`, `sfOdeOpI_def`, `sfOdeOpI_of_nonpos`, `sfOdeOpI_zero`, `sfOdeOpI_of_pos`,
  `sfOdeOpI_congr_Icc`, `norm_sfOdeOpI_le`, `norm_sfOdeOpI_sub_le`, `tendsto_sfOdeOpI_zero`,
  `continuous_sfOdeOpI`, `continuousOn_sfOdeOpI`: singular averaging integral operator.
* `IsSfOdeIntegralSol`, `isSfOdeIntegralSol_def`, `isSfOdeIntegralSol_iff`, `sfOdeXFromY`,
  `sfOdeXFromY_def`, `sfOdeXFromY_zero`, `sfOdeZFromYX`, `sfOdeZFromYX_def`,
  `continuousOn_sfOdeXFromY`, `continuousOn_sfOdeZFromYX`, `sfOde_iff_integral_eq`,
  `sfOde_iff_integral_eq_of_continuous_grad`: integral-equation equivalence.
* `SfOdePathSpace`, `sfOdeExtendPathIcc`, `sfOdeExtendPathIcc_def`, `sfOdeExtendPathIcc_of_mem`,
  `sfOdePicardOp`, `sfOdePicardOp_apply`, `sfOdePicardOp_fixedPoint_iff_integralSol`,
  `sfOdeLocalTime_pos`, `sfOdeLocalTime_le`, `sfOdePicardOp_contractingWith_local`,
  `existsUnique_sfOdePicardOp_fixedPoint`, `exists_sfOdeIntegralSol`, `sfOdeIntegralSol_eqOn`,
  `existsUnique_sfOdeIntegralSolOn`, `exists_sfOdeSolutionWithInit`, `sfOdeSolutionWithInit_eqOn`:
  local `(3 / 4)`-contraction and global existence and uniqueness on `[0, T]` for `T > 0`.
* `tendsto_inv_smul_z_sub_x_at_zero`, `hasDerivWithinAt_sfOde_x_zero`,
  `hasDerivWithinAt_sfOde_z_zero`, `hasDerivWithinAt_sfOde_y_zero`,
  `continuousOn_sfOde_deriv_x`, `continuousOn_sfOde_deriv_z`, `continuousOn_sfOde_deriv_y`:
  removable singularity and `C¹` derivative extension of `(x, y, z)` at `t = 0`.
* `sfOdeLyapunov`, `sfOdeLyapunov_def`, `tendsto_sfOdeLyapunov_zero`,
  `hasDerivWithinAt_sfOdeLyapunov`, `hasDerivAt_sfOdeLyapunov`, `deriv_sfOdeLyapunov_le`,
  `deriv_sfOdeLyapunov_nonpos`, `sfOde_stationarity_rate`, `sInf_sfOde_stationarity_rate`:
  continuous Lyapunov function, dissipation identity, and `O(1 / T)` stationarity guarantee.

## Source correspondence

* Section 3, Definition 3.1: `IsSfOdeSolution`, `IsSfOdeSolutionWithInit`.
* Appendix I:
  `sfOdeOpI`, `IsSfOdeIntegralSol`, `sfOdeXFromY`, `sfOdeZFromYX`, `sfOde_iff_integral_eq`.
* Appendix I, Proposition I.2 and Lemma I.3: `SfOdePathSpace`, `sfOdePicardOp`,
  `sfOdePicardOp_contractingWith_local`, `existsUnique_sfOdePicardOp_fixedPoint`,
  `exists_sfOdeIntegralSol`, `exists_sfOdeSolutionWithInit`.
* Appendix I, Proposition I.4: `tendsto_inv_smul_z_sub_x_at_zero`,
  `hasDerivWithinAt_sfOde_x_zero`, `hasDerivWithinAt_sfOde_z_zero`,
  `hasDerivWithinAt_sfOde_y_zero`, `continuousOn_sfOde_deriv_x`, `continuousOn_sfOde_deriv_z`,
  `continuousOn_sfOde_deriv_y`.
* Section 3 & Appendix C, Proposition 3.2 and
  Corollary 3.3: `sfOdeLyapunov`,
  `hasDerivWithinAt_sfOdeLyapunov`, `hasDerivAt_sfOdeLyapunov`, `deriv_sfOdeLyapunov_le`,
  `deriv_sfOdeLyapunov_nonpos`, `sfOde_stationarity_rate`, `sInf_sfOde_stationarity_rate`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_09167

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A triple `(x, y, z)` of curves in `E` solves the Schedule-Free ODE (`SF-ODE`) on `(0, T]` with
momentum parameter `β` if `0 < T` and for every `t ∈ (0, T]`, `y(t) = (1 - β) • z(t) + β • x(t)`,
`z'(t) = -∇f(y(t))`, and `x'(t) = t⁻¹ • (z(t) - x(t))` within `(0, T]`. -/
def IsSfOdeSolution (f : E → ℝ) (β T : ℝ) (x y z : ℝ → E) : Prop :=
  0 < T ∧ ∀ t ∈ Ioc 0 T,
    y t = (1 - β) • z t + β • x t ∧
      HasDerivWithinAt z (-gradient f (y t)) (Ioc 0 T) t ∧
      HasDerivWithinAt x (t⁻¹ • (z t - x t)) (Ioc 0 T) t

/-- Defining formula for `IsSfOdeSolution`. -/
theorem isSfOdeSolution_def (f : E → ℝ) (β T : ℝ) (x y z : ℝ → E) :
    IsSfOdeSolution f β T x y z = (0 < T ∧ ∀ t ∈ Ioc 0 T,
      y t = (1 - β) • z t + β • x t ∧
        HasDerivWithinAt z (-gradient f (y t)) (Ioc 0 T) t ∧
        HasDerivWithinAt x (t⁻¹ • (z t - x t)) (Ioc 0 T) t) := rfl

/-- Characterization of `IsSfOdeSolution`. -/
@[simp, grind =]
theorem isSfOdeSolution_iff {f : E → ℝ} {β T : ℝ} {x y z : ℝ → E} :
    IsSfOdeSolution f β T x y z ↔ 0 < T ∧ ∀ t ∈ Ioc 0 T,
      y t = (1 - β) • z t + β • x t ∧
        HasDerivWithinAt z (-gradient f (y t)) (Ioc 0 T) t ∧
        HasDerivWithinAt x (t⁻¹ • (z t - x t)) (Ioc 0 T) t := Iff.rfl

namespace IsSfOdeSolution
variable {f : E → ℝ} {β T : ℝ} {x y z : ℝ → E}

/-- The time horizon `T` of an `SF-ODE` solution is positive. -/
theorem pos (h : IsSfOdeSolution f β T x y z) : 0 < T := h.1
/-- Algebraic coupling `y(t) = (1 - β) • z(t) + β • x(t)` on `(0, T]`. -/
theorem y_eq (h : IsSfOdeSolution f β T x y z) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    y t = (1 - β) • z t + β • x t := (h.2 t ht).1
/-- Derivative of `z` within `(0, T]` along an `SF-ODE` solution. -/
theorem hasDerivWithinAt_z (h : IsSfOdeSolution f β T x y z) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    HasDerivWithinAt z (-gradient f (y t)) (Ioc 0 T) t := (h.2 t ht).2.1
/-- Derivative of `x` within `(0, T]` along an `SF-ODE` solution. -/
theorem hasDerivWithinAt_x (h : IsSfOdeSolution f β T x y z) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    HasDerivWithinAt x (t⁻¹ • (z t - x t)) (Ioc 0 T) t := (h.2 t ht).2.2
/-- Two-sided derivative of `z` at any interior point `t ∈ (0, T)`. -/
theorem hasDerivAt_z (h : IsSfOdeSolution f β T x y z) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt z (-gradient f (y t)) t :=
  (h.hasDerivWithinAt_z (Ioo_subset_Ioc_self ht)).hasDerivAt
    (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ioc_self)
/-- Two-sided derivative of `x` at any interior point `t ∈ (0, T)`. -/
theorem hasDerivAt_x (h : IsSfOdeSolution f β T x y z) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt x (t⁻¹ • (z t - x t)) t :=
  (h.hasDerivWithinAt_x (Ioo_subset_Ioc_self ht)).hasDerivAt
    (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ioc_self)
/-- Construct an `IsSfOdeSolution` from two-sided derivatives on `(0, T]`. -/
theorem of_hasDerivAt (hT : 0 < T)
    (h : ∀ t ∈ Ioc 0 T, y t = (1 - β) • z t + β • x t ∧
      HasDerivAt z (-gradient f (y t)) t ∧ HasDerivAt x (t⁻¹ • (z t - x t)) t) :
    IsSfOdeSolution f β T x y z :=
  ⟨hT, fun t ht ↦ ⟨(h t ht).1, (h t ht).2.1.hasDerivWithinAt, (h t ht).2.2.hasDerivWithinAt⟩⟩
end IsSfOdeSolution

/-- A continuous triple `(x, y, z)` on `[0, T]` solving the `SF-ODE` on `(0, T]` with initial
value `x(0) = y(0) = z(0) = x₀`. -/
def IsSfOdeSolutionWithInit (f : E → ℝ) (β T : ℝ) (x₀ : E) (x y z : ℝ → E) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ ContinuousOn y (Icc 0 T) ∧ ContinuousOn z (Icc 0 T) ∧
    x 0 = x₀ ∧ y 0 = x₀ ∧ z 0 = x₀ ∧ IsSfOdeSolution f β T x y z

/-- Defining formula for `IsSfOdeSolutionWithInit`. -/
theorem isSfOdeSolutionWithInit_def (f : E → ℝ) (β T : ℝ) (x₀ : E) (x y z : ℝ → E) :
    IsSfOdeSolutionWithInit f β T x₀ x y z =
      (ContinuousOn x (Icc 0 T) ∧ ContinuousOn y (Icc 0 T) ∧ ContinuousOn z (Icc 0 T) ∧
        x 0 = x₀ ∧ y 0 = x₀ ∧ z 0 = x₀ ∧ IsSfOdeSolution f β T x y z) := rfl

/-- Characterization of `IsSfOdeSolutionWithInit`. -/
@[simp, grind =]
theorem isSfOdeSolutionWithInit_iff {f : E → ℝ} {β T : ℝ} {x₀ : E} {x y z : ℝ → E} :
    IsSfOdeSolutionWithInit f β T x₀ x y z ↔
      ContinuousOn x (Icc 0 T) ∧ ContinuousOn y (Icc 0 T) ∧ ContinuousOn z (Icc 0 T) ∧
        x 0 = x₀ ∧ y 0 = x₀ ∧ z 0 = x₀ ∧ IsSfOdeSolution f β T x y z := Iff.rfl

namespace IsSfOdeSolutionWithInit
variable {f : E → ℝ} {β T : ℝ} {x₀ : E} {x y z : ℝ → E}
/-- Continuity of `x` on `[0, T]`. -/
theorem continuousOn_x (h : IsSfOdeSolutionWithInit f β T x₀ x y z) :
    ContinuousOn x (Icc 0 T) := h.1
/-- Continuity of `y` on `[0, T]`. -/
theorem continuousOn_y (h : IsSfOdeSolutionWithInit f β T x₀ x y z) :
    ContinuousOn y (Icc 0 T) := h.2.1
/-- Continuity of `z` on `[0, T]`. -/
theorem continuousOn_z (h : IsSfOdeSolutionWithInit f β T x₀ x y z) :
    ContinuousOn z (Icc 0 T) := h.2.2.1
/-- Initial value `x(0) = x₀`. -/
theorem x_zero (h : IsSfOdeSolutionWithInit f β T x₀ x y z) : x 0 = x₀ := h.2.2.2.1
/-- Initial value `y(0) = x₀`. -/
theorem y_zero (h : IsSfOdeSolutionWithInit f β T x₀ x y z) : y 0 = x₀ := h.2.2.2.2.1
/-- Initial value `z(0) = x₀`. -/
theorem z_zero (h : IsSfOdeSolutionWithInit f β T x₀ x y z) : z 0 = x₀ := h.2.2.2.2.2.1
/-- Forget the initial-condition data to obtain `IsSfOdeSolution`. -/
theorem toIsSfOdeSolution (h : IsSfOdeSolutionWithInit f β T x₀ x y z) :
    IsSfOdeSolution f β T x y z := h.2.2.2.2.2.2
end IsSfOdeSolutionWithInit
end Definitions

/-! ### Averaging Integral Operator `sfOdeOpI` (`eqn:opI`) -/

section OpI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The averaging integral operator `I(w)(t) = t⁻¹ • ∫₀ᵗ s • w(s) ds` for `t > 0` and `0` for
`t ≤ 0`. -/
def sfOdeOpI (w : ℝ → E) (t : ℝ) : E :=
  if t ≤ 0 then 0 else t⁻¹ • ∫ s in (0 : ℝ)..t, s • w s

/-- Defining formula for `sfOdeOpI`. -/
theorem sfOdeOpI_def (w : ℝ → E) (t : ℝ) :
    sfOdeOpI w t = if t ≤ 0 then 0 else t⁻¹ • ∫ s in (0 : ℝ)..t, s • w s := rfl

/-- Evaluation of `sfOdeOpI` at nonpositive times `t ≤ 0`. -/
theorem sfOdeOpI_of_nonpos (w : ℝ → E) {t : ℝ} (ht : t ≤ 0) : sfOdeOpI w t = 0 := by
  rw [sfOdeOpI_def, ite_eq_left_iff.2 fun h ↦ absurd ht h]

/-- Evaluation of `sfOdeOpI` at `t = 0`. -/
@[simp, grind =]
theorem sfOdeOpI_zero (w : ℝ → E) : sfOdeOpI w 0 = 0 := sfOdeOpI_of_nonpos w le_rfl

/-- Evaluation of `sfOdeOpI` at positive times `0 < t`. -/
theorem sfOdeOpI_of_pos (w : ℝ → E) {t : ℝ} (ht : 0 < t) :
    sfOdeOpI w t = t⁻¹ • ∫ s in (0 : ℝ)..t, s • w s := by
  rw [sfOdeOpI_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 ht)]

private lemma integral_id_zero_right (t : ℝ) : ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := fun s _ ↦ by
    simpa using (hasDerivAt_pow 2 s).div_const 2
  simpa using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 t)

/-- `sfOdeOpI w t` depends only on the values of `w` on `[0, t]` when `0 ≤ t`. -/
theorem sfOdeOpI_congr_Icc {w₁ w₂ : ℝ → E} {t : ℝ} (ht : 0 ≤ t) (h : EqOn w₁ w₂ (Icc 0 t)) :
    sfOdeOpI w₁ t = sfOdeOpI w₂ t := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp
  · rw [sfOdeOpI_of_pos w₁ ht0, sfOdeOpI_of_pos w₂ ht0]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht0.le] at hs; rw [h hs]

/-- Norm bound `‖sfOdeOpI w t‖ ≤ (t / 2) * M` when `0 ≤ t` and `‖w s‖ ≤ M` on `[0, t]`. -/
theorem norm_sfOdeOpI_le {w : ℝ → E} {t M : ℝ} (ht : 0 ≤ t) (hw : ContinuousOn w (Icc 0 t))
    (hM : ∀ s ∈ Icc 0 t, ‖w s‖ ≤ M) : ‖sfOdeOpI w t‖ ≤ (t / 2) * M := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp
  · have hle : ‖∫ s in (0 : ℝ)..t, s • w s‖ ≤ (t ^ 2 / 2) * M := by
      calc ‖∫ s in (0 : ℝ)..t, s • w s‖
          ≤ ∫ s in (0 : ℝ)..t, ‖s • w s‖ := intervalIntegral.norm_integral_le_integral_norm ht0.le
        _ ≤ ∫ s in (0 : ℝ)..t, s * M :=
            intervalIntegral.integral_mono_on ht0.le
              ((continuousOn_id.smul hw).norm.intervalIntegrable_of_Icc ht0.le)
              ((continuous_id.mul continuous_const).intervalIntegrable 0 t) fun s hs ↦ by
                rw [norm_smul, Real.norm_of_nonneg hs.1]
                exact mul_le_mul_of_nonneg_left (hM s hs) hs.1
        _ = (t ^ 2 / 2) * M := by rw [intervalIntegral.integral_mul_const, integral_id_zero_right]
    rw [sfOdeOpI_of_pos w ht0, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
    calc t⁻¹ * ‖∫ s in (0 : ℝ)..t, s • w s‖ ≤ t⁻¹ * ((t ^ 2 / 2) * M) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.2 ht0.le)
      _ = (t / 2) * M := by field_simp [ht0.ne']

/-- Difference bound `‖sfOdeOpI w₁ t - sfOdeOpI w₂ t‖ ≤ (t / 2) * M` on `[0, t]`. -/
theorem norm_sfOdeOpI_sub_le {w₁ w₂ : ℝ → E} {t M : ℝ} (ht : 0 ≤ t)
    (hw₁ : ContinuousOn w₁ (Icc 0 t)) (hw₂ : ContinuousOn w₂ (Icc 0 t))
    (hM : ∀ s ∈ Icc 0 t, ‖w₁ s - w₂ s‖ ≤ M) :
    ‖sfOdeOpI w₁ t - sfOdeOpI w₂ t‖ ≤ (t / 2) * M := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp
  · have hint : (∫ s in (0 : ℝ)..t, s • w₁ s) - (∫ s in (0 : ℝ)..t, s • w₂ s) =
        ∫ s in (0 : ℝ)..t, (s • w₁ s - s • w₂ s) :=
      (intervalIntegral.integral_sub (μ := volume)
        ((continuousOn_id.smul hw₁).intervalIntegrable_of_Icc ht0.le)
        ((continuousOn_id.smul hw₂).intervalIntegrable_of_Icc ht0.le)).symm
    have hsub : sfOdeOpI w₁ t - sfOdeOpI w₂ t = sfOdeOpI (fun s ↦ w₁ s - w₂ s) t := by
      rw [sfOdeOpI_of_pos w₁ ht0, sfOdeOpI_of_pos w₂ ht0, sfOdeOpI_of_pos _ ht0, ← smul_sub, hint]
      congr 1; exact intervalIntegral.integral_congr fun s _ ↦ (smul_sub s (w₁ s) (w₂ s)).symm
    rw [hsub]; exact norm_sfOdeOpI_le ht0.le (hw₁.sub hw₂) hM

/-- As `t → 0+`, `sfOdeOpI w t → 0` whenever `w` is continuous on `[0, T]` (`0 < T`). -/
theorem tendsto_sfOdeOpI_zero {w : ℝ → E} {T : ℝ} (hT : 0 < T) (hw : ContinuousOn w (Icc 0 T)) :
    Tendsto (sfOdeOpI w) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hw 0 (left_mem_Icc.2 hT.le)) 1 zero_lt_one
  let M : ℝ := ‖w 0‖ + 1
  refine ⟨min (min δ T) (ε / M), lt_min (lt_min hδ0 hT) (div_pos hε (by positivity)),
    fun t ht_pos ht_dist ↦ ?_⟩
  have ht0 : 0 < t := ht_pos
  have ht_lt : t < min (min δ T) (ε / M) := by simpa [Real.dist_eq, abs_of_pos ht0] using ht_dist
  have hsub : Icc 0 t ⊆ Icc 0 T :=
    Icc_subset_Icc_right (ht_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hbound : ∀ s ∈ Icc 0 t, ‖w s‖ ≤ M := fun s hs ↦ by
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (ht_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hw_dist : ‖w s - w 0‖ < 1 := by simpa [dist_eq_norm] using hδ (hsub hs) hs_dist
    calc ‖w s‖ = ‖(w s - w 0) + w 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖w s - w 0‖ + ‖w 0‖ := norm_add_le _ _
      _ ≤ M := by dsimp only [M]; linarith
  have hnorm := norm_sfOdeOpI_le ht0.le (hw.mono hsub) hbound
  have hmul : t * M < ε :=
    (lt_div_iff₀ (by positivity : 0 < M)).mp (ht_lt.trans_le (min_le_right _ _))
  rw [dist_zero_right]; linarith

/-- Global continuity of `sfOdeOpI w` on `ℝ` when `w` is continuous on `ℝ`. -/
theorem continuous_sfOdeOpI {w : ℝ → E} (hw : Continuous w) : Continuous (sfOdeOpI w) := by
  rw [continuous_iff_continuousAt]; intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (continuousAt_const (y := (0 : E))).congr ?_
    filter_upwards [Iio_mem_nhds ht] with s hs; exact (sfOdeOpI_of_nonpos w hs.le).symm
  · rw [ContinuousAt, sfOdeOpI_zero]
    have hleft : Tendsto (sfOdeOpI w) (𝓝[≤] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs; exact (sfOdeOpI_of_nonpos w hs).symm)
    rw [← show 𝓝[≤] (0 : ℝ) ⊔ 𝓝[>] 0 = 𝓝 0 by
      rw [← nhdsWithin_union, Iic_union_Ioi, nhdsWithin_univ]]
    exact hleft.sup (tendsto_sfOdeOpI_zero zero_lt_one hw.continuousOn)
  · have hint : Continuous fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, s • w s :=
      intervalIntegral.continuous_primitive
        (fun a b ↦ (continuous_id.smul hw).intervalIntegrable a b) 0
    refine ((continuousAt_inv₀ ht.ne').smul hint.continuousAt).congr ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs; exact (sfOdeOpI_of_pos w hs).symm

/-- Continuity of `sfOdeOpI w` on `[0, T]` when `w` is continuous on `[0, T]`. -/
theorem continuousOn_sfOdeOpI {w : ℝ → E} {T : ℝ} (hT : 0 ≤ T) (hw : ContinuousOn w (Icc 0 T)) :
    ContinuousOn (sfOdeOpI w) (Icc 0 T) := by
  have hw_ext : Continuous fun s : ℝ ↦ w (projIcc 0 T hT s) :=
    (continuousOn_iff_continuous_domRestrict.mp hw).comp continuous_projIcc
  refine (continuous_sfOdeOpI hw_ext).continuousOn.congr fun t ht ↦ ?_
  exact sfOdeOpI_congr_Icc ht.1 fun s hs ↦ by
    simp [projIcc_of_mem hT (Icc_subset_Icc_right ht.2 hs)]

end OpI

/-! ### Integral Equation Reformulation (`prop:sf-ie`) -/

section IntegralEquivAux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit reconstruction of `z(t)` from `x` and `y` via
`z(t) = (1 - β)⁻¹ • (y(t) - β • x(t))`. -/
def sfOdeZFromYX (β : ℝ) (x y : ℝ → E) (t : ℝ) : E :=
  (1 - β)⁻¹ • (y t - β • x t)

/-- Defining formula for `sfOdeZFromYX`. -/
theorem sfOdeZFromYX_def (β : ℝ) (x y : ℝ → E) (t : ℝ) :
    sfOdeZFromYX β x y t = (1 - β)⁻¹ • (y t - β • x t) := rfl

/-- Continuity of `sfOdeZFromYX β x y` on any set where `x` and `y` are continuous. -/
theorem continuousOn_sfOdeZFromYX (β : ℝ) {x y : ℝ → E} {s : Set ℝ}
    (hx : ContinuousOn x s) (hy : ContinuousOn y s) :
    ContinuousOn (sfOdeZFromYX β x y) s :=
  (hy.sub (continuousOn_const.smul hx)).const_smul (1 - β)⁻¹

private lemma intervalIntegral_projIcc_eq {w : ℝ → E} {T t : ℝ} (hT : 0 ≤ T)
    (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..t, w (projIcc 0 T hT s)) = ∫ s in (0 : ℝ)..t, w s := by
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs; simp [projIcc_of_mem hT (Icc_subset_Icc_right ht.2 hs)]

private lemma continuousOn_integral_Icc {w : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hw : ContinuousOn w (Icc 0 T)) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, w s) (Icc 0 T) := by
  have hw_ext : Continuous fun s : ℝ ↦ w (projIcc 0 T hT s) :=
    (continuousOn_iff_continuous_domRestrict.mp hw).comp continuous_projIcc
  exact (intervalIntegral.continuous_primitive (fun a b ↦ hw_ext.intervalIntegrable a b)
    0).continuousOn.congr fun t ht ↦ (intervalIntegral_projIcc_eq hT ht).symm

private lemma norm_integral_sub_le_of_bound {g₁ g₂ : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) {B : ℝ → ℝ} (hB : Continuous B)
    (hpt : ∀ s ∈ Icc 0 t, ‖g₁ s - g₂ s‖ ≤ B s) :
    ‖∫ s in (0 : ℝ)..t, (g₁ s - g₂ s)‖ ≤ ∫ s in (0 : ℝ)..t, B s :=
  (intervalIntegral.norm_integral_le_integral_norm ht).trans
    (intervalIntegral.integral_mono_on ht
      ((hg₁.sub hg₂).norm.intervalIntegrable 0 t) (hB.intervalIntegrable 0 t) hpt)

private lemma eq_of_hasDerivAt_zero_Ioo {g : ℝ → E} {T : ℝ}
    (hcont : ContinuousOn g (Icc 0 T)) (hderiv : ∀ s ∈ Ioo 0 T, HasDerivAt g 0 s) :
    ∀ t ∈ Icc 0 T, g t = g 0 := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht0
  · rfl
  · have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε = g t := by
      filter_upwards [Ioo_mem_nhdsGT ht0] with ε hε
      exact (constant_of_has_deriv_right_zero (hcont.mono (Icc_subset_Icc hε.1.le ht.2))
        (fun s hs ↦ (hderiv s ⟨hε.1.trans_le hs.1, hs.2.trans_le ht.2⟩).hasDerivWithinAt)
        t (right_mem_Icc.2 hε.2.le)).symm
    have hlim0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
      (hcont 0 ⟨le_rfl, ht0.le.trans ht.2⟩).tendsto.mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT (ht0.trans_le ht.2)))
    exact (tendsto_nhds_unique (hlim0.congr' hev) tendsto_const_nhds).symm

private lemma hasDerivAt_integral_of_continuous [CompleteSpace E] {g : ℝ → E} (hg : Continuous g)
    (t : ℝ) : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, g s) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt

private lemma hasDerivWithinAt_integral_Ioc [CompleteSpace E] {w : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hw : ContinuousOn w (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    HasDerivWithinAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, w s) (w t) (Ioc 0 T) t := by
  let w_ext : ℝ → E := fun s ↦ w (projIcc 0 T hT.le s)
  have hw_ext : Continuous w_ext :=
    (continuousOn_iff_continuous_domRestrict.mp hw).comp continuous_projIcc
  have hwt : w_ext t = w t := by simp [w_ext, projIcc_of_mem hT.le (Ioc_subset_Icc_self ht)]
  have hd : HasDerivWithinAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, w_ext s) (w t) (Ioc 0 T) t := by
    rw [← hwt]; exact (hasDerivAt_integral_of_continuous hw_ext t).hasDerivWithinAt
  exact hd.congr
    (fun u hu ↦ (intervalIntegral_projIcc_eq (w := w) hT.le (Ioc_subset_Icc_self hu)).symm)
    (intervalIntegral_projIcc_eq (w := w) hT.le (Ioc_subset_Icc_self ht)).symm

private lemma inv_one_sub_smul_sub {β : ℝ} (h1β : 1 - β ≠ 0) (x₀ : E) :
    (1 - β)⁻¹ • (x₀ - β • x₀) = x₀ := by
  rw [show x₀ - β • x₀ = (1 - β) • x₀ by module, smul_smul, inv_mul_cancel₀ h1β, one_smul]

end IntegralEquivAux

section IntegralEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `y` solves the Schedule-Free integral equation on `[0, T]` with initial point `x₀` if `y` is
continuous on `[0, T]` and `y(t) = x₀ - ∫₀ᵗ ∇f(y(s)) ds + β • sfOdeOpI (∇f ∘ y) t` for all
`t ∈ [0, T]`. -/
def IsSfOdeIntegralSol (f : E → ℝ) (β T : ℝ) (x₀ : E) (y : ℝ → E) : Prop :=
  ContinuousOn y (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
    y t = x₀ - (∫ s in (0 : ℝ)..t, gradient f (y s)) + β • sfOdeOpI (fun s ↦ gradient f (y s)) t

/-- Defining formula for `IsSfOdeIntegralSol`. -/
theorem isSfOdeIntegralSol_def (f : E → ℝ) (β T : ℝ) (x₀ : E) (y : ℝ → E) :
    IsSfOdeIntegralSol f β T x₀ y = (ContinuousOn y (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
      y t = x₀ - (∫ s in (0 : ℝ)..t, gradient f (y s)) +
        β • sfOdeOpI (fun s ↦ gradient f (y s)) t) := rfl

/-- Characterization of `IsSfOdeIntegralSol`. -/
@[simp, grind =]
theorem isSfOdeIntegralSol_iff {f : E → ℝ} {β T : ℝ} {x₀ : E} {y : ℝ → E} :
    IsSfOdeIntegralSol f β T x₀ y ↔ ContinuousOn y (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
      y t = x₀ - (∫ s in (0 : ℝ)..t, gradient f (y s)) +
        β • sfOdeOpI (fun s ↦ gradient f (y s)) t := Iff.rfl

/-- Explicit reconstruction of `x(t)` from `y` via `x(t) = x₀ - ∫₀ᵗ ∇f(y(s)) ds + I(∇f ∘ y)(t)`. -/
def sfOdeXFromY (f : E → ℝ) (x₀ : E) (y : ℝ → E) (t : ℝ) : E :=
  x₀ - (∫ s in (0 : ℝ)..t, gradient f (y s)) + sfOdeOpI (fun s ↦ gradient f (y s)) t

/-- Defining formula for `sfOdeXFromY`. -/
theorem sfOdeXFromY_def (f : E → ℝ) (x₀ : E) (y : ℝ → E) (t : ℝ) :
    sfOdeXFromY f x₀ y t =
      x₀ - (∫ s in (0 : ℝ)..t, gradient f (y s)) + sfOdeOpI (fun s ↦ gradient f (y s)) t := rfl

/-- Value of `sfOdeXFromY` at `t = 0`. -/
@[simp, grind =]
theorem sfOdeXFromY_zero (f : E → ℝ) (x₀ : E) (y : ℝ → E) : sfOdeXFromY f x₀ y 0 = x₀ := by
  simp [sfOdeXFromY_def]

/-- Continuity of `sfOdeXFromY f x₀ y` on `[0, T]` when `∇f` is continuous and `y` is continuous
on `[0, T]`. -/
theorem continuousOn_sfOdeXFromY {f : E → ℝ} {T : ℝ} (hT : 0 ≤ T) (x₀ : E) {y : ℝ → E}
    (hf : Continuous (gradient f)) (hy : ContinuousOn y (Icc 0 T)) :
    ContinuousOn (sfOdeXFromY f x₀ y) (Icc 0 T) :=
  (continuousOn_const.sub (continuousOn_integral_Icc hT (hf.comp_continuousOn hy))).add
    (continuousOn_sfOdeOpI hT (hf.comp_continuousOn hy))

/-- Equivalence between `IsSfOdeSolutionWithInit` on `[0, T]` and the Volterra-type integral
formulation, assuming `Continuous (gradient f)`. -/
theorem sfOde_iff_integral_eq_of_continuous_grad {f : E → ℝ} {β T : ℝ} {x₀ : E} {x y z : ℝ → E}
    (hT : 0 < T) (hβ : β ≠ 1) (hf : Continuous (gradient f)) :
    IsSfOdeSolutionWithInit f β T x₀ x y z ↔
      IsSfOdeIntegralSol f β T x₀ y ∧
        (∀ t ∈ Icc 0 T, x t = sfOdeXFromY f x₀ y t) ∧
        (∀ t ∈ Icc 0 T, z t = sfOdeZFromYX β x y t) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.2 hβ.symm
  constructor
  · intro hsol
    let w_ext : ℝ → E := fun s ↦ gradient f (y (projIcc 0 T hT.le s))
    have hw_ext : Continuous w_ext :=
      hf.comp ((continuousOn_iff_continuous_domRestrict.mp hsol.continuousOn_y).comp
        continuous_projIcc)
    have hint_w : ∀ t ∈ Icc 0 T,
        (∫ s in (0 : ℝ)..t, w_ext s) = ∫ s in (0 : ℝ)..t, gradient f (y s) :=
      fun t ht ↦ intervalIntegral_projIcc_eq (w := fun s ↦ gradient f (y s)) hT.le ht
    have hint_sw : ∀ t ∈ Icc 0 T,
        (∫ s in (0 : ℝ)..t, s • w_ext s) = ∫ s in (0 : ℝ)..t, s • gradient f (y s) := fun t ht ↦ by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; simp [w_ext, projIcc_of_mem hT.le (Icc_subset_Icc_right ht.2 hs)]
    let φ : ℝ → E := fun s ↦ z s - x₀ + ∫ u in (0 : ℝ)..s, w_ext u
    have hφ_cont : ContinuousOn φ (Icc 0 T) :=
      (hsol.continuousOn_z.sub continuousOn_const).add
        (intervalIntegral.continuous_primitive (fun a b ↦ hw_ext.intervalIntegrable a b)
          0).continuousOn
    have hφ_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt φ 0 s := fun s hs ↦ by
      have hws : w_ext s = gradient f (y s) := by
        simp [w_ext, projIcc_of_mem hT.le (Ioo_subset_Icc_self hs)]
      have hd2 := hasDerivAt_integral_of_continuous hw_ext s
      rw [hws] at hd2
      exact ((hsol.toIsSfOdeSolution.hasDerivAt_z hs).sub_const x₀ |>.add hd2).congr_deriv
        (by simp)
    have hφ_zero : ∀ t ∈ Icc 0 T, z t = x₀ - ∫ u in (0 : ℝ)..t, gradient f (y u) := fun t ht ↦ by
      have h0 := eq_of_hasDerivAt_zero_Ioo hφ_cont hφ_deriv t ht
      rw [show φ 0 = 0 by simp [φ, hsol.z_zero]] at h0
      change z t - x₀ + ∫ u in (0 : ℝ)..t, w_ext u = 0 at h0; rw [hint_w t ht] at h0
      calc z t = (z t - x₀ + ∫ u in (0 : ℝ)..t, gradient f (y u)) +
            (x₀ - ∫ u in (0 : ℝ)..t, gradient f (y u)) := by abel
        _ = x₀ - ∫ u in (0 : ℝ)..t, gradient f (y u) := by rw [h0, zero_add]
    let g : ℝ → E := fun s ↦
      s • (x s - x₀) + s • (∫ u in (0 : ℝ)..s, w_ext u) - ∫ u in (0 : ℝ)..s, u • w_ext u
    have hg_cont : ContinuousOn g (Icc 0 T) :=
      ((continuousOn_id.smul (hsol.continuousOn_x.sub continuousOn_const)).add
        (continuousOn_id.smul (intervalIntegral.continuous_primitive
          (fun a b ↦ hw_ext.intervalIntegrable a b) 0).continuousOn)).sub
        (intervalIntegral.continuous_primitive
          (fun a b ↦ (continuous_id.smul hw_ext).intervalIntegrable a b) 0).continuousOn
    have hg_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt g 0 s := fun s hs ↦ by
      have hws : w_ext s = gradient f (y s) := by
        simp [w_ext, projIcc_of_mem hT.le (Ioo_subset_Icc_self hs)]
      have hd1 : HasDerivAt (fun r : ℝ ↦ r • (x r - x₀)) (z s - x₀) s := by
        refine ((hasDerivAt_id' s).smul
          ((hsol.toIsSfOdeSolution.hasDerivAt_x hs).sub_const x₀)).congr_deriv ?_
        simp only [one_smul, smul_smul, mul_inv_cancel₀ hs.1.ne']; abel
      have hd_int1 : HasDerivAt (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, w_ext u) (gradient f (y s)) s := by
        simpa [hws] using hasDerivAt_integral_of_continuous hw_ext s
      have hd2 : HasDerivAt (fun r : ℝ ↦ r • ∫ u in (0 : ℝ)..r, w_ext u)
          ((∫ u in (0 : ℝ)..s, w_ext u) + s • gradient f (y s)) s :=
        ((hasDerivAt_id' s).smul hd_int1).congr_deriv (by simp only [one_smul]; abel)
      have hd3 : HasDerivAt (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, u • w_ext u)
          (s • gradient f (y s)) s := by
        simpa [hws] using hasDerivAt_integral_of_continuous (continuous_id.smul hw_ext) s
      refine ((hd1.add hd2).sub hd3).congr_deriv ?_
      have hφs : z s - x₀ + ∫ u in (0 : ℝ)..s, w_ext u = 0 := by
        rw [hφ_zero s (Ioo_subset_Icc_self hs), hint_w s (Ioo_subset_Icc_self hs)]; abel
      calc z s - x₀ + ((∫ u in (0 : ℝ)..s, w_ext u) + s • gradient f (y s)) -
            s • gradient f (y s) = z s - x₀ + ∫ u in (0 : ℝ)..s, w_ext u := by abel
        _ = 0 := hφs
    have hx_eq : ∀ t ∈ Icc 0 T, x t = sfOdeXFromY f x₀ y t := fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | ht0
      · simp [hsol.x_zero]
      · have h0 := eq_of_hasDerivAt_zero_Ioo hg_cont hg_deriv t ht
        rw [show g 0 = 0 by simp [g]] at h0
        change (t • (x t - x₀) + t • ∫ u in (0 : ℝ)..t, w_ext u) -
          ∫ u in (0 : ℝ)..t, u • w_ext u = 0 at h0
        rw [hint_w t ht, hint_sw t ht] at h0
        have hmul : t • (x t - x₀) = -(t • ∫ u in (0 : ℝ)..t, gradient f (y u)) +
            ∫ u in (0 : ℝ)..t, u • gradient f (y u) := by
          calc t • (x t - x₀) = ((t • (x t - x₀) + t • ∫ u in (0 : ℝ)..t, gradient f (y u)) -
                ∫ u in (0 : ℝ)..t, u • gradient f (y u)) +
              (-(t • ∫ u in (0 : ℝ)..t, gradient f (y u)) +
                ∫ u in (0 : ℝ)..t, u • gradient f (y u)) := by abel
            _ = _ := by rw [h0, zero_add]
        have hinv : x t - x₀ = t⁻¹ • (-(t • ∫ u in (0 : ℝ)..t, gradient f (y u)) +
            ∫ u in (0 : ℝ)..t, u • gradient f (y u)) := by
          rw [← hmul, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
        rw [eq_add_of_sub_eq hinv, sfOdeXFromY_def, sfOdeOpI_of_pos _ ht0, smul_add, smul_neg,
          smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]; abel
    have hz_eq : ∀ t ∈ Icc 0 T, z t = sfOdeZFromYX β x y t := fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | ht0
      · rw [hsol.z_zero, sfOdeZFromYX_def, hsol.y_zero, hsol.x_zero, inv_one_sub_smul_sub h1β]
      · rw [sfOdeZFromYX_def, hsol.toIsSfOdeSolution.y_eq ⟨ht0, ht.2⟩, add_sub_cancel_right,
          smul_smul, inv_mul_cancel₀ h1β, one_smul]
    have hy_eq : ∀ t ∈ Icc 0 T, y t = x₀ - (∫ s in (0 : ℝ)..t, gradient f (y s)) +
        β • sfOdeOpI (fun s ↦ gradient f (y s)) t := fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | ht0
      · simp [hsol.y_zero]
      · rw [hsol.toIsSfOdeSolution.y_eq ⟨ht0, ht.2⟩, hφ_zero t ht, hx_eq t ht, sfOdeXFromY_def]
        module
    exact ⟨⟨hsol.continuousOn_y, hy_eq⟩, hx_eq, hz_eq⟩
  · rintro ⟨⟨hy_cont, hy_eq⟩, hx_eq, hz_eq⟩
    have hw : ContinuousOn (fun s ↦ gradient f (y s)) (Icc 0 T) := hf.comp_continuousOn hy_cont
    have hx_cont : ContinuousOn x (Icc 0 T) :=
      (continuousOn_sfOdeXFromY hT.le x₀ hf hy_cont).congr hx_eq
    have hz_cont : ContinuousOn z (Icc 0 T) :=
      (continuousOn_sfOdeZFromYX β hx_cont hy_cont).congr hz_eq
    have hy0 : y 0 = x₀ := by simpa using hy_eq 0 (left_mem_Icc.2 hT.le)
    have hx0 : x 0 = x₀ := by simpa using hx_eq 0 (left_mem_Icc.2 hT.le)
    have hz0 : z 0 = x₀ := by
      rw [hz_eq 0 (left_mem_Icc.2 hT.le), sfOdeZFromYX_def, hy0, hx0, inv_one_sub_smul_sub h1β]
    refine ⟨hx_cont, hy_cont, hz_cont, hx0, hy0, hz0, hT, fun t ht ↦ ?_⟩
    have ht_icc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    have hy_coup : y t = (1 - β) • z t + β • x t := by
      rw [hz_eq t ht_icc, sfOdeZFromYX_def, smul_smul, mul_inv_cancel₀ h1β, one_smul,
        sub_add_cancel]
    have hz_int : ∀ u ∈ Icc 0 T, z u = x₀ - ∫ s in (0 : ℝ)..u, gradient f (y s) := fun u hu ↦ by
      rw [hz_eq u hu, sfOdeZFromYX_def, hy_eq u hu, hx_eq u hu, sfOdeXFromY_def]
      have halg : (x₀ - (∫ s in (0 : ℝ)..u, gradient f (y s)) +
            β • sfOdeOpI (fun s ↦ gradient f (y s)) u) -
          β • (x₀ - (∫ s in (0 : ℝ)..u, gradient f (y s)) +
            sfOdeOpI (fun s ↦ gradient f (y s)) u) =
          (1 - β) • (x₀ - ∫ s in (0 : ℝ)..u, gradient f (y s)) := by module
      rw [halg, smul_smul, inv_mul_cancel₀ h1β, one_smul]
    have hd_z : HasDerivWithinAt z (-gradient f (y t)) (Ioc 0 T) t :=
      ((hasDerivWithinAt_integral_Ioc hT hw ht).const_sub x₀).congr
        (fun u hu ↦ hz_int u (Ioc_subset_Icc_self hu)) (hz_int t ht_icc)
    have hx_sub_z : ∀ u ∈ Ioc 0 T,
        u • (z u - x u) = -∫ s in (0 : ℝ)..u, s • gradient f (y s) := fun u hu ↦ by
      have hu_icc : u ∈ Icc 0 T := Ioc_subset_Icc_self hu
      rw [hz_int u hu_icc, hx_eq u hu_icc, sfOdeXFromY_def, sfOdeOpI_of_pos _ hu.1]
      have hdiff : (x₀ - ∫ s in (0 : ℝ)..u, gradient f (y s)) -
          (x₀ - (∫ s in (0 : ℝ)..u, gradient f (y s)) +
            u⁻¹ • ∫ s in (0 : ℝ)..u, s • gradient f (y s)) =
          -(u⁻¹ • ∫ s in (0 : ℝ)..u, s • gradient f (y s)) := by abel
      rw [hdiff, smul_neg, smul_smul, mul_inv_cancel₀ hu.1.ne', one_smul]
    have hd_prod : HasDerivWithinAt (fun u : ℝ ↦ u • (z u - x u))
        (-(t • gradient f (y t))) (Ioc 0 T) t :=
      (hasDerivWithinAt_integral_Ioc hT (continuousOn_id.smul hw) ht).neg.congr
        (fun u hu ↦ hx_sub_z u hu) (hx_sub_z t ht)
    have hd_z_sub_x : HasDerivWithinAt (fun u : ℝ ↦ z u - x u)
        (-gradient f (y t) - t⁻¹ • (z t - x t)) (Ioc 0 T) t := by
      have hinv : ∀ u ∈ Ioc 0 T, z u - x u = u⁻¹ • (u • (z u - x u)) := fun u hu ↦ by
        rw [smul_smul, inv_mul_cancel₀ hu.1.ne', one_smul]
      refine (((hasDerivAt_inv ht.1.ne').hasDerivWithinAt.smul hd_prod).congr
        (fun u hu ↦ hinv u hu) (hinv t ht)).congr_deriv ?_
      have ht0 : t ≠ 0 := ht.1.ne'
      have hc2 : -(t ^ 2)⁻¹ * t = -t⁻¹ := by field_simp [ht0]
      rw [smul_neg, smul_smul, inv_mul_cancel₀ ht0, one_smul, smul_smul, hc2, neg_smul]; abel
    have hd_x : HasDerivWithinAt x (t⁻¹ • (z t - x t)) (Ioc 0 T) t := by
      convert hd_z.sub hd_z_sub_x using 1
      · ext u; simp only [Pi.sub_apply]; abel
      · abel
    exact ⟨hy_coup, hd_z, hd_x⟩

/-- Equivalence between `IsSfOdeSolutionWithInit` on `[0, T]` and the Volterra-type integral
formulation under `TauCeti.HasLipschitzGrad`. -/
theorem sfOde_iff_integral_eq {L : ℝ} {f : E → ℝ} {β T : ℝ} {x₀ : E} {x y z : ℝ → E}
    (hT : 0 < T) (hβ : β ≠ 1) (hf : TauCeti.HasLipschitzGrad L f (gradient f)) :
    IsSfOdeSolutionWithInit f β T x₀ x y z ↔
      IsSfOdeIntegralSol f β T x₀ y ∧
        (∀ t ∈ Icc 0 T, x t = sfOdeXFromY f x₀ y t) ∧
        (∀ t ∈ Icc 0 T, z t = sfOdeZFromYX β x y t) :=
  sfOde_iff_integral_eq_of_continuous_grad hT hβ hf.continuous_grad

end IntegralEquiv

/-! ### Local Contraction (`prop:t-is-contraction`) and Global Well-Posedness -/

section ExtendAux

variable {E : Type*} [TopologicalSpace E]

/-- Canonical continuous extension of a path `y ∈ C([0, T], E)` to `ℝ` via `Set.projIcc`. -/
def sfOdeExtendPathIcc {T : ℝ} (hT : 0 ≤ T) (y : C(Icc 0 T, E)) (t : ℝ) : E :=
  y (projIcc 0 T hT t)

/-- Defining formula for `sfOdeExtendPathIcc`. -/
theorem sfOdeExtendPathIcc_def {T : ℝ} (hT : 0 ≤ T) (y : C(Icc 0 T, E)) (t : ℝ) :
    sfOdeExtendPathIcc hT y t = y (projIcc 0 T hT t) := rfl

private lemma continuous_sfOdeExtendPathIcc {T : ℝ} (hT : 0 ≤ T) (y : C(Icc 0 T, E)) :
    Continuous (sfOdeExtendPathIcc hT y) :=
  y.continuous.comp continuous_projIcc

/-- On `[0, T]`, `sfOdeExtendPathIcc` agrees with evaluation on `Icc 0 T`. -/
theorem sfOdeExtendPathIcc_of_mem {T : ℝ} (hT : 0 ≤ T) (y : C(Icc 0 T, E)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : sfOdeExtendPathIcc hT y t = y ⟨t, ht⟩ := by
  simp [sfOdeExtendPathIcc, projIcc_of_mem hT ht]

end ExtendAux

/-- The complete affine subspace `{y ∈ C([0, T], E) | y(0) = x₀}` of continuous paths on `[0, T]`
anchored at `x₀`. -/
abbrev SfOdePathSpace {E : Type*} [NormedAddCommGroup E] (T : ℝ) (hT : 0 < T) (x₀ : E) :=
  {y : C(Icc 0 T, E) // y ⟨0, left_mem_Icc.2 hT.le⟩ = x₀}

/-- Constant path `t ↦ x₀` inhabiting `SfOdePathSpace T hT x₀`. -/
local instance instInhabitedSfOdePathSpace {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (hT : 0 < T) (x₀ : E) :
    Inhabited (SfOdePathSpace T hT x₀) :=
  ⟨⟨ContinuousMap.const _ x₀, rfl⟩⟩

/-- Completeness of `SfOdePathSpace T hT x₀` as a closed fiber of evaluation at `0`. -/
local instance instCompleteSpaceSfOdePathSpace {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (T : ℝ) (hT : 0 < T) (x₀ : E) :
    CompleteSpace (SfOdePathSpace T hT x₀) :=
  (isClosed_singleton.preimage (continuous_eval_const _)).completeSpace_coe

section WellPosedness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Schedule-Free Picard operator `T` mapping `y ∈ SfOdePathSpace T hT x₀` to
`t ↦ x₀ - ∫₀ᵗ ∇f(y(s)) ds + β • sfOdeOpI (∇f ∘ y) t`. -/
def sfOdePicardOp (f : E → ℝ) (β T : ℝ) (hT : 0 < T) (x₀ : E)
    (hf : Continuous (gradient f)) (y : SfOdePathSpace T hT x₀) :
    SfOdePathSpace T hT x₀ where
  val :=
    { toFun := fun t ↦
        x₀ - (∫ s in (0 : ℝ)..(t : ℝ), gradient f (sfOdeExtendPathIcc hT.le y.1 s)) +
          β • sfOdeOpI (fun s ↦ gradient f (sfOdeExtendPathIcc hT.le y.1 s)) (t : ℝ)
      continuous_toFun := by
        have hw : Continuous fun s : ℝ ↦ gradient f (sfOdeExtendPathIcc hT.le y.1 s) :=
          hf.comp (continuous_sfOdeExtendPathIcc hT.le y.1)
        exact ((continuous_const.sub (intervalIntegral.continuous_primitive
          (fun a b ↦ hw.intervalIntegrable a b) 0)).add
          (continuous_const.smul (continuous_sfOdeOpI hw))).comp continuous_subtype_val }
  property := by simp

/-- Pointwise evaluation formula for `sfOdePicardOp`. -/
theorem sfOdePicardOp_apply (f : E → ℝ) (β T : ℝ) (hT : 0 < T) (x₀ : E)
    (hf : Continuous (gradient f)) (y : SfOdePathSpace T hT x₀) (t : Icc 0 T) :
    (sfOdePicardOp f β T hT x₀ hf y).1 t =
      x₀ - (∫ s in (0 : ℝ)..(t : ℝ), gradient f (sfOdeExtendPathIcc hT.le y.1 s)) +
        β • sfOdeOpI (fun s ↦ gradient f (sfOdeExtendPathIcc hT.le y.1 s)) (t : ℝ) := rfl

/-- Fixed points of `sfOdePicardOp` correspond to solutions of `IsSfOdeIntegralSol`. -/
theorem sfOdePicardOp_fixedPoint_iff_integralSol {f : E → ℝ} {β T : ℝ} {hT : 0 < T} {x₀ : E}
    (hf : Continuous (gradient f)) (y : SfOdePathSpace T hT x₀) :
    sfOdePicardOp f β T hT x₀ hf y = y ↔
      IsSfOdeIntegralSol f β T x₀ (sfOdeExtendPathIcc hT.le y.1) := by
  rw [Subtype.ext_iff, ContinuousMap.ext_iff]
  constructor
  · intro hfix
    refine ⟨(continuous_sfOdeExtendPathIcc hT.le y.1).continuousOn, fun t ht ↦ ?_⟩
    have hpt := hfix ⟨t, ht⟩
    rw [sfOdeExtendPathIcc_of_mem hT.le y.1 ht, ← hpt, sfOdePicardOp_apply]
  · rintro ⟨_, heq⟩ ⟨t, ht⟩
    have hpt := heq t ht
    rw [sfOdeExtendPathIcc_of_mem hT.le y.1 ht] at hpt; exact hpt.symm

/-- Positivity of the local contraction horizon `(2 * L + 2 * ‖gradient f x₀‖)⁻¹` when `0 < L`. -/
theorem sfOdeLocalTime_pos {L : ℝ} (hL : 0 < L) (f : E → ℝ) (x₀ : E) :
    0 < (2 * L + 2 * ‖gradient f x₀‖)⁻¹ :=
  inv_pos.2 (by have hn : 0 ≤ ‖gradient f x₀‖ := norm_nonneg _; linarith)

/-- Upper bound `(2 * L + 2 * ‖gradient f x₀‖)⁻¹ ≤ (2 * L)⁻¹` when `0 < L`. -/
theorem sfOdeLocalTime_le {L : ℝ} (hL : 0 < L) (f : E → ℝ) (x₀ : E) :
    (2 * L + 2 * ‖gradient f x₀‖)⁻¹ ≤ (2 * L)⁻¹ :=
  inv_anti₀ (by linarith) (by have hn : 0 ≤ ‖gradient f x₀‖ := norm_nonneg _; linarith)

private lemma sfOdePicardOp_sub_apply {f : E → ℝ} {β T : ℝ} {hT : 0 < T} {x₀ : E}
    (hf : Continuous (gradient f)) (y w : SfOdePathSpace T hT x₀) (t : Icc 0 T) :
    (sfOdePicardOp f β T hT x₀ hf y).1 t - (sfOdePicardOp f β T hT x₀ hf w).1 t =
      -(∫ s in (0 : ℝ)..(t : ℝ),
        (gradient f (sfOdeExtendPathIcc hT.le y.1 s) -
          gradient f (sfOdeExtendPathIcc hT.le w.1 s))) +
        β • (sfOdeOpI (fun s ↦ gradient f (sfOdeExtendPathIcc hT.le y.1 s)) (t : ℝ) -
          sfOdeOpI (fun s ↦ gradient f (sfOdeExtendPathIcc hT.le w.1 s)) (t : ℝ)) := by
  let gy : ℝ → E := fun s ↦ gradient f (sfOdeExtendPathIcc hT.le y.1 s)
  let gw : ℝ → E := fun s ↦ gradient f (sfOdeExtendPathIcc hT.le w.1 s)
  have hint : (∫ s in (0 : ℝ)..(t : ℝ), gy s) - (∫ s in (0 : ℝ)..(t : ℝ), gw s) =
      ∫ s in (0 : ℝ)..(t : ℝ), (gy s - gw s) :=
    (intervalIntegral.integral_sub (μ := volume)
      ((hf.comp (continuous_sfOdeExtendPathIcc hT.le y.1)).intervalIntegrable 0 _)
      ((hf.comp (continuous_sfOdeExtendPathIcc hT.le w.1)).intervalIntegrable 0 _)).symm
  change (x₀ - ∫ s in (0 : ℝ)..(t : ℝ), gy s) + β • sfOdeOpI gy (t : ℝ) -
    ((x₀ - ∫ s in (0 : ℝ)..(t : ℝ), gw s) + β • sfOdeOpI gw (t : ℝ)) =
    -(∫ s in (0 : ℝ)..(t : ℝ), (gy s - gw s)) + β • (sfOdeOpI gy (t : ℝ) - sfOdeOpI gw (t : ℝ))
  rw [← hint, smul_sub]; abel

/-- Local `(3 / 4)`-contraction of `sfOdePicardOp` on `[0, (2 * L + 2 * ‖gradient f x₀‖)⁻¹]`. -/
theorem sfOdePicardOp_contractingWith_local {L : ℝ} (hL : 0 < L) {f : E → ℝ} {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x₀ : E) (hf : TauCeti.HasLipschitzGrad L f (gradient f)) :
    ContractingWith (3 / 4 : ℝ≥0)
      (sfOdePicardOp f β (2 * L + 2 * ‖gradient f x₀‖)⁻¹
        (sfOdeLocalTime_pos hL f x₀) x₀ hf.continuous_grad) := by
  let T : ℝ := (2 * L + 2 * ‖gradient f x₀‖)⁻¹
  let hT : 0 < T := sfOdeLocalTime_pos hL f x₀
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y w ↦ ?_⟩
  have hcast : ((3 / 4 : ℝ≥0) : ℝ) = 3 / 4 := by norm_num
  rw [hcast, Subtype.dist_eq, ContinuousMap.dist_le (by positivity)]
  intro t
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  let gy : ℝ → E := fun s ↦ gradient f (sfOdeExtendPathIcc hT.le y.1 s)
  let gw : ℝ → E := fun s ↦ gradient f (sfOdeExtendPathIcc hT.le w.1 s)
  have hgy : Continuous gy := hf.continuous_grad.comp (continuous_sfOdeExtendPathIcc hT.le y.1)
  have hgw : Continuous gw := hf.continuous_grad.comp (continuous_sfOdeExtendPathIcc hT.le w.1)
  have hlip_pt : ∀ s ∈ Icc (0 : ℝ) (t : ℝ), ‖gy s - gw s‖ ≤ L * dist y.1 w.1 := fun s _ ↦
    (hf.lipschitz _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _) hL.le)
  have hint_norm : ‖∫ s in (0 : ℝ)..(t : ℝ), (gy s - gw s)‖ ≤ (t : ℝ) * (L * dist y.1 w.1) := by
    calc ‖∫ s in (0 : ℝ)..(t : ℝ), (gy s - gw s)‖
        ≤ ∫ _s in (0 : ℝ)..(t : ℝ), L * dist y.1 w.1 :=
          norm_integral_sub_le_of_bound ht0 hgy hgw continuous_const hlip_pt
      _ = (t : ℝ) * (L * dist y.1 w.1) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hop_norm : ‖sfOdeOpI gy (t : ℝ) - sfOdeOpI gw (t : ℝ)‖ ≤
      ((t : ℝ) / 2) * (L * dist y.1 w.1) :=
    norm_sfOdeOpI_sub_le ht0 hgy.continuousOn hgw.continuousOn hlip_pt
  have hLT : L * T ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (sfOdeLocalTime_le hL f x₀) hL.le).trans_eq (by field_simp [hL.ne'])
  rw [dist_eq_norm, sfOdePicardOp_sub_apply hf.continuous_grad y w t]
  change ‖-(∫ s in (0 : ℝ)..(t : ℝ), (gy s - gw s)) +
      β • (sfOdeOpI gy (t : ℝ) - sfOdeOpI gw (t : ℝ))‖ ≤ (3 / 4) * dist y.1 w.1
  calc ‖-(∫ s in (0 : ℝ)..(t : ℝ), (gy s - gw s)) +
          β • (sfOdeOpI gy (t : ℝ) - sfOdeOpI gw (t : ℝ))‖
      ≤ ‖∫ s in (0 : ℝ)..(t : ℝ), (gy s - gw s)‖ +
          β * ‖sfOdeOpI gy (t : ℝ) - sfOdeOpI gw (t : ℝ)‖ := by
        simpa [norm_neg, norm_smul, Real.norm_of_nonneg hβ0] using
          norm_add_le (-(∫ s in (0 : ℝ)..(t : ℝ), (gy s - gw s)))
            (β • (sfOdeOpI gy (t : ℝ) - sfOdeOpI gw (t : ℝ)))
    _ ≤ (t : ℝ) * (L * dist y.1 w.1) + β * (((t : ℝ) / 2) * (L * dist y.1 w.1)) := by gcongr
    _ = (1 + β / 2) * (L * (t : ℝ)) * dist y.1 w.1 := by ring
    _ ≤ (3 / 2) * (L * T) * dist y.1 w.1 := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left t.2.2 hL.le)
          (mul_nonneg hL.le ht0) (by norm_num)) dist_nonneg
    _ ≤ (3 / 2) * (1 / 2) * dist y.1 w.1 := by gcongr
    _ = (3 / 4) * dist y.1 w.1 := by ring

private noncomputable def sfOdeScaleEquiv (c T : ℝ) (hT : 0 < T) (x₀ : E) :
    SfOdePathSpace T hT x₀ ≃ SfOdePathSpace T hT x₀ where
  toFun u :=
    ⟨{ toFun := fun t ↦ Real.exp (c * (t : ℝ)) • u.1 t
       continuous_toFun :=
         (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
           u.1.continuous },
      by simp [u.2]⟩
  invFun y :=
    ⟨{ toFun := fun t ↦ Real.exp (-c * (t : ℝ)) • y.1 t
       continuous_toFun :=
         (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
           y.1.continuous },
      by simp [y.2]⟩
  left_inv u := by ext t; simp [smul_smul, ← Real.exp_add]
  right_inv y := by ext t; simp [smul_smul, ← Real.exp_add]

private noncomputable def sfOdeWeightedPicardOp {L : ℝ} (f : E → ℝ) (β T : ℝ) (hT : 0 < T)
    (x₀ : E) (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (u : SfOdePathSpace T hT x₀) : SfOdePathSpace T hT x₀ :=
  (sfOdeScaleEquiv (3 * max L 1) T hT x₀).symm
    (sfOdePicardOp f β T hT x₀ hf.continuous_grad
      (sfOdeScaleEquiv (3 * max L 1) T hT x₀ u))

private lemma integral_exp_mul_zero_right {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (c * s) = (Real.exp (c * t) - 1) / c := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ Real.exp (c * r) / c) (Real.exp (c * s)) s := fun s _ ↦ by
    have h := ((Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id' s).const_mul c)).div_const c
    exact h.congr_deriv (by simp [mul_div_cancel_right₀ _ hc])
  simpa [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)

private lemma sfOdeWeightedPicardOp_contractingWith {L : ℝ} {f : E → ℝ} {β T : ℝ} (hT : 0 < T)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x₀ : E) (hf : TauCeti.HasLipschitzGrad L f (gradient f)) :
    ContractingWith (2 / 3 : ℝ≥0) (sfOdeWeightedPicardOp f β T hT x₀ hf) := by
  have hL0 : 0 ≤ L := hf.nonneg
  let c : ℝ := 3 * max L 1
  have hc : 0 < c := by have h1 : (1 : ℝ) ≤ max L 1 := le_max_right L 1; linarith
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  have hcast : ((2 / 3 : ℝ≥0) : ℝ) = 2 / 3 := by norm_num
  rw [hcast, Subtype.dist_eq, ContinuousMap.dist_le (by positivity)]
  intro t
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  let y := sfOdeScaleEquiv c T hT x₀ u
  let w := sfOdeScaleEquiv c T hT x₀ v
  let gy : ℝ → E := fun s ↦ gradient f (sfOdeExtendPathIcc hT.le y.1 s)
  let gw : ℝ → E := fun s ↦ gradient f (sfOdeExtendPathIcc hT.le w.1 s)
  have hgy : Continuous gy := hf.continuous_grad.comp (continuous_sfOdeExtendPathIcc hT.le y.1)
  have hgw : Continuous gw := hf.continuous_grad.comp (continuous_sfOdeExtendPathIcc hT.le w.1)
  have hB : Continuous fun s : ℝ ↦ (L * dist u.1 v.1) * Real.exp (c * s) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hlip_pt : ∀ s ∈ Icc (0 : ℝ) (t : ℝ),
      ‖gy s - gw s‖ ≤ (L * dist u.1 v.1) * Real.exp (c * s) := fun s hs ↦ by
    have hsT : s ∈ Icc 0 T := Icc_subset_Icc_right t.2.2 hs
    have harg : sfOdeExtendPathIcc hT.le y.1 s - sfOdeExtendPathIcc hT.le w.1 s =
        Real.exp (c * s) • (u.1 ⟨s, hsT⟩ - v.1 ⟨s, hsT⟩) := by
      rw [sfOdeExtendPathIcc_of_mem hT.le y.1 hsT, sfOdeExtendPathIcc_of_mem hT.le w.1 hsT]
      simp [y, w, sfOdeScaleEquiv, smul_sub]
    calc ‖gy s - gw s‖
        ≤ L * ‖sfOdeExtendPathIcc hT.le y.1 s - sfOdeExtendPathIcc hT.le w.1 s‖ :=
          hf.lipschitz _ _
      _ = L * (Real.exp (c * s) * ‖u.1 ⟨s, hsT⟩ - v.1 ⟨s, hsT⟩‖) := by
          rw [harg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ L * (Real.exp (c * s) * dist u.1 v.1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hL0
          rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _
      _ = (L * dist u.1 v.1) * Real.exp (c * s) := by ring
  have hexp_int : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * s) ≤ Real.exp (c * (t : ℝ)) / c := by
    rw [integral_exp_mul_zero_right hc.ne']
    exact div_le_div_of_nonneg_right (by linarith) hc.le
  have hint1 : ‖∫ s in (0 : ℝ)..(t : ℝ), (gy s - gw s)‖ ≤
      (L * dist u.1 v.1) * (Real.exp (c * (t : ℝ)) / c) := by
    calc ‖∫ s in (0 : ℝ)..(t : ℝ), (gy s - gw s)‖
        ≤ ∫ s in (0 : ℝ)..(t : ℝ), (L * dist u.1 v.1) * Real.exp (c * s) :=
          norm_integral_sub_le_of_bound ht0 hgy hgw hB hlip_pt
      _ = (L * dist u.1 v.1) * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * s) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (L * dist u.1 v.1) * (Real.exp (c * (t : ℝ)) / c) :=
          mul_le_mul_of_nonneg_left hexp_int (mul_nonneg hL0 dist_nonneg)
  have hint2 : ‖sfOdeOpI gy (t : ℝ) - sfOdeOpI gw (t : ℝ)‖ ≤
      (L * dist u.1 v.1) * (Real.exp (c * (t : ℝ)) / c) := by
    rcases ht0.eq_or_lt with h0 | ht_pos
    · rw [← h0, sfOdeOpI_zero, sfOdeOpI_zero, sub_self, norm_zero]; positivity
    · have hint_s : (∫ s in (0 : ℝ)..(t : ℝ), s • gy s) - (∫ s in (0 : ℝ)..(t : ℝ), s • gw s) =
          ∫ s in (0 : ℝ)..(t : ℝ), (s • gy s - s • gw s) :=
        (intervalIntegral.integral_sub (μ := volume)
          ((continuous_id.smul hgy).intervalIntegrable 0 _)
          ((continuous_id.smul hgw).intervalIntegrable 0 _)).symm
      have hsub : sfOdeOpI gy (t : ℝ) - sfOdeOpI gw (t : ℝ) =
          (t : ℝ)⁻¹ • ∫ s in (0 : ℝ)..(t : ℝ), s • (gy s - gw s) := by
        rw [sfOdeOpI_of_pos gy ht_pos, sfOdeOpI_of_pos gw ht_pos, ← smul_sub, hint_s]
        congr 1; exact intervalIntegral.integral_congr fun s _ ↦ (smul_sub s (gy s) (gw s)).symm
      have hle : ‖∫ s in (0 : ℝ)..(t : ℝ), s • (gy s - gw s)‖ ≤
          (t : ℝ) * ((L * dist u.1 v.1) * (Real.exp (c * (t : ℝ)) / c)) := by
        calc ‖∫ s in (0 : ℝ)..(t : ℝ), s • (gy s - gw s)‖
            ≤ ∫ s in (0 : ℝ)..(t : ℝ), (t : ℝ) * ((L * dist u.1 v.1) * Real.exp (c * s)) :=
              (intervalIntegral.norm_integral_le_integral_norm ht_pos.le).trans
                (intervalIntegral.integral_mono_on ht_pos.le
                  ((continuous_id.smul (hgy.sub hgw)).norm.intervalIntegrable 0 _)
                  ((continuous_const.mul hB).intervalIntegrable 0 _) fun s hs ↦ by
                    rw [norm_smul, Real.norm_of_nonneg hs.1]
                    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans
                      (mul_le_mul_of_nonneg_left (hlip_pt s hs) ht_pos.le))
          _ = (t : ℝ) * ((L * dist u.1 v.1) * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * s)) := by
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          _ ≤ (t : ℝ) * ((L * dist u.1 v.1) * (Real.exp (c * (t : ℝ)) / c)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp_int (mul_nonneg hL0 dist_nonneg)) ht_pos.le
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le)]
      calc (t : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..(t : ℝ), s • (gy s - gw s)‖
          ≤ (t : ℝ)⁻¹ * ((t : ℝ) * ((L * dist u.1 v.1) * (Real.exp (c * (t : ℝ)) / c))) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.2 ht_pos.le)
        _ = (L * dist u.1 v.1) * (Real.exp (c * (t : ℝ)) / c) := by
            rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
  have hratio : 2 * L / c ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hc (by norm_num : (0 : ℝ) < 3)]
    have hLmax : L ≤ max L 1 := le_max_left L 1; dsimp only [c]; linarith
  have houter : (sfOdeWeightedPicardOp f β T hT x₀ hf u).1 t -
      (sfOdeWeightedPicardOp f β T hT x₀ hf v).1 t =
      Real.exp (-c * (t : ℝ)) •
        ((sfOdePicardOp f β T hT x₀ hf.continuous_grad y).1 t -
          (sfOdePicardOp f β T hT x₀ hf.continuous_grad w).1 t) := by
    dsimp only [sfOdeWeightedPicardOp, sfOdeScaleEquiv, y, w, c]; simp [smul_sub]
  rw [dist_eq_norm, houter, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    sfOdePicardOp_sub_apply hf.continuous_grad y w t]
  change Real.exp (-c * (t : ℝ)) *
      ‖-(∫ s in (0 : ℝ)..(t : ℝ), (gy s - gw s)) +
        β • (sfOdeOpI gy (t : ℝ) - sfOdeOpI gw (t : ℝ))‖ ≤ (2 / 3) * dist u.1 v.1
  calc Real.exp (-c * (t : ℝ)) *
        ‖-(∫ s in (0 : ℝ)..(t : ℝ), (gy s - gw s)) +
          β • (sfOdeOpI gy (t : ℝ) - sfOdeOpI gw (t : ℝ))‖
      ≤ Real.exp (-c * (t : ℝ)) *
        (‖∫ s in (0 : ℝ)..(t : ℝ), (gy s - gw s)‖ +
          β * ‖sfOdeOpI gy (t : ℝ) - sfOdeOpI gw (t : ℝ)‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        simpa [norm_neg, norm_smul, Real.norm_of_nonneg hβ0] using
          norm_add_le (-(∫ s in (0 : ℝ)..(t : ℝ), (gy s - gw s)))
            (β • (sfOdeOpI gy (t : ℝ) - sfOdeOpI gw (t : ℝ)))
    _ ≤ Real.exp (-c * (t : ℝ)) *
        ((L * dist u.1 v.1) * (Real.exp (c * (t : ℝ)) / c) +
          β * ((L * dist u.1 v.1) * (Real.exp (c * (t : ℝ)) / c))) := by gcongr
    _ = ((1 + β) * L / c) * (Real.exp (-c * (t : ℝ)) * Real.exp (c * (t : ℝ))) * dist u.1 v.1 := by
        ring
    _ = ((1 + β) * L / c) * dist u.1 v.1 := by
        rw [← Real.exp_add, show -c * (t : ℝ) + c * (t : ℝ) = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ (2 * L / c) * dist u.1 v.1 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hL0) hc.le)
          dist_nonneg
    _ ≤ (2 / 3) * dist u.1 v.1 := mul_le_mul_of_nonneg_right hratio dist_nonneg

/-- Unique fixed point of `sfOdePicardOp` on `[0, T]` for every `T > 0`. -/
theorem existsUnique_sfOdePicardOp_fixedPoint {L : ℝ} {f : E → ℝ} {β T : ℝ} (hT : 0 < T)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x₀ : E) (hf : TauCeti.HasLipschitzGrad L f (gradient f)) :
    ∃! y : SfOdePathSpace T hT x₀, sfOdePicardOp f β T hT x₀ hf.continuous_grad y = y := by
  let e := sfOdeScaleEquiv (3 * max L 1) T hT x₀
  have hcontr := sfOdeWeightedPicardOp_contractingWith hT hβ0 hβ1 x₀ hf
  refine ⟨e (hcontr.fixedPoint _), e.symm_apply_eq.mp hcontr.fixedPoint_isFixedPt, fun y hy ↦ ?_⟩
  have hu : sfOdeWeightedPicardOp f β T hT x₀ hf (e.symm y) = e.symm y := by
    dsimp only [sfOdeWeightedPicardOp]; rw [e.apply_symm_apply, hy]
  exact e.symm_apply_eq.mp (hcontr.fixedPoint_unique hu)

/-- Global existence of a continuous solution to the Schedule-Free integral equation on `[0, T]`
for every `T > 0`. -/
theorem exists_sfOdeIntegralSol {L : ℝ} {f : E → ℝ} {β T : ℝ} (hT : 0 < T)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x₀ : E) (hf : TauCeti.HasLipschitzGrad L f (gradient f)) :
    ∃ y : ℝ → E, IsSfOdeIntegralSol f β T x₀ y := by
  obtain ⟨y, hy, _⟩ := existsUnique_sfOdePicardOp_fixedPoint hT hβ0 hβ1 x₀ hf
  exact ⟨sfOdeExtendPathIcc hT.le y.1,
    (sfOdePicardOp_fixedPoint_iff_integralSol hf.continuous_grad y).mp hy⟩

private lemma isSfOdeIntegralSol_extendPathIcc {f : E → ℝ} {β T : ℝ} (hT : 0 < T) {x₀ : E}
    {y : ℝ → E} (hy : IsSfOdeIntegralSol f β T x₀ y) (hy0 : y 0 = x₀) :
    IsSfOdeIntegralSol f β T x₀ (sfOdeExtendPathIcc hT.le
      (⟨⟨fun t ↦ y t, hy.1.domRestrict⟩, hy0⟩ : SfOdePathSpace T hT x₀).1) := by
  let p : SfOdePathSpace T hT x₀ := ⟨⟨fun t ↦ y t, hy.1.domRestrict⟩, hy0⟩
  refine ⟨(continuous_sfOdeExtendPathIcc hT.le p.1).continuousOn, fun t ht ↦ ?_⟩
  rw [sfOdeExtendPathIcc_of_mem hT.le p.1 ht]; change y t = _; rw [hy.2 t ht]
  have hint : (∫ s in (0 : ℝ)..t, gradient f (y s)) =
      ∫ s in (0 : ℝ)..t, gradient f (sfOdeExtendPathIcc hT.le p.1 s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    rw [sfOdeExtendPathIcc_of_mem hT.le p.1 (Icc_subset_Icc_right ht.2 hs)]; rfl
  have hop : sfOdeOpI (fun s ↦ gradient f (y s)) t =
      sfOdeOpI (fun s ↦ gradient f (sfOdeExtendPathIcc hT.le p.1 s)) t :=
    sfOdeOpI_congr_Icc ht.1 fun s hs ↦ by
      rw [sfOdeExtendPathIcc_of_mem hT.le p.1 (Icc_subset_Icc_right ht.2 hs)]; rfl
  rw [hint, hop]

/-- Uniqueness on `[0, T]` of solutions to the Schedule-Free integral equation for every `T > 0`. -/
theorem sfOdeIntegralSol_eqOn {L : ℝ} {f : E → ℝ} {β T : ℝ} (hT : 0 < T)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x₀ : E) (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {y₁ y₂ : ℝ → E} (h₁ : IsSfOdeIntegralSol f β T x₀ y₁)
    (h₂ : IsSfOdeIntegralSol f β T x₀ y₂) : EqOn y₁ y₂ (Icc 0 T) := by
  have hy₁0 : y₁ 0 = x₀ := by simpa using h₁.2 0 (left_mem_Icc.2 hT.le)
  have hy₂0 : y₂ 0 = x₀ := by simpa using h₂.2 0 (left_mem_Icc.2 hT.le)
  let p₁ : SfOdePathSpace T hT x₀ := ⟨⟨fun t ↦ y₁ t, h₁.1.domRestrict⟩, hy₁0⟩
  let p₂ : SfOdePathSpace T hT x₀ := ⟨⟨fun t ↦ y₂ t, h₂.1.domRestrict⟩, hy₂0⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_sfOdePicardOp_fixedPoint hT hβ0 hβ1 x₀ hf
  have h12 : p₁ = p₂ :=
    (huniq p₁ ((sfOdePicardOp_fixedPoint_iff_integralSol hf.continuous_grad p₁).mpr
      (isSfOdeIntegralSol_extendPathIcc hT h₁ hy₁0))).trans
      (huniq p₂ ((sfOdePicardOp_fixedPoint_iff_integralSol hf.continuous_grad p₂).mpr
        (isSfOdeIntegralSol_extendPathIcc hT h₂ hy₂0))).symm
  exact fun t ht ↦ congrArg (fun p : SfOdePathSpace T hT x₀ ↦ p.1 ⟨t, ht⟩) h12

/-- Global existence and uniqueness on `[0, T]` for the Schedule-Free integral equation. -/
theorem existsUnique_sfOdeIntegralSolOn {L : ℝ} {f : E → ℝ} {β T : ℝ} (hT : 0 < T)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x₀ : E) (hf : TauCeti.HasLipschitzGrad L f (gradient f)) :
    ∃ y : ℝ → E, IsSfOdeIntegralSol f β T x₀ y ∧
      ∀ y' : ℝ → E, IsSfOdeIntegralSol f β T x₀ y' → EqOn y' y (Icc 0 T) := by
  obtain ⟨y, hy⟩ := exists_sfOdeIntegralSol hT hβ0 hβ1 x₀ hf
  exact ⟨y, hy, fun y' hy' ↦ sfOdeIntegralSol_eqOn hT hβ0 hβ1 x₀ hf hy' hy⟩

/-- Global existence of a solution `(x, y, z)` to `IsSfOdeSolutionWithInit` on `[0, T]` for every
`T > 0` and `β ∈ [0, 1)`. -/
theorem exists_sfOdeSolutionWithInit {L : ℝ} {f : E → ℝ} {β T : ℝ} (hT : 0 < T)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x₀ : E) (hf : TauCeti.HasLipschitzGrad L f (gradient f)) :
    ∃ x y z : ℝ → E, IsSfOdeSolutionWithInit f β T x₀ x y z := by
  obtain ⟨y, hy⟩ := exists_sfOdeIntegralSol hT hβ0 hβ1.le x₀ hf
  refine ⟨sfOdeXFromY f x₀ y, y, sfOdeZFromYX β (sfOdeXFromY f x₀ y) y, ?_⟩
  rw [sfOde_iff_integral_eq hT hβ1.ne hf]; exact ⟨hy, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Uniqueness on `[0, T]` of solutions to `IsSfOdeSolutionWithInit` for every `T > 0` and
`β ∈ [0, 1)`. -/
theorem sfOdeSolutionWithInit_eqOn {L : ℝ} {f : E → ℝ} {β T : ℝ} (hT : 0 < T)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x₀ : E) (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ → E}
    (h₁ : IsSfOdeSolutionWithInit f β T x₀ x₁ y₁ z₁)
    (h₂ : IsSfOdeSolutionWithInit f β T x₀ x₂ y₂ z₂) :
    EqOn x₁ x₂ (Icc 0 T) ∧ EqOn y₁ y₂ (Icc 0 T) ∧ EqOn z₁ z₂ (Icc 0 T) := by
  obtain ⟨hy₁, hx₁, hz₁⟩ := (sfOde_iff_integral_eq hT hβ1.ne hf).mp h₁
  obtain ⟨hy₂, hx₂, hz₂⟩ := (sfOde_iff_integral_eq hT hβ1.ne hf).mp h₂
  have hy_eq : EqOn y₁ y₂ (Icc 0 T) := sfOdeIntegralSol_eqOn hT hβ0 hβ1.le x₀ hf hy₁ hy₂
  have hx_eq : EqOn x₁ x₂ (Icc 0 T) := fun t ht ↦ by
    rw [hx₁ t ht, hx₂ t ht, sfOdeXFromY_def, sfOdeXFromY_def]
    have hint : (∫ s in (0 : ℝ)..t, gradient f (y₁ s)) =
        ∫ s in (0 : ℝ)..t, gradient f (y₂ s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; rw [hy_eq (Icc_subset_Icc_right ht.2 hs)]
    rw [hint, sfOdeOpI_congr_Icc ht.1 fun s hs ↦
      congrArg (gradient f) (hy_eq (Icc_subset_Icc_right ht.2 hs))]
  exact ⟨hx_eq, hy_eq, fun t ht ↦ by
    rw [hz₁ t ht, hz₂ t ht, sfOdeZFromYX_def, sfOdeZFromYX_def, hy_eq ht, hx_eq ht]⟩

end WellPosedness

/-! ### `C¹` Extension at `t → 0+` (`prop:c1-extension`) -/

section C1Extension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma ici_diff_zero : Ici (0 : ℝ) \ {0} = Ioi 0 := by
  ext x; simp [lt_iff_le_and_ne, ne_comm]

private lemma continuousOn_if_nonpos_Icc {α : Type*} [TopologicalSpace α] {g : ℝ → α} {c : α}
    {T : ℝ} (hT : 0 < T) (hg : ContinuousOn g (Ioc 0 T))
    (hlim : Tendsto g (𝓝[>] 0) (𝓝 c)) :
    ContinuousOn (fun t : ℝ ↦ if t ≤ 0 then c else g t) (Icc 0 T) := fun t ht ↦ by
  rcases ht.1.eq_or_lt with rfl | ht0
  · have h0 : (if (0 : ℝ) ≤ 0 then c else g 0) = c := ite_eq_left_iff.2 fun h ↦ absurd le_rfl h
    rw [ContinuousWithinAt, h0, ← insert_eq_of_mem (left_mem_Icc.2 hT.le),
      show insert (0 : ℝ) (Icc 0 T) = insert 0 (Ioc 0 T) by
        ext x; simp only [mem_insert_iff, mem_Icc, mem_Ioc]; constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact Or.inl rfl
          · rcases h1.eq_or_lt with rfl | h1'
            · exact Or.inl rfl
            · exact Or.inr ⟨h1', h2⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨h1.le, h2⟩,
      nhdsWithin_insert, tendsto_sup]
    refine ⟨?_, (hlim.mono_left (nhdsWithin_mono 0 Ioc_subset_Ioi_self)).congr' ?_⟩
    · simpa [h0] using tendsto_pure_nhds (fun t : ℝ ↦ if t ≤ 0 then c else g t) 0
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hs.1)).symm
  · have hmem : Ioc 0 T ∈ 𝓝[Icc 0 T] t :=
      mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, ht0, fun s hs ↦ ⟨hs.1, hs.2.2⟩⟩
    exact ((hg t ⟨ht0, ht.2⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
      (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht0)] with s hs
          exact ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hs))
      (ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 ht0))

private lemma tendsto_inv_smul_integral_zero {w : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hw : ContinuousOn w (Icc 0 T)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ s in (0 : ℝ)..t, w s) (𝓝[>] 0) (𝓝 (w 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.mp (hw 0 (left_mem_Icc.2 hT.le)) (ε / 2)
    (half_pos hε)
  refine ⟨min δ T, lt_min hδ0 hT, fun t ht_pos ht_dist ↦ ?_⟩
  have ht0 : 0 < t := ht_pos
  have ht_lt : t < min δ T := by simpa [Real.dist_eq, abs_of_pos ht0] using ht_dist
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right (ht_lt.trans_le (min_le_right _ _)).le
  have hconst : t⁻¹ • ∫ _s in (0 : ℝ)..t, w 0 = w 0 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
  have hint_s : (∫ s in (0 : ℝ)..t, w s) - (∫ _s in (0 : ℝ)..t, w 0) =
      ∫ s in (0 : ℝ)..t, (w s - w 0) :=
    (intervalIntegral.integral_sub (μ := volume)
      ((hw.mono hsub).intervalIntegrable_of_Icc ht0.le)
      (continuous_const.intervalIntegrable 0 t)).symm
  have hdiff : t⁻¹ • (∫ s in (0 : ℝ)..t, w s) - w 0 = t⁻¹ • ∫ s in (0 : ℝ)..t, (w s - w 0) := by
    conv_lhs => rw [← hconst]; rw [← smul_sub, hint_s]
  have hle : ‖∫ s in (0 : ℝ)..t, (w s - w 0)‖ ≤ t * (ε / 2) := by
    calc ‖∫ s in (0 : ℝ)..t, (w s - w 0)‖
        ≤ ∫ s in (0 : ℝ)..t, ‖w s - w 0‖ := intervalIntegral.norm_integral_le_integral_norm ht0.le
      _ ≤ ∫ _s in (0 : ℝ)..t, ε / 2 := by
          refine intervalIntegral.integral_mono_on ht0.le
            (((hw.mono hsub).sub continuousOn_const).norm.intervalIntegrable_of_Icc ht0.le)
            (continuous_const.intervalIntegrable 0 t) fun s hs ↦ ?_
          have hs_dist : dist s 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
            exact hs.2.trans_lt (ht_lt.trans_le (min_le_left _ _))
          rw [← dist_eq_norm]; exact (hδ (hsub hs) hs_dist).le
      _ = t * (ε / 2) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
  calc t⁻¹ * ‖∫ s in (0 : ℝ)..t, (w s - w 0)‖ ≤ t⁻¹ * (t * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 ht0.le)
    _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul]
    _ < ε := half_lt_self hε

private lemma tendsto_inv_sq_smul_integral_smul_zero {w : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hw : ContinuousOn w (Icc 0 T)) :
    Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ • ∫ s in (0 : ℝ)..t, s • w s) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) • w 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.mp (hw 0 (left_mem_Icc.2 hT.le)) ε hε
  refine ⟨min δ T, lt_min hδ0 hT, fun t ht_pos ht_dist ↦ ?_⟩
  have ht0 : 0 < t := ht_pos
  have ht_lt : t < min δ T := by simpa [Real.dist_eq, abs_of_pos ht0] using ht_dist
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right (ht_lt.trans_le (min_le_right _ _)).le
  have hconst : (t ^ 2)⁻¹ • ∫ s in (0 : ℝ)..t, s • w 0 = (1 / 2 : ℝ) • w 0 := by
    rw [intervalIntegral.integral_smul_const, integral_id_zero_right, smul_smul]
    congr 1; field_simp [ht0.ne']
  have hint_s : (∫ s in (0 : ℝ)..t, s • w s) - (∫ s in (0 : ℝ)..t, s • w 0) =
      ∫ s in (0 : ℝ)..t, (s • w s - s • w 0) :=
    (intervalIntegral.integral_sub (μ := volume)
      ((continuousOn_id.smul (hw.mono hsub)).intervalIntegrable_of_Icc ht0.le)
      ((continuous_id.smul continuous_const).intervalIntegrable 0 t)).symm
  have hdiff : (t ^ 2)⁻¹ • (∫ s in (0 : ℝ)..t, s • w s) - (1 / 2 : ℝ) • w 0 =
      (t ^ 2)⁻¹ • ∫ s in (0 : ℝ)..t, s • (w s - w 0) := by
    conv_lhs => rw [← hconst]; rw [← smul_sub, hint_s]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ (smul_sub s (w s) (w 0)).symm
  have hle : ‖∫ s in (0 : ℝ)..t, s • (w s - w 0)‖ ≤ (t ^ 2 / 2) * ε := by
    calc ‖∫ s in (0 : ℝ)..t, s • (w s - w 0)‖
        ≤ ∫ s in (0 : ℝ)..t, ‖s • (w s - w 0)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht0.le
      _ ≤ ∫ s in (0 : ℝ)..t, s * ε := by
          refine intervalIntegral.integral_mono_on ht0.le
            ((continuousOn_id.smul
              ((hw.mono hsub).sub continuousOn_const)).norm.intervalIntegrable_of_Icc ht0.le)
            ((continuous_id.mul continuous_const).intervalIntegrable 0 t) fun s hs ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg hs.1]
          have hs_dist : dist s 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
            exact hs.2.trans_lt (ht_lt.trans_le (min_le_left _ _))
          rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_left (hδ (hsub hs) hs_dist).le hs.1
      _ = (t ^ 2 / 2) * ε := by rw [intervalIntegral.integral_mul_const, integral_id_zero_right]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg t))]
  calc (t ^ 2)⁻¹ * ‖∫ s in (0 : ℝ)..t, s • (w s - w 0)‖ ≤ (t ^ 2)⁻¹ * ((t ^ 2 / 2) * ε) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (sq_nonneg t))
    _ = ε / 2 := by field_simp [ht0.ne']
    _ < ε := half_lt_self hε

/-- Removable singularity limit `lim_{t → 0+} t⁻¹ • (z(t) - x(t)) = -(1 / 2) • ∇f(x₀)`. -/
theorem tendsto_inv_smul_z_sub_x_at_zero {f : E → ℝ} {β T : ℝ} {x₀ : E} {x y z : ℝ → E}
    (hT : 0 < T) (hβ : β ≠ 1) (hf : Continuous (gradient f))
    (hsol : IsSfOdeSolutionWithInit f β T x₀ x y z) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (z t - x t)) (𝓝[>] 0) (𝓝 (-(1 / 2 : ℝ) • gradient f x₀)) := by
  obtain ⟨⟨hy_cont, hy_eq⟩, hx_eq, _⟩ :=
    (sfOde_iff_integral_eq_of_continuous_grad hT hβ hf).mp hsol
  have hlim := (tendsto_inv_sq_smul_integral_smul_zero hT (hf.comp_continuousOn hy_cont)).neg
  simp only [Function.comp_apply, hsol.y_zero, ← neg_smul] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have h1β : 1 - β ≠ 0 := sub_ne_zero.2 hβ.symm
  have hzx : z t - x t = -(t⁻¹ • ∫ s in (0 : ℝ)..t, s • gradient f (y s)) := by
    have hdiff : (1 - β) • (z t - x t) = -(1 - β) • sfOdeOpI (fun s ↦ gradient f (y s)) t := by
      have hy_sub : y t - x t = (1 - β) • (z t - x t) := by
        rw [hsol.toIsSfOdeSolution.y_eq (Ioo_subset_Ioc_self ht)]; module
      rw [← hy_sub, hy_eq t ht_icc, hx_eq t ht_icc, sfOdeXFromY_def]; module
    have hinv := congrArg ((1 - β)⁻¹ • ·) hdiff
    rw [smul_smul, inv_mul_cancel₀ h1β, one_smul] at hinv
    rw [hinv, sfOdeOpI_of_pos _ ht.1, smul_smul, mul_neg, inv_mul_cancel₀ h1β, neg_one_smul]
  rw [hzx, smul_neg, smul_smul, sq, mul_inv, neg_smul]

/-- Right derivative of `x` at `t = 0`: `HasDerivWithinAt x (-(1 / 2) • ∇f(x₀)) (Ici 0) 0`. -/
theorem hasDerivWithinAt_sfOde_x_zero {f : E → ℝ} {β T : ℝ} {x₀ : E} {x y z : ℝ → E}
    (hT : 0 < T) (hβ : β ≠ 1) (hf : Continuous (gradient f))
    (hsol : IsSfOdeSolutionWithInit f β T x₀ x y z) :
    HasDerivWithinAt x (-(1 / 2 : ℝ) • gradient f x₀) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, ici_diff_zero]
  obtain ⟨⟨hy_cont, _⟩, hx_eq, _⟩ := (sfOde_iff_integral_eq_of_continuous_grad hT hβ hf).mp hsol
  have hw : ContinuousOn (fun s ↦ gradient f (y s)) (Icc 0 T) := hf.comp_continuousOn hy_cont
  have hsum := (tendsto_inv_smul_integral_zero hT hw).neg.add
    (tendsto_inv_sq_smul_integral_smul_zero hT hw)
  rw [hsol.y_zero, show -gradient f x₀ + (1 / 2 : ℝ) • gradient f x₀ =
    -(1 / 2 : ℝ) • gradient f x₀ by module] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  rw [slope_def_module, sub_zero, hsol.x_zero, hx_eq t (Ioo_subset_Icc_self ht), sfOdeXFromY_def,
    sfOdeOpI_of_pos _ ht.1, show (x₀ - (∫ s in (0 : ℝ)..t, gradient f (y s)) +
      t⁻¹ • ∫ s in (0 : ℝ)..t, s • gradient f (y s)) - x₀ =
      -(∫ s in (0 : ℝ)..t, gradient f (y s)) +
      t⁻¹ • ∫ s in (0 : ℝ)..t, s • gradient f (y s) by abel,
    smul_add, smul_neg, smul_smul, ← sq, ← inv_pow]

/-- Right derivative of `z` at `t = 0`: `HasDerivWithinAt z (-∇f(x₀)) (Ici 0) 0`. -/
theorem hasDerivWithinAt_sfOde_z_zero {f : E → ℝ} {β T : ℝ} {x₀ : E} {x y z : ℝ → E}
    (hT : 0 < T) (hβ : β ≠ 1) (hf : Continuous (gradient f))
    (hsol : IsSfOdeSolutionWithInit f β T x₀ x y z) :
    HasDerivWithinAt z (-gradient f x₀) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, ici_diff_zero]
  obtain ⟨⟨hy_cont, hy_eq⟩, hx_eq, hz_eq⟩ :=
    (sfOde_iff_integral_eq_of_continuous_grad hT hβ hf).mp hsol
  have h1 := (tendsto_inv_smul_integral_zero hT (hf.comp_continuousOn hy_cont)).neg
  simp only [Function.comp_apply, hsol.y_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hz_int : z t = x₀ - ∫ s in (0 : ℝ)..t, gradient f (y s) := by
    rw [hz_eq t ht_icc, sfOdeZFromYX_def, hy_eq t ht_icc, hx_eq t ht_icc, sfOdeXFromY_def]
    have halg : (x₀ - (∫ s in (0 : ℝ)..t, gradient f (y s)) +
          β • sfOdeOpI (fun s ↦ gradient f (y s)) t) -
        β • (x₀ - (∫ s in (0 : ℝ)..t, gradient f (y s)) +
          sfOdeOpI (fun s ↦ gradient f (y s)) t) =
        (1 - β) • (x₀ - ∫ s in (0 : ℝ)..t, gradient f (y s)) := by module
    rw [halg, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hβ.symm), one_smul]
  rw [slope_def_module, sub_zero, hsol.z_zero, hz_int, sub_sub_cancel_left, smul_neg]

/-- Right derivative of `y` at `t = 0`:
`HasDerivWithinAt y (-(1 - β / 2) • ∇f(x₀)) (Ici 0) 0`. -/
theorem hasDerivWithinAt_sfOde_y_zero {f : E → ℝ} {β T : ℝ} {x₀ : E} {x y z : ℝ → E}
    (hT : 0 < T) (hβ : β ≠ 1) (hf : Continuous (gradient f))
    (hsol : IsSfOdeSolutionWithInit f β T x₀ x y z) :
    HasDerivWithinAt y (-(1 - β / 2) • gradient f x₀) (Ici 0) 0 := by
  have hd := ((hasDerivWithinAt_sfOde_z_zero hT hβ hf hsol).const_smul (1 - β)).add
    ((hasDerivWithinAt_sfOde_x_zero hT hβ hf hsol).const_smul β)
  rw [show (1 - β) • (-gradient f x₀) + β • (-(1 / 2 : ℝ) • gradient f x₀) =
    -(1 - β / 2) • gradient f x₀ by module] at hd
  refine hd.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Icc_mem_nhdsGE hT] with t ht
    simp only [Pi.add_apply, Pi.smul_apply]
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [hsol.y_zero, hsol.z_zero, hsol.x_zero]; module
    · exact hsol.toIsSfOdeSolution.y_eq ⟨ht0, ht.2⟩
  · simp only [Pi.add_apply, Pi.smul_apply]; rw [hsol.y_zero, hsol.z_zero, hsol.x_zero]; module

/-- Continuity on `[0, T]` of the extended derivative of `x` (`-(1 / 2) • ∇f(x₀)` at `0` and
`t⁻¹ • (z(t) - x(t))` on `(0, T]`). -/
theorem continuousOn_sfOde_deriv_x {f : E → ℝ} {β T : ℝ} {x₀ : E} {x y z : ℝ → E}
    (hT : 0 < T) (hβ : β ≠ 1) (hf : Continuous (gradient f))
    (hsol : IsSfOdeSolutionWithInit f β T x₀ x y z) :
    ContinuousOn
      (fun t : ℝ ↦ if t ≤ 0 then -(1 / 2 : ℝ) • gradient f x₀ else t⁻¹ • (z t - x t))
      (Icc 0 T) :=
  continuousOn_if_nonpos_Icc hT
    ((continuousOn_inv₀.mono fun _ (h : _ ∈ Ioc 0 T) ↦ h.1.ne').smul
      ((hsol.continuousOn_z.sub hsol.continuousOn_x).mono Ioc_subset_Icc_self))
    (tendsto_inv_smul_z_sub_x_at_zero hT hβ hf hsol)

/-- Continuity on `[0, T]` of the derivative `t ↦ -∇f(y(t))` of `z`. -/
theorem continuousOn_sfOde_deriv_z {f : E → ℝ} {β T : ℝ} {x₀ : E} {x y z : ℝ → E}
    (hf : Continuous (gradient f)) (hsol : IsSfOdeSolutionWithInit f β T x₀ x y z) :
    ContinuousOn (fun t : ℝ ↦ -gradient f (y t)) (Icc 0 T) :=
  (hf.comp_continuousOn hsol.continuousOn_y).neg

/-- Continuity on `[0, T]` of the extended derivative of `y`. -/
theorem continuousOn_sfOde_deriv_y {f : E → ℝ} {β T : ℝ} {x₀ : E} {x y z : ℝ → E}
    (hT : 0 < T) (hβ : β ≠ 1) (hf : Continuous (gradient f))
    (hsol : IsSfOdeSolutionWithInit f β T x₀ x y z) :
    ContinuousOn
      (fun t : ℝ ↦
        (1 - β) • (-gradient f (y t)) +
          β • if t ≤ 0 then -(1 / 2 : ℝ) • gradient f x₀ else t⁻¹ • (z t - x t))
      (Icc 0 T) :=
  ((continuousOn_sfOde_deriv_z hf hsol).const_smul (1 - β)).add
    ((continuousOn_sfOde_deriv_x hT hβ hf hsol).const_smul β)

end C1Extension

/-! ### Continuous Lyapunov Function and `O(1 / T)` Stationarity Rate -/

section LyapunovDef

variable {E : Type*} [NormedAddCommGroup E]

/-- Continuous-time Lyapunov function `L(t) = f(y(t)) - f* + (β / (2 t)) ‖z(t) - x(t)‖²`. -/
def sfOdeLyapunov (f : E → ℝ) (f_star β : ℝ) (x y z : ℝ → E) (t : ℝ) : ℝ :=
  f (y t) - f_star + (β / (2 * t)) * ‖z t - x t‖ ^ 2

/-- Defining formula for `sfOdeLyapunov`. -/
theorem sfOdeLyapunov_def (f : E → ℝ) (f_star β : ℝ) (x y z : ℝ → E) (t : ℝ) :
    sfOdeLyapunov f f_star β x y z t = f (y t) - f_star + (β / (2 * t)) * ‖z t - x t‖ ^ 2 := rfl

end LyapunovDef

section Lyapunov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Right limit `lim_{t → 0+} L(t) = f(x₀) - f*` along an `SF-ODE` solution anchored at `x₀`. -/
theorem tendsto_sfOdeLyapunov_zero {L : ℝ} {f : E → ℝ} {f_star β T : ℝ} {x₀ : E} {x y z : ℝ → E}
    (hT : 0 < T) (hβ : β ≠ 1) (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hsol : IsSfOdeSolutionWithInit f β T x₀ x y z) :
    Tendsto (sfOdeLyapunov f f_star β x y z) (𝓝[>] 0) (𝓝 (f x₀ - f_star)) := by
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 := nhdsWithin_le_of_mem (Icc_mem_nhdsGT hT)
  have hy_lim : Tendsto y (𝓝[>] 0) (𝓝 x₀) :=
    hsol.y_zero ▸ (hsol.continuousOn_y 0 (left_mem_Icc.2 hT.le)).tendsto.mono_left hle
  have hz_lim : Tendsto z (𝓝[>] 0) (𝓝 x₀) :=
    hsol.z_zero ▸ (hsol.continuousOn_z 0 (left_mem_Icc.2 hT.le)).tendsto.mono_left hle
  have hx_lim : Tendsto x (𝓝[>] 0) (𝓝 x₀) :=
    hsol.x_zero ▸ (hsol.continuousOn_x 0 (left_mem_Icc.2 hT.le)).tendsto.mono_left hle
  have h1 : Tendsto (fun t : ℝ ↦ f (y t) - f_star) (𝓝[>] 0) (𝓝 (f x₀ - f_star)) :=
    (hf.continuous.continuousAt.tendsto.comp hy_lim).sub tendsto_const_nhds
  have hslope := tendsto_inv_smul_z_sub_x_at_zero hT hβ hf.continuous_grad hsol
  have hdiff : Tendsto (fun t : ℝ ↦ z t - x t) (𝓝[>] 0) (𝓝 0) := by simpa using hz_lim.sub hx_lim
  have hinner : Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • (z t - x t), z t - x t⟫) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using
      ((continuous_inner (𝕜 := ℝ) (E := E)).continuousAt.tendsto.comp (hslope.prodMk_nhds hdiff))
  have h2 : Tendsto (fun t : ℝ ↦ (β / (2 * t)) * ‖z t - x t‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine (by simpa using hinner.const_mul (β / 2) :
      Tendsto (fun t : ℝ ↦ (β / 2) * ⟪t⁻¹ • (z t - x t), z t - x t⟫) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left]; ring
  have hadd : Tendsto (sfOdeLyapunov f f_star β x y z) (𝓝[>] 0) (𝓝 ((f x₀ - f_star) + 0)) :=
    h1.add h2
  rwa [add_zero] at hadd

/-- Derivative of `sfOdeLyapunov` within `(0, T]`:
`L'(t) = -(1 - β) ‖∇f(y(t))‖² - (3 β / (2 t²)) ‖z(t) - x(t)‖²`. -/
theorem hasDerivWithinAt_sfOdeLyapunov {L : ℝ} {f : E → ℝ} {f_star β T : ℝ} {x y z : ℝ → E}
    (hsol : IsSfOdeSolution f β T x y z) (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    HasDerivWithinAt (sfOdeLyapunov f f_star β x y z)
      (-(1 - β) * ‖gradient f (y t)‖ ^ 2 - (3 * β / (2 * t ^ 2)) * ‖z t - x t‖ ^ 2)
      (Ioc 0 T) t := by
  let g : E := gradient f (y t); let d : E := z t - x t; let v : E := t⁻¹ • d
  have hdz : HasDerivWithinAt z (-g) (Ioc 0 T) t := hsol.hasDerivWithinAt_z ht
  have hdx : HasDerivWithinAt x v (Ioc 0 T) t := hsol.hasDerivWithinAt_x ht
  have hdy : HasDerivWithinAt y ((1 - β) • (-g) + β • v) (Ioc 0 T) t :=
    ((hdz.const_smul (1 - β)).add (hdx.const_smul β)).congr
      (fun s hs ↦ hsol.y_eq hs) (hsol.y_eq ht)
  have hdf : HasDerivWithinAt (fun s : ℝ ↦ f (y s) - f_star) ⟪g, (1 - β) • (-g) + β • v⟫
      (Ioc 0 T) t := by
    simpa only [Function.comp_def, innerSL_apply_apply] using
      ((hf.hasFDerivAt (y t)).comp_hasDerivWithinAt t hdy).sub_const f_star
  have hd_coeff : HasDerivWithinAt (fun s : ℝ ↦ β / (2 * s)) (-β / (2 * t ^ 2)) (Ioc 0 T) t := by
    convert ((hasDerivAt_inv ht.1.ne').const_mul (β / 2)).hasDerivWithinAt (s := Ioc 0 T) using 1
    · ext s; ring
    · ring
  have hd_norm : HasDerivWithinAt (fun s : ℝ ↦ ‖z s - x s‖ ^ 2) (2 * ⟪d, -g - v⟫) (Ioc 0 T) t :=
    (hdz.sub hdx).norm_sq
  refine (hdf.add (hd_coeff.mul hd_norm)).congr_deriv ?_
  have ht0 : t ≠ 0 := ht.1.ne'
  have h1 : ⟪g, (1 - β) • (-g) + β • v⟫ = -(1 - β) * ‖g‖ ^ 2 + β * (t⁻¹ * ⟪g, d⟫) := by
    rw [inner_add_right, real_inner_smul_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq,
      show ⟪g, v⟫ = t⁻¹ * ⟪g, d⟫ by dsimp only [v]; rw [real_inner_smul_right]]
    ring
  have h2 : ⟪d, -g - v⟫ = -⟪g, d⟫ - t⁻¹ * ‖d‖ ^ 2 := by
    rw [inner_sub_right, inner_neg_right, real_inner_comm,
      show ⟪d, v⟫ = t⁻¹ * ‖d‖ ^ 2 by
        dsimp only [v]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]]
  rw [h1, h2]; field_simp [ht0]; ring

/-- Two-sided derivative of `sfOdeLyapunov` on `(0, T)`. -/
theorem hasDerivAt_sfOdeLyapunov {L : ℝ} {f : E → ℝ} {f_star β T : ℝ} {x y z : ℝ → E}
    (hsol : IsSfOdeSolution f β T x y z) (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (sfOdeLyapunov f f_star β x y z)
      (-(1 - β) * ‖gradient f (y t)‖ ^ 2 - (3 * β / (2 * t ^ 2)) * ‖z t - x t‖ ^ 2) t :=
  (hasDerivWithinAt_sfOdeLyapunov hsol hf (Ioo_subset_Ioc_self ht)).hasDerivAt
    (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ioc_self)

/-- Lyapunov dissipation inequality `deriv L t ≤ -(1 - β) ‖∇f(y(t))‖²` on `(0, T)`. -/
theorem deriv_sfOdeLyapunov_le {L : ℝ} {f : E → ℝ} {f_star β T : ℝ} {x y z : ℝ → E}
    (hsol : IsSfOdeSolution f β T x y z) (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hβ0 : 0 ≤ β) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv (sfOdeLyapunov f f_star β x y z) t ≤ -(1 - β) * ‖gradient f (y t)‖ ^ 2 := by
  rw [(hasDerivAt_sfOdeLyapunov hsol hf ht).deriv]
  linarith [show 0 ≤ (3 * β / (2 * t ^ 2)) * ‖z t - x t‖ ^ 2 by positivity]

/-- Nonpositivity `deriv L t ≤ 0` on `(0, T)` when `0 ≤ β ≤ 1`. -/
theorem deriv_sfOdeLyapunov_nonpos {L : ℝ} {f : E → ℝ} {f_star β T : ℝ} {x y z : ℝ → E}
    (hsol : IsSfOdeSolution f β T x y z) (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv (sfOdeLyapunov f f_star β x y z) t ≤ 0 := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.2 hβ1
  linarith [deriv_sfOdeLyapunov_le (f_star := f_star) hsol hf hβ0 ht,
    show 0 ≤ (1 - β) * ‖gradient f (y t)‖ ^ 2 by positivity]

/-- `O(1 / T)` stationarity guarantee: for any `T > 0` and `β ∈ [0, 1)`, there exists `t ∈ [0, T]`
with `‖∇f(y(t))‖² ≤ (f(x₀) - f*) / ((1 - β) * T)`. -/
theorem sfOde_stationarity_rate {L : ℝ} {f : E → ℝ} {f_star β T : ℝ} {x₀ : E} {x y z : ℝ → E}
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hlow : ∀ w : E, f_star ≤ f w)
    (hsol : IsSfOdeSolutionWithInit f β T x₀ x y z) :
    ∃ t ∈ Icc 0 T, ‖gradient f (y t)‖ ^ 2 ≤ (f x₀ - f_star) / ((1 - β) * T) := by
  let L₀ : ℝ → ℝ := fun t ↦ if t ≤ 0 then f x₀ - f_star else sfOdeLyapunov f f_star β x y z t
  let gnorm : ℝ → ℝ := fun s ↦ ‖gradient f (y s)‖ ^ 2
  have hgnorm_cont : ContinuousOn gnorm (Icc 0 T) :=
    ((hf.continuous_grad.comp_continuousOn hsol.continuousOn_y).norm).pow 2
  have hL₀_cont : ContinuousOn L₀ (Icc 0 T) :=
    continuousOn_if_nonpos_Icc hT
      (((hf.continuous.comp_continuousOn (hsol.continuousOn_y.mono Ioc_subset_Icc_self)).sub
          continuousOn_const).add
        ((continuousOn_const.div (continuousOn_const.mul continuousOn_id)
            fun _ (h : _ ∈ Ioc 0 T) ↦ mul_ne_zero two_ne_zero h.1.ne').mul
          (((hsol.continuousOn_z.sub hsol.continuousOn_x).mono
            Ioc_subset_Icc_self).norm.pow 2)))
      (tendsto_sfOdeLyapunov_zero hT hβ1.ne hf hsol)
  let gnorm_ext : ℝ → ℝ := fun s ↦ gnorm (projIcc 0 T hT.le s)
  have hgnorm_ext_cont : Continuous gnorm_ext :=
    (continuousOn_iff_continuous_domRestrict.mp hgnorm_cont).comp continuous_projIcc
  let G : ℝ → ℝ := fun t ↦ L₀ t + (1 - β) * ∫ s in (0 : ℝ)..t, gnorm_ext s
  have hG_cont : ContinuousOn G (Icc 0 T) :=
    hL₀_cont.add (continuousOn_const.mul (intervalIntegral.continuous_primitive
      (fun a b ↦ hgnorm_ext_cont.intervalIntegrable a b) 0).continuousOn)
  have hG_anti : AntitoneOn G (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t : ℝ ↦ -(3 * β / (2 * t ^ 2)) * ‖z t - x t‖ ^ 2) hG_cont
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      have hL₀_deriv : HasDerivAt L₀
          (-(1 - β) * ‖gradient f (y t)‖ ^ 2 - (3 * β / (2 * t ^ 2)) * ‖z t - x t‖ ^ 2) t :=
        (hasDerivAt_sfOdeLyapunov (f_star := f_star)
          hsol.toIsSfOdeSolution hf ht).congr_of_eventuallyEq
          (by filter_upwards [Ioi_mem_nhds ht.1] with s hs
              exact ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hs))
      have hint_deriv : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, gnorm_ext u) (gnorm t) t := by
        rw [show gnorm t = gnorm_ext t by
          simp [gnorm_ext, projIcc_of_mem hT.le (Ioo_subset_Icc_self ht)]]
        exact hasDerivAt_integral_of_continuous hgnorm_ext_cont t
      exact ((hL₀_deriv.add (hint_deriv.const_mul (1 - β))).hasDerivWithinAt).congr_deriv
        (by dsimp only [gnorm]; ring)
    · rw [interior_Icc] at ht
      linarith [show 0 ≤ (3 * β / (2 * t ^ 2)) * ‖z t - x t‖ ^ 2 by positivity]
  have hGT_le : G T ≤ G 0 := hG_anti (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le) hT.le
  have hL₀T_nonneg : 0 ≤ L₀ T := by
    dsimp only [L₀]; rw [ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hT), sfOdeLyapunov_def]
    linarith [sub_nonneg.2 (hlow (y T)), show 0 ≤ (β / (2 * T)) * ‖z T - x T‖ ^ 2 by positivity]
  have hint_bound : (1 - β) * ∫ s in (0 : ℝ)..T, gnorm s ≤ f x₀ - f_star := by
    dsimp only [G] at hGT_le
    simp only [intervalIntegral.integral_same, mul_zero, add_zero, L₀, le_rfl, ↓reduceIte] at hGT_le
    rw [intervalIntegral_projIcc_eq (w := gnorm) hT.le (right_mem_Icc.2 hT.le)] at hGT_le
    linarith
  obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT.le) hgnorm_cont
  have hmin_int : T * gnorm t_min ≤ ∫ s in (0 : ℝ)..T, gnorm s :=
    (by simp [smul_eq_mul] : T * gnorm t_min = ∫ _s in (0 : ℝ)..T, gnorm t_min).trans_le
      (intervalIntegral.integral_mono_on hT.le (continuous_const.intervalIntegrable 0 T)
        (hgnorm_cont.intervalIntegrable_of_Icc hT.le) fun s hs ↦ hmin hs)
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  have hprod : ((1 - β) * T) * gnorm t_min ≤ f x₀ - f_star := by
    linarith [mul_le_mul_of_nonneg_left hmin_int h1β.le,
      show ((1 - β) * T) * gnorm t_min = (1 - β) * (T * gnorm t_min) by ring]
  exact ⟨t_min, ht_min, (le_div_iff₀ (mul_pos h1β hT)).2 (by linarith)⟩

/-- `sInf` form of the `O(1 / T)` stationarity guarantee on `[0, T]`. -/
theorem sInf_sfOde_stationarity_rate {L : ℝ} {f : E → ℝ} {f_star β T : ℝ} {x₀ : E} {x y z : ℝ → E}
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hlow : ∀ w : E, f_star ≤ f w)
    (hsol : IsSfOdeSolutionWithInit f β T x₀ x y z) :
    sInf ((fun t : ℝ ↦ ‖gradient f (y t)‖ ^ 2) '' Icc 0 T) ≤
      (f x₀ - f_star) / ((1 - β) * T) := by
  obtain ⟨t, ht, hrate⟩ := sfOde_stationarity_rate hT hβ0 hβ1 hf hlow hsol
  exact (csInf_le (s := (fun s : ℝ ↦ ‖gradient f (y s)‖ ^ 2) '' Icc 0 T)
    ⟨0, by rintro _ ⟨s, _, rfl⟩; positivity⟩ ⟨t, ht, rfl⟩).trans hrate
end Lyapunov
end Papers.arxiv_2607_09167
end
