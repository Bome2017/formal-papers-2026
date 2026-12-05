module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ohad Vilk, Baruch Meerson, "Lattice
   Brownian bees with cooperative reproduction: steady states, collapse, and spreading",
   arXiv:2605.29958 (v2), https://arxiv.org/abs/2605.29958. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29958.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marginal Cubic Dynamics (`k = 3`) and Fixed-Domain Rescaling

This module formalizes the self-similar collapse and spreading theory for the mass-critical cubic
nonlinearity `k = 3`, together with the general fixed-domain rescaling equivalence for all
`k ≥ 1` (`arXiv:2605.29958v2`, Sec. 3.4 and Appendix A):

1. **Self-similar ansatz and ODE reductions** (`selfSimilarDensity`, `IsSelfSimilarScaleProfile`,
   `IsCollapseScaleProfile`, `IsExpansionScaleProfile`,
   `isEvenFreeBoundarySol_selfSimilar_collapse_iff`,
   `isEvenFreeBoundarySol_selfSimilar_expansion_iff`): exact equivalence between the `k = 3`
   free-boundary PDE and the nonlinear eigenvalue ODEs `F'' + α F^3 = γ (F + y F')` (collapse) and
   `F'' + α F^3 + β (F + y F') = 0` (expansion) with boundary and mass conditions.
2. **Exact dynamical collapse scalings** (`collapseSupport_eq`, `collapsePeak_eq`):
   `L(t) = √(2 D γ (T - t))` on `[t₀, T]` and `u(0, t) = (F(0) / √(2 D γ)) (T - t)^(-1/2)` on
   `[t₀, T)`.
3. **Exact dynamical expansion scalings** (`expansionSupport_eq`,
   `tendsto_expansionSupport_div_sqrt`, `tendsto_expansionPeak_div_rpow`):
   `L(t) = √(L(t₀)^2 + 2 D β (t - t₀))` on `[t₀, ∞)`, asymptotic diffusive support growth
   `L(t) / √(2 D β t) → 1`, and peak decay `u(0, t) / ((F(0) / √(2 D β)) t^(-1/2)) → 1`.
4. **Appendix A fixed-domain rescaling equivalence** (`isEvenFreeBoundarySol_iff_isRescaledPDE`,
   `isRescaledPDE_iff_isEvenFreeBoundarySol`): exact equivalence between `IsEvenFreeBoundarySol`
   and `IsRescaledPDE` via `W(y, t) = L(t) u(L(t) y, t)` for all `k ≥ 1` and any `D, lam`.

## Source correspondence

* Sec. 3.4 (`eq:ss_ansatz`, `eq:ss_bcs`, `eq:k3_collapse_ode`, `eq:k3_collapse_scaling`,
  `eq:k3_expansion_ode`, `eq:k3_expansion_scaling`) and Appendix A (`eq:pde_rescaled`) of
  `arXiv:2605.29958v2`.
-/

namespace Papers.arxiv_2605_29958

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Self-similar ansatz and ODE reductions (`eq:ss_ansatz`--`eq:k3_expansion_ode`) -/

/-- Self-similar density ansatz `u(x, t) = L(t)⁻¹ * F(x / L(t))` (`eq:ss_ansatz`). -/
noncomputable def selfSimilarDensity (L F : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (L t)⁻¹ * F (x / L t)

theorem selfSimilarDensity_def (L F : ℝ → ℝ) :
    selfSimilarDensity L F = fun x t ↦ (L t)⁻¹ * F (x / L t) := by rfl

@[simp]
theorem selfSimilarDensity_apply (L F : ℝ → ℝ) (x t : ℝ) :
    selfSimilarDensity L F x t = (L t)⁻¹ * F (x / L t) := by rfl

/-- General self-similar scaling-profile boundary value problem on `[0, 1]`:
`F'' + α F^3 + c (F + y F') = 0` on `[0, 1)`, `F'(0) = 0`, `F > 0` on `[0, 1)`, `F(1) = 0`,
and `∫_0^1 F = 1 / 2`. -/
def IsSelfSimilarScaleProfile (α c : ℝ) (F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Icc 0 1) ∧
  (∀ y ∈ Ico 0 1,
    DifferentiableAt ℝ F y ∧
    DifferentiableAt ℝ (deriv F) y ∧
    deriv (deriv F) y + α * (F y) ^ 3 + c * (F y + y * deriv F y) = 0) ∧
  deriv F 0 = 0 ∧
  (∀ y ∈ Ico 0 1, 0 < F y) ∧
  F 1 = 0 ∧
  (∫ y in (0 : ℝ)..1, F y) = 1 / 2

theorem isSelfSimilarScaleProfile_def (α c : ℝ) (F : ℝ → ℝ) :
    IsSelfSimilarScaleProfile α c F =
      (ContinuousOn F (Icc 0 1) ∧
       (∀ y ∈ Ico 0 1,
         DifferentiableAt ℝ F y ∧
         DifferentiableAt ℝ (deriv F) y ∧
         deriv (deriv F) y + α * (F y) ^ 3 + c * (F y + y * deriv F y) = 0) ∧
       deriv F 0 = 0 ∧
       (∀ y ∈ Ico 0 1, 0 < F y) ∧
       F 1 = 0 ∧
       (∫ y in (0 : ℝ)..1, F y) = 1 / 2) := by rfl

/-- Self-similar collapse scaling-profile BVP (`eq:ss_bcs`, `eq:k3_collapse_ode`):
`F'' + α F^3 = γ (F + y F')` on `[0, 1)`, `F'(0) = 0`, `F > 0` on `[0, 1)`, `F(1) = 0`,
and `∫_0^1 F = 1 / 2`. -/
def IsCollapseScaleProfile (α γ : ℝ) (F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Icc 0 1) ∧
  (∀ y ∈ Ico 0 1,
    DifferentiableAt ℝ F y ∧
    DifferentiableAt ℝ (deriv F) y ∧
    deriv (deriv F) y + α * (F y) ^ 3 = γ * (F y + y * deriv F y)) ∧
  deriv F 0 = 0 ∧
  (∀ y ∈ Ico 0 1, 0 < F y) ∧
  F 1 = 0 ∧
  (∫ y in (0 : ℝ)..1, F y) = 1 / 2

theorem isCollapseScaleProfile_def (α γ : ℝ) (F : ℝ → ℝ) :
    IsCollapseScaleProfile α γ F =
      (ContinuousOn F (Icc 0 1) ∧
       (∀ y ∈ Ico 0 1,
         DifferentiableAt ℝ F y ∧
         DifferentiableAt ℝ (deriv F) y ∧
         deriv (deriv F) y + α * (F y) ^ 3 = γ * (F y + y * deriv F y)) ∧
       deriv F 0 = 0 ∧
       (∀ y ∈ Ico 0 1, 0 < F y) ∧
       F 1 = 0 ∧
       (∫ y in (0 : ℝ)..1, F y) = 1 / 2) := by rfl

/-- Self-similar expansion scaling-profile BVP (`eq:ss_bcs`, `eq:k3_expansion_ode`):
`F'' + α F^3 + β (F + y F') = 0` on `[0, 1)`, `F'(0) = 0`, `F > 0` on `[0, 1)`, `F(1) = 0`,
and `∫_0^1 F = 1 / 2`. -/
def IsExpansionScaleProfile (α β : ℝ) (F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Icc 0 1) ∧
  (∀ y ∈ Ico 0 1,
    DifferentiableAt ℝ F y ∧
    DifferentiableAt ℝ (deriv F) y ∧
    deriv (deriv F) y + α * (F y) ^ 3 + β * (F y + y * deriv F y) = 0) ∧
  deriv F 0 = 0 ∧
  (∀ y ∈ Ico 0 1, 0 < F y) ∧
  F 1 = 0 ∧
  (∫ y in (0 : ℝ)..1, F y) = 1 / 2

theorem isExpansionScaleProfile_def (α β : ℝ) (F : ℝ → ℝ) :
    IsExpansionScaleProfile α β F =
      (ContinuousOn F (Icc 0 1) ∧
       (∀ y ∈ Ico 0 1,
         DifferentiableAt ℝ F y ∧
         DifferentiableAt ℝ (deriv F) y ∧
         deriv (deriv F) y + α * (F y) ^ 3 + β * (F y + y * deriv F y) = 0) ∧
       deriv F 0 = 0 ∧
       (∀ y ∈ Ico 0 1, 0 < F y) ∧
       F 1 = 0 ∧
       (∫ y in (0 : ℝ)..1, F y) = 1 / 2) := by rfl

theorem isCollapseScaleProfile_iff_isSelfSimilarScaleProfile (α γ : ℝ) (F : ℝ → ℝ) :
    IsCollapseScaleProfile α γ F ↔ IsSelfSimilarScaleProfile α (-γ) F := by
  simp only [isCollapseScaleProfile_def, isSelfSimilarScaleProfile_def]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;> refine ⟨h1, fun y hy ↦ ?_, h3, h4, h5, h6⟩
  · obtain ⟨d1, d2, heq⟩ := h2 y hy
    exact ⟨d1, d2, by linarith⟩
  · obtain ⟨d1, d2, heq⟩ := h2 y hy
    exact ⟨d1, d2, by linarith⟩

theorem isExpansionScaleProfile_iff_isSelfSimilarScaleProfile (α β : ℝ) (F : ℝ → ℝ) :
    IsExpansionScaleProfile α β F ↔ IsSelfSimilarScaleProfile α β F := by
  rfl

private lemma deriv_comp_mul_left_real (f : ℝ → ℝ) (c x : ℝ) :
    deriv (fun y ↦ f (c * y)) x = c * deriv f (c * x) := by
  simpa [Function.comp_def, smul_eq_mul] using deriv_comp_mul_left c f x

private lemma selfSimilarScaleProfile_pos_of_nonneg {α c : ℝ} {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc 0 1))
    (hF_ode : ∀ y ∈ Ico 0 1,
      DifferentiableAt ℝ F y ∧ DifferentiableAt ℝ (deriv F) y ∧
      deriv (deriv F) y + α * (F y) ^ 3 + c * (F y + y * deriv F y) = 0)
    (hF_deriv0 : deriv F 0 = 0)
    (hF_nonneg : ∀ y ∈ Icc 0 1, 0 ≤ F y)
    (hF_mass : (∫ y in (0 : ℝ)..1, F y) = 1 / 2) :
    ∀ y ∈ Ico 0 1, 0 < F y := by
  by_contra hnot
  push Not at hnot
  obtain ⟨y₀, hy₀, hy₀_le⟩ := hnot
  have hy₀_eq : F y₀ = 0 := le_antisymm hy₀_le (hF_nonneg y₀ (Ico_subset_Icc_self hy₀))
  have hdy₀_eq : deriv F y₀ = 0 := by
    rcases eq_or_lt_of_le hy₀.1 with rfl | hy₀_pos
    · exact hF_deriv0
    · have hmin : IsLocalMin F y₀ := by
        filter_upwards [Ioo_mem_nhds hy₀_pos hy₀.2] with z hz
        rw [hy₀_eq]
        exact hF_nonneg z (Ioo_subset_Icc_self hz)
      exact hmin.deriv_eq_zero
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
  set M₀ : ℝ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  have hF_bd : ∀ z ∈ Icc (0 : ℝ) 1, |F z| ≤ M₀ := fun z hz ↦
    (hM z hz).trans (le_max_left M 0)
  set C : ℝ := |1 - c| + |α| * M₀ ^ 2 + 2 * |c|
  have hC_nonneg : 0 ≤ C := by positivity
  let E : ℝ → ℝ := fun z ↦ (F z) ^ 2 + (deriv F z) ^ 2
  have hE_nonneg : ∀ z, 0 ≤ E z := fun z ↦ by positivity
  have hE_y₀ : E y₀ = 0 := by simp [E, hy₀_eq, hdy₀_eq]
  have hE_deriv : ∀ z ∈ Ico (0 : ℝ) 1,
      HasDerivAt E (2 * F z * deriv F z + 2 * deriv F z * deriv (deriv F) z) z := by
    intro z hz
    obtain ⟨hd1, hd2, _⟩ := hF_ode z hz
    have h1 : HasDerivAt (fun w ↦ (F w) ^ 2) (2 * F z * deriv F z) z :=
      ((hd1.hasDerivAt.mul hd1.hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ sq (F w))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun w ↦ (deriv F w) ^ 2) (2 * deriv F z * deriv (deriv F) z) z :=
      ((hd2.hasDerivAt.mul hd2.hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ sq (deriv F w))).congr_deriv (by ring)
    exact h1.add h2
  have hE_bound : ∀ z ∈ Ico (0 : ℝ) 1,
      |2 * F z * deriv F z + 2 * deriv F z * deriv (deriv F) z| ≤ C * E z := by
    intro z hz
    obtain ⟨_, _, hode⟩ := hF_ode z hz
    have hdd : deriv (deriv F) z = -(α * (F z) ^ 3 + c * (F z + z * deriv F z)) := by linarith
    have hexpr : 2 * F z * deriv F z + 2 * deriv F z * deriv (deriv F) z =
        (1 - c - α * (F z) ^ 2) * (2 * F z * deriv F z) - 2 * c * z * (deriv F z) ^ 2 := by
      rw [hdd]; ring
    rw [hexpr]
    have h1 : |1 - c - α * (F z) ^ 2| ≤ |1 - c| + |α| * M₀ ^ 2 := by
      have hFz : |F z| ≤ M₀ := hF_bd z (Ico_subset_Icc_self hz)
      have hFz2 : (F z) ^ 2 ≤ M₀ ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (F z)]) hFz
      calc |1 - c - α * (F z) ^ 2|
          ≤ |1 - c| + |α * (F z) ^ 2| := abs_sub _ _
        _ = |1 - c| + |α| * (F z) ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg (F z))]
        _ ≤ |1 - c| + |α| * M₀ ^ 2 := by gcongr
    have h2 : |2 * F z * deriv F z| ≤ E z := by
      rw [mul_assoc, abs_mul, abs_mul, abs_of_pos two_pos, ← mul_assoc]
      simpa [E, sq_abs] using two_mul_le_add_sq |F z| |deriv F z|
    have h3 : |2 * c * z * (deriv F z) ^ 2| ≤ 2 * |c| * E z := by
      have hz_abs : |z| ≤ 1 := by
        rw [abs_of_nonneg hz.1]; exact hz.2.le
      have hd_le : (deriv F z) ^ 2 ≤ E z := by dsimp [E]; linarith [sq_nonneg (F z)]
      calc |2 * c * z * (deriv F z) ^ 2|
          = 2 * |c| * |z| * (deriv F z) ^ 2 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg (sq_nonneg (deriv F z))]
        _ ≤ 2 * |c| * 1 * E z := by gcongr
        _ = 2 * |c| * E z := by ring
    calc |(1 - c - α * (F z) ^ 2) * (2 * F z * deriv F z) - 2 * c * z * (deriv F z) ^ 2|
        ≤ |(1 - c - α * (F z) ^ 2) * (2 * F z * deriv F z)| +
            |2 * c * z * (deriv F z) ^ 2| := abs_sub _ _
      _ ≤ (|1 - c| + |α| * M₀ ^ 2) * E z + 2 * |c| * E z := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3
      _ = C * E z := by dsimp [C]; ring
  have hE_zero : ∀ y ∈ Ico (0 : ℝ) 1, E y = 0 := by
    intro y hy
    rcases lt_trichotomy y y₀ with hlt | rfl | hgt
    · let ψ : ℝ → ℝ := fun z ↦ E z * Real.exp (C * z)
      have hψ_deriv : ∀ z ∈ Icc y y₀,
          HasDerivAt ψ (((2 * F z * deriv F z + 2 * deriv F z * deriv (deriv F) z) + C * E z) *
            Real.exp (C * z)) z := by
        intro z hz
        have hzI : z ∈ Ico (0 : ℝ) 1 := ⟨hy.1.trans hz.1, hz.2.trans_lt hy₀.2⟩
        have hexp : HasDerivAt (fun w ↦ Real.exp (C * w)) (C * Real.exp (C * z)) z :=
          ((hasDerivAt_id' z).const_mul C).exp.congr_deriv (by ring)
        refine ((hE_deriv z hzI).mul hexp).congr_deriv ?_
        ring
      have hψ_cont : ContinuousOn ψ (Icc y y₀) := fun z hz ↦
        (hψ_deriv z hz).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ _ hlt hψ_cont
        fun z hz ↦ hψ_deriv z (Ioo_subset_Icc_self hz)
      have hξI : ξ ∈ Ico (0 : ℝ) 1 := ⟨hy.1.trans hξ.1.le, hξ.2.le.trans_lt hy₀.2⟩
      have hbd := (abs_le.mp (hE_bound ξ hξI)).1
      have hderiv_nonneg : 0 ≤
          ((2 * F ξ * deriv F ξ + 2 * deriv F ξ * deriv (deriv F) ξ) + C * E ξ) *
            Real.exp (C * ξ) :=
        mul_nonneg (by linarith) (Real.exp_pos _).le
      have hψ_le : ψ y ≤ ψ y₀ := by
        have hpos : 0 < y₀ - y := sub_pos.mpr hlt
        have hdiv : 0 ≤ (ψ y₀ - ψ y) / (y₀ - y) := hslope ▸ hderiv_nonneg
        exact (div_nonneg_iff.mp hdiv).elim (fun h ↦ by linarith) (fun h ↦ by linarith)
      have hψ_y₀ : ψ y₀ = 0 := by simp [ψ, hE_y₀]
      have hψ_nonneg : 0 ≤ ψ y := mul_nonneg (hE_nonneg y) (Real.exp_pos _).le
      have hψ_eq : ψ y = 0 := le_antisymm (hψ_le.trans_eq hψ_y₀) hψ_nonneg
      exact (mul_eq_zero.mp hψ_eq).resolve_right (Real.exp_pos _).ne'
    · exact hE_y₀
    · let φ : ℝ → ℝ := fun z ↦ E z * Real.exp (-C * z)
      have hφ_deriv : ∀ z ∈ Icc y₀ y,
          HasDerivAt φ (((2 * F z * deriv F z + 2 * deriv F z * deriv (deriv F) z) - C * E z) *
            Real.exp (-C * z)) z := by
        intro z hz
        have hzI : z ∈ Ico (0 : ℝ) 1 := ⟨hy₀.1.trans hz.1, hz.2.trans_lt hy.2⟩
        have hexp : HasDerivAt (fun w ↦ Real.exp (-C * w)) (-C * Real.exp (-C * z)) z :=
          ((hasDerivAt_id' z).const_mul (-C)).exp.congr_deriv (by ring)
        refine ((hE_deriv z hzI).mul hexp).congr_deriv ?_
        ring
      have hφ_cont : ContinuousOn φ (Icc y₀ y) := fun z hz ↦
        (hφ_deriv z hz).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hgt hφ_cont
        fun z hz ↦ hφ_deriv z (Ioo_subset_Icc_self hz)
      have hξI : ξ ∈ Ico (0 : ℝ) 1 := ⟨hy₀.1.trans hξ.1.le, hξ.2.le.trans_lt hy.2⟩
      have hbd := (abs_le.mp (hE_bound ξ hξI)).2
      have hderiv_nonpos :
          ((2 * F ξ * deriv F ξ + 2 * deriv F ξ * deriv (deriv F) ξ) - C * E ξ) *
            Real.exp (-C * ξ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
      have hφ_le : φ y ≤ φ y₀ := by
        have hpos : 0 < y - y₀ := sub_pos.mpr hgt
        have hdiv : (φ y - φ y₀) / (y - y₀) ≤ 0 := hslope ▸ hderiv_nonpos
        exact (div_nonpos_iff.mp hdiv).elim (fun h ↦ by linarith) (fun h ↦ by linarith)
      have hφ_y₀ : φ y₀ = 0 := by simp [φ, hE_y₀]
      have hφ_nonneg : 0 ≤ φ y := mul_nonneg (hE_nonneg y) (Real.exp_pos _).le
      have hφ_eq : φ y = 0 := le_antisymm (hφ_le.trans_eq hφ_y₀) hφ_nonneg
      exact (mul_eq_zero.mp hφ_eq).resolve_right (Real.exp_pos _).ne'
  have hF_zero : ∀ y ∈ Ioo (0 : ℝ) 1, F y = 0 := by
    intro y hy
    have hEy := hE_zero y (Ioo_subset_Ico_self hy)
    dsimp [E] at hEy
    nlinarith [sq_nonneg (F y), sq_nonneg (deriv F y)]
  have hint0 : (∫ y in (0 : ℝ)..1, F y) = 0 := by
    have hcongr : (∫ y in (0 : ℝ)..1, F y) = ∫ _y in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne 1] with y hy1 hy_mem
      rw [Set.uIoc_of_le zero_le_one] at hy_mem
      exact hF_zero y ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hy1⟩
    rw [hcongr, intervalIntegral.integral_zero]
  linarith

private lemma deriv_selfSimilarDensity (L F : ℝ → ℝ) (x t : ℝ) :
    deriv (fun z ↦ selfSimilarDensity L F z t) x = (L t)⁻¹ ^ 2 * deriv F (x / L t) := by
  simp only [selfSimilarDensity_apply, div_eq_inv_mul]
  rw [deriv_const_mul_field, deriv_comp_mul_left_real F (L t)⁻¹ x]
  ring

private lemma deriv_deriv_selfSimilarDensity (L F : ℝ → ℝ) (x t : ℝ) :
    deriv (deriv (fun z ↦ selfSimilarDensity L F z t)) x =
      (L t)⁻¹ ^ 3 * deriv (deriv F) (x / L t) := by
  have hfun : deriv (fun z ↦ selfSimilarDensity L F z t) =
      fun z ↦ (L t)⁻¹ ^ 2 * deriv F ((L t)⁻¹ * z) := by
    ext z
    rw [deriv_selfSimilarDensity, div_eq_inv_mul]
  rw [hfun, deriv_const_mul_field, deriv_comp_mul_left_real (deriv F) (L t)⁻¹ x]
  simp only [div_eq_inv_mul]
  ring

private lemma hasDerivWithinAt_selfSimilarDensity {L F : ℝ → ℝ} {I : Set ℝ} {x t dL : ℝ}
    (hL_pos : 0 < L t) (hL : HasDerivWithinAt L dL I t)
    (hF : DifferentiableAt ℝ F (x / L t)) :
    HasDerivWithinAt (fun s ↦ selfSimilarDensity L F x s)
      ((-dL * L t) * (F (x / L t) + (x / L t) * deriv F (x / L t)) / (L t) ^ 3) I t := by
  have hLt : L t ≠ 0 := hL_pos.ne'
  have hinv : HasDerivWithinAt (fun s ↦ (L s)⁻¹) (-dL / (L t) ^ 2) I t := hL.inv hLt
  have hy : HasDerivWithinAt (fun s ↦ x / L s) (-x * dL / (L t) ^ 2) I t := by
    refine ((hasDerivWithinAt_const t I x).div hL hLt).congr_deriv ?_
    ring
  have hcomp : HasDerivWithinAt (fun s ↦ F (x / L s))
      (deriv F (x / L t) * (-x * dL / (L t) ^ 2)) I t :=
    hF.hasDerivAt.comp_hasDerivWithinAt t hy
  refine ((hinv.mul hcomp).congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
  · simp [selfSimilarDensity_apply]
  · simp [selfSimilarDensity_apply]
  · field_simp
    ring

/-- General self-similar PDE ↔ ODE reduction (`eq:ss_ansatz`, `eq:ss_bcs`, `eq:k3_collapse_ode`,
`eq:k3_expansion_ode`): when `L(t) > 0` and `L'(t) * L(t) / D = c` on a nonempty unique-diff set
`I`, `selfSimilarDensity L F` solves `IsEvenFreeBoundarySol D lam 3 I L` iff `F` solves
`IsSelfSimilarScaleProfile (lam / D) c F`. -/
theorem isEvenFreeBoundarySol_selfSimilar_iff
    {D lam c : ℝ} (hD : 0 < D) {I : Set ℝ} (hI_ne : I.Nonempty) (hI_ud : UniqueDiffOn ℝ I)
    {L F : ℝ → ℝ}
    (hL_pos : ∀ t ∈ I, 0 < L t)
    (hL_ode : ∀ t ∈ I, ∃ L' : ℝ, HasDerivWithinAt L L' I t ∧ L' * L t / D = c) :
    IsEvenFreeBoundarySol D lam 3 I L (selfSimilarDensity L F) ↔
      IsSelfSimilarScaleProfile (lam / D) c F := by
  rw [isEvenFreeBoundarySol_def, isSelfSimilarScaleProfile_def]
  constructor
  · rintro ⟨_, hcont, hpde, hderiv0, hnonneg, hbc, hmass⟩
    obtain ⟨t₀, ht₀⟩ := hI_ne
    have hL₀_pos : 0 < L t₀ := hL_pos t₀ ht₀
    have hL₀ : L t₀ ≠ 0 := hL₀_pos.ne'
    have hF_cont : ContinuousOn F (Icc 0 1) := by
      have hmap : MapsTo (fun y ↦ L t₀ * y) (Icc 0 1) (Icc 0 (L t₀)) := fun y hy ↦
        ⟨mul_nonneg hL₀_pos.le hy.1, by nlinarith [hy.2]⟩
      have hmul_cont : ContinuousOn (fun y : ℝ ↦ L t₀ * y) (Icc 0 1) := by fun_prop
      have hc := ((hcont t₀ ht₀).comp hmul_cont hmap).const_mul (L t₀)
      refine hc.congr fun y _ ↦ ?_
      simp only [Function.comp_def, selfSimilarDensity_apply]
      rw [mul_div_cancel_left₀ _ hL₀, ← mul_assoc, mul_inv_cancel₀ hL₀, one_mul]
    have hF_ode : ∀ y ∈ Ico 0 1,
        DifferentiableAt ℝ F y ∧
        DifferentiableAt ℝ (deriv F) y ∧
        deriv (deriv F) y + (lam / D) * (F y) ^ 3 + c * (F y + y * deriv F y) = 0 := by
      intro y hy
      have hx : L t₀ * y ∈ Ico 0 (L t₀) :=
        ⟨mul_nonneg hL₀_pos.le hy.1, by nlinarith [hy.2]⟩
      obtain ⟨hd1, hd2, hdt⟩ := hpde t₀ ht₀ (L t₀ * y) hx
      have hFy_diff : DifferentiableAt ℝ F y := by
        have hcomp : DifferentiableAt ℝ (fun z ↦ L t₀ * selfSimilarDensity L F (L t₀ * z) t₀) y :=
          (hd1.comp y (differentiableAt_id.const_mul (L t₀))).const_mul (L t₀)
        refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
        simp only [selfSimilarDensity_apply]
        rw [mul_div_cancel_left₀ _ hL₀, ← mul_assoc, mul_inv_cancel₀ hL₀, one_mul]
      have hdFy_diff : DifferentiableAt ℝ (deriv F) y := by
        have hcomp : DifferentiableAt ℝ
            (fun z ↦ (L t₀) ^ 2 * deriv (fun w ↦ selfSimilarDensity L F w t₀) (L t₀ * z)) y :=
          (hd2.comp y (differentiableAt_id.const_mul (L t₀))).const_mul ((L t₀) ^ 2)
        refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [deriv_selfSimilarDensity, mul_div_cancel_left₀ _ hL₀]
        field_simp
      obtain ⟨dL, hL', hrate⟩ := hL_ode t₀ ht₀
      have hdt_ss := hasDerivWithinAt_selfSimilarDensity (x := L t₀ * y) hL₀_pos hL'
        (by rw [mul_div_cancel_left₀ _ hL₀]; exact hFy_diff)
      have heq_deriv := (hI_ud t₀ ht₀).eq_deriv I hdt hdt_ss
      rw [deriv_deriv_selfSimilarDensity, selfSimilarDensity_apply,
        mul_div_cancel_left₀ _ hL₀] at heq_deriv
      refine ⟨hFy_diff, hdFy_diff, ?_⟩
      have hmul : (L t₀) ^ 3 / D *
          (D * ((L t₀)⁻¹ ^ 3 * deriv (deriv F) y) + lam * ((L t₀)⁻¹ * F y) ^ 3) =
          (L t₀) ^ 3 / D *
            ((-dL * L t₀) * (F y + y * deriv F y) / (L t₀) ^ 3) :=
        congrArg ((L t₀) ^ 3 / D * ·) heq_deriv
      have hL₀_pow : (L t₀) ^ 3 ≠ 0 := pow_ne_zero 3 hL₀
      have hD_ne : D ≠ 0 := hD.ne'
      have h1 : (L t₀) ^ 3 / D *
          (D * ((L t₀)⁻¹ ^ 3 * deriv (deriv F) y) + lam * ((L t₀)⁻¹ * F y) ^ 3) =
          deriv (deriv F) y + (lam / D) * (F y) ^ 3 := by
        field_simp
      have h2 : (L t₀) ^ 3 / D *
          ((-dL * L t₀) * (F y + y * deriv F y) / (L t₀) ^ 3) =
          -(dL * L t₀ / D) * (F y + y * deriv F y) := by
        field_simp
      rw [h1, h2, hrate] at hmul
      linarith
    have hF_deriv0 : deriv F 0 = 0 := by
      have h0 := hderiv0 t₀ ht₀
      rw [deriv_selfSimilarDensity, zero_div] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (inv_ne_zero hL₀))
    have hF_nonneg : ∀ y ∈ Icc 0 1, 0 ≤ F y := by
      intro y hy
      have hx : L t₀ * y ∈ Icc 0 (L t₀) :=
        ⟨mul_nonneg hL₀_pos.le hy.1, by nlinarith [hy.2]⟩
      have hnn := hnonneg t₀ ht₀ (L t₀ * y) hx
      simp only [selfSimilarDensity_apply, mul_div_cancel_left₀ _ hL₀] at hnn
      exact nonneg_of_mul_nonneg_right hnn (inv_pos.mpr hL₀_pos)
    have hF_one : F 1 = 0 := by
      have h1 := hbc t₀ ht₀
      simp only [selfSimilarDensity_apply, div_self hL₀] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hL₀)
    have hF_mass : (∫ y in (0 : ℝ)..1, F y) = 1 / 2 := by
      have hm := hmass t₀ ht₀
      have hsub := intervalIntegral.integral_comp_mul_left (fun x ↦ F (x / L t₀)) hL₀
        (a := (0 : ℝ)) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hsub
      have hm' : (L t₀)⁻¹ * ∫ x in (0 : ℝ)..(L t₀), F (x / L t₀) = 1 / 2 := by
        simpa [selfSimilarDensity_apply, intervalIntegral.integral_const_mul] using hm
      rw [← hm', ← hsub]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [mul_div_cancel_left₀ _ hL₀]
    have hF_pos : ∀ y ∈ Ico 0 1, 0 < F y :=
      selfSimilarScaleProfile_pos_of_nonneg hF_cont hF_ode hF_deriv0 hF_nonneg hF_mass
    exact ⟨hF_cont, hF_ode, hF_deriv0, hF_pos, hF_one, hF_mass⟩
  · rintro ⟨hF_cont, hF_ode, hF_deriv0, hF_pos, hF_one, hF_mass⟩
    refine ⟨hL_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have hLt_pos : 0 < L t := hL_pos t ht
      have hmap : MapsTo (fun x ↦ x / L t) (Icc 0 (L t)) (Icc 0 1) := fun x hx ↦
        ⟨div_nonneg hx.1 hLt_pos.le, (div_le_one hLt_pos).mpr hx.2⟩
      exact (hF_cont.comp (continuousOn_id.div_const (L t)) hmap).const_mul (L t)⁻¹
    · intro t ht x hx
      have hLt_pos : 0 < L t := hL_pos t ht
      have hLt : L t ≠ 0 := hLt_pos.ne'
      have hy : x / L t ∈ Ico 0 1 := ⟨div_nonneg hx.1 hLt_pos.le, (div_lt_one hLt_pos).mpr hx.2⟩
      obtain ⟨hd1, hd2, hode⟩ := hF_ode (x / L t) hy
      have hd1u : DifferentiableAt ℝ (fun z ↦ selfSimilarDensity L F z t) x := by
        simp only [selfSimilarDensity_def]
        exact (hd1.comp x (differentiableAt_id.div_const (L t))).const_mul (L t)⁻¹
      have hd2u : DifferentiableAt ℝ (deriv (fun z ↦ selfSimilarDensity L F z t)) x := by
        have hfun : deriv (fun z ↦ selfSimilarDensity L F z t) =
            fun z ↦ (L t)⁻¹ ^ 2 * deriv F (z / L t) := by
          ext z; exact deriv_selfSimilarDensity L F z t
        rw [hfun]
        exact (hd2.comp x (differentiableAt_id.div_const (L t))).const_mul ((L t)⁻¹ ^ 2)
      obtain ⟨dL, hL', hrate⟩ := hL_ode t ht
      have hdt := hasDerivWithinAt_selfSimilarDensity hLt_pos hL' hd1
      refine ⟨hd1u, hd2u, hdt.congr_deriv ?_⟩
      rw [deriv_deriv_selfSimilarDensity, selfSimilarDensity_apply]
      have hode' : deriv (deriv F) (x / L t) + (lam / D) * (F (x / L t)) ^ 3 =
          -c * (F (x / L t) + (x / L t) * deriv F (x / L t)) := by linarith
      have hD_ne : D ≠ 0 := hD.ne'
      rw [← hrate] at hode'
      calc (-dL * L t) * (F (x / L t) + (x / L t) * deriv F (x / L t)) / (L t) ^ 3
          = (D / (L t) ^ 3) *
              (-(dL * L t / D) * (F (x / L t) + (x / L t) * deriv F (x / L t))) := by
            field_simp
        _ = (D / (L t) ^ 3) * (deriv (deriv F) (x / L t) + (lam / D) * (F (x / L t)) ^ 3) := by
            rw [hode']
        _ = D * ((L t)⁻¹ ^ 3 * deriv (deriv F) (x / L t)) +
              lam * ((L t)⁻¹ * F (x / L t)) ^ 3 := by
            field_simp
    · intro t ht
      rw [deriv_selfSimilarDensity, zero_div, hF_deriv0, mul_zero]
    · intro t ht x hx
      have hLt_pos : 0 < L t := hL_pos t ht
      rw [selfSimilarDensity_apply]
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · rw [div_self hLt_pos.ne', hF_one, mul_zero]
      · exact mul_nonneg (inv_pos.mpr hLt_pos).le
          (hF_pos (x / L t) ⟨div_nonneg hx.1 hLt_pos.le, (div_lt_one hLt_pos).mpr hlt⟩).le
    · intro t ht
      rw [selfSimilarDensity_apply, div_self (hL_pos t ht).ne', hF_one, mul_zero]
    · intro t ht
      have hLt : (L t) ≠ 0 := (hL_pos t ht).ne'
      have hsub := intervalIntegral.integral_comp_mul_left (fun x ↦ F (x / L t)) hLt
        (a := (0 : ℝ)) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hsub
      have hcongr : (∫ y in (0 : ℝ)..1, F (L t * y / L t)) = ∫ y in (0 : ℝ)..1, F y := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [mul_div_cancel_left₀ _ hLt]
      rw [hcongr] at hsub
      simp only [selfSimilarDensity_apply, intervalIntegral.integral_const_mul]
      rw [← hsub, hF_mass]

/-- **Self-similar collapse PDE ↔ ODE equivalence** (`eq:ss_ansatz`, `eq:ss_bcs`,
`eq:k3_collapse_ode`): when `L(t) > 0` and `-L'(t) * L(t) / D = γ`, `selfSimilarDensity L F`
solves `IsEvenFreeBoundarySol D lam 3 I L` iff `F` solves
`IsCollapseScaleProfile (lam / D) γ F`. -/
theorem isEvenFreeBoundarySol_selfSimilar_collapse_iff
    {D lam γ : ℝ} (hD : 0 < D) {I : Set ℝ} (hI_ne : I.Nonempty) (hI_ud : UniqueDiffOn ℝ I)
    {L F : ℝ → ℝ}
    (hL_pos : ∀ t ∈ I, 0 < L t)
    (hL_ode : ∀ t ∈ I, ∃ L' : ℝ, HasDerivWithinAt L L' I t ∧ -L' * L t / D = γ) :
    IsEvenFreeBoundarySol D lam 3 I L (selfSimilarDensity L F) ↔
      IsCollapseScaleProfile (lam / D) γ F := by
  have hL_ode' : ∀ t ∈ I, ∃ L' : ℝ, HasDerivWithinAt L L' I t ∧ L' * L t / D = -γ := by
    intro t ht
    obtain ⟨L', hL', hrate⟩ := hL_ode t ht
    refine ⟨L', hL', ?_⟩
    calc L' * L t / D = -(-L' * L t / D) := by ring
      _ = -γ := by rw [hrate]
  exact (isEvenFreeBoundarySol_selfSimilar_iff hD hI_ne hI_ud hL_pos hL_ode').trans
    (isCollapseScaleProfile_iff_isSelfSimilarScaleProfile (lam / D) γ F).symm

/-- **Self-similar expansion PDE ↔ ODE equivalence** (`eq:ss_ansatz`, `eq:ss_bcs`,
`eq:k3_expansion_ode`): when `L(t) > 0` and `L'(t) * L(t) / D = β`, `selfSimilarDensity L F`
solves `IsEvenFreeBoundarySol D lam 3 I L` iff `F` solves `IsExpansionScaleProfile (lam / D) β F`.
-/
theorem isEvenFreeBoundarySol_selfSimilar_expansion_iff
    {D lam β : ℝ} (hD : 0 < D) {I : Set ℝ} (hI_ne : I.Nonempty) (hI_ud : UniqueDiffOn ℝ I)
    {L F : ℝ → ℝ}
    (hL_pos : ∀ t ∈ I, 0 < L t)
    (hL_ode : ∀ t ∈ I, ∃ L' : ℝ, HasDerivWithinAt L L' I t ∧ L' * L t / D = β) :
    IsEvenFreeBoundarySol D lam 3 I L (selfSimilarDensity L F) ↔
      IsExpansionScaleProfile (lam / D) β F :=
  (isEvenFreeBoundarySol_selfSimilar_iff hD hI_ne hI_ud hL_pos hL_ode).trans
    (isExpansionScaleProfile_iff_isSelfSimilarScaleProfile (lam / D) β F).symm

/-! ### 2. Exact dynamical collapse scalings (`eq:k3_collapse_scaling`) -/

/-- Exact collapse scaling for the support half-width (`eq:k3_collapse_scaling`):
integrating `L'(t) * L(t) = -D * γ` on `(t₀, T)` with `L(T) = 0` yields
`L(t) = √(2 D γ (T - t))` on `[t₀, T]`. -/
theorem collapseSupport_eq {L : ℝ → ℝ} {t₀ T D γ : ℝ}
    (hL_cont : ContinuousOn L (Icc t₀ T))
    (hL_T : L T = 0)
    (hL_pos : ∀ t ∈ Ico t₀ T, 0 < L t)
    (hL_ode : ∀ t ∈ Ioo t₀ T, ∃ L' : ℝ, HasDerivAt L L' t ∧ L' * L t = -D * γ)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    L t = Real.sqrt (2 * D * γ * (T - t)) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simp [hL_T]
  · let g : ℝ → ℝ := fun s ↦ (L s) ^ 2 + 2 * D * γ * s
    have hg_cont : ContinuousOn g (Icc t T) := by
      have hL_sub : ContinuousOn L (Icc t T) := hL_cont.mono (Icc_subset_Icc ht.1 le_rfl)
      exact (hL_sub.pow 2).add (continuousOn_const.mul continuousOn_id)
    have hg_deriv : ∀ s ∈ Ioo t T, HasDerivAt g 0 s := by
      intro s hs
      obtain ⟨L', hL', hode⟩ := hL_ode s ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩
      refine ((hL'.pow 2).add ((hasDerivAt_id s).const_mul (2 * D * γ))).congr_deriv ?_
      calc 2 * L s ^ (2 - 1) * L' + 2 * D * γ * 1
          = 2 * (L' * L s) + 2 * D * γ := by ring
        _ = 0 := by rw [hode]; ring
    obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope g 0 hlt hg_cont hg_deriv
    have hg_eq : g t = g T := by
      have hdiv : (g T - g t) / (T - t) = 0 := hslope.symm
      rw [div_eq_zero_iff] at hdiv
      rcases hdiv with h0 | h0
      · linarith
      · exact absurd h0 (sub_ne_zero.mpr hlt.ne')
    have hL_sq : (L t) ^ 2 = 2 * D * γ * (T - t) := by
      dsimp [g] at hg_eq
      rw [hL_T] at hg_eq
      linarith
    have hL_nonneg : 0 ≤ L t := (hL_pos t ⟨ht.1, hlt⟩).le
    rw [← Real.sqrt_sq hL_nonneg, hL_sq]

/-- Peak density collapse identity (`eq:k3_collapse_scaling`) from `L(t) = √(2 D γ (T - t))`. -/
theorem collapsePeak_eq_of_support {L F : ℝ → ℝ} {T D γ t : ℝ}
    (hD : 0 < D) (hγ : 0 < γ) (ht : t < T)
    (hL : L t = Real.sqrt (2 * D * γ * (T - t))) :
    selfSimilarDensity L F 0 t =
      (F 0 / Real.sqrt (2 * D * γ)) * (T - t) ^ (-(1 / 2 : ℝ)) := by
  have hT : 0 < T - t := sub_pos.mpr ht
  have hcoef : 0 ≤ 2 * D * γ := by positivity
  rw [selfSimilarDensity_apply, zero_div, hL, Real.sqrt_mul hcoef, mul_inv,
    Real.sqrt_eq_rpow (T - t), ← Real.rpow_neg hT.le]
  ring

/-- Exact collapse scaling for the peak density (`eq:k3_collapse_scaling`):
`selfSimilarDensity L F 0 t = (F 0 / √(2 D γ)) (T - t)^(-1/2)` on `[t₀, T)`. -/
theorem collapsePeak_eq {L F : ℝ → ℝ} {t₀ T D γ : ℝ}
    (hD : 0 < D) (hγ : 0 < γ)
    (hL_cont : ContinuousOn L (Icc t₀ T))
    (hL_T : L T = 0)
    (hL_pos : ∀ t ∈ Ico t₀ T, 0 < L t)
    (hL_ode : ∀ t ∈ Ioo t₀ T, ∃ L' : ℝ, HasDerivAt L L' t ∧ L' * L t = -D * γ)
    {t : ℝ} (ht : t ∈ Ico t₀ T) :
    selfSimilarDensity L F 0 t =
      (F 0 / Real.sqrt (2 * D * γ)) * (T - t) ^ (-(1 / 2 : ℝ)) :=
  collapsePeak_eq_of_support hD hγ ht.2
    (collapseSupport_eq hL_cont hL_T hL_pos hL_ode (Ico_subset_Icc_self ht))

/-! ### 3. Exact dynamical expansion scalings (`eq:k3_expansion_scaling`) -/

/-- Exact expansion scaling for the support half-width (`eq:k3_expansion_scaling`) under
continuity on `[t₀, ∞)` and ODE on `(t₀, ∞)`. -/
theorem expansionSupport_eq_of_continuousOn {L : ℝ → ℝ} {t₀ D β : ℝ}
    (hL_cont : ContinuousOn L (Ici t₀))
    (hL_pos : ∀ t ∈ Ici t₀, 0 < L t)
    (hL_ode : ∀ t ∈ Ioi t₀, ∃ L' : ℝ, HasDerivAt L L' t ∧ L' * L t = D * β)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    L t = Real.sqrt (L t₀ ^ 2 + 2 * D * β * (t - t₀)) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [Real.sqrt_sq (hL_pos t₀ self_mem_Ici).le]
  · let g : ℝ → ℝ := fun s ↦ (L s) ^ 2 - 2 * D * β * s
    have hg_cont : ContinuousOn g (Icc t₀ t) := by
      have hL_sub : ContinuousOn L (Icc t₀ t) := hL_cont.mono Icc_subset_Ici_self
      exact (hL_sub.pow 2).sub (continuousOn_const.mul continuousOn_id)
    have hg_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt g 0 s := by
      intro s hs
      obtain ⟨L', hL', hode⟩ := hL_ode s hs.1
      refine ((hL'.pow 2).sub ((hasDerivAt_id s).const_mul (2 * D * β))).congr_deriv ?_
      calc 2 * L s ^ (2 - 1) * L' - 2 * D * β * 1
          = 2 * (L' * L s) - 2 * D * β := by ring
        _ = 0 := by rw [hode]; ring
    obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope g 0 hlt hg_cont hg_deriv
    have hg_eq : g t = g t₀ := by
      have hdiv : (g t - g t₀) / (t - t₀) = 0 := hslope.symm
      rw [div_eq_zero_iff] at hdiv
      rcases hdiv with h0 | h0
      · linarith
      · exact absurd h0 (sub_ne_zero.mpr hlt.ne')
    have hL_sq : (L t) ^ 2 = L t₀ ^ 2 + 2 * D * β * (t - t₀) := by
      dsimp [g] at hg_eq
      linarith
    have hL_nonneg : 0 ≤ L t := (hL_pos t ht).le
    rw [← Real.sqrt_sq hL_nonneg, hL_sq]

/-- Exact expansion scaling for the support half-width (`eq:k3_expansion_scaling`):
integrating `L'(t) * L(t) = D * β` on `[t₀, ∞)` yields
`L(t) = √(L(t₀)^2 + 2 D β (t - t₀))`. -/
theorem expansionSupport_eq {L : ℝ → ℝ} {t₀ D β : ℝ}
    (hL_pos : ∀ t ∈ Ici t₀, 0 < L t)
    (hL_ode : ∀ t ∈ Ici t₀, ∃ L' : ℝ, HasDerivWithinAt L L' (Ici t₀) t ∧ L' * L t = D * β)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    L t = Real.sqrt (L t₀ ^ 2 + 2 * D * β * (t - t₀)) := by
  have hL_cont : ContinuousOn L (Ici t₀) := fun s hs ↦
    (hL_ode s hs).choose_spec.1.continuousWithinAt
  have hL_oi : ∀ s ∈ Ioi t₀, ∃ L' : ℝ, HasDerivAt L L' s ∧ L' * L s = D * β := by
    intro s hs
    obtain ⟨L', hL', hode⟩ := hL_ode s (Ioi_subset_Ici_self hs)
    exact ⟨L', hL'.hasDerivAt (Ici_mem_nhds hs), hode⟩
  exact expansionSupport_eq_of_continuousOn hL_cont hL_pos hL_oi ht

/-- Asymptotic support ratio `L(t) / √(2 D β t) → 1` (`eq:k3_expansion_scaling`) from the
explicit formula `L(t) = √(L₀^2 + 2 D β (t - t₀))`. -/
theorem tendsto_expansionSupport_div_sqrt_of_eq {L : ℝ → ℝ} {L₀ t₀ D β : ℝ}
    (hD : 0 < D) (hβ : 0 < β)
    (hL : ∀ᶠ t in atTop, L t = Real.sqrt (L₀ ^ 2 + 2 * D * β * (t - t₀))) :
    Tendsto (fun t ↦ L t / Real.sqrt (2 * D * β * t)) atTop (𝓝 1) := by
  have hc : 0 < 2 * D * β := by positivity
  have hlim : Tendsto (fun t : ℝ ↦ 1 + (L₀ ^ 2 - 2 * D * β * t₀) / (2 * D * β * t))
      atTop (𝓝 (1 + 0)) := by
    refine tendsto_const_nhds.add ?_
    exact tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hc)
  rw [add_zero] at hlim
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (1 + (L₀ ^ 2 - 2 * D * β * t₀) / (2 * D * β * t)))
      atTop (𝓝 1) := by
    simpa [Real.sqrt_one] using hlim.sqrt
  refine hsqrt.congr' ?_
  filter_upwards [hL, eventually_gt_atTop (max t₀ 0)] with t hLt ht
  have ht_t₀ : t₀ < t := (le_max_left t₀ 0).trans_lt ht
  have ht_pos : 0 < t := (le_max_right t₀ 0).trans_lt ht
  have hnum : 0 ≤ L₀ ^ 2 + 2 * D * β * (t - t₀) := by
    have : 0 < 2 * D * β * (t - t₀) := mul_pos hc (sub_pos.mpr ht_t₀)
    linarith [sq_nonneg L₀]
  have hden : 2 * D * β * t ≠ 0 := (mul_pos hc ht_pos).ne'
  rw [hLt, ← Real.sqrt_div hnum]
  congr 1
  field_simp
  ring

/-- Asymptotic diffusive spreading rate `L(t) / √(2 D β t) → 1` (`eq:k3_expansion_scaling`). -/
theorem tendsto_expansionSupport_div_sqrt {L : ℝ → ℝ} {t₀ D β : ℝ}
    (hD : 0 < D) (hβ : 0 < β)
    (hL_pos : ∀ t ∈ Ici t₀, 0 < L t)
    (hL_ode : ∀ t ∈ Ici t₀, ∃ L' : ℝ, HasDerivWithinAt L L' (Ici t₀) t ∧ L' * L t = D * β) :
    Tendsto (fun t ↦ L t / Real.sqrt (2 * D * β * t)) atTop (𝓝 1) := by
  refine tendsto_expansionSupport_div_sqrt_of_eq (L₀ := L t₀) (t₀ := t₀) hD hβ ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact expansionSupport_eq hL_pos hL_ode ht

/-- Asymptotic peak decay (`eq:k3_expansion_scaling`) from `L(t) / √(2 D β t) → 1`. -/
theorem tendsto_expansionPeak_div_rpow_of_tendsto {L F : ℝ → ℝ} {D β : ℝ}
    (hD : 0 < D) (hβ : 0 < β) (hF0 : F 0 ≠ 0)
    (hLim : Tendsto (fun t ↦ L t / Real.sqrt (2 * D * β * t)) atTop (𝓝 1)) :
    Tendsto
      (fun t ↦ selfSimilarDensity L F 0 t / ((F 0 / Real.sqrt (2 * D * β)) * t ^ (-(1 / 2 : ℝ))))
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun t ↦ (L t / Real.sqrt (2 * D * β * t))⁻¹) atTop (𝓝 1⁻¹) :=
    hLim.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht_pos
  have hc : 0 ≤ 2 * D * β := by positivity
  have hsqrt_c : Real.sqrt (2 * D * β) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrt_t_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
  have hsqrt_t : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg ht_pos.le]
  rw [selfSimilarDensity_apply, zero_div, hsqrt_t, Real.sqrt_mul hc t]
  field_simp

/-- Asymptotic peak density decay (`eq:k3_expansion_scaling`):
`selfSimilarDensity L F 0 t / ((F 0 / √(2 D β)) * t^(-1/2)) → 1` as `t → ∞`. -/
theorem tendsto_expansionPeak_div_rpow {L F : ℝ → ℝ} {t₀ D β : ℝ}
    (hD : 0 < D) (hβ : 0 < β)
    (hL_pos : ∀ t ∈ Ici t₀, 0 < L t)
    (hL_ode : ∀ t ∈ Ici t₀, ∃ L' : ℝ, HasDerivWithinAt L L' (Ici t₀) t ∧ L' * L t = D * β)
    (hF0 : F 0 ≠ 0) :
    Tendsto
      (fun t ↦ selfSimilarDensity L F 0 t / ((F 0 / Real.sqrt (2 * D * β)) * t ^ (-(1 / 2 : ℝ))))
      atTop (𝓝 1) :=
  tendsto_expansionPeak_div_rpow_of_tendsto hD hβ hF0
    (tendsto_expansionSupport_div_sqrt hD hβ hL_pos hL_ode)

/-! ### 4. Appendix A fixed-domain rescaling equivalence (`eq:pde_rescaled`) -/

private lemma deriv_rescaled_spatial (L : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (y t : ℝ) :
    deriv (fun z ↦ L t * u (L t * z) t) y = (L t) ^ 2 * deriv (fun w ↦ u w t) (L t * y) := by
  rw [deriv_const_mul_field, deriv_comp_mul_left_real (fun w ↦ u w t) (L t) y]
  ring

private lemma deriv_deriv_rescaled_spatial (L : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (y t : ℝ) :
    deriv (deriv (fun z ↦ L t * u (L t * z) t)) y =
      (L t) ^ 3 * deriv (deriv (fun w ↦ u w t)) (L t * y) := by
  have hfun : deriv (fun z ↦ L t * u (L t * z) t) =
      fun z ↦ (L t) ^ 2 * deriv (fun w ↦ u w t) (L t * z) := by
    ext z; exact deriv_rescaled_spatial L u z t
  rw [hfun, deriv_const_mul_field, deriv_comp_mul_left_real (deriv (fun w ↦ u w t)) (L t) y]
  ring

private lemma isRescaledPDE_congr {D lam : ℝ} {k : ℕ} {I : Set ℝ} {L : ℝ → ℝ}
    {W₁ W₂ : ℝ → ℝ → ℝ} (heq : ∀ t ∈ I, ∀ y : ℝ, W₁ y t = W₂ y t) :
    IsRescaledPDE D lam k I L W₁ ↔ IsRescaledPDE D lam k I L W₂ := by
  have hfun : ∀ t ∈ I, (fun z ↦ W₁ z t) = fun z ↦ W₂ z t := fun t ht ↦ funext (heq t ht)
  rw [isRescaledPDE_def, isRescaledPDE_def]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ <;> refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t ht ↦ hfun t ht ▸ h2 t ht
  · intro t ht y hy
    obtain ⟨d1, d2, hdt⟩ := h3 t ht y hy
    rw [hfun t ht] at d1 d2
    refine ⟨d1, d2, (hdt.congr (fun s hs ↦ (heq s hs y).symm) (heq t ht y).symm).congr_deriv ?_⟩
    rw [hfun t ht, heq t ht y]
  · exact fun t ht ↦ hfun t ht ▸ h4 t ht
  · exact fun t ht y hy ↦ heq t ht y ▸ h5 t ht y hy
  · exact fun t ht ↦ heq t ht 1 ▸ h6 t ht
  · exact fun t ht ↦ hfun t ht ▸ h7 t ht
  · exact fun t ht ↦ (hfun t ht).symm ▸ h2 t ht
  · intro t ht y hy
    obtain ⟨d1, d2, hdt⟩ := h3 t ht y hy
    rw [← hfun t ht] at d1 d2
    refine ⟨d1, d2, (hdt.congr (fun s hs ↦ heq s hs y) (heq t ht y)).congr_deriv ?_⟩
    rw [← hfun t ht, heq t ht y]
  · exact fun t ht ↦ (hfun t ht).symm ▸ h4 t ht
  · exact fun t ht y hy ↦ (heq t ht y).symm ▸ h5 t ht y hy
  · exact fun t ht ↦ (heq t ht 1).symm ▸ h6 t ht
  · exact fun t ht ↦ (hfun t ht).symm ▸ h7 t ht

private lemma hasDerivWithinAt_rescaled_time {I : Set ℝ} {L : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {t y x : ℝ} (ht : t ∈ I) (hx_eq : L t * y = x)
    (hL : HasDerivWithinAt L (derivWithin L I t) I t)
    (hu : DifferentiableWithinAt ℝ (Function.uncurry u) (Set.univ ×ˢ I) (x, t)) :
    ∃ A01 : ℝ,
      HasDerivWithinAt (fun s ↦ u x s) A01 I t ∧
      HasDerivWithinAt (fun s ↦ L s * u (L s * y) s)
        (derivWithin L I t * u x t +
          L t * (derivWithin L I t * y * deriv (fun w ↦ u w t) x + A01)) I t := by
  have hF : HasFDerivWithinAt (Function.uncurry u)
      (fderivWithin ℝ (Function.uncurry u) (Set.univ ×ˢ I) (x, t)) (Set.univ ×ˢ I) (x, t) :=
    hu.hasFDerivWithinAt
  set A := fderivWithin ℝ (Function.uncurry u) (Set.univ ×ˢ I) (x, t)
  have hAx : A (1, 0) = deriv (fun w ↦ u w t) x := by
    have hpath : HasDerivWithinAt (fun z : ℝ ↦ (z, t)) ((1 : ℝ), (0 : ℝ)) Set.univ x :=
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x t)).hasDerivWithinAt
    have hcomp := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun z : ℝ ↦ (z, t))
      x hF hpath (fun z _ ↦ ⟨mem_univ z, ht⟩)
    rw [hasDerivWithinAt_univ] at hcomp
    exact hcomp.deriv.symm
  have hAt : HasDerivWithinAt (fun s ↦ u x s) (A (0, 1)) I t := by
    have hpath : HasDerivWithinAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) I t :=
      (hasDerivWithinAt_const t I x).prodMk (hasDerivWithinAt_id t I)
    exact HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ ↦ (x, s))
      t hF hpath (fun s hs ↦ ⟨mem_univ x, hs⟩)
  have hcomp_mov : HasDerivWithinAt (fun s ↦ u (L s * y) s)
      (derivWithin L I t * y * deriv (fun w ↦ u w t) x + A (0, 1)) I t := by
    have hpath : HasDerivWithinAt (fun s ↦ (L s * y, s))
        (derivWithin L I t * y, (1 : ℝ)) I t :=
      (hL.mul_const y).prodMk (hasDerivWithinAt_id t I)
    have hF' : HasFDerivWithinAt (Function.uncurry u) A (Set.univ ×ˢ I) (L t * y, t) := by
      rwa [hx_eq]
    have hc := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s ↦ (L s * y, s))
      t hF' hpath (fun s hs ↦ ⟨mem_univ _, hs⟩)
    refine hc.congr_deriv ?_
    have hpair : (derivWithin L I t * y, (1 : ℝ)) =
        (derivWithin L I t * y) • ((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul, hAx]
  have hm : HasDerivWithinAt (fun s ↦ L s * u (L s * y) s)
      (derivWithin L I t * u (L t * y) t +
        L t * (derivWithin L I t * y * deriv (fun w ↦ u w t) x + A (0, 1))) I t :=
    hL.mul hcomp_mov
  exact ⟨A (0, 1), hAt, hm.congr_deriv (by rw [hx_eq])⟩

/-- **Appendix A fixed-domain rescaling equivalence** (`eq:pde_rescaled`): for all `k ≥ 1` and
any `D, lam : ℝ`, assuming `L` is differentiable within `I` and `u` is jointly differentiable
within `Set.univ ×ˢ I` on `{ (x, t) | t ∈ I, 0 ≤ x < L(t) }`, `u` satisfies
`IsEvenFreeBoundarySol D lam k I L u` iff `W(y, t) = L(t) u(L(t) y, t)` satisfies
`IsRescaledPDE D lam k I L W`. -/
theorem isEvenFreeBoundarySol_iff_isRescaledPDE
    {D lam : ℝ} {k : ℕ} (hk : 1 ≤ k) {I : Set ℝ} {L : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hL_diff : ∀ t ∈ I, DifferentiableWithinAt ℝ L I t)
    (hu_diff : ∀ t ∈ I, ∀ x ∈ Ico 0 (L t),
      DifferentiableWithinAt ℝ (Function.uncurry u) (Set.univ ×ˢ I) (x, t)) :
    IsEvenFreeBoundarySol D lam k I L u ↔
      IsRescaledPDE D lam k I L (fun y t ↦ L t * u (L t * y) t) := by
  rw [isEvenFreeBoundarySol_def, isRescaledPDE_def]
  have hpow : ∀ r : ℝ, r ≠ 0 → r ^ k / r ^ (k - 1) = r := by
    intro r hr
    cases k with
    | zero => omega
    | succ k' => simp [pow_succ, hr]
  constructor
  · rintro ⟨hL_pos, hcont, hpde, hderiv0, hnonneg, hbc, hmass⟩
    refine ⟨fun t ht ↦ ⟨hL_pos t ht, hL_diff t ht⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have hLt : 0 < L t := hL_pos t ht
      have hmap : MapsTo (fun y ↦ L t * y) (Icc 0 1) (Icc 0 (L t)) := fun y hy ↦
        ⟨mul_nonneg hLt.le hy.1, by nlinarith [hy.2]⟩
      have hmul_cont : ContinuousOn (fun y : ℝ ↦ L t * y) (Icc 0 1) := by fun_prop
      exact ((hcont t ht).comp hmul_cont hmap).const_mul (L t)
    · intro t ht y hy
      have hLt_pos : 0 < L t := hL_pos t ht
      have hLt : L t ≠ 0 := hLt_pos.ne'
      set x : ℝ := L t * y
      have hx : x ∈ Ico 0 (L t) := ⟨mul_nonneg hLt_pos.le hy.1, by nlinarith [hy.2]⟩
      obtain ⟨hd1, hd2, hdt⟩ := hpde t ht x hx
      have hd1W : DifferentiableAt ℝ (fun z ↦ L t * u (L t * z) t) y :=
        (hd1.comp y (differentiableAt_id.const_mul (L t))).const_mul (L t)
      have hd2W : DifferentiableAt ℝ (deriv (fun z ↦ L t * u (L t * z) t)) y := by
        have hfun : deriv (fun z ↦ L t * u (L t * z) t) =
            fun z ↦ (L t) ^ 2 * deriv (fun w ↦ u w t) (L t * z) := by
          ext z; exact deriv_rescaled_spatial L u z t
        rw [hfun]
        exact (hd2.comp y (differentiableAt_id.const_mul (L t))).const_mul ((L t) ^ 2)
      refine ⟨hd1W, hd2W, ?_⟩
      obtain ⟨A01, hAt, hW_A⟩ := hasDerivWithinAt_rescaled_time ht rfl
        (hL_diff t ht).hasDerivWithinAt (hu_diff t ht x hx)
      have hzero := (hdt.sub hAt).const_mul (L t)
      have hres : HasDerivWithinAt (fun s ↦ L s * u (L s * y) s)
          (derivWithin L I t * u x t +
            L t * (derivWithin L I t * y * deriv (fun w ↦ u w t) x + A01) +
            L t * (D * deriv (deriv (fun z ↦ u z t)) x + lam * u x t ^ k - A01)) I t :=
        (hW_A.add hzero).congr
          (fun s _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
          (by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
      refine hres.congr_deriv ?_
      have hk_eq : lam * (L t * u x t) ^ k / (L t) ^ (k - 1) = L t * (lam * u x t ^ k) := by
        rw [mul_pow, show lam * ((L t) ^ k * u x t ^ k) / (L t) ^ (k - 1) =
            (lam * u x t ^ k) * ((L t) ^ k / (L t) ^ (k - 1)) by ring, hpow (L t) hLt]
        ring
      rw [deriv_rescaled_spatial, deriv_deriv_rescaled_spatial]
      have hx_eq : L t * y = x := rfl
      rw [hx_eq, hk_eq]
      field_simp
      ring
    · intro t ht
      rw [deriv_rescaled_spatial, mul_zero, hderiv0 t ht, mul_zero]
    · intro t ht y hy
      have hLt_pos : 0 < L t := hL_pos t ht
      have hx : L t * y ∈ Icc 0 (L t) := ⟨mul_nonneg hLt_pos.le hy.1, by nlinarith [hy.2]⟩
      exact mul_nonneg hLt_pos.le (hnonneg t ht (L t * y) hx)
    · intro t ht
      rw [mul_one, hbc t ht, mul_zero]
    · intro t ht
      have hLt : L t ≠ 0 := (hL_pos t ht).ne'
      have hsub := intervalIntegral.integral_comp_mul_left (fun x ↦ u x t) hLt
        (a := (0 : ℝ)) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hsub
      rw [intervalIntegral.integral_const_mul, hsub, ← mul_assoc, mul_inv_cancel₀ hLt, one_mul,
        hmass t ht]
  · rintro ⟨hL, hcont, hpde, hderiv0, hnonneg, hbc, hmass⟩
    have hL_pos : ∀ t ∈ I, 0 < L t := fun t ht ↦ (hL t ht).1
    refine ⟨hL_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have hLt_pos : 0 < L t := hL_pos t ht
      have hLt : L t ≠ 0 := hLt_pos.ne'
      have hmap : MapsTo (fun x ↦ x / L t) (Icc 0 (L t)) (Icc 0 1) := fun x hx ↦
        ⟨div_nonneg hx.1 hLt_pos.le, (div_le_one hLt_pos).mpr hx.2⟩
      have hdiv_cont : ContinuousOn (fun x : ℝ ↦ x / L t) (Icc 0 (L t)) := by fun_prop
      have hc := ((hcont t ht).comp hdiv_cont hmap).const_mul (L t)⁻¹
      refine hc.congr fun x _ ↦ ?_
      simp only [Function.comp_def]
      rw [mul_div_cancel₀ _ hLt, ← mul_assoc, inv_mul_cancel₀ hLt, one_mul]
    · intro t ht x hx
      have hLt_pos : 0 < L t := hL_pos t ht
      have hLt : L t ≠ 0 := hLt_pos.ne'
      set y : ℝ := x / L t
      have hy : y ∈ Ico 0 1 := ⟨div_nonneg hx.1 hLt_pos.le, (div_lt_one hLt_pos).mpr hx.2⟩
      have hLy : L t * y = x := mul_div_cancel₀ x hLt
      obtain ⟨hd1W, hd2W, hdWt⟩ := hpde t ht y hy
      have hd1u : DifferentiableAt ℝ (fun w ↦ u w t) x := by
        have hcomp : DifferentiableAt ℝ
            (fun w ↦ (L t)⁻¹ * ((fun z ↦ L t * u (L t * z) t) ∘ fun w ↦ w / L t) w) x :=
          (hd1W.comp x (differentiableAt_id.div_const (L t))).const_mul (L t)⁻¹
        refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
        dsimp only [Function.comp_def]
        rw [mul_div_cancel₀ _ hLt, ← mul_assoc, inv_mul_cancel₀ hLt, one_mul]
      have hd2u : DifferentiableAt ℝ (deriv (fun w ↦ u w t)) x := by
        have hcomp : DifferentiableAt ℝ
            (fun w ↦ (L t)⁻¹ ^ 2 *
              ((deriv (fun z ↦ L t * u (L t * z) t)) ∘ fun w ↦ w / L t) w) x :=
          (hd2W.comp x (differentiableAt_id.div_const (L t))).const_mul ((L t)⁻¹ ^ 2)
        refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
        dsimp only [Function.comp_def]
        rw [deriv_rescaled_spatial, mul_div_cancel₀ _ hLt]
        field_simp
      refine ⟨hd1u, hd2u, ?_⟩
      obtain ⟨A01, hAt, hW_A⟩ := hasDerivWithinAt_rescaled_time ht hLy
        (hL t ht).2.hasDerivWithinAt (hu_diff t ht x hx)
      have hzero := (hdWt.sub hW_A).const_mul (L t)⁻¹
      have hres : HasDerivWithinAt (fun s ↦ u x s)
          (A01 + (L t)⁻¹ *
            (D / (L t) ^ 2 * deriv (deriv (fun z ↦ L t * u (L t * z) t)) y +
              derivWithin L I t / L t *
                (L t * u (L t * y) t + y * deriv (fun z ↦ L t * u (L t * z) t) y) +
              lam * (L t * u (L t * y) t) ^ k / (L t) ^ (k - 1) -
              (derivWithin L I t * u x t +
                L t * (derivWithin L I t * y * deriv (fun w ↦ u w t) x + A01)))) I t :=
        (hAt.add hzero).congr
          (fun s _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
          (by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
      refine hres.congr_deriv ?_
      have hk_eq : lam * (L t * u x t) ^ k / (L t) ^ (k - 1) = L t * (lam * u x t ^ k) := by
        rw [mul_pow, show lam * ((L t) ^ k * u x t ^ k) / (L t) ^ (k - 1) =
            (lam * u x t ^ k) * ((L t) ^ k / (L t) ^ (k - 1)) by ring, hpow (L t) hLt]
        ring
      rw [deriv_rescaled_spatial, deriv_deriv_rescaled_spatial, hLy, hk_eq]
      dsimp only [y]
      field_simp
      ring
    · intro t ht
      have h0 := hderiv0 t ht
      rw [deriv_rescaled_spatial, mul_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (hL_pos t ht).ne')
    · intro t ht x hx
      have hLt_pos : 0 < L t := hL_pos t ht
      have hLt : L t ≠ 0 := hLt_pos.ne'
      have hy : x / L t ∈ Icc 0 1 := ⟨div_nonneg hx.1 hLt_pos.le, (div_le_one hLt_pos).mpr hx.2⟩
      have hnn := hnonneg t ht (x / L t) hy
      rw [mul_div_cancel₀ _ hLt] at hnn
      exact nonneg_of_mul_nonneg_right hnn hLt_pos
    · intro t ht
      have h1 := hbc t ht
      rw [mul_one] at h1
      exact (mul_eq_zero.mp h1).resolve_left (hL_pos t ht).ne'
    · intro t ht
      have hLt : L t ≠ 0 := (hL_pos t ht).ne'
      have hm := hmass t ht
      have hsub := intervalIntegral.integral_comp_mul_left (fun x ↦ u x t) hLt
        (a := (0 : ℝ)) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hsub
      rw [intervalIntegral.integral_const_mul, hsub, ← mul_assoc, mul_inv_cancel₀ hLt, one_mul]
        at hm
      exact hm

/-- **Appendix A fixed-domain rescaling equivalence** (from `W` to `u`): `W` solves
`IsRescaledPDE D lam k I L W` iff `u(x, t) = L(t)⁻¹ W(x / L(t), t)` solves
`IsEvenFreeBoundarySol D lam k I L u`. -/
theorem isRescaledPDE_iff_isEvenFreeBoundarySol
    {D lam : ℝ} {k : ℕ} (hk : 1 ≤ k) {I : Set ℝ} {L : ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hL_diff : ∀ t ∈ I, DifferentiableWithinAt ℝ L I t)
    (hW_diff : ∀ t ∈ I, ∀ y ∈ Ico 0 1,
      DifferentiableWithinAt ℝ (Function.uncurry W) (Set.univ ×ˢ I) (y, t)) :
    IsRescaledPDE D lam k I L W ↔
      IsEvenFreeBoundarySol D lam k I L (fun x t ↦ (L t)⁻¹ * W (x / L t) t) := by
  by_cases hL_pos : ∀ t ∈ I, 0 < L t
  · let u : ℝ → ℝ → ℝ := fun x t ↦ (L t)⁻¹ * W (x / L t) t
    have hu_diff : ∀ t ∈ I, ∀ x ∈ Ico 0 (L t),
        DifferentiableWithinAt ℝ (Function.uncurry u) (Set.univ ×ˢ I) (x, t) := by
      intro t ht x hx
      have hLt_pos : 0 < L t := hL_pos t ht
      have hLt : L t ≠ 0 := hLt_pos.ne'
      have hy : x / L t ∈ Ico 0 1 := ⟨div_nonneg hx.1 hLt_pos.le, (div_lt_one hLt_pos).mpr hx.2⟩
      have hfst : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ ↦ p.1) (Set.univ ×ˢ I) (x, t) :=
        differentiableWithinAt_fst
      have hsnd : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ ↦ p.2) (Set.univ ×ˢ I) (x, t) :=
        differentiableWithinAt_snd
      have hL2 : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ ↦ L p.2) (Set.univ ×ˢ I) (x, t) :=
        (hL_diff t ht).comp (x, t) hsnd (fun _ hp ↦ hp.2)
      have hdiv_fst : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ ↦ p.1 / L p.2)
          (Set.univ ×ˢ I) (x, t) :=
        (hfst.mul (hL2.inv hLt)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun p ↦ div_eq_mul_inv p.1 (L p.2)) rfl
      have hdiv : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ ↦ (p.1 / L p.2, p.2))
          (Set.univ ×ˢ I) (x, t) :=
        hdiv_fst.prodMk hsnd
      have hW_comp : DifferentiableWithinAt ℝ
          (fun p : ℝ × ℝ ↦ Function.uncurry W (p.1 / L p.2, p.2)) (Set.univ ×ˢ I) (x, t) :=
        DifferentiableWithinAt.comp (f := fun p : ℝ × ℝ ↦ (p.1 / L p.2, p.2))
          (t := Set.univ ×ˢ I) (x, t) (hW_diff t ht (x / L t) hy) hdiv
          (fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      exact ((hL2.inv hLt).mul hW_comp).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) rfl
    have hiff := isEvenFreeBoundarySol_iff_isRescaledPDE (D := D) (lam := lam) hk hL_diff hu_diff
    have heq : ∀ t ∈ I, ∀ y : ℝ, L t * u (L t * y) t = W y t := by
      intro t ht y
      have hLt : L t ≠ 0 := (hL_pos t ht).ne'
      dsimp [u]
      rw [mul_div_cancel_left₀ _ hLt, ← mul_assoc, mul_inv_cancel₀ hLt, one_mul]
    exact (isRescaledPDE_congr heq).symm.trans hiff.symm
  · push Not at hL_pos
    obtain ⟨t, ht, hLt⟩ := hL_pos
    have hf1 : ¬ IsRescaledPDE D lam k I L W := by
      rw [isRescaledPDE_def]
      exact fun h ↦ hLt.not_gt (h.1 t ht).1
    have hf2 : ¬ IsEvenFreeBoundarySol D lam k I L (fun x t ↦ (L t)⁻¹ * W (x / L t) t) := by
      rw [isEvenFreeBoundarySol_def]
      exact fun h ↦ hLt.not_gt (h.1 t ht)
    exact iff_of_false hf1 hf2

end

end Papers.arxiv_2605_29958
