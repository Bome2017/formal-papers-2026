module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, William Kyle Barker, "The
   traveling wave solutions of the 1D hyperbolic Keller-Segel equations", arXiv:2608.12226,
   https://arxiv.org/abs/2608.12226. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12226.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.OrderClosed

/-!
# Stationary Solutions of the 1D Hyperbolic Keller–Segel System

Construction, verification, and jump classification of piecewise-smooth stationary entropy
solutions ($c = 0$) to the 1D hyperbolic Keller–Segel system under vacuum ($\sigma_\infty = 0$),
non-vacuum ($\sigma_\infty \in (0, 1)$), and saturated ($\sigma_\infty = 1$) left far fields.
All results are proved under standard Lean axioms.

## Main declarations

- `vacuumStationarySigma`, `vacuumStationaryS`, `nonVacuumStationaryTypeISigma`,
  `nonVacuumStationaryTypeIS`, `nonVacuumStationaryTypeIISigma`, `nonVacuumStationaryTypeIIS`:
  explicit stationary profiles, `@[simp]` evaluation lemmas, coefficient forms, and duality.
- `vacuumStationary_isEntropyTravelingWave`, `vacuumStationary_isLeftFarField`,
  `vacuumStationary_isOneSidedTravelingSemiWave`, `vacuumStationary_isClassicalHKS`,
  `nonVacuumStationaryTypeI_isEntropyTravelingWave`,
  `nonVacuumStationaryTypeII_isEntropyTravelingWave`, `saturatedStationary_isEntropyTravelingWave`:
  entropy wave, far-field, space-time PDE, and saturation-complement verification theorems.
- `stationary_flux_eq_zero`, `stationary_pointwise_trichotomy`, `stationary_typeI_ode_sol`,
  `stationary_typeII_ode_sol`, `stationary_typeIII_ode_sol`, `stationary_interval_trichotomy`:
  zero-flux reduction and interval ODE classification into Types I, II, and III.
- `stationary_left_typeI_farField`, `stationary_left_typeII_farField`,
  `vacuum_typeI_no_jump_to_typeIII`, `vacuum_typeI_to_typeII_jump`, `vacuum_typeII_no_second_jump`,
  `vacuum_typeIII_to_typeII_jump`, `nonVacuum_typeIII_to_typeI_jump`,
  `nonVacuum_typeIII_to_typeII_jump`, `nonVacuum_typeIII_no_jump_to_typeIII`: far-field
  restrictions and repaired jump classification for Sections 3.1, 3.2, and 5.2 under the
  distributional entropy inequality `(2.4)`.
- `thm_stationary_solutions_vacuum`, `thm_stationary_solutions_nonvacuum`,
  `thm_stationary_solutions`: repaired Theorem 1.1 (`thm:stn-sol`) under `(2.4)`.

## Source correspondence

- `main.tex` (`arXiv:2608.12226`): Theorem 1.1 (`thm:stn-sol`, `eq:stn-first-kind`, `eq:stn-24`,
  `eq:stn-nv-105`, `eq:stn-nv-106`, `eq:stn-nv-205`, `eq:stn-nv-206`), Remark 1.3 (`remark:thm`),
  Section 3 (`sys:stationary`, `eq:stn-03`–`eq:stn-10`), Section 3.1 (`eq:stn-11`–`eq:stn-24`),
  Section 3.2 (`eq:stn-001`–`eq:stn-008`), and Section 5.2 (`eq:stn-nv-101`–`eq:stn-nv-206`).

## Formalization Notes

Under the distributional entropy inequality `(2.4)` (`eq:entropy_inequality`), the admissible jump
condition requires $S'(x_0) \ge 0$ for an upward jump $\sigma^- < \sigma^+$ and $S'(x_0) \le 0$
for a downward jump $\sigma^+ < \sigma^-$ (opposite to the sign-inverted `(2.10)`/`eq:RH-3` in
`main.tex`). Consequently:
1. The vacuum stationary family `(1.3)`–`(1.4)` is entropy-admissible precisely for $A_0 \ge 0$
   (not $A_0 \le 0$ as stated in Theorem 1.1(1)).
2. A second admissible jump after Type II in Section 3.1 is excluded precisely in the regime
   $A_0 e^{x_0} \ge 1/2$ ($C_0 \ge 0$), whereas admissible two-jump stationary solutions exist for
   $0 \le A_0 e^{x_0} < 1/2$ (including $A_0 = 0$ in Section 3.2) and for both non-vacuum families
   in Section 5.2; see `ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2608_12226

open Filter Set Topology

/-! ### Explicit stationary profile constructors -/

/-- Vacuum left far-field stationary density ($\sigma = 0$ for $x \le x_0$, $1$ for $x > x_0$). -/
noncomputable def vacuumStationarySigma (x₀ x : ℝ) : ℝ := if x ≤ x₀ then 0 else 1
/-- Vacuum left far-field stationary potential centered at $x_0$ with parameter $A_0$. -/
noncomputable def vacuumStationaryS (x₀ A₀ x : ℝ) : ℝ :=
  if x ≤ x₀ then A₀ * Real.exp x
  else 1 + (A₀ - (1 / 2) * Real.exp (-x₀)) * Real.exp x - (1 / 2) * Real.exp (x₀ - x)
/-- Non-vacuum Type I stationary density ($\sigma_\infty$ for $x \le x_0$, $0$ for $x > x_0$). -/
noncomputable def nonVacuumStationaryTypeISigma (σ_inf x₀ x : ℝ) : ℝ :=
  if x ≤ x₀ then σ_inf else 0
/-- Non-vacuum Type I stationary potential centered at $x_0$. -/
noncomputable def nonVacuumStationaryTypeIS (σ_inf x₀ x : ℝ) : ℝ :=
  if x ≤ x₀ then σ_inf
  else (σ_inf / 2) * Real.exp (x - x₀) + (σ_inf / 2) * Real.exp (x₀ - x)
/-- Non-vacuum Type II stationary density ($\sigma_\infty$ for $x \le x_0$, $1$ for $x > x_0$). -/
noncomputable def nonVacuumStationaryTypeIISigma (σ_inf x₀ x : ℝ) : ℝ :=
  if x ≤ x₀ then σ_inf else 1
/-- Non-vacuum Type II stationary potential centered at $x_0$. -/
noncomputable def nonVacuumStationaryTypeIIS (σ_inf x₀ x : ℝ) : ℝ :=
  if x ≤ x₀ then σ_inf
  else 1 + ((σ_inf - 1) / 2) * Real.exp (x - x₀) + ((σ_inf - 1) / 2) * Real.exp (x₀ - x)

@[simp] theorem vacuumStationarySigma_of_le {x₀ x : ℝ} (h : x ≤ x₀) :
    vacuumStationarySigma x₀ x = 0 := by simp only [vacuumStationarySigma, ite_eq_left h]
@[simp] theorem vacuumStationarySigma_of_gt {x₀ x : ℝ} (h : x₀ < x) :
    vacuumStationarySigma x₀ x = 1 := by
  simp only [vacuumStationarySigma, ite_eq_right (not_le.mpr h)]
@[simp] theorem vacuumStationaryS_of_le {x₀ A₀ x : ℝ} (h : x ≤ x₀) :
    vacuumStationaryS x₀ A₀ x = A₀ * Real.exp x := by simp only [vacuumStationaryS, ite_eq_left h]
@[simp] theorem vacuumStationaryS_of_gt {x₀ A₀ x : ℝ} (h : x₀ < x) :
    vacuumStationaryS x₀ A₀ x =
      1 + (A₀ - (1 / 2) * Real.exp (-x₀)) * Real.exp x - (1 / 2) * Real.exp (x₀ - x) := by
  simp only [vacuumStationaryS, ite_eq_right (not_le.mpr h)]
@[simp] theorem nonVacuumStationaryTypeISigma_of_le {σ_inf x₀ x : ℝ} (h : x ≤ x₀) :
    nonVacuumStationaryTypeISigma σ_inf x₀ x = σ_inf := by
  simp only [nonVacuumStationaryTypeISigma, ite_eq_left h]
@[simp] theorem nonVacuumStationaryTypeISigma_of_gt {σ_inf x₀ x : ℝ} (h : x₀ < x) :
    nonVacuumStationaryTypeISigma σ_inf x₀ x = 0 := by
  simp only [nonVacuumStationaryTypeISigma, ite_eq_right (not_le.mpr h)]
@[simp] theorem nonVacuumStationaryTypeIS_of_le {σ_inf x₀ x : ℝ} (h : x ≤ x₀) :
    nonVacuumStationaryTypeIS σ_inf x₀ x = σ_inf := by
  simp only [nonVacuumStationaryTypeIS, ite_eq_left h]
@[simp] theorem nonVacuumStationaryTypeIS_of_gt {σ_inf x₀ x : ℝ} (h : x₀ < x) :
    nonVacuumStationaryTypeIS σ_inf x₀ x =
      (σ_inf / 2) * Real.exp (x - x₀) + (σ_inf / 2) * Real.exp (x₀ - x) := by
  simp only [nonVacuumStationaryTypeIS, ite_eq_right (not_le.mpr h)]
@[simp] theorem nonVacuumStationaryTypeIISigma_of_le {σ_inf x₀ x : ℝ} (h : x ≤ x₀) :
    nonVacuumStationaryTypeIISigma σ_inf x₀ x = σ_inf := by
  simp only [nonVacuumStationaryTypeIISigma, ite_eq_left h]
@[simp] theorem nonVacuumStationaryTypeIISigma_of_gt {σ_inf x₀ x : ℝ} (h : x₀ < x) :
    nonVacuumStationaryTypeIISigma σ_inf x₀ x = 1 := by
  simp only [nonVacuumStationaryTypeIISigma, ite_eq_right (not_le.mpr h)]
@[simp] theorem nonVacuumStationaryTypeIIS_of_le {σ_inf x₀ x : ℝ} (h : x ≤ x₀) :
    nonVacuumStationaryTypeIIS σ_inf x₀ x = σ_inf := by
  simp only [nonVacuumStationaryTypeIIS, ite_eq_left h]
@[simp] theorem nonVacuumStationaryTypeIIS_of_gt {σ_inf x₀ x : ℝ} (h : x₀ < x) :
    nonVacuumStationaryTypeIIS σ_inf x₀ x =
      1 + ((σ_inf - 1) / 2) * Real.exp (x - x₀) + ((σ_inf - 1) / 2) * Real.exp (x₀ - x) := by
  simp only [nonVacuumStationaryTypeIIS, ite_eq_right (not_le.mpr h)]

private lemma exp_mul_exp_neg (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
private lemma exp_neg_mul_exp (x : ℝ) : Real.exp (-x) * Real.exp x = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
private lemma exp_sub_eq_mul (a b : ℝ) : Real.exp (a - b) = Real.exp a * Real.exp (-b) := by
  rw [sub_eq_add_neg, Real.exp_add]
private lemma eq_of_mul_exp {a b x₀ : ℝ} (h : a * Real.exp x₀ = b) : a = b * Real.exp (-x₀) := by
  linear_combination congrArg (· * Real.exp (-x₀)) h - a * exp_mul_exp_neg x₀
private lemma eq_of_mul_exp_neg {a b x₀ : ℝ} (h : a * Real.exp (-x₀) = b) :
    a = b * Real.exp x₀ := by
  linear_combination congrArg (· * Real.exp x₀) h - a * exp_neg_mul_exp x₀

/-- Coefficient form of `vacuumStationaryS` for $x > x_0$ under
$C_0 e^{x_0} = A_0 e^{x_0} - 1/2$ and $D_0 e^{-x_0} = -1/2$. -/
theorem vacuumStationaryS_eq_coeff {x₀ A₀ C₀ D₀ x : ℝ} (hx : x₀ < x)
    (hC : C₀ * Real.exp x₀ = A₀ * Real.exp x₀ - 1 / 2) (hD : D₀ * Real.exp (-x₀) = -(1 / 2)) :
    vacuumStationaryS x₀ A₀ x = 1 + C₀ * Real.exp x + D₀ * Real.exp (-x) := by
  rw [vacuumStationaryS_of_gt hx, exp_sub_eq_mul, eq_of_mul_exp hC, eq_of_mul_exp_neg hD]
  linear_combination -(A₀ * Real.exp x) * exp_mul_exp_neg x₀

/-- Coefficient form of `nonVacuumStationaryTypeIS` for $x > x_0$ under
$A_0 e^{x_0} = B_0 e^{-x_0} = \sigma_\infty / 2$. -/
theorem nonVacuumStationaryTypeIS_eq_coeff {σ_inf x₀ A₀ B₀ x : ℝ} (hx : x₀ < x)
    (hA : A₀ * Real.exp x₀ = σ_inf / 2) (hB : B₀ * Real.exp (-x₀) = σ_inf / 2) :
    nonVacuumStationaryTypeIS σ_inf x₀ x = A₀ * Real.exp x + B₀ * Real.exp (-x) := by
  rw [nonVacuumStationaryTypeIS_of_gt hx, exp_sub_eq_mul, exp_sub_eq_mul,
    eq_of_mul_exp hA, eq_of_mul_exp_neg hB]; ring

/-- Coefficient form of `nonVacuumStationaryTypeIIS` for $x > x_0$ under
$C_0 e^{x_0} = D_0 e^{-x_0} = (\sigma_\infty - 1) / 2$. -/
theorem nonVacuumStationaryTypeIIS_eq_coeff {σ_inf x₀ C₀ D₀ x : ℝ} (hx : x₀ < x)
    (hC : C₀ * Real.exp x₀ = (σ_inf - 1) / 2) (hD : D₀ * Real.exp (-x₀) = (σ_inf - 1) / 2) :
    nonVacuumStationaryTypeIIS σ_inf x₀ x = 1 + C₀ * Real.exp x + D₀ * Real.exp (-x) := by
  rw [nonVacuumStationaryTypeIIS_of_gt hx, exp_sub_eq_mul, exp_sub_eq_mul,
    eq_of_mul_exp hC, eq_of_mul_exp_neg hD]; ring

/-- Saturation complement duality between the non-vacuum Type I and Type II stationary profiles. -/
theorem nonVacuumStationaryTypeII_eq_complement (σ_inf x₀ : ℝ) :
    (nonVacuumStationaryTypeIISigma σ_inf x₀, nonVacuumStationaryTypeIIS σ_inf x₀) =
      complementProfile (nonVacuumStationaryTypeISigma (1 - σ_inf) x₀)
        (nonVacuumStationaryTypeIS (1 - σ_inf) x₀) := by
  refine Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_) <;> dsimp only
  · rcases le_or_gt x x₀ with h | h
    · rw [nonVacuumStationaryTypeIISigma_of_le h, complementProfile_fst,
        nonVacuumStationaryTypeISigma_of_le h]; ring
    · rw [nonVacuumStationaryTypeIISigma_of_gt h, complementProfile_fst,
        nonVacuumStationaryTypeISigma_of_gt h]; ring
  · rcases le_or_gt x x₀ with h | h
    · rw [nonVacuumStationaryTypeIIS_of_le h, complementProfile_snd,
        nonVacuumStationaryTypeIS_of_le h]; ring
    · rw [nonVacuumStationaryTypeIIS_of_gt h, complementProfile_snd,
        nonVacuumStationaryTypeIS_of_gt h]; ring

/-! ### Private calculus helpers for piecewise $C^1$ stationary waves -/

private lemma hasDerivAt_exp_sub_const (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (y - c)) (Real.exp (x - c)) x := by
  simpa [Function.comp_def] using
    ((Real.hasDerivAt_exp (x - c)).comp x ((hasDerivAt_id x).sub_const c))

private lemma hasDerivAt_exp_const_sub (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (c - y)) (-Real.exp (c - x)) x := by
  simpa [Function.comp_def] using ((Real.hasDerivAt_exp (c - x)).comp x
    ((hasDerivAt_const x c).sub (hasDerivAt_id x))).congr_deriv (by ring)

private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
  simpa [Function.comp_def] using
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)

private lemma piecewise_hasDerivAt_and_contDiff_one {f f' g g' : ℝ → ℝ} {x₀ : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hf'_cont : Continuous f') (hg'_cont : Continuous g')
    (hval : f x₀ = g x₀) (hder : f' x₀ = g' x₀) :
    (∀ x, HasDerivAt (fun y ↦ if y ≤ x₀ then f y else g y)
        (if x ≤ x₀ then f' x else g' x) x) ∧
      ContDiff ℝ 1 (fun y ↦ if y ≤ x₀ then f y else g y) := by
  let S : ℝ → ℝ := fun y ↦ if y ≤ x₀ then f y else g y
  let S' : ℝ → ℝ := fun y ↦ if y ≤ x₀ then f' y else g' y
  have hderiv : ∀ x, HasDerivAt S (S' x) x := fun x ↦ by
    rcases lt_trichotomy x x₀ with hlt | hx | hgt
    · rw [show S' x = f' x from ite_eq_left hlt.le]
      exact (hf x).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hlt)
        fun y hy ↦ ite_eq_left hy.le)
    · rw [hx, show S' x₀ = f' x₀ from ite_eq_left le_rfl, hasDerivAt_iff_tendsto_slope_left_right]
      exact ⟨((hf x₀).tendsto_slope.mono_left (nhdsLT_le_nhdsNE x₀)).congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by
            simp only [slope, vsub_eq_sub, S, ite_eq_left hy.le, ite_eq_left le_rfl]),
        (hder ▸ (hg x₀).tendsto_slope.mono_left (nhdsGT_le_nhdsNE x₀)).congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by
            simp only [slope, vsub_eq_sub, S, ite_eq_right (not_le.mpr hy), ite_eq_left le_rfl,
              hval])⟩
    · rw [show S' x = g' x from ite_eq_right (not_le.mpr hgt)]
      exact (hg x).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hgt)
        fun y hy ↦ ite_eq_right (not_le.mpr hy))
  have hdeq : deriv S = S' := funext fun x ↦ (hderiv x).deriv
  have hcont : Continuous S' :=
    hf'_cont.if_le hg'_cont continuous_id continuous_const fun _ hx ↦ hx ▸ hder
  exact ⟨hderiv, contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hderiv x).differentiableAt, hdeq ▸ hcont⟩⟩

private lemma piecewise_stationary_isEntropyTravelingWave {x₀ σL σR : ℝ} {S f' g' : ℝ → ℝ}
    (hL : σL ∈ Icc (0 : ℝ) 1) (hR : σR ∈ Icc (0 : ℝ) 1)
    (hS_deriv : ∀ x, HasDerivAt S (if x ≤ x₀ then f' x else g' x) x) (hS_c1 : ContDiff ℝ 1 S)
    (hf' : ∀ x < x₀, HasDerivAt f' (S x - σL) x) (hg' : ∀ x > x₀, HasDerivAt g' (S x - σR) x)
    (hfluxL : ∀ x ≤ x₀, logisticFlux σL * f' x = 0)
    (hfluxR : ∀ x > x₀, logisticFlux σR * g' x = 0)
    (hrh : σR ≠ σL → (0 : ℝ) = f' x₀ * (1 - σR - σL))
    (hup : σL < σR → 0 ≤ f' x₀) (hdown : σR < σL → f' x₀ ≤ 0) :
    IsEntropyTravelingWave 0 {x₀} (fun x ↦ if x ≤ x₀ then σL else σR) S := by
  have hd : deriv S = fun x ↦ if x ≤ x₀ then f' x else g' x := funext fun x ↦ (hS_deriv x).deriv
  have hflux0 : (fun y ↦ -0 * (if y ≤ x₀ then σL else σR) +
      logisticFlux (if y ≤ x₀ then σL else σR) * deriv S y) = fun _ ↦ 0 := by
    ext y; rw [hd]; dsimp only
    by_cases h : y ≤ x₀
    · rw [ite_eq_left h, ite_eq_left h]; linarith [hfluxL y h]
    · rw [ite_eq_right h, ite_eq_right h]; linarith [hfluxR y (lt_of_not_ge h)]
  refine ⟨fun x ↦ by by_cases h : x ≤ x₀ <;> simp [h, hL, hR], hS_c1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases lt_or_gt_of_ne (by simpa using hx) with hlt | hgt
    · refine ⟨((hasDerivAt_const x σL).congr_of_eventuallyEq (Filter.eventually_of_mem
          (Iio_mem_nhds hlt) fun y hy ↦ ite_eq_left hy.le)).differentiableAt,
        hflux0 ▸ hasDerivAt_const x 0, ?_⟩
      dsimp only; rw [ite_eq_left hlt.le]
      exact (hf' x hlt).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hlt)
        fun y hy ↦ by rw [hd]; exact ite_eq_left hy.le)
    · refine ⟨((hasDerivAt_const x σR).congr_of_eventuallyEq (Filter.eventually_of_mem
          (Ioi_mem_nhds hgt) fun y hy ↦ ite_eq_right (not_le.mpr hy))).differentiableAt,
        hflux0 ▸ hasDerivAt_const x 0, ?_⟩
      dsimp only; rw [ite_eq_right (not_le.mpr hgt)]
      exact (hg' x hgt).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hgt)
        fun y hy ↦ by rw [hd]; exact ite_eq_right (not_le.mpr hy))
  · rw [mem_singleton_iff] at hx; rw [hx]
    have hd0 : deriv S x₀ = f' x₀ := by rw [hd]; exact ite_eq_left le_rfl
    obtain ⟨hRH, hEnt⟩ := (hasRHJump_and_kruzkov_iff_admissible hL hR).mpr
      (show HasAdmissibleJump 0 σL σR (S x₀) (S x₀) (deriv S x₀) (deriv S x₀) by
        rw [hd0]; exact ⟨sub_self _, sub_self _, hrh, hup, hdown⟩)
    exact ⟨σL, σR, hL, hR, ⟨tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin
        fun y hy ↦ (ite_eq_left hy.le).symm),
      tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin
        fun y hy ↦ (ite_eq_right (not_le.mpr hy)).symm)⟩,
      Or.inl (ite_eq_left le_rfl), hRH, hEnt⟩

private lemma piecewise_stationary_isLeftFarField {x₀ σ_inf : ℝ} {σ S f f' g' : ℝ → ℝ}
    (hσ : ∀ x ≤ x₀, σ x = σ_inf) (hS : ∀ x ≤ x₀, S x = f x)
    (hS_deriv : ∀ x, HasDerivAt S (if x ≤ x₀ then f' x else g' x) x)
    (hf_lim : Tendsto f atBot (𝓝 σ_inf)) (hf'_lim : Tendsto f' atBot (𝓝 0)) :
    IsLeftFarField σ_inf σ S := by
  have hd : deriv S = fun x ↦ if x ≤ x₀ then f' x else g' x := funext fun x ↦ (hS_deriv x).deriv
  exact ⟨tendsto_const_nhds.congr' (Filter.eventually_of_mem (eventually_le_atBot x₀)
      fun x hx ↦ (hσ x hx).symm),
    hf_lim.congr' (Filter.eventually_of_mem (eventually_le_atBot x₀) fun x hx ↦ (hS x hx).symm),
    hd ▸ hf'_lim.congr' (Filter.eventually_of_mem (eventually_le_atBot x₀)
      fun x hx ↦ (ite_eq_left hx).symm)⟩

/-! ### Existence and verification of stationary solution families -/

/-- Exact first derivative and $C^1$ regularity of `vacuumStationaryS`. -/
theorem hasDerivAt_vacuumStationaryS (x₀ A₀ : ℝ) :
    (∀ x, HasDerivAt (vacuumStationaryS x₀ A₀)
        (if x ≤ x₀ then A₀ * Real.exp x
          else (A₀ - (1 / 2) * Real.exp (-x₀)) * Real.exp x + (1 / 2) * Real.exp (x₀ - x)) x) ∧
      ContDiff ℝ 1 (vacuumStationaryS x₀ A₀) :=
  piecewise_hasDerivAt_and_contDiff_one (fun x ↦ (Real.hasDerivAt_exp x).const_mul A₀)
    (fun x ↦ (((hasDerivAt_const x (1 : ℝ)).add
      ((Real.hasDerivAt_exp x).const_mul (A₀ - (1 / 2) * Real.exp (-x₀)))).sub
      ((hasDerivAt_exp_const_sub x₀ x).const_mul (1 / 2))).congr_deriv (by ring))
    (continuous_const.mul Real.continuous_exp)
    ((continuous_const.mul Real.continuous_exp).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.sub continuous_id))))
    (by rw [sub_self, Real.exp_zero]; linear_combination (1 / 2) * exp_neg_mul_exp x₀)
    (by rw [sub_self, Real.exp_zero]; linear_combination (1 / 2) * exp_neg_mul_exp x₀)

/-- For $A_0 \ge 0$, the vacuum stationary profile is an entropy traveling wave of speed $0$. -/
theorem vacuumStationary_isEntropyTravelingWave (x₀ : ℝ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) :
    IsEntropyTravelingWave 0 {x₀} (vacuumStationarySigma x₀) (vacuumStationaryS x₀ A₀) :=
  piecewise_stationary_isEntropyTravelingWave ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    (hasDerivAt_vacuumStationaryS x₀ A₀).1 (hasDerivAt_vacuumStationaryS x₀ A₀).2
    (fun x hx ↦ ((Real.hasDerivAt_exp x).const_mul A₀).congr_deriv
      (by rw [vacuumStationaryS_of_le hx.le]; ring))
    (fun x hx ↦ (((Real.hasDerivAt_exp x).const_mul (A₀ - (1 / 2) * Real.exp (-x₀))).add
      ((hasDerivAt_exp_const_sub x₀ x).const_mul (1 / 2))).congr_deriv
      (by rw [vacuumStationaryS_of_gt hx]; ring))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ ↦ by ring)
    (fun _ ↦ mul_nonneg hA₀ (Real.exp_pos x₀).le) (fun h ↦ by linarith)

/-- Left vacuum far-field condition for `vacuumStationarySigma` and `vacuumStationaryS`. -/
theorem vacuumStationary_isLeftFarField (x₀ A₀ : ℝ) :
    IsLeftFarField 0 (vacuumStationarySigma x₀) (vacuumStationaryS x₀ A₀) :=
  piecewise_stationary_isLeftFarField (fun _ ↦ vacuumStationarySigma_of_le)
    (fun _ ↦ vacuumStationaryS_of_le) (hasDerivAt_vacuumStationaryS x₀ A₀).1
    (by simpa [mul_zero] using Real.tendsto_exp_atBot.const_mul A₀)
    (by simpa [mul_zero] using Real.tendsto_exp_atBot.const_mul A₀)

/-- The vacuum stationary family forms a one-sided traveling semi-wave of speed $0$. -/
theorem vacuumStationary_isOneSidedTravelingSemiWave (x₀ : ℝ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) :
    IsOneSidedTravelingSemiWave 0 0 {x₀} (vacuumStationarySigma x₀) (vacuumStationaryS x₀ A₀) :=
  ⟨⟨le_rfl, zero_le_one⟩, vacuumStationary_isEntropyTravelingWave x₀ hA₀,
    Or.inl (vacuumStationary_isLeftFarField x₀ A₀)⟩

/-- Off $x = x_0$, the vacuum stationary profile solves the space-time PDE. -/
theorem vacuumStationary_isClassicalHKS (x₀ : ℝ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) {t x : ℝ} (hx : x ≠ x₀) :
    IsClassicalHKS (travelingWaveDensity 0 (vacuumStationarySigma x₀))
      (travelingWavePotential 0 (vacuumStationaryS x₀ A₀)) t x :=
  (vacuumStationary_isEntropyTravelingWave x₀ hA₀).isClassicalHKS_spaceTime (by simpa using hx)

/-- Exact first derivative and $C^1$ regularity of `nonVacuumStationaryTypeIS`. -/
theorem hasDerivAt_nonVacuumStationaryTypeIS (σ_inf x₀ : ℝ) :
    (∀ x, HasDerivAt (nonVacuumStationaryTypeIS σ_inf x₀)
        (if x ≤ x₀ then 0
          else (σ_inf / 2) * Real.exp (x - x₀) - (σ_inf / 2) * Real.exp (x₀ - x)) x) ∧
      ContDiff ℝ 1 (nonVacuumStationaryTypeIS σ_inf x₀) :=
  piecewise_hasDerivAt_and_contDiff_one (fun x ↦ hasDerivAt_const x σ_inf)
    (fun x ↦ (((hasDerivAt_exp_sub_const x₀ x).const_mul (σ_inf / 2)).add
      ((hasDerivAt_exp_const_sub x₀ x).const_mul (σ_inf / 2))).congr_deriv (by ring))
    continuous_const
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.sub continuous_const))).sub
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.sub continuous_id))))
    (by rw [sub_self, Real.exp_zero]; ring) (by ring)

/-- For $\sigma_\infty \in (0, 1)$, the non-vacuum Type I stationary profile is an entropy
traveling wave of speed $0$ with jump set $\{x_0\}$. -/
theorem nonVacuumStationaryTypeI_isEntropyTravelingWave {σ_inf : ℝ}
    (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) (x₀ : ℝ) :
    IsEntropyTravelingWave 0 {x₀}
      (nonVacuumStationaryTypeISigma σ_inf x₀) (nonVacuumStationaryTypeIS σ_inf x₀) :=
  piecewise_stationary_isEntropyTravelingWave (Ioo_subset_Icc_self hσ) ⟨le_rfl, zero_le_one⟩
    (hasDerivAt_nonVacuumStationaryTypeIS σ_inf x₀).1
    (hasDerivAt_nonVacuumStationaryTypeIS σ_inf x₀).2
    (fun x hx ↦ (hasDerivAt_const x (0 : ℝ)).congr_deriv
      (by rw [nonVacuumStationaryTypeIS_of_le hx.le]; ring))
    (fun x hx ↦ (((hasDerivAt_exp_sub_const x₀ x).const_mul (σ_inf / 2)).sub
      ((hasDerivAt_exp_const_sub x₀ x).const_mul (σ_inf / 2))).congr_deriv
      (by rw [nonVacuumStationaryTypeIS_of_gt hx]; ring))
    (fun _ _ ↦ by ring) (fun _ _ ↦ by simp) (fun _ ↦ by ring) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)

/-- Left non-vacuum far-field condition for the Type I stationary family. -/
theorem nonVacuumStationaryTypeI_isLeftFarField (σ_inf x₀ : ℝ) :
    IsLeftFarField σ_inf
      (nonVacuumStationaryTypeISigma σ_inf x₀) (nonVacuumStationaryTypeIS σ_inf x₀) :=
  piecewise_stationary_isLeftFarField (fun _ ↦ nonVacuumStationaryTypeISigma_of_le)
    (fun _ ↦ nonVacuumStationaryTypeIS_of_le)
    (hasDerivAt_nonVacuumStationaryTypeIS σ_inf x₀).1 tendsto_const_nhds tendsto_const_nhds

/-- The non-vacuum Type I stationary profile is a one-sided traveling semi-wave of speed $0$. -/
theorem nonVacuumStationaryTypeI_isOneSidedTravelingSemiWave {σ_inf : ℝ}
    (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) (x₀ : ℝ) :
    IsOneSidedTravelingSemiWave 0 σ_inf {x₀}
      (nonVacuumStationaryTypeISigma σ_inf x₀) (nonVacuumStationaryTypeIS σ_inf x₀) :=
  ⟨Ioo_subset_Icc_self hσ, nonVacuumStationaryTypeI_isEntropyTravelingWave hσ x₀,
    Or.inl (nonVacuumStationaryTypeI_isLeftFarField σ_inf x₀)⟩

/-- Off $x = x_0$, the non-vacuum Type I stationary profile solves the space-time PDE. -/
theorem nonVacuumStationaryTypeI_isClassicalHKS {σ_inf : ℝ} (hσ : σ_inf ∈ Ioo (0 : ℝ) 1)
    (x₀ : ℝ) {t x : ℝ} (hx : x ≠ x₀) :
    IsClassicalHKS (travelingWaveDensity 0 (nonVacuumStationaryTypeISigma σ_inf x₀))
      (travelingWavePotential 0 (nonVacuumStationaryTypeIS σ_inf x₀)) t x :=
  (nonVacuumStationaryTypeI_isEntropyTravelingWave hσ x₀).isClassicalHKS_spaceTime
    (by simpa using hx)

/-- For $\sigma_\infty \in (0, 1)$, the non-vacuum Type II stationary profile is an entropy
traveling wave of speed $0$ with jump set $\{x_0\}$ (via complement duality with Type I). -/
theorem nonVacuumStationaryTypeII_isEntropyTravelingWave {σ_inf : ℝ}
    (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) (x₀ : ℝ) :
    IsEntropyTravelingWave 0 {x₀}
      (nonVacuumStationaryTypeIISigma σ_inf x₀) (nonVacuumStationaryTypeIIS σ_inf x₀) := by
  have h1σ : 1 - σ_inf ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have hcomp := (nonVacuumStationaryTypeI_isEntropyTravelingWave h1σ x₀).complement
  have heq := nonVacuumStationaryTypeII_eq_complement σ_inf x₀
  rwa [← congrArg Prod.fst heq, ← congrArg Prod.snd heq] at hcomp

/-- Left non-vacuum far-field condition for the Type II stationary family. -/
theorem nonVacuumStationaryTypeII_isLeftFarField (σ_inf x₀ : ℝ) :
    IsLeftFarField σ_inf
      (nonVacuumStationaryTypeIISigma σ_inf x₀) (nonVacuumStationaryTypeIIS σ_inf x₀) := by
  have hcomp := (nonVacuumStationaryTypeI_isLeftFarField (1 - σ_inf) x₀).complement
    (hasDerivAt_nonVacuumStationaryTypeIS (1 - σ_inf) x₀).2
  have heq := nonVacuumStationaryTypeII_eq_complement σ_inf x₀
  rw [← congrArg Prod.fst heq, ← congrArg Prod.snd heq, sub_sub_cancel] at hcomp; exact hcomp

/-- The non-vacuum Type II stationary profile is a one-sided traveling semi-wave of speed $0$. -/
theorem nonVacuumStationaryTypeII_isOneSidedTravelingSemiWave {σ_inf : ℝ}
    (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) (x₀ : ℝ) :
    IsOneSidedTravelingSemiWave 0 σ_inf {x₀}
      (nonVacuumStationaryTypeIISigma σ_inf x₀) (nonVacuumStationaryTypeIIS σ_inf x₀) :=
  ⟨Ioo_subset_Icc_self hσ, nonVacuumStationaryTypeII_isEntropyTravelingWave hσ x₀,
    Or.inl (nonVacuumStationaryTypeII_isLeftFarField σ_inf x₀)⟩

/-- Off $x = x_0$, the non-vacuum Type II stationary profile solves the space-time PDE. -/
theorem nonVacuumStationaryTypeII_isClassicalHKS {σ_inf : ℝ} (hσ : σ_inf ∈ Ioo (0 : ℝ) 1)
    (x₀ : ℝ) {t x : ℝ} (hx : x ≠ x₀) :
    IsClassicalHKS (travelingWaveDensity 0 (nonVacuumStationaryTypeIISigma σ_inf x₀))
      (travelingWavePotential 0 (nonVacuumStationaryTypeIIS σ_inf x₀)) t x :=
  (nonVacuumStationaryTypeII_isEntropyTravelingWave hσ x₀).isClassicalHKS_spaceTime
    (by simpa using hx)

/-- Saturated far-field ($\sigma_\infty = 1$) stationary solutions via the complement map
$(\eta, Q) = (1 - \sigma, 1 - S)$ applied to the vacuum stationary family. -/
theorem saturatedStationary_isEntropyTravelingWave (x₀ : ℝ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) :
    let p := complementProfile (vacuumStationarySigma x₀) (vacuumStationaryS x₀ A₀)
    IsEntropyTravelingWave 0 {x₀} p.1 p.2 ∧ IsLeftFarField 1 p.1 p.2 ∧
      IsOneSidedTravelingSemiWave 0 1 {x₀} p.1 p.2 ∧
      ∀ t x : ℝ, x ≠ x₀ →
        IsClassicalHKS (travelingWaveDensity 0 p.1) (travelingWavePotential 0 p.2) t x := by
  dsimp only
  let p := complementProfile (vacuumStationarySigma x₀) (vacuumStationaryS x₀ A₀)
  have htw : IsEntropyTravelingWave 0 {x₀} p.1 p.2 :=
    (vacuumStationary_isEntropyTravelingWave x₀ hA₀).complement
  have hff : IsLeftFarField 1 p.1 p.2 := by
    simpa [p] using (vacuumStationary_isLeftFarField x₀ A₀).complement
      (hasDerivAt_vacuumStationaryS x₀ A₀).2
  exact ⟨htw, hff, ⟨⟨zero_le_one, le_rfl⟩, htw, Or.inl hff⟩,
    fun _ _ hx ↦ htw.isClassicalHKS_spaceTime (by simpa using hx)⟩

/-! ### Zero-flux reduction and interval ODE solutions (Types I, II, III) -/

/-- For any stationary entropy traveling wave with finite jump set $J$ and left far-field state
$\sigma_\infty$, the flux $\sigma(x)(1 - \sigma(x)) \partial_x S(x)$ vanishes identically. -/
theorem stationary_flux_eq_zero {σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (htw : IsEntropyTravelingWave 0 J σ S) (hJ : J.Finite) (hff : IsLeftFarField σ_inf σ S)
    (x : ℝ) : logisticFlux (σ x) * deriv S x = 0 := by simpa using htw.flux_eq_const hJ hff x

/-- Pointwise stationary trichotomy off $J$: at every $x \notin J$, one of
$-\partial_{xx} S + S = 0$ (Type I), $1 + \partial_{xx} S - S = 0$ (Type II), or
$\partial_x S = 0$ (Type III) holds. -/
theorem stationary_pointwise_trichotomy {σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (htw : IsEntropyTravelingWave 0 J σ S) (hJ : J.Finite) (hff : IsLeftFarField σ_inf σ S)
    {x : ℝ} (hx : x ∉ J) :
    (-deriv (deriv S) x + S x = 0) ∨ (1 + deriv (deriv S) x - S x = 0) ∨ deriv S x = 0 := by
  have hflux := stationary_flux_eq_zero htw hJ hff x
  have hode : deriv (deriv S) x = S x - σ x := (htw.2.2.1 x hx).2.2.deriv
  simp only [logisticFlux_apply] at hflux
  rcases mul_eq_zero.mp hflux with hσ | hS'
  · rcases mul_eq_zero.mp hσ with h0 | h1
    · left; linarith
    · right; left; linarith
  · right; right; exact hS'

private lemma constOn_of_hasDerivAt_zero_interior {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : ContinuousOn f I) (hderiv : ∀ x ∈ interior I, HasDerivAt f 0 x)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : f a = f b := by
  suffices hle : ∀ x y : ℝ, x ∈ I → y ∈ I → x ≤ y → f x = f y by
    exact (le_total a b).elim (hle a b ha hb) fun h ↦ (hle b a hb ha h).symm
  intro x y hx hy hxy
  have hsub : Icc x y ⊆ I := hI.ordConnected.out hx hy
  have hint : Ioo x y ⊆ interior I := interior_maximal (Ioo_subset_Icc_self.trans hsub) isOpen_Ioo
  have hdw : DifferentiableOn ℝ f (interior (Icc x y)) := fun z hz ↦ by
    rw [interior_Icc] at hz; exact (hderiv z (hint hz)).differentiableAt.differentiableWithinAt
  have hd0 : ∀ z ∈ interior (Icc x y), deriv f z = 0 := fun z hz ↦ by
    rw [interior_Icc] at hz; exact (hderiv z (hint hz)).deriv
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc x y) (hf.mono hsub) hdw
    fun z hz ↦ (hd0 z hz).ge
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc x y) (hf.mono hsub) hdw
    fun z hz ↦ (hd0 z hz).le
  exact (le_antisymm (hanti (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy)
    (hmono (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy)).symm

/-- General Type I ODE solution on any convex set $I \subseteq \mathbb{R}$: if $S, S'$ are
continuous on $I$ and $S'' = S$ on $\mathrm{int}(I)$, then $S(x) = A e^x + B e^{-x}$ and
$S'(x) = A e^x - B e^{-x}$ on $I$. -/
theorem stationary_typeI_ode_sol {S : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hS : ContinuousOn S I) (hS' : ContinuousOn (deriv S) I)
    (hdiff : ∀ x ∈ interior I, HasDerivAt S (deriv S x) x)
    (hode : ∀ x ∈ interior I, HasDerivAt (deriv S) (S x) x) :
    ∃ A B : ℝ, ∀ x ∈ I,
      S x = A * Real.exp x + B * Real.exp (-x) ∧
      deriv S x = A * Real.exp x - B * Real.exp (-x) := by
  by_cases hne : I.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let u : ℝ → ℝ := fun x ↦ Real.exp (-x) * (S x + deriv S x)
    let v : ℝ → ℝ := fun x ↦ Real.exp x * (S x - deriv S x)
    have hu : ∀ x ∈ I, u x = u x₀ := fun x hx ↦ constOn_of_hasDerivAt_zero_interior hI
      ((Real.continuous_exp.comp continuous_neg).continuousOn.mul (hS.add hS'))
      (fun z hz ↦ ((hasDerivAt_exp_neg z).mul ((hdiff z hz).add (hode z hz))).congr_deriv
        (by dsimp only [Pi.add_apply]; ring)) hx hx₀
    have hv : ∀ x ∈ I, v x = v x₀ := fun x hx ↦ constOn_of_hasDerivAt_zero_interior hI
      (Real.continuous_exp.continuousOn.mul (hS.sub hS'))
      (fun z hz ↦ ((Real.hasDerivAt_exp z).mul ((hdiff z hz).sub (hode z hz))).congr_deriv
        (by dsimp only [Pi.sub_apply]; ring)) hx hx₀
    refine ⟨u x₀ / 2, v x₀ / 2, fun x hx ↦ ?_⟩
    have hsum : S x + deriv S x = u x₀ * Real.exp x := by
      linear_combination congrArg (· * Real.exp x) (hu x hx) - (S x + deriv S x) * exp_mul_exp_neg x
    have hdif : S x - deriv S x = v x₀ * Real.exp (-x) := by
      linear_combination congrArg (· * Real.exp (-x)) (hv x hx) -
        (S x - deriv S x) * exp_mul_exp_neg x
    exact ⟨by linarith, by linarith⟩
  · rw [not_nonempty_iff_eq_empty] at hne; exact ⟨0, 0, fun _ hx ↦ (hne ▸ hx).elim⟩

/-- General Type II ODE solution on any convex set $I \subseteq \mathbb{R}$: if $S, S'$ are
continuous on $I$ and $S'' = S - 1$ on $\mathrm{int}(I)$, then $S(x) = 1 + C e^x + D e^{-x}$ and
$S'(x) = C e^x - D e^{-x}$ on $I$. -/
theorem stationary_typeII_ode_sol {S : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hS : ContinuousOn S I) (hS' : ContinuousOn (deriv S) I)
    (hdiff : ∀ x ∈ interior I, HasDerivAt S (deriv S x) x)
    (hode : ∀ x ∈ interior I, HasDerivAt (deriv S) (S x - 1) x) :
    ∃ C D : ℝ, ∀ x ∈ I,
      S x = 1 + C * Real.exp x + D * Real.exp (-x) ∧
      deriv S x = C * Real.exp x - D * Real.exp (-x) := by
  let T : ℝ → ℝ := fun x ↦ S x - 1
  have hdT : deriv T = deriv S := funext fun _ ↦ deriv_sub_const (1 : ℝ)
  obtain ⟨C, D, hCD⟩ := stationary_typeI_ode_sol (S := T) hI (hS.sub continuousOn_const) (hdT ▸ hS')
    (fun x hx ↦ by rw [hdT]; exact (hdiff x hx).sub_const 1)
    (fun x hx ↦ by rw [hdT]; exact hode x hx)
  exact ⟨C, D, fun x hx ↦ ⟨by linarith [(hCD x hx).1], by rw [← hdT]; exact (hCD x hx).2⟩⟩

/-- General Type III ODE solution on any convex set $I \subseteq \mathbb{R}$: if $S$ is continuous
on $I$ and $S' = 0$ on $\mathrm{int}(I)$, then $S$ is constant on $I$. -/
theorem stationary_typeIII_ode_sol {S : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hS : ContinuousOn S I) (hode : ∀ x ∈ interior I, HasDerivAt S 0 x) :
    ∃ E : ℝ, ∀ x ∈ I, S x = E := by
  by_cases hne : I.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨S x₀, fun x hx ↦ constOn_of_hasDerivAt_zero_interior hI hS hode hx hx₀⟩
  · rw [not_nonempty_iff_eq_empty] at hne; exact ⟨0, fun _ hx ↦ (hne ▸ hx).elim⟩

/-- Open-interval trichotomy for stationary entropy waves: on any open convex interval $I$ disjoint
from a finite jump set $J$, $\sigma \equiv 0$ (Type I), $\sigma \equiv 1$ (Type II), or
$\sigma \equiv S \equiv E \in (0, 1)$ with $S' \equiv 0$ (Type III). -/
theorem stationary_interval_trichotomy {σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (htw : IsEntropyTravelingWave 0 J σ S) (hJ : J.Finite) (hff : IsLeftFarField σ_inf σ S)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_sub : I ⊆ Jᶜ) :
    (∀ x ∈ I, σ x = 0) ∨ (∀ x ∈ I, σ x = 1) ∨
      ∃ E ∈ Ioo (0 : ℝ) 1, ∀ x ∈ I, σ x = E ∧ S x = E ∧ deriv S x = 0 := by
  have hσ_cont : ∀ x ∈ I, ContinuousAt σ x := fun x hx ↦ (htw.2.2.1 x (hI_sub hx)).1.continuousAt
  have hS_diff : Differentiable ℝ S := (htw.2.1 : ContDiff ℝ 1 S).differentiable one_ne_zero
  have hpre_open : ∀ s : Set ℝ, IsOpen s → IsOpen (I ∩ σ ⁻¹' s) := fun s hs ↦
    isOpen_iff_mem_nhds.mpr fun y ⟨hyI, hys⟩ ↦
      Filter.inter_mem (hI_open.mem_nhds hyI) ((hσ_cont y hyI).preimage_mem_nhds (hs.mem_nhds hys))
  by_cases hex : ∃ x₀ ∈ I, σ x₀ ∈ Ioo (0 : ℝ) 1
  · right; right; obtain ⟨x₀, hx₀, hE⟩ := hex
    let E := σ x₀; let V : Set ℝ := {x ∈ I | σ x = E}; let W : Set ℝ := I ∩ σ ⁻¹' {y | y ≠ E}
    have hV_open : IsOpen V := isOpen_iff_mem_nhds.mpr fun y ⟨hyI, hyE⟩ ↦ by
      have hy_Ioo : σ y ∈ Ioo (0 : ℝ) 1 := by rwa [hyE]
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
        ((hpre_open _ isOpen_Ioo).mem_nhds ⟨hyI, hy_Ioo⟩)
      have hsub : Ioo (y - δ) (y + δ) ⊆ I ∩ σ ⁻¹' Ioo (0 : ℝ) 1 := fun z hz ↦
        hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
      have hS'_zero : ∀ z ∈ Ioo (y - δ) (y + δ), deriv S z = 0 := fun z hz ↦
        (mul_eq_zero.mp (stationary_flux_eq_zero htw hJ hff z)).resolve_left
          (logisticFlux_pos (hsub hz).2.1 (hsub hz).2.2).ne'
      have hS_const : ∀ z ∈ Ioo (y - δ) (y + δ), S z = S y := fun z hz ↦
        constOn_of_hasDerivAt_zero_interior (convex_Ioo _ _) hS_diff.continuous.continuousOn
          (fun w hw ↦ by
            rw [interior_Ioo] at hw; simpa [hS'_zero w hw] using (hS_diff w).hasDerivAt)
          hz ⟨by linarith, by linarith⟩
      have hσ_eq : ∀ z ∈ Ioo (y - δ) (y + δ), σ z = S y := fun z hz ↦ by
        have h0 : HasDerivAt (deriv S) 0 z := (hasDerivAt_const z 0).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz) hS'_zero)
        linarith [(htw.2.2.1 z (hI_sub (hsub hz).1)).2.2.unique h0, hS_const z hz]
      have hSy : S y = E := by linarith [hσ_eq y ⟨by linarith, by linarith⟩, hyE]
      exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) fun z hz ↦
        ⟨(hsub hz).1, by rw [hσ_eq z hz, hSy]⟩
    have hI_V : I ⊆ V := (isPreconnected_iff_subset_of_disjoint.mp hI_conv.isPreconnected V W
      hV_open (hpre_open _ isOpen_ne) (fun z hz ↦ by by_cases h : σ z = E <;> simp [V, W, hz, h])
      (by ext z; simp only [V, W, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_empty_iff_false,
            iff_false]; rintro ⟨_, ⟨_, h1⟩, ⟨_, h2⟩⟩; exact h2 h1)).resolve_right
      fun h ↦ (h hx₀).2 rfl
    have hS'_all : ∀ z ∈ I, deriv S z = 0 := fun z hz ↦
      (mul_eq_zero.mp (stationary_flux_eq_zero htw hJ hff z)).resolve_left
        (by rw [(hI_V hz).2]; exact (logisticFlux_pos hE.1 hE.2).ne')
    refine ⟨E, hE, fun x hx ↦ ?_⟩
    have h0 : HasDerivAt (deriv S) 0 x := (hasDerivAt_const x 0).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI_open.mem_nhds hx) hS'_all)
    exact ⟨(hI_V hx).2, by linarith [(htw.2.2.1 x (hI_sub hx)).2.2.unique h0, (hI_V hx).2],
      hS'_all x hx⟩
  · push Not at hex
    have hbin : ∀ x ∈ I, σ x = 0 ∨ σ x = 1 := fun x hx ↦ by
      rcases eq_or_lt_of_le (htw.1 x).1 with h0 | h0
      · exact Or.inl h0.symm
      · rcases eq_or_lt_of_le (htw.1 x).2 with h1 | h1
        · exact Or.inr h1
        · exact False.elim (hex x hx ⟨h0, h1⟩)
    rcases isPreconnected_iff_subset_of_disjoint.mp hI_conv.isPreconnected
      (I ∩ σ ⁻¹' Iio (1 / 2)) (I ∩ σ ⁻¹' Ioi (1 / 2))
      (hpre_open _ isOpen_Iio) (hpre_open _ isOpen_Ioi)
      (fun z hz ↦ by
        rcases hbin z hz with h0 | h1
        · exact Or.inl ⟨hz, by rw [mem_preimage, mem_Iio, h0]; norm_num⟩
        · exact Or.inr ⟨hz, by rw [mem_preimage, mem_Ioi, h1]; norm_num⟩)
      (by ext z; simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioi, mem_empty_iff_false,
            iff_false]; rintro ⟨_, ⟨_, h1⟩, ⟨_, h2⟩⟩; linarith) with hsub | hsub
    · left; exact fun x hx ↦ (hbin x hx).resolve_right fun h1 ↦ by
        have hlt : σ x < 1 / 2 := (hsub hx).2; linarith
    · right; left; exact fun x hx ↦ (hbin x hx).resolve_left fun h0 ↦ by
        have hgt : 1 / 2 < σ x := (hsub hx).2; linarith

/-! ### Left far-field constraints and jump classification -/

/-- A Type I potential $S(x) = A e^x + B e^{-x}$ on $(-\infty, x_0]$ tending to $\sigma_\infty$ as
$x \to -\infty$ forces $B = 0$ and $\sigma_\infty = 0$. -/
theorem stationary_left_typeI_farField {S : ℝ → ℝ} {x₀ A B σ_inf : ℝ}
    (hS : ∀ x ≤ x₀, S x = A * Real.exp x + B * Real.exp (-x))
    (hlim : Tendsto S atBot (𝓝 σ_inf)) : B = 0 ∧ σ_inf = 0 := by
  have hA0 : Tendsto (fun x : ℝ ↦ A * Real.exp x) atBot (𝓝 0) := by
    simpa [mul_zero] using Real.tendsto_exp_atBot.const_mul A
  have hB1 : Tendsto (fun x : ℝ ↦ Real.exp x * (S x - A * Real.exp x)) atBot (𝓝 0) := by
    simpa [zero_mul] using Real.tendsto_exp_atBot.mul (hlim.sub hA0)
  have hB2 : Tendsto (fun x : ℝ ↦ Real.exp x * (S x - A * Real.exp x)) atBot (𝓝 B) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem (eventually_le_atBot x₀) fun x hx ↦ by
      dsimp only; rw [hS x hx]; linear_combination -B * exp_mul_exp_neg x)
  have hB : B = 0 := tendsto_nhds_unique hB2 hB1
  subst hB
  exact ⟨rfl, tendsto_nhds_unique hlim (hA0.congr' (Filter.eventually_of_mem
    (eventually_le_atBot x₀) fun x hx ↦ by rw [hS x hx]; ring))⟩

/-- A Type II potential $S(x) = 1 + C e^x + D e^{-x}$ on $(-\infty, x_0]$ tending to $\sigma_\infty$
as $x \to -\infty$ forces $D = 0$ and $\sigma_\infty = 1$. -/
theorem stationary_left_typeII_farField {S : ℝ → ℝ} {x₀ C D σ_inf : ℝ}
    (hS : ∀ x ≤ x₀, S x = 1 + C * Real.exp x + D * Real.exp (-x))
    (hlim : Tendsto S atBot (𝓝 σ_inf)) : D = 0 ∧ σ_inf = 1 := by
  have h1 := stationary_left_typeI_farField (S := fun x ↦ S x - 1) (A := C) (B := D)
    (σ_inf := σ_inf - 1) (fun x hx ↦ by rw [hS x hx]; ring) (hlim.sub tendsto_const_nhds)
  exact ⟨h1.1, by linarith [h1.2]⟩

private lemma typeI_deriv_strict_mono {A₀ B₀ x₀ x₁ : ℝ}
    (hA : 0 < A₀) (hB : 0 < B₀) (hx : x₀ < x₁) :
    A₀ * Real.exp x₀ - B₀ * Real.exp (-x₀) < A₀ * Real.exp x₁ - B₀ * Real.exp (-x₁) := by
  linarith [mul_lt_mul_of_pos_left (Real.exp_strictMono hx) hA,
    mul_lt_mul_of_pos_left (Real.exp_strictMono (neg_lt_neg hx)) hB]

private lemma typeII_deriv_strict_antitone {C₀ D₀ x₀ x₁ : ℝ}
    (hC : C₀ < 0) (hD : D₀ < 0) (hx : x₀ < x₁) :
    C₀ * Real.exp x₁ - D₀ * Real.exp (-x₁) < C₀ * Real.exp x₀ - D₀ * Real.exp (-x₀) := by
  linarith [mul_lt_mul_of_neg_left (Real.exp_strictMono hx) hC,
    mul_lt_mul_of_pos_left (Real.exp_strictMono (neg_lt_neg hx)) (neg_pos.mpr hD)]

/-- A left vacuum Type I branch $(0, A_0 e^x)$ cannot jump to a Type III branch $(E, E)$ at $x_0$:
continuity of $S$ and $S'$ forces $A_0 = 0$ and $E = 0$. -/
theorem vacuum_typeI_no_jump_to_typeIII {x₀ A₀ E : ℝ}
    (hS : E - A₀ * Real.exp x₀ = 0) (hS' : 0 - A₀ * Real.exp x₀ = 0) : A₀ = 0 ∧ E = 0 :=
  ⟨(mul_eq_zero.mp (by linarith)).resolve_right (Real.exp_pos x₀).ne', by linarith⟩

/-- Vacuum stationary jump from Type I $(0, A_0 e^x)$ to Type II $(1, 1 + C_0 e^x + D_0 e^{-x})$
at $x_0$: admissibility under the distributional entropy inequality forces $D_0 e^{-x_0} = -1/2$,
$C_0 e^{x_0} = A_0 e^{x_0} - 1/2$, $A_0 \ge 0$, $D_0 < 0$, and $C_0 \ge 0 \iff A_0 e^{x_0} \ge 1/2$.
-/
theorem vacuum_typeI_to_typeII_jump {x₀ A₀ C₀ D₀ : ℝ}
    (hadm : HasAdmissibleJump 0 0 1 (A₀ * Real.exp x₀)
      (1 + C₀ * Real.exp x₀ + D₀ * Real.exp (-x₀))
      (A₀ * Real.exp x₀) (C₀ * Real.exp x₀ - D₀ * Real.exp (-x₀))) :
    D₀ * Real.exp (-x₀) = -(1 / 2) ∧ C₀ * Real.exp x₀ = A₀ * Real.exp x₀ - 1 / 2 ∧
      0 ≤ A₀ ∧ D₀ < 0 ∧ (0 ≤ C₀ ↔ 1 / 2 ≤ A₀ * Real.exp x₀) := by
  obtain ⟨hS, hS', _, hup, _⟩ := hadm
  have hSx_ge : 0 ≤ C₀ * Real.exp x₀ - D₀ * Real.exp (-x₀) := hup zero_lt_one
  have hA : 0 ≤ A₀ := nonneg_of_mul_nonneg_left (by linarith) (Real.exp_pos x₀)
  have hD : D₀ < 0 := neg_of_mul_neg_left (by linarith) (Real.exp_pos (-x₀)).le
  have hCeq : C₀ * Real.exp x₀ = A₀ * Real.exp x₀ - 1 / 2 := by linarith
  refine ⟨by linarith, hCeq, hA, hD, ⟨fun hC ↦ ?_, fun hge ↦ ?_⟩⟩
  · have hmul : 0 ≤ C₀ * Real.exp x₀ := mul_nonneg hC (Real.exp_pos x₀).le
    linarith
  · exact nonneg_of_mul_nonneg_left (by linarith) (Real.exp_pos x₀)

/-- On a Type II branch with $C_0 \ge 0$ and $D_0 < 0$ (the sharp vacuum regime
$A_0 e^{x_0} \ge 1/2$), $S'(x_1) = C_0 e^{x_1} - D_0 e^{-x_1} > 0$ at every $x_1 \in \mathbb{R}$,
so no second admissible jump can occur at any $x_1$ (neither to Type III nor to any
$\sigma^+ < 1$). -/
theorem vacuum_typeII_no_second_jump {x₁ C₀ D₀ : ℝ} (hC : 0 ≤ C₀) (hD : D₀ < 0) :
    0 < C₀ * Real.exp x₁ - D₀ * Real.exp (-x₁) ∧
      (∀ E : ℝ, ¬ HasAdmissibleJump 0 1 E (1 + C₀ * Real.exp x₁ + D₀ * Real.exp (-x₁)) E
        (C₀ * Real.exp x₁ - D₀ * Real.exp (-x₁)) 0) ∧
      (∀ σPlus SPlus SxPlus : ℝ, σPlus < 1 →
        ¬ HasAdmissibleJump 0 1 σPlus (1 + C₀ * Real.exp x₁ + D₀ * Real.exp (-x₁)) SPlus
          (C₀ * Real.exp x₁ - D₀ * Real.exp (-x₁)) SxPlus) := by
  have hpos : 0 < C₀ * Real.exp x₁ - D₀ * Real.exp (-x₁) := by
    have h1 : 0 ≤ C₀ * Real.exp x₁ := mul_nonneg hC (Real.exp_pos x₁).le
    have h2 : 0 < -D₀ * Real.exp (-x₁) := mul_pos (neg_pos.mpr hD) (Real.exp_pos (-x₁))
    linarith
  exact ⟨hpos, fun _ hadm ↦ by linarith [hadm.2.1],
    fun _ _ _ hσ hadm ↦ by linarith [hadm.2.1, hadm.2.2.2.2 hσ]⟩

/-- Vacuum stationary jump from Type III $(0, 0)$ to Type II $(1, 1 + C_0 e^x + D_0 e^{-x})$ at
$x_0$: continuity forces $C_0 e^{x_0} = D_0 e^{-x_0} = -1/2$, $C_0, D_0 < 0$ (the $A_0 = 0$
specialization), strictly negative slope $S'(x_1) < 0$ for all $x_1 > x_0$ (excluding any jump
back to Type III), while any Type II to Type I continuity match at $x_1 > x_0$ satisfies
$A_1 e^{x_1} = 1/2 + C_0 e^{x_1}$, $B_1 e^{-x_1} = 1/2 + D_0 e^{-x_1}$ and is entropy-admissible
under the distributional entropy inequality. -/
theorem vacuum_typeIII_to_typeII_jump {x₀ C₀ D₀ : ℝ}
    (hS : 1 + C₀ * Real.exp x₀ + D₀ * Real.exp (-x₀) = 0)
    (hS' : C₀ * Real.exp x₀ - D₀ * Real.exp (-x₀) = 0) :
    C₀ * Real.exp x₀ = -(1 / 2) ∧ D₀ * Real.exp (-x₀) = -(1 / 2) ∧ C₀ < 0 ∧ D₀ < 0 ∧
      HasAdmissibleJump 0 0 1 0 (1 + C₀ * Real.exp x₀ + D₀ * Real.exp (-x₀))
        0 (C₀ * Real.exp x₀ - D₀ * Real.exp (-x₀)) ∧
      (∀ x > x₀, vacuumStationaryS x₀ 0 x = 1 + C₀ * Real.exp x + D₀ * Real.exp (-x)) ∧
      (∀ x₁ > x₀, C₀ * Real.exp x₁ - D₀ * Real.exp (-x₁) < 0) ∧
      (∀ x₁ > x₀, ∀ E : ℝ, ¬ HasAdmissibleJump 0 1 E (1 + C₀ * Real.exp x₁ + D₀ * Real.exp (-x₁))
        E (C₀ * Real.exp x₁ - D₀ * Real.exp (-x₁)) 0) ∧
      (∀ x₁ A₁ B₁ : ℝ, x₀ < x₁ →
        1 + C₀ * Real.exp x₁ + D₀ * Real.exp (-x₁) = A₁ * Real.exp x₁ + B₁ * Real.exp (-x₁) →
        C₀ * Real.exp x₁ - D₀ * Real.exp (-x₁) = A₁ * Real.exp x₁ - B₁ * Real.exp (-x₁) →
        A₁ * Real.exp x₁ = 1 / 2 + C₀ * Real.exp x₁ ∧
          B₁ * Real.exp (-x₁) = 1 / 2 + D₀ * Real.exp (-x₁) ∧
          HasAdmissibleJump 0 1 0 (1 + C₀ * Real.exp x₁ + D₀ * Real.exp (-x₁))
            (A₁ * Real.exp x₁ + B₁ * Real.exp (-x₁)) (C₀ * Real.exp x₁ - D₀ * Real.exp (-x₁))
            (A₁ * Real.exp x₁ - B₁ * Real.exp (-x₁))) := by
  have hC : C₀ < 0 := neg_of_mul_neg_left (by linarith) (Real.exp_pos x₀).le
  have hD : D₀ < 0 := neg_of_mul_neg_left (by linarith) (Real.exp_pos (-x₀)).le
  have hlt : ∀ x₁ > x₀, C₀ * Real.exp x₁ - D₀ * Real.exp (-x₁) < 0 :=
    fun _ hx₁ ↦ by linarith [typeII_deriv_strict_antitone hC hD hx₁]
  exact ⟨by linarith, by linarith, hC, hD,
    ⟨by linarith, by linarith, fun _ ↦ by rw [hS']; ring, fun _ ↦ by linarith, fun h ↦ by linarith⟩,
    fun _ hx ↦ vacuumStationaryS_eq_coeff hx (by linarith) (by linarith), hlt,
    fun x₁ hx₁ _ hadm ↦ by linarith [hlt x₁ hx₁, hadm.2.1],
    fun x₁ _ _ hx₁ hS1 hS'1 ↦ ⟨by linarith, by linarith,
      ⟨by linarith, by linarith, fun _ ↦ by ring, fun h ↦ by linarith,
        fun _ ↦ by linarith [hlt x₁ hx₁]⟩⟩⟩

/-- Non-vacuum stationary jump from Type III $(\sigma_\infty, \sigma_\infty)$
($\sigma_\infty \in (0, 1)$) to Type I $(0, A_0 e^x + B_0 e^{-x})$ at $x_0$: forces
$A_0 e^{x_0} = B_0 e^{-x_0} = \sigma_\infty / 2$, $A_0, B_0 > 0$, strictly positive slope for
$x_1 > x_0$, impossibility of any further jump back to Type III, while any Type I to Type II
continuity match at $x_1 > x_0$ satisfies $C_1 e^{x_1} = A_0 e^{x_1} - 1/2$,
$D_1 e^{-x_1} = B_0 e^{-x_1} - 1/2$ and is entropy-admissible under the distributional entropy
inequality `(2.4)`. -/
theorem nonVacuum_typeIII_to_typeI_jump {σ_inf x₀ A₀ B₀ : ℝ} (hσ : σ_inf ∈ Ioo (0 : ℝ) 1)
    (hS : A₀ * Real.exp x₀ + B₀ * Real.exp (-x₀) = σ_inf)
    (hS' : A₀ * Real.exp x₀ - B₀ * Real.exp (-x₀) = 0) :
    A₀ * Real.exp x₀ = σ_inf / 2 ∧ B₀ * Real.exp (-x₀) = σ_inf / 2 ∧ 0 < A₀ ∧ 0 < B₀ ∧
      HasAdmissibleJump 0 σ_inf 0 σ_inf (A₀ * Real.exp x₀ + B₀ * Real.exp (-x₀))
        0 (A₀ * Real.exp x₀ - B₀ * Real.exp (-x₀)) ∧
      (∀ x₁ > x₀, 0 < A₀ * Real.exp x₁ - B₀ * Real.exp (-x₁)) ∧
      (∀ x₁ > x₀, ∀ E : ℝ, ¬ HasAdmissibleJump 0 0 E (A₀ * Real.exp x₁ + B₀ * Real.exp (-x₁))
        E (A₀ * Real.exp x₁ - B₀ * Real.exp (-x₁)) 0) ∧
      (∀ x₁ C₁ D₁ : ℝ, x₀ < x₁ →
        A₀ * Real.exp x₁ + B₀ * Real.exp (-x₁) = 1 + C₁ * Real.exp x₁ + D₁ * Real.exp (-x₁) →
        A₀ * Real.exp x₁ - B₀ * Real.exp (-x₁) = C₁ * Real.exp x₁ - D₁ * Real.exp (-x₁) →
        C₁ * Real.exp x₁ = A₀ * Real.exp x₁ - 1 / 2 ∧
          D₁ * Real.exp (-x₁) = B₀ * Real.exp (-x₁) - 1 / 2 ∧
          HasAdmissibleJump 0 0 1 (A₀ * Real.exp x₁ + B₀ * Real.exp (-x₁))
            (1 + C₁ * Real.exp x₁ + D₁ * Real.exp (-x₁)) (A₀ * Real.exp x₁ - B₀ * Real.exp (-x₁))
            (C₁ * Real.exp x₁ - D₁ * Real.exp (-x₁))) := by
  have hA : 0 < A₀ := pos_of_mul_pos_left (by linarith [hσ.1]) (Real.exp_pos x₀).le
  have hB : 0 < B₀ := pos_of_mul_pos_left (by linarith [hσ.1]) (Real.exp_pos (-x₀)).le
  have hgt : ∀ x₁ > x₀, 0 < A₀ * Real.exp x₁ - B₀ * Real.exp (-x₁) :=
    fun _ hx₁ ↦ by linarith [typeI_deriv_strict_mono hA hB hx₁]
  exact ⟨by linarith, by linarith, hA, hB,
    ⟨by linarith, by linarith, fun _ ↦ by rw [hS']; ring,
      fun h ↦ by linarith [hσ.1], fun _ ↦ by linarith⟩,
    hgt, fun x₁ hx₁ _ hadm ↦ by linarith [hgt x₁ hx₁, hadm.2.1],
    fun x₁ _ _ hx₁ hS1 hS'1 ↦ ⟨by linarith, by linarith,
      ⟨by linarith, by linarith, fun _ ↦ by ring, fun _ ↦ by linarith [hgt x₁ hx₁],
        fun h ↦ by linarith⟩⟩⟩

/-- Non-vacuum stationary jump from Type III $(\sigma_\infty, \sigma_\infty)$
($\sigma_\infty \in (0, 1)$) to Type II $(1, 1 + C_0 e^x + D_0 e^{-x})$ at $x_0$: forces
$C_0 e^{x_0} = D_0 e^{-x_0} = (\sigma_\infty - 1) / 2$, $C_0, D_0 < 0$, strictly negative slope for
$x_1 > x_0$, impossibility of any further jump back to Type III, while any Type II to Type I
continuity match at $x_1 > x_0$ satisfies $A_1 e^{x_1} = 1/2 + C_0 e^{x_1}$,
$B_1 e^{-x_1} = 1/2 + D_0 e^{-x_1}$ and is entropy-admissible under the distributional entropy
inequality `(2.4)`. -/
theorem nonVacuum_typeIII_to_typeII_jump {σ_inf x₀ C₀ D₀ : ℝ} (hσ : σ_inf ∈ Ioo (0 : ℝ) 1)
    (hS : 1 + C₀ * Real.exp x₀ + D₀ * Real.exp (-x₀) = σ_inf)
    (hS' : C₀ * Real.exp x₀ - D₀ * Real.exp (-x₀) = 0) :
    C₀ * Real.exp x₀ = (σ_inf - 1) / 2 ∧ D₀ * Real.exp (-x₀) = (σ_inf - 1) / 2 ∧
      C₀ < 0 ∧ D₀ < 0 ∧
      HasAdmissibleJump 0 σ_inf 1 σ_inf (1 + C₀ * Real.exp x₀ + D₀ * Real.exp (-x₀))
        0 (C₀ * Real.exp x₀ - D₀ * Real.exp (-x₀)) ∧
      (∀ x₁ > x₀, C₀ * Real.exp x₁ - D₀ * Real.exp (-x₁) < 0) ∧
      (∀ x₁ > x₀, ∀ E : ℝ, ¬ HasAdmissibleJump 0 1 E (1 + C₀ * Real.exp x₁ + D₀ * Real.exp (-x₁))
        E (C₀ * Real.exp x₁ - D₀ * Real.exp (-x₁)) 0) ∧
      (∀ x₁ A₁ B₁ : ℝ, x₀ < x₁ →
        1 + C₀ * Real.exp x₁ + D₀ * Real.exp (-x₁) = A₁ * Real.exp x₁ + B₁ * Real.exp (-x₁) →
        C₀ * Real.exp x₁ - D₀ * Real.exp (-x₁) = A₁ * Real.exp x₁ - B₁ * Real.exp (-x₁) →
        A₁ * Real.exp x₁ = 1 / 2 + C₀ * Real.exp x₁ ∧
          B₁ * Real.exp (-x₁) = 1 / 2 + D₀ * Real.exp (-x₁) ∧
          HasAdmissibleJump 0 1 0 (1 + C₀ * Real.exp x₁ + D₀ * Real.exp (-x₁))
            (A₁ * Real.exp x₁ + B₁ * Real.exp (-x₁)) (C₀ * Real.exp x₁ - D₀ * Real.exp (-x₁))
            (A₁ * Real.exp x₁ - B₁ * Real.exp (-x₁))) := by
  have hC : C₀ < 0 := neg_of_mul_neg_left (by linarith [hσ.2]) (Real.exp_pos x₀).le
  have hD : D₀ < 0 := neg_of_mul_neg_left (by linarith [hσ.2]) (Real.exp_pos (-x₀)).le
  have hlt : ∀ x₁ > x₀, C₀ * Real.exp x₁ - D₀ * Real.exp (-x₁) < 0 :=
    fun _ hx₁ ↦ by linarith [typeII_deriv_strict_antitone hC hD hx₁]
  exact ⟨by linarith, by linarith, hC, hD,
    ⟨by linarith, by linarith, fun _ ↦ by rw [hS']; ring,
      fun _ ↦ by linarith, fun h ↦ by linarith [hσ.2]⟩,
    hlt, fun x₁ hx₁ _ hadm ↦ by linarith [hlt x₁ hx₁, hadm.2.1],
    fun x₁ _ _ hx₁ hS1 hS'1 ↦ ⟨by linarith, by linarith,
      ⟨by linarith, by linarith, fun _ ↦ by ring, fun h ↦ by linarith,
        fun _ ↦ by linarith [hlt x₁ hx₁]⟩⟩⟩

/-- A Type III branch $(\sigma_\infty, \sigma_\infty)$ cannot jump to another Type III branch
$(E, E)$ with $E \ne \sigma_\infty$ because $[[S]] = E - \sigma_\infty \ne 0$. -/
theorem nonVacuum_typeIII_no_jump_to_typeIII {σ_inf E : ℝ} (hne : E ≠ σ_inf) :
    ¬ HasAdmissibleJump 0 σ_inf E σ_inf E 0 0 := fun hadm ↦ hne (sub_eq_zero.mp hadm.1)

/-! ### Assembly of stationary solution existence results -/

/-- Vacuum far-field stationary solutions: for every $x_0 \in \mathbb{R}$ and $A_0 \ge 0$, there
exist $C_0, D_0 \in \mathbb{R}$ with $D_0 < 0$, $D_0 e^{-x_0} = -1/2$, and
$C_0 e^{x_0} = A_0 e^{x_0} - 1/2$ such that `(vacuumStationarySigma x₀, vacuumStationaryS x₀ A₀)`
is an entropy stationary wave with vacuum left far field matching the piecewise exponential
formula. -/
theorem thm_stationary_solutions_vacuum (x₀ : ℝ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) :
    ∃ C₀ D₀ : ℝ,
      IsEntropyTravelingWave 0 {x₀} (vacuumStationarySigma x₀) (vacuumStationaryS x₀ A₀) ∧
      IsLeftFarField 0 (vacuumStationarySigma x₀) (vacuumStationaryS x₀ A₀) ∧
      IsOneSidedTravelingSemiWave 0 0 {x₀} (vacuumStationarySigma x₀) (vacuumStationaryS x₀ A₀) ∧
      D₀ * Real.exp (-x₀) = -(1 / 2) ∧ C₀ * Real.exp x₀ = A₀ * Real.exp x₀ - 1 / 2 ∧
      D₀ < 0 ∧
      (∀ x ≤ x₀, vacuumStationarySigma x₀ x = 0 ∧ vacuumStationaryS x₀ A₀ x = A₀ * Real.exp x) ∧
      (∀ x > x₀, vacuumStationarySigma x₀ x = 1 ∧
        vacuumStationaryS x₀ A₀ x = 1 + C₀ * Real.exp x + D₀ * Real.exp (-x)) := by
  have hD : (-(1 / 2) * Real.exp x₀) * Real.exp (-x₀) = -(1 / 2) := by
    linear_combination -(1 / 2) * exp_mul_exp_neg x₀
  have hC : (A₀ - (1 / 2) * Real.exp (-x₀)) * Real.exp x₀ = A₀ * Real.exp x₀ - 1 / 2 := by
    linear_combination -(1 / 2) * exp_neg_mul_exp x₀
  exact ⟨_, _, vacuumStationary_isEntropyTravelingWave x₀ hA₀,
    vacuumStationary_isLeftFarField x₀ A₀, vacuumStationary_isOneSidedTravelingSemiWave x₀ hA₀,
    hD, hC, by linarith [Real.exp_pos x₀],
    fun _ hx ↦ ⟨vacuumStationarySigma_of_le hx, vacuumStationaryS_of_le hx⟩,
    fun _ hx ↦ ⟨vacuumStationarySigma_of_gt hx, vacuumStationaryS_eq_coeff hx hC hD⟩⟩

/-- Non-vacuum far-field stationary solutions: for every $\sigma_\infty \in (0, 1)$ and
$x_0 \in \mathbb{R}$, both the Type I ($A_0 e^{x_0} = B_0 e^{-x_0} = \sigma_\infty / 2$,
$A_0, B_0 > 0$) and Type II ($C_0 e^{x_0} = D_0 e^{-x_0} = (\sigma_\infty - 1) / 2$,
$C_0, D_0 < 0$) families yield entropy stationary waves with left far field $\sigma_\infty$. -/
theorem thm_stationary_solutions_nonvacuum {σ_inf : ℝ} (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) (x₀ : ℝ) :
    (∃ A₀ B₀ : ℝ,
      IsEntropyTravelingWave 0 {x₀} (nonVacuumStationaryTypeISigma σ_inf x₀)
        (nonVacuumStationaryTypeIS σ_inf x₀) ∧
      IsLeftFarField σ_inf (nonVacuumStationaryTypeISigma σ_inf x₀)
        (nonVacuumStationaryTypeIS σ_inf x₀) ∧
      IsOneSidedTravelingSemiWave 0 σ_inf {x₀} (nonVacuumStationaryTypeISigma σ_inf x₀)
        (nonVacuumStationaryTypeIS σ_inf x₀) ∧
      A₀ * Real.exp x₀ = σ_inf / 2 ∧ B₀ * Real.exp (-x₀) = σ_inf / 2 ∧ 0 < A₀ ∧ 0 < B₀ ∧
      (∀ x ≤ x₀, nonVacuumStationaryTypeISigma σ_inf x₀ x = σ_inf ∧
        nonVacuumStationaryTypeIS σ_inf x₀ x = σ_inf) ∧
      (∀ x > x₀, nonVacuumStationaryTypeISigma σ_inf x₀ x = 0 ∧
        nonVacuumStationaryTypeIS σ_inf x₀ x = A₀ * Real.exp x + B₀ * Real.exp (-x))) ∧
    (∃ C₀ D₀ : ℝ,
      IsEntropyTravelingWave 0 {x₀} (nonVacuumStationaryTypeIISigma σ_inf x₀)
        (nonVacuumStationaryTypeIIS σ_inf x₀) ∧
      IsLeftFarField σ_inf (nonVacuumStationaryTypeIISigma σ_inf x₀)
        (nonVacuumStationaryTypeIIS σ_inf x₀) ∧
      IsOneSidedTravelingSemiWave 0 σ_inf {x₀} (nonVacuumStationaryTypeIISigma σ_inf x₀)
        (nonVacuumStationaryTypeIIS σ_inf x₀) ∧
      C₀ * Real.exp x₀ = (σ_inf - 1) / 2 ∧ D₀ * Real.exp (-x₀) = (σ_inf - 1) / 2 ∧
      C₀ < 0 ∧ D₀ < 0 ∧
      (∀ x ≤ x₀, nonVacuumStationaryTypeIISigma σ_inf x₀ x = σ_inf ∧
        nonVacuumStationaryTypeIIS σ_inf x₀ x = σ_inf) ∧
      (∀ x > x₀, nonVacuumStationaryTypeIISigma σ_inf x₀ x = 1 ∧
        nonVacuumStationaryTypeIIS σ_inf x₀ x = 1 + C₀ * Real.exp x + D₀ * Real.exp (-x))) := by
  have hA : ((σ_inf / 2) * Real.exp (-x₀)) * Real.exp x₀ = σ_inf / 2 := by
    linear_combination (σ_inf / 2) * exp_neg_mul_exp x₀
  have hB : ((σ_inf / 2) * Real.exp x₀) * Real.exp (-x₀) = σ_inf / 2 := by
    linear_combination (σ_inf / 2) * exp_mul_exp_neg x₀
  have hC : (((σ_inf - 1) / 2) * Real.exp (-x₀)) * Real.exp x₀ = (σ_inf - 1) / 2 := by
    linear_combination ((σ_inf - 1) / 2) * exp_neg_mul_exp x₀
  have hD : (((σ_inf - 1) / 2) * Real.exp x₀) * Real.exp (-x₀) = (σ_inf - 1) / 2 := by
    linear_combination ((σ_inf - 1) / 2) * exp_mul_exp_neg x₀
  exact ⟨⟨_, _, nonVacuumStationaryTypeI_isEntropyTravelingWave hσ x₀,
      nonVacuumStationaryTypeI_isLeftFarField σ_inf x₀,
      nonVacuumStationaryTypeI_isOneSidedTravelingSemiWave hσ x₀, hA, hB,
      mul_pos (by linarith [hσ.1]) (Real.exp_pos (-x₀)),
      mul_pos (by linarith [hσ.1]) (Real.exp_pos x₀),
      fun _ hx ↦ ⟨nonVacuumStationaryTypeISigma_of_le hx, nonVacuumStationaryTypeIS_of_le hx⟩,
      fun _ hx ↦ ⟨nonVacuumStationaryTypeISigma_of_gt hx,
        nonVacuumStationaryTypeIS_eq_coeff hx hA hB⟩⟩,
    ⟨_, _, nonVacuumStationaryTypeII_isEntropyTravelingWave hσ x₀,
      nonVacuumStationaryTypeII_isLeftFarField σ_inf x₀,
      nonVacuumStationaryTypeII_isOneSidedTravelingSemiWave hσ x₀, hC, hD,
      mul_neg_of_neg_of_pos (by linarith [hσ.2]) (Real.exp_pos (-x₀)),
      mul_neg_of_neg_of_pos (by linarith [hσ.2]) (Real.exp_pos x₀),
      fun _ hx ↦ ⟨nonVacuumStationaryTypeIISigma_of_le hx, nonVacuumStationaryTypeIIS_of_le hx⟩,
      fun _ hx ↦ ⟨nonVacuumStationaryTypeIISigma_of_gt hx,
        nonVacuumStationaryTypeIIS_eq_coeff hx hC hD⟩⟩⟩

/-- Combined stationary solutions theorem for vacuum ($\sigma_\infty = 0$) and non-vacuum
($\sigma_\infty \in (0, 1)$) left far fields. -/
theorem thm_stationary_solutions :
    (∀ x₀ A₀ : ℝ, 0 ≤ A₀ → ∃ C₀ D₀ : ℝ,
      IsEntropyTravelingWave 0 {x₀} (vacuumStationarySigma x₀) (vacuumStationaryS x₀ A₀) ∧
      IsLeftFarField 0 (vacuumStationarySigma x₀) (vacuumStationaryS x₀ A₀) ∧
      D₀ * Real.exp (-x₀) = -(1 / 2) ∧ C₀ * Real.exp x₀ = A₀ * Real.exp x₀ - 1 / 2 ∧
      (∀ x ≤ x₀, vacuumStationarySigma x₀ x = 0 ∧ vacuumStationaryS x₀ A₀ x = A₀ * Real.exp x) ∧
      (∀ x > x₀, vacuumStationarySigma x₀ x = 1 ∧
        vacuumStationaryS x₀ A₀ x = 1 + C₀ * Real.exp x + D₀ * Real.exp (-x))) ∧
    (∀ σ_inf ∈ Ioo (0 : ℝ) 1, ∀ x₀ : ℝ,
      (∃ A₀ B₀ : ℝ,
        IsEntropyTravelingWave 0 {x₀} (nonVacuumStationaryTypeISigma σ_inf x₀)
          (nonVacuumStationaryTypeIS σ_inf x₀) ∧
        IsLeftFarField σ_inf (nonVacuumStationaryTypeISigma σ_inf x₀)
          (nonVacuumStationaryTypeIS σ_inf x₀) ∧
        A₀ * Real.exp x₀ = σ_inf / 2 ∧ B₀ * Real.exp (-x₀) = σ_inf / 2 ∧ 0 < A₀ ∧ 0 < B₀ ∧
        (∀ x ≤ x₀, nonVacuumStationaryTypeISigma σ_inf x₀ x = σ_inf ∧
          nonVacuumStationaryTypeIS σ_inf x₀ x = σ_inf) ∧
        (∀ x > x₀, nonVacuumStationaryTypeISigma σ_inf x₀ x = 0 ∧
          nonVacuumStationaryTypeIS σ_inf x₀ x = A₀ * Real.exp x + B₀ * Real.exp (-x))) ∧
      (∃ C₀ D₀ : ℝ,
        IsEntropyTravelingWave 0 {x₀} (nonVacuumStationaryTypeIISigma σ_inf x₀)
          (nonVacuumStationaryTypeIIS σ_inf x₀) ∧
        IsLeftFarField σ_inf (nonVacuumStationaryTypeIISigma σ_inf x₀)
          (nonVacuumStationaryTypeIIS σ_inf x₀) ∧
        C₀ * Real.exp x₀ = (σ_inf - 1) / 2 ∧ D₀ * Real.exp (-x₀) = (σ_inf - 1) / 2 ∧
        C₀ < 0 ∧ D₀ < 0 ∧
        (∀ x ≤ x₀, nonVacuumStationaryTypeIISigma σ_inf x₀ x = σ_inf ∧
          nonVacuumStationaryTypeIIS σ_inf x₀ x = σ_inf) ∧
        (∀ x > x₀, nonVacuumStationaryTypeIISigma σ_inf x₀ x = 1 ∧
          nonVacuumStationaryTypeIIS σ_inf x₀ x = 1 + C₀ * Real.exp x + D₀ * Real.exp (-x)))) := by
  refine ⟨fun x₀ _ hA₀ ↦ ?_, fun _ hσ x₀ ↦ ?_⟩
  · obtain ⟨C₀, D₀, h1, h2, _, h3, h4, _, h5, h6⟩ := thm_stationary_solutions_vacuum x₀ hA₀
    exact ⟨C₀, D₀, h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨⟨A₀, B₀, h1, h2, _, h3, h4, h5, h6, h7, h8⟩,
      ⟨C₀, D₀, g1, g2, _, g3, g4, g5, g6, g7, g8⟩⟩ := thm_stationary_solutions_nonvacuum hσ x₀
    exact ⟨⟨A₀, B₀, h1, h2, h3, h4, h5, h6, h7, h8⟩, ⟨C₀, D₀, g1, g2, g3, g4, g5, g6, g7, g8⟩⟩

end Papers.arxiv_2608_12226
