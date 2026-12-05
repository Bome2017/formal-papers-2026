module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Guevara, Marco Zenari, Giorgio
   Nicoletti, Elisa Marini, Samir Suweis, Sandro Azaele, Marco Formentin, "Pulse
   desynchronization of neural populations by targeting the centroid of the limit cycle in phase
   space", arXiv:2603.12878 (v1), https://arxiv.org/abs/2603.12878v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12878.Model
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.NhdsWithin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# Return Times to the Limit Cycle and Thermodynamic-Limit Cubic Analysis

This module formalizes Sections 3.2.1 and 3.2.2 of Guevara, Zenari, Nicoletti, Marini, Suweis,
Azaele, and Formentin, *Pulse desynchronization of neural populations by targeting the centroid of
the limit cycle in phase space* (`arXiv:2603.12878v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_12878.returnTime`, `returnTime_nonneg`, `returnTime_eq_zero_of_lt`,
  `returnTime_le_of_mem`, `le_returnTime_of_lipschitz`: first return time of a planar trajectory
  to the $dr$-neighborhood of a target set $\Gamma$, together with a Lipschitz lower bound.
* `Papers.arxiv_2603_12878.horizontalDrift`, `particleDriftX_sync_eq_horizontalDrift`,
  `hasDerivAt_horizontalDrift`, `returnTime_eq_integral_inv_horizontalDrift`: zero-noise mean-field
  horizontal return ODE and separation-of-variables return-time integral.
* `Papers.arxiv_2603_12878.depressedP`, `depressedQ`, `cubicDiscriminant`,
  `exists_three_distinct_roots_of_discr_pos`, `exists_three_distinct_roots_horizontalDrift`:
  depressed cubic reduction and existence of three distinct real roots when $\Delta > 0$.
* `Papers.arxiv_2603_12878.horizontalDrift_eq_prod_roots`, `deriv_horizontalDrift_root_eq`,
  `partial_fraction_horizontalDrift`, `integral_inv_horizontalDrift_eq_sum_log`,
  `returnTime_eq_sum_log`: cubic root factorization, partial-fraction decomposition, and
  closed-form logarithmic return-time formula.
* `Papers.arxiv_2603_12878.integral_inv_horizontalDrift_strictAntiOn`,
  `tendsto_integral_inv_horizontalDrift_atTop`, `benchmark_cubicDiscriminant_mem_Icc`,
  `benchmark_cubicDiscriminant_pos`, `exists_three_distinct_roots_benchmark`: strict monotonicity
  and logarithmic divergence of the return time as $X_0 \to r_1^+$, and positivity and bounds of
  the cubic discriminant across the benchmark coupling regime $\varepsilon \in [0, 0.5]$.

## Source correspondence

* Section 3.2.1: `returnTime`, `returnTime_def`, `returnTime_nonneg`, `returnTime_eq_zero_of_lt`,
  `returnTime_le_of_mem`, `le_returnTime_of_lipschitz`.
* Section 3.2.2, Eqs. (3)–(4): `horizontalDrift`, `horizontalDrift_def`,
  `particleDriftX_sync_eq_horizontalDrift`, `hasDerivAt_horizontalDrift`,
  `returnTime_eq_integral_inv_horizontalDrift`.
* Section 3.2.2, Eqs. (5)–(6): `depressedP`, `depressedQ`, `cubicDiscriminant`,
  `horizontalDrift_eq_mul_depressed`, `horizontalDrift_eq_zero_iff_depressed`,
  `exists_three_distinct_roots_of_discr_pos`, `exists_three_distinct_roots_horizontalDrift`.
* Section 3.2.2, Eqs. (7)–(9): `horizontalDrift_eq_prod_roots`, `deriv_horizontalDrift_root_eq`,
  `partial_fraction_horizontalDrift`, `integral_inv_horizontalDrift_eq_sum_log`,
  `returnTime_eq_sum_log`.
* Section 3.2.2, nullcline maximization and benchmark discriminant:
  `integral_inv_horizontalDrift_strictAntiOn`, `tendsto_integral_inv_horizontalDrift_atTop`,
  `benchmark_cubicDiscriminant_mem_Icc`, `benchmark_cubicDiscriminant_pos`,
  `exists_three_distinct_roots_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2603_12878

/-! ### First Return Time to the Mean-Field Limit Cycle -/

/-- First return time $\inf \{ t \ge 0 \mid \mathrm{dist}(\gamma(t), \Gamma) < dr \}$ of a planar
trajectory $\gamma$ to the $dr$-neighborhood of a set $\Gamma \subseteq \mathbb{R}^2$. -/
noncomputable def returnTime (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (Γ : Set (EuclideanSpace ℝ (Fin 2))) (dr : ℝ) : ℝ :=
  sInf { t : ℝ | 0 ≤ t ∧ Metric.infDist (γ t) Γ < dr }

/-- Unfolding equation for `returnTime`. -/
theorem returnTime_def (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (Γ : Set (EuclideanSpace ℝ (Fin 2))) (dr : ℝ) :
    returnTime γ Γ dr = sInf { t : ℝ | 0 ≤ t ∧ Metric.infDist (γ t) Γ < dr } := rfl

/-- The first return time is always nonnegative. -/
theorem returnTime_nonneg (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (Γ : Set (EuclideanSpace ℝ (Fin 2))) (dr : ℝ) :
    0 ≤ returnTime γ Γ dr :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

/-- Any nonnegative time `t` at which `γ t` lies strictly within distance `dr` of `Γ` is an upper
bound for `returnTime γ Γ dr`. -/
theorem returnTime_le_of_mem {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} {dr t : ℝ}
    (ht0 : 0 ≤ t) (ht : Metric.infDist (γ t) Γ < dr) :
    returnTime γ Γ dr ≤ t :=
  csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ⟨ht0, ht⟩

/-- If the initial point `γ 0` already lies strictly within distance `dr` of `Γ`, then the
first return time vanishes. -/
theorem returnTime_eq_zero_of_lt {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} {dr : ℝ}
    (h : Metric.infDist (γ 0) Γ < dr) :
    returnTime γ Γ dr = 0 :=
  le_antisymm (returnTime_le_of_mem le_rfl h) (returnTime_nonneg γ Γ dr)

/-- Quantitative Lipschitz lower bound on the return time: if `γ` starts at distance at least
`D > dr` from `Γ`, has speed bound `‖γ t - γ 0‖ ≤ M * t` (`M > 0`), and enters the
`dr`-neighborhood of `Γ` at some `t ≥ 0`, then `returnTime γ Γ dr ≥ (D - dr) / M`. -/
theorem le_returnTime_of_lipschitz {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} {dr D M : ℝ}
    (hM : 0 < M) (hdr : dr < D) (hD : D ≤ Metric.infDist (γ 0) Γ)
    (hlip : ∀ t ≥ 0, ‖γ t - γ 0‖ ≤ M * t)
    (hret : ∃ t ≥ 0, Metric.infDist (γ t) Γ < dr) :
    (D - dr) / M ≤ returnTime γ Γ dr := by
  have hpos : 0 ≤ (D - dr) / M := div_nonneg (sub_nonneg.mpr hdr.le) hM.le
  rw [← max_eq_right hpos, returnTime_def]
  refine max_le (Real.sInf_nonneg fun _ ht ↦ ht.1) (le_csInf hret fun t ht ↦ ?_)
  have htri : Metric.infDist (γ 0) Γ ≤ Metric.infDist (γ t) Γ + dist (γ 0) (γ t) :=
    Metric.infDist_le_infDist_add_dist
  have hdist : dist (γ 0) (γ t) ≤ M * t := by
    rw [dist_eq_norm, norm_sub_rev]
    exact hlip t ht.1
  have hle : D - dr ≤ M * t := by linarith [ht.2]
  exact (div_le_iff₀ hM).mpr (by linarith)

/-! ### Zero-Noise Horizontal Return ODE and Separation of Variables -/

/-- Zero-noise mean-field horizontal drift along the constant-$Y_0$ slice:
$f(X) = \delta X^3 + (\xi + \varepsilon) X + (\nu Y_0 + \mu)$. -/
def horizontalDrift (P : FitzHughNagumoParams) (Y₀ X : ℝ) : ℝ :=
  P.δ * X ^ 3 + (P.ξ + P.ε) * X + (P.ν * Y₀ + P.μ)

/-- Unfolding equation for `horizontalDrift`. -/
theorem horizontalDrift_def (P : FitzHughNagumoParams) (Y₀ X : ℝ) :
    horizontalDrift P Y₀ X = P.δ * X ^ 3 + (P.ξ + P.ε) * X + (P.ν * Y₀ + P.μ) := rfl

/-- Along a synchronized zero-noise population state `(X, Y₀)`, the particle drift in `Model`
reduces to `horizontalDrift P Y₀ X`. -/
theorem particleDriftX_sync_eq_horizontalDrift (P : FitzHughNagumoParams) (N : ℕ) (hN : N ≠ 0)
    (I : Fin N → ℝ) (hσ : P.σ = 0) (X Y₀ : ℝ) (i : Fin N) :
    particleDriftX P N I (fun _ ↦ X) (fun _ ↦ Y₀) i = horizontalDrift P Y₀ X := by
  rw [particleDriftX_def, horizontalDrift_def, meanField_const hN, hσ]
  ring

/-- Derivative of `horizontalDrift P Y₀` with respect to `X`. -/
theorem hasDerivAt_horizontalDrift (P : FitzHughNagumoParams) (Y₀ X : ℝ) :
    HasDerivAt (horizontalDrift P Y₀) (3 * P.δ * X ^ 2 + (P.ξ + P.ε)) X := by
  have h1 : HasDerivAt (fun x : ℝ ↦ P.δ * x ^ 3) (P.δ * (3 * X ^ 2)) X :=
    (hasDerivAt_pow 3 X).const_mul P.δ
  have h2 : HasDerivAt (fun x : ℝ ↦ (P.ξ + P.ε) * x) ((P.ξ + P.ε) * 1) X :=
    (hasDerivAt_id X).const_mul (P.ξ + P.ε)
  have hsum : HasDerivAt (fun x : ℝ ↦ P.δ * x ^ 3 + (P.ξ + P.ε) * x + (P.ν * Y₀ + P.μ))
      (P.δ * (3 * X ^ 2) + (P.ξ + P.ε) * 1) X :=
    (h1.add h2).add_const (P.ν * Y₀ + P.μ)
  convert hsum using 1
  · ext x
    rw [horizontalDrift_def]
  · ring

private lemma continuous_horizontalDrift (P : FitzHughNagumoParams) (Y₀ : ℝ) :
    Continuous (horizontalDrift P Y₀) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_horizontalDrift P Y₀ x).continuousAt

/-- Separation-of-variables return-time integral: if `X` solves $\dot{X} = f(X)$ on $[0, T_r]$
($T_r \ge 0$) with $X(0) = X_0$, $X(T_r) = X_f$, and $f(X(t)) \neq 0$ for all $t \in [0, T_r]$,
then $T_r = \int_{X_0}^{X_f} f(u)^{-1}\,du$. -/
theorem returnTime_eq_integral_inv_horizontalDrift (P : FitzHughNagumoParams) (Y₀ : ℝ)
    {X : ℝ → ℝ} {Tr X₀ Xf : ℝ} (hTr : 0 ≤ Tr)
    (hode : ∀ t ∈ Set.Icc 0 Tr, HasDerivAt X (horizontalDrift P Y₀ (X t)) t)
    (hX₀ : X 0 = X₀) (hXf : X Tr = Xf)
    (hne : ∀ t ∈ Set.Icc 0 Tr, horizontalDrift P Y₀ (X t) ≠ 0) :
    Tr = ∫ u in X₀..Xf, (horizontalDrift P Y₀ u)⁻¹ := by
  have hf_cont : Continuous (horizontalDrift P Y₀) := continuous_horizontalDrift P Y₀
  have hX_cont : ContinuousOn X (Set.Icc 0 Tr) :=
    fun t ht ↦ (hode t ht).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ [[(0 : ℝ), Tr]], HasDerivAt X (horizontalDrift P Y₀ (X t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hTr] at ht
    exact hode t ht
  have hfX_cont : ContinuousOn (fun t ↦ horizontalDrift P Y₀ (X t)) [[(0 : ℝ), Tr]] := by
    rw [Set.uIcc_of_le hTr]
    exact hf_cont.comp_continuousOn hX_cont
  have hinv_cont : ContinuousOn (fun u ↦ (horizontalDrift P Y₀ u)⁻¹) (X '' [[(0 : ℝ), Tr]]) := by
    rw [Set.uIcc_of_le hTr]
    refine hf_cont.continuousOn.inv₀ fun u hu ↦ ?_
    rcases hu with ⟨t, ht, rfl⟩
    exact hne t ht
  have hcov := intervalIntegral.integral_comp_mul_deriv' hderiv hfX_cont hinv_cont
  have hlhs : ∫ t in (0 : ℝ)..Tr,
      ((fun u ↦ (horizontalDrift P Y₀ u)⁻¹) ∘ X) t * horizontalDrift P Y₀ (X t) = Tr := by
    have hcongr : ∫ t in (0 : ℝ)..Tr,
        ((fun u ↦ (horizontalDrift P Y₀ u)⁻¹) ∘ X) t * horizontalDrift P Y₀ (X t) =
        ∫ _ in (0 : ℝ)..Tr, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hTr] at ht
      exact inv_mul_cancel₀ (hne t ht)
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [← hlhs, hcov, hX₀, hXf]

/-! ### Depressed Cubic, Discriminant, and Three Real Roots -/

/-- Depressed cubic linear coefficient $p = (\xi + \varepsilon) / \delta$. -/
noncomputable def depressedP (P : FitzHughNagumoParams) : ℝ :=
  (P.ξ + P.ε) / P.δ

/-- Depressed cubic constant coefficient $q = (\nu Y_0 + \mu) / \delta$. -/
noncomputable def depressedQ (P : FitzHughNagumoParams) (Y₀ : ℝ) : ℝ :=
  (P.ν * Y₀ + P.μ) / P.δ

/-- Discriminant $\Delta = -4p^3 - 27q^2$ of the depressed cubic $X^3 + pX + q = 0$. -/
def cubicDiscriminant (p q : ℝ) : ℝ :=
  -4 * p ^ 3 - 27 * q ^ 2

/-- Unfolding equation for `depressedP`. -/
theorem depressedP_def (P : FitzHughNagumoParams) :
    depressedP P = (P.ξ + P.ε) / P.δ := rfl

/-- Unfolding equation for `depressedQ`. -/
theorem depressedQ_def (P : FitzHughNagumoParams) (Y₀ : ℝ) :
    depressedQ P Y₀ = (P.ν * Y₀ + P.μ) / P.δ := rfl

/-- Unfolding equation for `cubicDiscriminant`. -/
theorem cubicDiscriminant_def (p q : ℝ) :
    cubicDiscriminant p q = -4 * p ^ 3 - 27 * q ^ 2 := rfl

/-- Factorization of `horizontalDrift` in terms of the depressed cubic when $\delta \neq 0$. -/
theorem horizontalDrift_eq_mul_depressed (P : FitzHughNagumoParams) (hδ : P.δ ≠ 0) (Y₀ X : ℝ) :
    horizontalDrift P Y₀ X = P.δ * (X ^ 3 + depressedP P * X + depressedQ P Y₀) := by
  rw [horizontalDrift_def, depressedP_def, depressedQ_def]
  field_simp

/-- Root equivalence between `horizontalDrift P Y₀` and its depressed cubic when $\delta \neq 0$. -/
theorem horizontalDrift_eq_zero_iff_depressed (P : FitzHughNagumoParams) (hδ : P.δ ≠ 0)
    (Y₀ X : ℝ) :
    horizontalDrift P Y₀ X = 0 ↔ X ^ 3 + depressedP P * X + depressedQ P Y₀ = 0 := by
  rw [horizontalDrift_eq_mul_depressed P hδ Y₀ X, mul_eq_zero, or_iff_right hδ]

/-- A depressed cubic $x^3 + px + q = 0$ with strictly positive discriminant
$\Delta = -4p^3 - 27q^2 > 0$ admits three strictly ordered real roots $r_1 < r_2 < r_3$. -/
theorem exists_three_distinct_roots_of_discr_pos {p q : ℝ}
    (hΔ : 0 < cubicDiscriminant p q) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      r₁ ^ 3 + p * r₁ + q = 0 ∧ r₂ ^ 3 + p * r₂ + q = 0 ∧ r₃ ^ 3 + p * r₃ + q = 0 := by
  rw [cubicDiscriminant_def] at hΔ
  have hp_neg : p < 0 := by
    by_contra hp_nonneg
    push Not at hp_nonneg
    have hp3 : 0 ≤ p ^ 3 := pow_nonneg hp_nonneg 3
    have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
    linarith
  set s : ℝ := Real.sqrt (-p / 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = -p / 3 := Real.sq_sqrt (by linarith)
  have hp_eq : p = -3 * s ^ 2 := by linarith
  let g : ℝ → ℝ := fun x ↦ x ^ 3 + p * x + q
  have hg_cont : Continuous g :=
    ((continuous_pow 3).add (continuous_const.mul continuous_id)).add continuous_const
  have hg_neg_s : g (-s) = 2 * s ^ 3 + q := by
    dsimp only [g]
    rw [hp_eq]
    ring
  have hg_pos_s : g s = -2 * s ^ 3 + q := by
    dsimp only [g]
    rw [hp_eq]
    ring
  have hs6 : s ^ 6 = -p ^ 3 / 27 := by
    calc s ^ 6 = (s ^ 2) ^ 3 := by ring
      _ = (-p / 3) ^ 3 := by rw [hs_sq]
      _ = -p ^ 3 / 27 := by ring
  have hprod_neg : g (-s) * g s < 0 := by
    rw [hg_neg_s, hg_pos_s]
    have h_eq : (2 * s ^ 3 + q) * (-2 * s ^ 3 + q) = q ^ 2 - 4 * s ^ 6 := by ring
    rw [h_eq, hs6]
    linarith
  have hdiff_pos : g s < g (-s) := by
    rw [hg_neg_s, hg_pos_s]
    have hs3 : 0 < s ^ 3 := pow_pos hs_pos 3
    linarith
  have hg_neg_s_pos : 0 < g (-s) := by
    by_contra hle
    push Not at hle
    have hgs_neg : g s < 0 := lt_of_lt_of_le hdiff_pos hle
    have hprod_nonneg : 0 ≤ g (-s) * g s := mul_nonneg_of_nonpos_of_nonpos hle hgs_neg.le
    linarith
  have hg_pos_s_neg : g s < 0 := by
    by_contra hge
    push Not at hge
    have hprod_nonneg : 0 ≤ g (-s) * g s := mul_nonneg hg_neg_s_pos.le hge
    linarith
  set R : ℝ := max (s + 1) (|p| + |q| + 1)
  have hsR : s < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR1 : 1 ≤ R := (by linarith : (1 : ℝ) ≤ s + 1).trans (le_max_left _ _)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hpqR : |p| + |q| + 1 ≤ R := le_max_right _ _
  have hdom : (|p| + |q|) * R < R ^ 3 := by
    have h1 : (|p| + |q|) * R < R * R := by nlinarith
    have h2 : R * R ≤ R ^ 3 := by nlinarith
    linarith
  have hp_le : |p * R| ≤ |p| * R := by rw [abs_mul, abs_of_pos hR_pos]
  have hq_le : |q| ≤ |q| * R := le_mul_of_one_le_right (abs_nonneg q) hR1
  have hg_neg_R : g (-R) < 0 := by
    have h1 : -(p * R) ≤ |p * R| := neg_le_abs _
    have h2 : q ≤ |q| := le_abs_self q
    have h3 : (-R) ^ 3 + p * (-R) + q = -R ^ 3 + (-(p * R) + q) := by ring
    dsimp only [g]
    linarith
  have hg_pos_R : 0 < g R := by
    have h1 : -(p * R) ≤ |p * R| := neg_le_abs _
    have h2 : -q ≤ |q| := neg_le_abs q
    dsimp only [g]
    linarith
  obtain ⟨r₁, hr₁_mem, hr₁⟩ :=
    intermediate_value_Icc (by linarith : -R ≤ -s) hg_cont.continuousOn
      ⟨hg_neg_R.le, hg_neg_s_pos.le⟩
  obtain ⟨r₂, hr₂_mem, hr₂⟩ :=
    intermediate_value_Icc' (by linarith : -s ≤ s) hg_cont.continuousOn
      ⟨hg_pos_s_neg.le, hg_neg_s_pos.le⟩
  obtain ⟨r₃, hr₃_mem, hr₃⟩ :=
    intermediate_value_Icc (by linarith : s ≤ R) hg_cont.continuousOn
      ⟨hg_pos_s_neg.le, hg_pos_R.le⟩
  have hr₁_lt : r₁ < -s := lt_of_le_of_ne hr₁_mem.2 fun h ↦ by
    have h0 : g (-s) = 0 := by rw [← h, hr₁]
    linarith
  have h_lt_r₂ : -s < r₂ := lt_of_le_of_ne hr₂_mem.1 fun h ↦ by
    have h0 : g (-s) = 0 := by rw [h, hr₂]
    linarith
  have hr₂_lt : r₂ < s := lt_of_le_of_ne hr₂_mem.2 fun h ↦ by
    have h0 : g s = 0 := by rw [← h, hr₂]
    linarith
  have h_lt_r₃ : s < r₃ := lt_of_le_of_ne hr₃_mem.1 fun h ↦ by
    have h0 : g s = 0 := by rw [h, hr₃]
    linarith
  exact ⟨r₁, r₂, r₃, hr₁_lt.trans h_lt_r₂, hr₂_lt.trans h_lt_r₃, hr₁, hr₂, hr₃⟩

/-- Existence of three strictly ordered real roots `r 0 < r 1 < r 2` of `horizontalDrift P Y₀`
when $\delta \neq 0$ and the depressed cubic discriminant is strictly positive. -/
theorem exists_three_distinct_roots_horizontalDrift (P : FitzHughNagumoParams) (Y₀ : ℝ)
    (hδ : P.δ ≠ 0) (hΔ : 0 < cubicDiscriminant (depressedP P) (depressedQ P Y₀)) :
    ∃ r : Fin 3 → ℝ, r 0 < r 1 ∧ r 1 < r 2 ∧
      ∀ k : Fin 3, horizontalDrift P Y₀ (r k) = 0 := by
  obtain ⟨r₁, r₂, r₃, h12, h23, hr₁, hr₂, hr₃⟩ := exists_three_distinct_roots_of_discr_pos hΔ
  refine ⟨![r₁, r₂, r₃], h12, h23, fun k ↦ ?_⟩
  rw [horizontalDrift_eq_zero_iff_depressed P hδ]
  fin_cases k
  · exact hr₁
  · exact hr₂
  · exact hr₃

/-! ### Cubic Factorization, Partial Fractions, and Logarithmic Return Time -/

/-- Linear factorization $f(X) = \delta \prod_{k=0}^2 (X - r_k)$ of `horizontalDrift` given three
distinct real roots $r_0, r_1, r_2$. -/
theorem horizontalDrift_eq_prod_roots (P : FitzHughNagumoParams) (Y₀ : ℝ)
    (hδ : P.δ ≠ 0) (r : Fin 3 → ℝ) (hinj : Function.Injective r)
    (hroots : ∀ k : Fin 3, horizontalDrift P Y₀ (r k) = 0) (X : ℝ) :
    horizontalDrift P Y₀ X = P.δ * ∏ k : Fin 3, (X - r k) := by
  set p : ℝ := depressedP P
  set q : ℝ := depressedQ P Y₀
  have hdep : ∀ x : ℝ, horizontalDrift P Y₀ x = P.δ * (x ^ 3 + p * x + q) :=
    fun x ↦ horizontalDrift_eq_mul_depressed P hδ Y₀ x
  have hr0 : r 0 ^ 3 + p * r 0 + q = 0 :=
    (horizontalDrift_eq_zero_iff_depressed P hδ Y₀ (r 0)).mp (hroots 0)
  have hr1 : r 1 ^ 3 + p * r 1 + q = 0 :=
    (horizontalDrift_eq_zero_iff_depressed P hδ Y₀ (r 1)).mp (hroots 1)
  have hr2 : r 2 ^ 3 + p * r 2 + q = 0 :=
    (horizontalDrift_eq_zero_iff_depressed P hδ Y₀ (r 2)).mp (hroots 2)
  have h01 : r 0 - r 1 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide : (0 : Fin 3) ≠ 1))
  have h12 : r 1 - r 2 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide : (1 : Fin 3) ≠ 2))
  have hp01 : (r 0 - r 1) * (r 0 ^ 2 + r 0 * r 1 + r 1 ^ 2 + p) = 0 := by
    linear_combination hr0 - hr1
  have hp12 : (r 1 - r 2) * (r 1 ^ 2 + r 1 * r 2 + r 2 ^ 2 + p) = 0 := by
    linear_combination hr1 - hr2
  have hp_eq1 : r 0 ^ 2 + r 0 * r 1 + r 1 ^ 2 + p = 0 := (mul_eq_zero.mp hp01).resolve_left h01
  have hp_eq2 : r 1 ^ 2 + r 1 * r 2 + r 2 ^ 2 + p = 0 := (mul_eq_zero.mp hp12).resolve_left h12
  have h02 : r 0 - r 2 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide : (0 : Fin 3) ≠ 2))
  have hsum : (r 0 - r 2) * (r 0 + r 1 + r 2) = 0 := by
    linear_combination hp_eq1 - hp_eq2
  have hr_sum : r 0 + r 1 + r 2 = 0 := (mul_eq_zero.mp hsum).resolve_left h02
  have hr2_eq : r 2 = -(r 0 + r 1) := by linarith
  have hp_eq : p = -(r 0 ^ 2 + r 0 * r 1 + r 1 ^ 2) := by linarith
  have hq_eq : q = -(r 0 ^ 3 + p * r 0) := by linarith
  rw [hdep X, Fin.prod_univ_three, hr2_eq, hq_eq, hp_eq]
  ring

private lemma hasDerivAt_cubic_factor (δ a b c : ℝ) :
    HasDerivAt (fun x : ℝ ↦ δ * ((x - a) * (x - b) * (x - c))) (δ * ((a - b) * (a - c))) a := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x - a) 1 a := (hasDerivAt_id a).sub_const a
  have h2 : HasDerivAt (fun x : ℝ ↦ (x - b) * (x - c))
      (1 * (a - c) + (a - b) * 1) a :=
    ((hasDerivAt_id a).sub_const b).mul ((hasDerivAt_id a).sub_const c)
  have h3 : HasDerivAt (fun x : ℝ ↦ δ * ((x - a) * ((x - b) * (x - c))))
      (δ * (1 * ((a - b) * (a - c)) + (a - a) * (1 * (a - c) + (a - b) * 1))) a :=
    (h1.mul h2).const_mul δ
  convert h3 using 1
  · ext x
    ring
  · ring

private lemma finset_erase_zero : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
private lemma finset_erase_one : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
private lemma finset_erase_two : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide

/-- Derivative of `horizontalDrift P Y₀` at a simple root `r k` equals
$\delta \prod_{j \neq k} (r_k - r_j)$ and is nonzero. -/
theorem deriv_horizontalDrift_root_eq (P : FitzHughNagumoParams) (Y₀ : ℝ)
    (hδ : P.δ ≠ 0) (r : Fin 3 → ℝ) (hinj : Function.Injective r)
    (hroots : ∀ k : Fin 3, horizontalDrift P Y₀ (r k) = 0) (k : Fin 3) :
    3 * P.δ * (r k) ^ 2 + (P.ξ + P.ε) = P.δ * ∏ j ∈ Finset.univ.erase k, (r k - r j) ∧
      3 * P.δ * (r k) ^ 2 + (P.ξ + P.ε) ≠ 0 := by
  have hprod : horizontalDrift P Y₀ = fun X ↦ P.δ * ∏ j : Fin 3, (X - r j) :=
    funext fun X ↦ horizontalDrift_eq_prod_roots P Y₀ hδ r hinj hroots X
  have hd1 : HasDerivAt (horizontalDrift P Y₀) (3 * P.δ * (r k) ^ 2 + (P.ξ + P.ε)) (r k) :=
    hasDerivAt_horizontalDrift P Y₀ (r k)
  have heq : 3 * P.δ * (r k) ^ 2 + (P.ξ + P.ε) =
      P.δ * ∏ j ∈ Finset.univ.erase k, (r k - r j) := by
    fin_cases k <;> dsimp
    · have hfn : horizontalDrift P Y₀ =
          fun x ↦ P.δ * ((x - r 0) * (x - r 1) * (x - r 2)) := by
        ext x
        rw [hprod]
        dsimp only
        rw [Fin.prod_univ_three]
      have hd2 := hfn ▸ hasDerivAt_cubic_factor P.δ (r 0) (r 1) (r 2)
      rw [finset_erase_zero, Finset.prod_pair (by decide)]
      exact hd1.unique hd2
    · have hfn : horizontalDrift P Y₀ =
          fun x ↦ P.δ * ((x - r 1) * (x - r 0) * (x - r 2)) := by
        ext x
        rw [hprod]
        dsimp only
        rw [Fin.prod_univ_three]
        ring
      have hd2 := hfn ▸ hasDerivAt_cubic_factor P.δ (r 1) (r 0) (r 2)
      rw [finset_erase_one, Finset.prod_pair (by decide)]
      exact hd1.unique hd2
    · have hfn : horizontalDrift P Y₀ =
          fun x ↦ P.δ * ((x - r 2) * (x - r 0) * (x - r 1)) := by
        ext x
        rw [hprod]
        dsimp only
        rw [Fin.prod_univ_three]
        ring
      have hd2 := hfn ▸ hasDerivAt_cubic_factor P.δ (r 2) (r 0) (r 1)
      rw [finset_erase_two, Finset.prod_pair (by decide)]
      exact hd1.unique hd2
  refine ⟨heq, ?_⟩
  rw [heq]
  refine mul_ne_zero hδ (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
  exact sub_ne_zero.mpr (hinj.ne (Finset.ne_of_mem_erase hj).symm)

/-- Partial fraction decomposition of $(f(X))^{-1}$ across the three distinct real roots:
$f(X)^{-1} = \sum_{k=0}^2 f'(r_k)^{-1} (X - r_k)^{-1}$. -/
theorem partial_fraction_horizontalDrift (P : FitzHughNagumoParams) (Y₀ : ℝ)
    (hδ : P.δ ≠ 0) (r : Fin 3 → ℝ) (hinj : Function.Injective r)
    (hroots : ∀ k : Fin 3, horizontalDrift P Y₀ (r k) = 0)
    {X : ℝ} (hX : ∀ k : Fin 3, X ≠ r k) :
    (horizontalDrift P Y₀ X)⁻¹ =
      ∑ k : Fin 3, (3 * P.δ * (r k) ^ 2 + (P.ξ + P.ε))⁻¹ * (X - r k)⁻¹ := by
  rw [horizontalDrift_eq_prod_roots P Y₀ hδ r hinj hroots X, Fin.prod_univ_three,
    Fin.sum_univ_three]
  have hd0 := (deriv_horizontalDrift_root_eq P Y₀ hδ r hinj hroots 0).1
  have hd1 := (deriv_horizontalDrift_root_eq P Y₀ hδ r hinj hroots 1).1
  have hd2 := (deriv_horizontalDrift_root_eq P Y₀ hδ r hinj hroots 2).1
  rw [hd0, hd1, hd2, finset_erase_zero, finset_erase_one, finset_erase_two,
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  have h01 : r 0 - r 1 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide : (0 : Fin 3) ≠ 1))
  have h02 : r 0 - r 2 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide : (0 : Fin 3) ≠ 2))
  have h12 : r 1 - r 2 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide : (1 : Fin 3) ≠ 2))
  have h10 : r 1 - r 0 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide : (1 : Fin 3) ≠ 0))
  have h20 : r 2 - r 0 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide : (2 : Fin 3) ≠ 0))
  have h21 : r 2 - r 1 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide : (2 : Fin 3) ≠ 1))
  have hx0 : X - r 0 ≠ 0 := sub_ne_zero.mpr (hX 0)
  have hx1 : X - r 1 ≠ 0 := sub_ne_zero.mpr (hX 1)
  have hx2 : X - r 2 ≠ 0 := sub_ne_zero.mpr (hX 2)
  field_simp
  ring

private lemma integral_inv_sub_eq_log {X₀ Xf c : ℝ}
    (hsign : 0 < (X₀ - c) * (Xf - c)) :
    ∫ x in X₀..Xf, (x - c)⁻¹ = Real.log |(Xf - c) / (X₀ - c)| := by
  rw [intervalIntegral.integral_comp_sub_right (fun x ↦ x⁻¹) c]
  rcases mul_pos_iff.mp hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [integral_inv_of_pos h1 h2, abs_of_pos (div_pos h2 h1)]
  · rw [integral_inv_of_neg h1 h2, abs_of_pos (div_pos_of_neg_of_neg h2 h1)]

private lemma ne_of_mem_uIcc_of_mul_pos {X₀ Xf c x : ℝ}
    (hsign : 0 < (X₀ - c) * (Xf - c)) (hx : x ∈ [[X₀, Xf]]) : x ≠ c := by
  intro rfl
  rcases mul_pos_iff.mp hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hlt : x < min X₀ Xf := lt_min (by linarith) (by linarith)
    linarith [hx.1]
  · have hgt : max X₀ Xf < x := max_lt (by linarith) (by linarith)
    linarith [hx.2]

/-- Closed-form logarithmic return-time formula (Eq. 9): when $X_0$ and $X_f$ lie on the same
side of every root $r_k$ (i.e. $(X_0 - r_k)(X_f - r_k) > 0$),
$$\int_{X_0}^{X_f} f(X)^{-1}\,dX = \sum_{k=0}^2 f'(r_k)^{-1}
  \ln \left|\frac{X_f - r_k}{X_0 - r_k}\right|.$$
-/
theorem integral_inv_horizontalDrift_eq_sum_log (P : FitzHughNagumoParams) (Y₀ : ℝ)
    (hδ : P.δ ≠ 0) (r : Fin 3 → ℝ) (hinj : Function.Injective r)
    (hroots : ∀ k : Fin 3, horizontalDrift P Y₀ (r k) = 0)
    {X₀ Xf : ℝ} (hsign : ∀ k : Fin 3, 0 < (X₀ - r k) * (Xf - r k)) :
    ∫ X in X₀..Xf, (horizontalDrift P Y₀ X)⁻¹ =
      ∑ k : Fin 3,
        (3 * P.δ * (r k) ^ 2 + (P.ξ + P.ε))⁻¹ * Real.log (|(Xf - r k) / (X₀ - r k)|) := by
  have hcongr : ∫ X in X₀..Xf, (horizontalDrift P Y₀ X)⁻¹ =
      ∫ X in X₀..Xf, ∑ k : Fin 3, (3 * P.δ * (r k) ^ 2 + (P.ξ + P.ε))⁻¹ * (X - r k)⁻¹ := by
    refine intervalIntegral.integral_congr fun X hX ↦ ?_
    exact partial_fraction_horizontalDrift P Y₀ hδ r hinj hroots
      fun k ↦ ne_of_mem_uIcc_of_mul_pos (hsign k) hX
  have hint : ∀ k : Fin 3,
      IntervalIntegrable
        (fun X ↦ (3 * P.δ * (r k) ^ 2 + (P.ξ + P.ε))⁻¹ * (X - r k)⁻¹) volume X₀ Xf := by
    intro k
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun X hX ↦ ?_)
    exact sub_ne_zero.mpr (ne_of_mem_uIcc_of_mul_pos (hsign k) hX)
  rw [hcongr]
  simp_rw [Fin.sum_univ_three]
  rw [intervalIntegral.integral_add ((hint 0).add (hint 1)) (hint 2),
    intervalIntegral.integral_add (hint 0) (hint 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_inv_sub_eq_log (hsign 0),
    integral_inv_sub_eq_log (hsign 1), integral_inv_sub_eq_log (hsign 2)]

/-! ### Nullcline Maximization, Logarithmic Divergence, and Benchmark Regime -/

private lemma strictMono_of_ordered_roots {r : Fin 3 → ℝ} (hr01 : r 0 < r 1) (hr12 : r 1 < r 2) :
    StrictMono r :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    · exact hr01
    · exact hr12

private lemma horizontalDrift_pos_on_Ioo {P : FitzHughNagumoParams} {Y₀ : ℝ}
    (hδ : P.δ < 0) {r : Fin 3 → ℝ} (hr01 : r 0 < r 1) (hr12 : r 1 < r 2)
    (hroots : ∀ k : Fin 3, horizontalDrift P Y₀ (r k) = 0)
    {X : ℝ} (hX : X ∈ Set.Ioo (r 1) (r 2)) :
    0 < horizontalDrift P Y₀ X := by
  have hinj : Function.Injective r := (strictMono_of_ordered_roots hr01 hr12).injective
  rw [horizontalDrift_eq_prod_roots P Y₀ hδ.ne r hinj hroots X, Fin.prod_univ_three]
  have h0 : 0 < X - r 0 := by linarith [hr01, hX.1]
  have h1 : 0 < X - r 1 := by linarith [hX.1]
  have h2 : X - r 2 < 0 := by linarith [hX.2]
  have hprod : (X - r 0) * (X - r 1) * (X - r 2) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos h0 h1) h2
  exact mul_pos_of_neg_of_neg hδ hprod

/-- Nullcline maximization (monotonicity): when $\delta < 0$ and $r_0 < r_1 < r_2$ are the three
real roots of `horizontalDrift P Y₀`, for any fixed $X_f \in (r_1, r_2)$, the return-time integral
$X_0 \mapsto \int_{X_0}^{X_f} f(X)^{-1}\,dX$ is strictly decreasing on $(r_1, X_f)$, so moving
$X_0$ closer to the nullcline root $r_1$ strictly increases the return time. -/
theorem integral_inv_horizontalDrift_strictAntiOn (P : FitzHughNagumoParams) (Y₀ : ℝ)
    (hδ : P.δ < 0) (r : Fin 3 → ℝ) (hr01 : r 0 < r 1) (hr12 : r 1 < r 2)
    (hroots : ∀ k : Fin 3, horizontalDrift P Y₀ (r k) = 0)
    {Xf : ℝ} (hXf : Xf ∈ Set.Ioo (r 1) (r 2)) :
    StrictAntiOn (fun X₀ ↦ ∫ X in X₀..Xf, (horizontalDrift P Y₀ X)⁻¹) (Set.Ioo (r 1) Xf) := by
  intro X₀ hX₀ X₀' hX₀' hlt
  have hf_cont : Continuous (horizontalDrift P Y₀) := continuous_horizontalDrift P Y₀
  have hint1 : IntervalIntegrable (fun X ↦ (horizontalDrift P Y₀ X)⁻¹) volume X₀ X₀' := by
    refine ContinuousOn.intervalIntegrable (hf_cont.continuousOn.inv₀ fun X hX ↦ ?_)
    rw [Set.uIcc_of_le hlt.le] at hX
    exact (horizontalDrift_pos_on_Ioo hδ hr01 hr12 hroots
      ⟨lt_of_lt_of_le hX₀.1 hX.1, lt_of_le_of_lt hX.2 (lt_trans hX₀'.2 hXf.2)⟩).ne'
  have hint2 : IntervalIntegrable (fun X ↦ (horizontalDrift P Y₀ X)⁻¹) volume X₀' Xf := by
    refine ContinuousOn.intervalIntegrable (hf_cont.continuousOn.inv₀ fun X hX ↦ ?_)
    rw [Set.uIcc_of_le hX₀'.2.le] at hX
    exact (horizontalDrift_pos_on_Ioo hδ hr01 hr12 hroots
      ⟨lt_of_lt_of_le hX₀'.1 hX.1, lt_of_le_of_lt hX.2 hXf.2⟩).ne'
  have hsplit : ∫ X in X₀..Xf, (horizontalDrift P Y₀ X)⁻¹ =
      (∫ X in X₀..X₀', (horizontalDrift P Y₀ X)⁻¹) +
        ∫ X in X₀'..Xf, (horizontalDrift P Y₀ X)⁻¹ :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hcont_seg : ContinuousOn (fun X ↦ (horizontalDrift P Y₀ X)⁻¹) (Set.Icc X₀ X₀') := by
    refine hf_cont.continuousOn.inv₀ fun X hX ↦ ?_
    exact (horizontalDrift_pos_on_Ioo hδ hr01 hr12 hroots
      ⟨lt_of_lt_of_le hX₀.1 hX.1, lt_of_le_of_lt hX.2 (lt_trans hX₀'.2 hXf.2)⟩).ne'
  have hpos_seg : 0 < ∫ X in X₀..X₀', (horizontalDrift P Y₀ X)⁻¹ := by
    refine intervalIntegral.integral_pos hlt hcont_seg ?_ ?_
    · intro X hX
      exact inv_nonneg.mpr (horizontalDrift_pos_on_Ioo hδ hr01 hr12 hroots
        ⟨lt_trans hX₀.1 hX.1, lt_of_le_of_lt hX.2 (lt_trans hX₀'.2 hXf.2)⟩).le
    · refine ⟨X₀, left_mem_Icc.mpr hlt.le, ?_⟩
      exact inv_pos.mpr (horizontalDrift_pos_on_Ioo hδ hr01 hr12 hroots
        ⟨hX₀.1, lt_trans hX₀.2 hXf.2⟩)
  linarith

/-- Logarithmic divergence at the nullcline: as $X_0 \to r_1^+$ from the right of the middle
root $r_1$, the return-time integral $\int_{X_0}^{X_f} f(X)^{-1}\,dX$ diverges to $+\infty$. -/
theorem tendsto_integral_inv_horizontalDrift_atTop (P : FitzHughNagumoParams) (Y₀ : ℝ)
    (hδ : P.δ < 0) (r : Fin 3 → ℝ) (hr01 : r 0 < r 1) (hr12 : r 1 < r 2)
    (hroots : ∀ k : Fin 3, horizontalDrift P Y₀ (r k) = 0)
    {Xf : ℝ} (hXf : Xf ∈ Set.Ioo (r 1) (r 2)) :
    Filter.Tendsto (fun X₀ ↦ ∫ X in X₀..Xf, (horizontalDrift P Y₀ X)⁻¹)
      (nhdsWithin (r 1) (Set.Ioi (r 1))) Filter.atTop := by
  have hinj : Function.Injective r := (strictMono_of_ordered_roots hr01 hr12).injective
  let A : Fin 3 → ℝ := fun k ↦ (3 * P.δ * (r k) ^ 2 + (P.ξ + P.ε))⁻¹
  have h_mem : Set.Ioo (r 1) Xf ∈ nhdsWithin (r 1) (Set.Ioi (r 1)) :=
    inter_mem_nhdsWithin (Set.Ioi (r 1)) (Iio_mem_nhds hXf.1)
  have h_ev : ∀ᶠ X₀ in nhdsWithin (r 1) (Set.Ioi (r 1)),
      ∫ X in X₀..Xf, (horizontalDrift P Y₀ X)⁻¹ =
        ∑ k : Fin 3, A k * Real.log (|(Xf - r k) / (X₀ - r k)|) := by
    filter_upwards [h_mem] with X₀ hX₀
    refine integral_inv_horizontalDrift_eq_sum_log P Y₀ hδ.ne r hinj hroots fun k ↦ ?_
    fin_cases k <;> dsimp
    · exact mul_pos (by linarith [hr01, hX₀.1]) (by linarith [hr01, hXf.1])
    · exact mul_pos (by linarith [hX₀.1]) (by linarith [hXf.1])
    · exact mul_pos_of_neg_of_neg (by linarith [hX₀.2, hXf.2]) (by linarith [hXf.2])
  rw [Filter.tendsto_congr' h_ev]
  simp_rw [Fin.sum_univ_three]
  have ht0 : Filter.Tendsto (fun X₀ ↦ A 0 * Real.log (|(Xf - r 0) / (X₀ - r 0)|))
      (nhdsWithin (r 1) (Set.Ioi (r 1)))
      (𝓝 (A 0 * Real.log (|(Xf - r 0) / (r 1 - r 0)|))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
    refine continuousAt_const.mul (ContinuousAt.log ?_ ?_)
    · exact ((continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr hr01.ne')).abs)
    · exact abs_ne_zero.mpr (div_ne_zero (by linarith [hr01, hXf.1]) (sub_ne_zero.mpr hr01.ne'))
  have ht2 : Filter.Tendsto (fun X₀ ↦ A 2 * Real.log (|(Xf - r 2) / (X₀ - r 2)|))
      (nhdsWithin (r 1) (Set.Ioi (r 1)))
      (𝓝 (A 2 * Real.log (|(Xf - r 2) / (r 1 - r 2)|))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
    refine continuousAt_const.mul (ContinuousAt.log ?_ ?_)
    · exact ((continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr hr12.ne)).abs)
    · exact abs_ne_zero.mpr (div_ne_zero (by linarith [hXf.2]) (sub_ne_zero.mpr hr12.ne))
  have hA1_pos : 0 < A 1 := by
    dsimp only [A]
    have hd1 := (deriv_horizontalDrift_root_eq P Y₀ hδ.ne r hinj hroots 1).1
    rw [hd1, finset_erase_one, Finset.prod_pair (by decide)]
    have hprod_neg : (r 1 - r 0) * (r 1 - r 2) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hr01) (sub_neg.mpr hr12)
    exact inv_pos.mpr (mul_pos_of_neg_of_neg hδ hprod_neg)
  have ht1 : Filter.Tendsto (fun X₀ ↦ A 1 * Real.log (|(Xf - r 1) / (X₀ - r 1)|))
      (nhdsWithin (r 1) (Set.Ioi (r 1))) Filter.atTop := by
    have hsub : Filter.Tendsto (fun X₀ : ℝ ↦ X₀ - r 1)
        (nhdsWithin (r 1) (Set.Ioi (r 1))) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Filter.Tendsto (fun X₀ : ℝ ↦ X₀ - r 1) (𝓝 (r 1)) (𝓝 (r 1 - r 1)) :=
          (continuousAt_id.sub continuousAt_const).tendsto
        rw [sub_self] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with X₀ hX₀
        exact sub_pos.mpr hX₀
    have hinv : Filter.Tendsto (fun X₀ : ℝ ↦ (Xf - r 1) * (X₀ - r 1)⁻¹)
        (nhdsWithin (r 1) (Set.Ioi (r 1))) Filter.atTop :=
      (tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop (sub_pos.mpr hXf.1)
    have hlog : Filter.Tendsto (fun X₀ : ℝ ↦ A 1 * Real.log ((Xf - r 1) * (X₀ - r 1)⁻¹))
        (nhdsWithin (r 1) (Set.Ioi (r 1))) Filter.atTop :=
      (Real.tendsto_log_atTop.comp hinv).const_mul_atTop hA1_pos
    refine hlog.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with X₀ hX₀
    have hpos : 0 < (Xf - r 1) / (X₀ - r 1) :=
      div_pos (sub_pos.mpr hXf.1) (sub_pos.mpr hX₀)
    rw [abs_of_pos hpos, div_eq_mul_inv]
  exact ((ht0.add_atTop ht1).atTop_add ht2)

/-- Closed-form return time (Eq. 4 + Eq. 9) for a horizontal return trajectory $X$ on
$[0, T_r]$ ($T_r \ge 0$) staying inside the positive-drift interval $(r_1, r_2)$ when
$\delta < 0$ and $r_0 < r_1 < r_2$ are the three roots of `horizontalDrift P Y₀`. -/
theorem returnTime_eq_sum_log (P : FitzHughNagumoParams) (Y₀ : ℝ)
    (hδ : P.δ < 0) (r : Fin 3 → ℝ) (hr01 : r 0 < r 1) (hr12 : r 1 < r 2)
    (hroots : ∀ k : Fin 3, horizontalDrift P Y₀ (r k) = 0)
    {X : ℝ → ℝ} {Tr X₀ Xf : ℝ} (hTr : 0 ≤ Tr)
    (hode : ∀ t ∈ Set.Icc 0 Tr, HasDerivAt X (horizontalDrift P Y₀ (X t)) t)
    (hX₀ : X 0 = X₀) (hXf : X Tr = Xf)
    (hrange : ∀ t ∈ Set.Icc 0 Tr, X t ∈ Set.Ioo (r 1) (r 2)) :
    Tr = ∑ k : Fin 3,
      (3 * P.δ * (r k) ^ 2 + (P.ξ + P.ε))⁻¹ * Real.log (|(Xf - r k) / (X₀ - r k)|) := by
  have hinj : Function.Injective r := (strictMono_of_ordered_roots hr01 hr12).injective
  have hne : ∀ t ∈ Set.Icc 0 Tr, horizontalDrift P Y₀ (X t) ≠ 0 :=
    fun t ht ↦ (horizontalDrift_pos_on_Ioo hδ hr01 hr12 hroots (hrange t ht)).ne'
  have h0_mem : X₀ ∈ Set.Ioo (r 1) (r 2) := hX₀ ▸ hrange 0 (left_mem_Icc.mpr hTr)
  have hf_mem : Xf ∈ Set.Ioo (r 1) (r 2) := hXf ▸ hrange Tr (right_mem_Icc.mpr hTr)
  have hsign : ∀ k : Fin 3, 0 < (X₀ - r k) * (Xf - r k) := by
    intro k
    fin_cases k <;> dsimp
    · exact mul_pos (by linarith [hr01, h0_mem.1]) (by linarith [hr01, hf_mem.1])
    · exact mul_pos (by linarith [h0_mem.1]) (by linarith [hf_mem.1])
    · exact mul_pos_of_neg_of_neg (by linarith [h0_mem.2]) (by linarith [hf_mem.2])
  rw [returnTime_eq_integral_inv_horizontalDrift P Y₀ hTr hode hX₀ hXf hne,
    integral_inv_horizontalDrift_eq_sum_log P Y₀ hδ.ne r hinj hroots hsign]

/-- Sharp range bound on the depressed cubic discriminant at $Y_0 = 0.5$ across the benchmark
coupling regime $\varepsilon \in [0, 0.5]$: $\Delta(\varepsilon, 0.5) \in [105.57, 362.07]$. -/
theorem benchmark_cubicDiscriminant_mem_Icc (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 0.5) :
    cubicDiscriminant (depressedP (benchmarkParams ε))
      (depressedQ (benchmarkParams ε) 0.5) ∈ Set.Icc (10557 / 100 : ℝ) (36207 / 100) := by
  rw [cubicDiscriminant_def, depressedP_def, depressedQ_def]
  simp only [benchmarkParams_ξ, benchmarkParams_ε, benchmarkParams_δ,
    benchmarkParams_ν, benchmarkParams_μ]
  have h_low : (1 : ℝ) ≤ (1 + ε) ^ 3 := one_le_pow₀ (by linarith)
  have h_high : (1 + ε) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h_eq : -4 * ((1 + ε) / (-1 / 3)) ^ 3 - 27 * ((-1 * 0.5 + 0.6) / (-1 / 3)) ^ 2 =
      108 * (1 + ε) ^ 3 - 243 / 100 := by ring
  refine ⟨by linarith, by linarith⟩

/-- Positivity of the depressed cubic discriminant $\Delta > 0$ at $Y_0 = 0.5$ across the
benchmark coupling regime $\varepsilon \in [0, 0.5]$, guaranteeing three distinct real roots of the
horizontal return drift. -/
theorem benchmark_cubicDiscriminant_pos (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 0.5) :
    0 < cubicDiscriminant (depressedP (benchmarkParams ε))
      (depressedQ (benchmarkParams ε) 0.5) := by
  have hmem := benchmark_cubicDiscriminant_mem_Icc ε hε0 hε1
  linarith [hmem.1]

/-- Existence of three strictly ordered real roots $r_0 < r_1 < r_2$ of the horizontal return
drift at $Y_0 = 0.5$ for every coupling strength $\varepsilon \in [0, 0.5]$ in the benchmark
parameter regime. -/
theorem exists_three_distinct_roots_benchmark (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 0.5) :
    ∃ r : Fin 3 → ℝ, r 0 < r 1 ∧ r 1 < r 2 ∧
      ∀ k : Fin 3, horizontalDrift (benchmarkParams ε) 0.5 (r k) = 0 :=
  exists_three_distinct_roots_horizontalDrift (benchmarkParams ε) 0.5
    (benchmarkParams_delta_neg ε).ne (benchmark_cubicDiscriminant_pos ε hε0 hε1)

end Papers.arxiv_2603_12878
