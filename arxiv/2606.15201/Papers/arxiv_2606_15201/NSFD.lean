module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Matthias Ehrhardt, Moulay
   Rchid Sidi Ammi, "A Koopman-PINN Framework for Epidemic Models: Parameter Inference and
   Forecasting", arXiv:2606.15201 (v1), https://arxiv.org/abs/2606.15201. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2606_15201.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonstandard Finite Difference Discretization of the Normalized SEIRSD Model

Nonstandard finite difference (NSFD) denominator `φ(k)`, semi-implicit discretization and
sequential rational update of the normalized SEIRSD system, conservation, positivity, exact
deceased balance, sharp and unconditional (`α = 0`) `simplexDelta` invariance, first-order
consistency with `normalizedField`, and a rational `α > 0` boundary counterexample.

## Main declarations

* `Papers.arxiv_2606_15201.nsfdDenom`: denominator `φ(k) = (exp(η k) - 1) / η` (`k` at `η = 0`),
  with `nsfdDenom_pos`, `tendsto_nsfdDenom_zero`, and `isBigO_nsfdDenom_sub_id`.
* `Papers.arxiv_2606_15201.IsImplicitNSFDStep` and `nsfdStep`: semi-implicit NSFD system and
  unique sequential solution `isImplicitNSFDStep_iff_eq_nsfdStep`.
* `Papers.arxiv_2606_15201.totalPop_nsfdStep`, `nsfdStep_living_nonneg`,
  `livingPop_nsfdStep_pos`, `nsfdStep_four_lt_one`, `nsfdStep_four_sub`, and
  `nsfdStep_mem_simplexDelta_iff`: conservation, positivity, deceased balance, and `Δ` criterion.
* `Papers.arxiv_2606_15201.nsfdStep_mem_simplexDelta_of_alpha_zero`,
  `nsfdTrajectory_mem_simplexDelta_of_alpha_zero`, `tendsto_nsfdStep_slope_normalizedField`, and
  `nsfdStep_deceased_neg_counterexample`: `α = 0` invariance, consistency, and `α > 0` witness.

## Source correspondence

* `paper.tex` (`arXiv:2606.15201v1`), Section 4.1 (Equations (7)–(8), lines 538–596) and
  Section 5 specialization `α = 0` and Mpox rates (lines 845, 861).
-/

public section

namespace Papers.arxiv_2606_15201

open Filter Set Topology

/-! ### Nonstandard finite-difference denominator function -/

/-- Nonstandard finite-difference denominator function `φ(k) = (exp(η k) - 1) / η` for `η ≠ 0`,
extended continuously by `φ(k) = k` when `η = 0`. -/
noncomputable def nsfdDenom (η k : ℝ) : ℝ :=
  if η = 0 then k else (Real.exp (η * k) - 1) / η

theorem nsfdDenom_def (η k : ℝ) :
    nsfdDenom η k = if η = 0 then k else (Real.exp (η * k) - 1) / η := by rfl

@[simp]
theorem nsfdDenom_zero_left (k : ℝ) : nsfdDenom 0 k = k := by simp [nsfdDenom_def]

/-- Explicit exponential-quotient formula for `nsfdDenom η k` when `η ≠ 0`. -/
theorem nsfdDenom_of_ne_zero {η : ℝ} (hη : η ≠ 0) (k : ℝ) :
    nsfdDenom η k = (Real.exp (η * k) - 1) / η := by simp [nsfdDenom_def, hη]

@[simp]
theorem nsfdDenom_zero_right (η : ℝ) : nsfdDenom η 0 = 0 := by
  by_cases hη : η = 0 <;> simp [nsfdDenom_def, hη]

private lemma abs_nsfdDenom_sub_le {η k : ℝ} (h : |η * k| ≤ 1) :
    |nsfdDenom η k - k| ≤ |η| * k ^ 2 := by
  by_cases hη : η = 0
  · simp [hη]
  · have hsub : nsfdDenom η k - k = (Real.exp (η * k) - 1 - η * k) / η := by
      rw [nsfdDenom_of_ne_zero hη]; field_simp
    have hsq : (η * k) ^ 2 / |η| = |η| * k ^ 2 := by
      rw [mul_pow, ← sq_abs, sq, mul_assoc, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hη)]
    rw [hsub, abs_div, ← hsq]
    exact div_le_div_of_nonneg_right (Real.abs_exp_sub_one_sub_id_le h) (abs_nonneg η)

/-- As the stabilization parameter `η → 0`, `nsfdDenom η k` converges to the step size `k`. -/
theorem tendsto_nsfdDenom_zero (k : ℝ) :
    Tendsto (fun η ↦ nsfdDenom η k) (nhds 0) (nhds k) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun η ↦ |η| * k ^ 2) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ?_ ?_
  · have hc : ContinuousAt (fun η : ℝ ↦ |η * k|) 0 :=
      (continuous_id.mul continuous_const).abs.continuousAt
    filter_upwards [hc (by simpa using Iic_mem_nhds zero_lt_one)] with η hη
    simpa [Real.norm_eq_abs] using abs_nsfdDenom_sub_le hη
  · have hc : Continuous fun η : ℝ ↦ |η| * k ^ 2 := by fun_prop
    simpa using hc.tendsto 0

/-- For every stabilization parameter `η` and positive step size `k > 0`, `nsfdDenom η k > 0`. -/
theorem nsfdDenom_pos (η : ℝ) {k : ℝ} (hk : 0 < k) : 0 < nsfdDenom η k := by
  rcases lt_trichotomy η 0 with hη | rfl | hη
  · rw [nsfdDenom_of_ne_zero hη.ne]
    exact div_pos_of_neg_of_neg
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hη hk))) hη
  · simpa using hk
  · rw [nsfdDenom_of_ne_zero hη.ne']
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hη hk))) hη

/-- Asymptotic consistency `φ(k) - k = O(k^2)` as `k → 0` for every stabilization parameter `η`. -/
theorem isBigO_nsfdDenom_sub_id (η : ℝ) :
    Asymptotics.IsBigO (nhds 0) (fun k ↦ nsfdDenom η k - k) (fun k ↦ k ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|η|, ?_⟩
  have hc : ContinuousAt (fun k : ℝ ↦ |η * k|) 0 :=
    (continuous_const.mul continuous_id).abs.continuousAt
  filter_upwards [hc (by simpa using Iic_mem_nhds zero_lt_one)] with k hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  exact abs_nsfdDenom_sub_le hk

/-! ### Semi-implicit NSFD discretization and sequential rational update -/

/-- Relational specification of one semi-implicit NSFD step from `x = (s^n, e^n, i^n, r^n, d^n)`
to `xNext = (s^{n+1}, e^{n+1}, i^{n+1}, r^{n+1}, d^{n+1})` with denominator `φk`. -/
def IsImplicitNSFDStep (β σ γ μ α φk : ℝ)
    (x xNext : EuclideanSpace ℝ (Fin 5)) : Prop :=
  (xNext 0 - x 0) / φk = -β * (xNext 0 * x 2 / (1 - x 4)) + α * x 3 ∧
    (xNext 1 - x 1) / φk = β * (xNext 0 * x 2 / (1 - x 4)) - σ * xNext 1 ∧
    (xNext 2 - x 2) / φk = σ * xNext 1 - (γ + μ) * xNext 2 ∧
    (xNext 3 - x 3) / φk = γ * xNext 2 - α * xNext 3 ∧
    xNext 4 = 1 - xNext 0 - xNext 1 - xNext 2 - xNext 3

@[simp]
theorem isImplicitNSFDStep_iff {β σ γ μ α φk : ℝ} {x xNext : EuclideanSpace ℝ (Fin 5)} :
    IsImplicitNSFDStep β σ γ μ α φk x xNext ↔
      (xNext 0 - x 0) / φk = -β * (xNext 0 * x 2 / (1 - x 4)) + α * x 3 ∧
        (xNext 1 - x 1) / φk = β * (xNext 0 * x 2 / (1 - x 4)) - σ * xNext 1 ∧
        (xNext 2 - x 2) / φk = σ * xNext 1 - (γ + μ) * xNext 2 ∧
        (xNext 3 - x 3) / φk = γ * xNext 2 - α * xNext 3 ∧
        xNext 4 = 1 - xNext 0 - xNext 1 - xNext 2 - xNext 3 := by rfl

/-- Explicit sequential rational NSFD update map sending `x = (s^n, e^n, i^n, r^n, d^n)` to
`(s^{n+1}, e^{n+1}, i^{n+1}, r^{n+1}, 1 - s^{n+1} - e^{n+1} - i^{n+1} - r^{n+1})`. -/
noncomputable def nsfdStep (β σ γ μ α φk : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  let sNext := (x 0 + α * φk * x 3) / (1 + β * φk * (x 2 / (1 - x 4)))
  let eNext := (x 1 + β * φk * (sNext * x 2 / (1 - x 4))) / (1 + σ * φk)
  let iNext := (x 2 + σ * φk * eNext) / (1 + (γ + μ) * φk)
  let rNext := (x 3 + γ * φk * iNext) / (1 + α * φk)
  mkCompartments sNext eNext iNext rNext (1 - sNext - eNext - iNext - rNext)

theorem nsfdStep_def (β σ γ μ α φk : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    nsfdStep β σ γ μ α φk x =
      let sNext := (x 0 + α * φk * x 3) / (1 + β * φk * (x 2 / (1 - x 4)))
      let eNext := (x 1 + β * φk * (sNext * x 2 / (1 - x 4))) / (1 + σ * φk)
      let iNext := (x 2 + σ * φk * eNext) / (1 + (γ + μ) * φk)
      let rNext := (x 3 + γ * φk * iNext) / (1 + α * φk)
      mkCompartments sNext eNext iNext rNext (1 - sNext - eNext - iNext - rNext) := by rfl

/-- Susceptible coordinate `s^{n+1}` of `nsfdStep`. -/
theorem nsfdStep_zero (β σ γ μ α φk : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    nsfdStep β σ γ μ α φk x 0 =
      (x 0 + α * φk * x 3) / (1 + β * φk * (x 2 / (1 - x 4))) := by simp [nsfdStep_def]

/-- Exposed coordinate `e^{n+1}` of `nsfdStep` in terms of `s^{n+1}`. -/
theorem nsfdStep_one (β σ γ μ α φk : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    nsfdStep β σ γ μ α φk x 1 =
      (x 1 + β * φk * (nsfdStep β σ γ μ α φk x 0 * x 2 / (1 - x 4))) / (1 + σ * φk) := by
  simp [nsfdStep_def]

/-- Infected coordinate `i^{n+1}` of `nsfdStep` in terms of `e^{n+1}`. -/
theorem nsfdStep_two (β σ γ μ α φk : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    nsfdStep β σ γ μ α φk x 2 =
      (x 2 + σ * φk * nsfdStep β σ γ μ α φk x 1) / (1 + (γ + μ) * φk) := by simp [nsfdStep_def]

/-- Recovered coordinate `r^{n+1}` of `nsfdStep` in terms of `i^{n+1}`. -/
theorem nsfdStep_three (β σ γ μ α φk : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    nsfdStep β σ γ μ α φk x 3 =
      (x 3 + γ * φk * nsfdStep β σ γ μ α φk x 2) / (1 + α * φk) := by simp [nsfdStep_def]

/-- Deceased coordinate `d^{n+1}` of `nsfdStep` enforced by discrete unit-sum conservation. -/
theorem nsfdStep_four (β σ γ μ α φk : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    nsfdStep β σ γ μ α φk x 4 =
      1 - nsfdStep β σ γ μ α φk x 0 - nsfdStep β σ γ μ α φk x 1 -
        nsfdStep β σ γ μ α φk x 2 - nsfdStep β σ γ μ α φk x 3 := by simp [nsfdStep_def]

private lemma nsfd_denom_zero_pos {β φk : ℝ} (hβ : 0 < β) (hφ : 0 < φk)
    {x : EuclideanSpace ℝ (Fin 5)} (hx2 : 0 ≤ x 2) (hx4 : x 4 < 1) :
    0 < 1 + β * φk * (x 2 / (1 - x 4)) := by
  linarith [mul_nonneg (mul_nonneg hβ.le hφ.le) (div_nonneg hx2 (sub_pos.mpr hx4).le)]

/-- Under admissible epidemic parameters (`β, σ, γ, μ > 0`, `α ≥ 0`), `φk > 0`, and any state `x`
with `x 2 ≥ 0` and `x 4 < 1`, all four sequential denominators are strictly positive and `nsfdStep`
is the unique solution of `IsImplicitNSFDStep`. -/
theorem isImplicitNSFDStep_iff_eq_nsfdStep {β σ γ μ α φk : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 ≤ α) (hφ : 0 < φk)
    {x xNext : EuclideanSpace ℝ (Fin 5)} (hx2 : 0 ≤ x 2) (hx4 : x 4 < 1) :
    IsImplicitNSFDStep β σ γ μ α φk x xNext ↔ xNext = nsfdStep β σ γ μ α φk x := by
  have hd0 : 0 < 1 + β * φk * (x 2 / (1 - x 4)) := nsfd_denom_zero_pos hβ hφ hx2 hx4
  have hd1 : 0 < 1 + σ * φk := add_pos zero_lt_one (mul_pos hσ hφ)
  have hd2 : 0 < 1 + (γ + μ) * φk := add_pos zero_lt_one (mul_pos (add_pos hγ hμ) hφ)
  have hd3 : 0 < 1 + α * φk := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα hφ.le)
  have hφne : φk ≠ 0 := hφ.ne'
  constructor
  · rintro ⟨heq0, heq1, heq2, heq3, heq4⟩
    have hs : xNext 0 = nsfdStep β σ γ μ α φk x 0 := by
      rw [nsfdStep_zero, eq_div_iff hd0.ne']; rw [div_eq_iff hφne, mul_div_assoc] at heq0; linarith
    have he : xNext 1 = nsfdStep β σ γ μ α φk x 1 := by
      rw [nsfdStep_one, ← hs, eq_div_iff hd1.ne']; rw [div_eq_iff hφne] at heq1; linarith
    have hi : xNext 2 = nsfdStep β σ γ μ α φk x 2 := by
      rw [nsfdStep_two, ← he, eq_div_iff hd2.ne']; rw [div_eq_iff hφne] at heq2; linarith
    have hr : xNext 3 = nsfdStep β σ γ μ α φk x 3 := by
      rw [nsfdStep_three, ← hi, eq_div_iff hd3.ne']; rw [div_eq_iff hφne] at heq3; linarith
    exact compartment_ext hs he hi hr (by rw [nsfdStep_four, heq4, hs, he, hi, hr])
  · rintro rfl
    rw [isImplicitNSFDStep_iff]
    refine ⟨?_, ?_, ?_, ?_, nsfdStep_four β σ γ μ α φk x⟩
    · rw [div_eq_iff hφne, mul_div_assoc]
      linarith [(eq_div_iff hd0.ne').mp (nsfdStep_zero β σ γ μ α φk x)]
    · rw [div_eq_iff hφne]; linarith [(eq_div_iff hd1.ne').mp (nsfdStep_one β σ γ μ α φk x)]
    · rw [div_eq_iff hφne]; linarith [(eq_div_iff hd2.ne').mp (nsfdStep_two β σ γ μ α φk x)]
    · rw [div_eq_iff hφne]; linarith [(eq_div_iff hd3.ne').mp (nsfdStep_three β σ γ μ α φk x)]

/-- The sequential update `nsfdStep` satisfies `IsImplicitNSFDStep` whenever `x 2 ≥ 0` and
`x 4 < 1`. -/
theorem nsfdStep_isImplicitNSFDStep {β σ γ μ α φk : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 ≤ α) (hφ : 0 < φk)
    {x : EuclideanSpace ℝ (Fin 5)} (hx2 : 0 ≤ x 2) (hx4 : x 4 < 1) :
    IsImplicitNSFDStep β σ γ μ α φk x (nsfdStep β σ γ μ α φk x) := by
  exact (isImplicitNSFDStep_iff_eq_nsfdStep hβ hσ hγ hμ hα hφ hx2 hx4).mpr rfl

/-! ### Conservation, living-compartment positivity, balance law, and simplex invariance -/

/-- Discrete total-population conservation: the five coordinates of `nsfdStep` always sum to `1`. -/
@[simp]
theorem totalPop_nsfdStep (β σ γ μ α φk : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    totalPop (nsfdStep β σ γ μ α φk x) = 1 := by
  simp only [nsfdStep_def, totalPop_mkCompartments]; ring

/-- Living-population fraction after one NSFD step equals `1 - d^{n+1}`. -/
theorem livingPop_nsfdStep (β σ γ μ α φk : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    livingPop (nsfdStep β σ γ μ α φk x) = 1 - nsfdStep β σ γ μ α φk x 4 := by
  rw [livingPop_eq_totalPop_sub_deceased, totalPop_nsfdStep]

/-- All four living compartments (`s^{n+1}, e^{n+1}, i^{n+1}, r^{n+1}`, indices `j ≠ 4`) are
nonnegative after one NSFD step from any state `x ∈ simplexDelta`. -/
theorem nsfdStep_living_nonneg {β σ γ μ α φk : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 ≤ α) (hφ : 0 < φk)
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ simplexDelta) {j : Fin 5} (hj : j ≠ 4) :
    0 ≤ nsfdStep β σ γ μ α φk x j := by
  rcases mem_simplexDelta_iff.mp hx with ⟨hnn, -, hx4⟩
  have hs : 0 ≤ nsfdStep β σ γ μ α φk x 0 := by
    rw [nsfdStep_zero]
    exact div_nonneg (add_nonneg (hnn 0) (mul_nonneg (mul_nonneg hα hφ.le) (hnn 3)))
      (nsfd_denom_zero_pos hβ hφ (hnn 2) hx4).le
  have he : 0 ≤ nsfdStep β σ γ μ α φk x 1 := by
    rw [nsfdStep_one]
    have hinc := mul_nonneg (mul_nonneg hβ.le hφ.le)
      (div_nonneg (mul_nonneg hs (hnn 2)) (sub_pos.mpr hx4).le)
    exact div_nonneg (add_nonneg (hnn 1) hinc) (add_pos zero_lt_one (mul_pos hσ hφ)).le
  have hi : 0 ≤ nsfdStep β σ γ μ α φk x 2 := by
    rw [nsfdStep_two]
    exact div_nonneg (add_nonneg (hnn 2) (mul_nonneg (mul_nonneg hσ.le hφ.le) he))
      (add_pos zero_lt_one (mul_pos (add_pos hγ hμ) hφ)).le
  have hr : 0 ≤ nsfdStep β σ γ μ α φk x 3 := by
    rw [nsfdStep_three]
    exact div_nonneg (add_nonneg (hnn 3) (mul_nonneg (mul_nonneg hγ.le hφ.le) hi))
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα hφ.le)).le
  fin_cases j
  · exact hs
  · exact he
  · exact hi
  · exact hr
  · exact absurd rfl hj

/-- Strict positivity of the living population is preserved by one NSFD step from `simplexDelta`. -/
theorem livingPop_nsfdStep_pos {β σ γ μ α φk : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 ≤ α) (hφ : 0 < φk)
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ simplexDelta) :
    0 < livingPop (nsfdStep β σ γ μ α φk x) := by
  have hLpos := mem_livingPosDomain_iff.mp (simplexDelta_subset_livingPosDomain hx)
  rw [livingPop_def] at hLpos ⊢
  have hnn' (j : Fin 5) (hj : j ≠ 4) := nsfdStep_living_nonneg hβ hσ hγ hμ hα hφ hx hj
  have hs := hnn' 0 (by decide); have he := hnn' 1 (by decide)
  have hi := hnn' 2 (by decide); have hr := hnn' 3 (by decide)
  rcases mem_simplexDelta_iff.mp hx with ⟨hnn, -, hx4⟩
  by_contra hle
  have hs0 : nsfdStep β σ γ μ α φk x 0 = 0 := by linarith
  have he0 : nsfdStep β σ γ μ α φk x 1 = 0 := by linarith
  have hi0 : nsfdStep β σ γ μ α φk x 2 = 0 := by linarith
  have hr0 : nsfdStep β σ γ μ α φk x 3 = 0 := by linarith
  have hnum0 := (div_eq_zero_iff.mp (nsfdStep_zero β σ γ μ α φk x ▸ hs0)).resolve_right
    (nsfd_denom_zero_pos hβ hφ (hnn 2) hx4).ne'
  have hnum1 := (div_eq_zero_iff.mp (nsfdStep_one β σ γ μ α φk x ▸ he0)).resolve_right
    (add_pos zero_lt_one (mul_pos hσ hφ)).ne'
  have hnum2 := (div_eq_zero_iff.mp (nsfdStep_two β σ γ μ α φk x ▸ hi0)).resolve_right
    (add_pos zero_lt_one (mul_pos (add_pos hγ hμ) hφ)).ne'
  have hnum3 := (div_eq_zero_iff.mp (nsfdStep_three β σ γ μ α φk x ▸ hr0)).resolve_right
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα hφ.le)).ne'
  rw [hs0, zero_mul, zero_div, mul_zero, add_zero] at hnum1
  rw [he0, mul_zero, add_zero] at hnum2; rw [hi0, mul_zero, add_zero] at hnum3
  nlinarith [hnn 0, hnn 1, hnn 2, hnn 3, mul_nonneg hα hφ.le]

/-- After one NSFD step from `simplexDelta`, the deceased fraction satisfies `d^{n+1} < 1`. -/
theorem nsfdStep_four_lt_one {β σ γ μ α φk : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 ≤ α) (hφ : 0 < φk)
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ simplexDelta) :
    nsfdStep β σ γ μ α φk x 4 < 1 := by
  linarith [livingPop_nsfdStep β σ γ μ α φk x, livingPop_nsfdStep_pos hβ hσ hγ hμ hα hφ hx]

/-- Exact deceased-compartment balance law: for `x ∈ simplexDelta`,
`d^{n+1} - d^n = φk μ i^{n+1} - φk α (r^n - r^{n+1})`. -/
theorem nsfdStep_four_sub {β σ γ μ α φk : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 ≤ α) (hφ : 0 < φk)
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ simplexDelta) :
    nsfdStep β σ γ μ α φk x 4 - x 4 =
      φk * μ * nsfdStep β σ γ μ α φk x 2 - φk * α * (x 3 - nsfdStep β σ γ μ α φk x 3) := by
  have hmem := mem_simplexDelta_iff.mp hx
  rcases (isImplicitNSFDStep_iff.mp
    (nsfdStep_isImplicitNSFDStep hβ hσ hγ hμ hα hφ (hmem.1 2) hmem.2.2)) with ⟨h0, h1, h2, h3, h4⟩
  rw [div_eq_iff hφ.ne'] at h0 h1 h2 h3
  have htot : x 0 + x 1 + x 2 + x 3 + x 4 = 1 := by rw [← totalPop_def]; exact hmem.2.1
  linarith

/-- Sharp necessary and sufficient condition for one NSFD step from `x ∈ simplexDelta` to remain in
`simplexDelta`: `φk α (r^n - r^{n+1}) ≤ d^n + φk μ i^{n+1}`. -/
theorem nsfdStep_mem_simplexDelta_iff {β σ γ μ α φk : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 ≤ α) (hφ : 0 < φk)
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ simplexDelta) :
    nsfdStep β σ γ μ α φk x ∈ simplexDelta ↔
      φk * α * (x 3 - nsfdStep β σ γ μ α φk x 3) ≤ x 4 + φk * μ * nsfdStep β σ γ μ α φk x 2 := by
  rw [mem_simplexDelta_iff]
  have hbal := nsfdStep_four_sub hβ hσ hγ hμ hα hφ hx
  refine ⟨fun ⟨hnn, _, _⟩ ↦ by linarith [hnn 4], fun hineq ↦ ⟨fun j ↦ ?_,
    totalPop_nsfdStep β σ γ μ α φk x, nsfdStep_four_lt_one hβ hσ hγ hμ hα hφ hx⟩⟩
  by_cases hj : j = 4
  · subst hj; linarith
  · exact nsfdStep_living_nonneg hβ hσ hγ hμ hα hφ hx hj

/-- When `α = 0` (permanent immunity), the deceased fraction is nondecreasing across every NSFD
step on `simplexDelta` for any positive denominator `φk > 0`. -/
theorem le_nsfdStep_four_of_alpha_zero {β σ γ μ φk : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hφ : 0 < φk)
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ simplexDelta) :
    x 4 ≤ nsfdStep β σ γ μ 0 φk x 4 := by
  linarith [nsfdStep_four_sub hβ hσ hγ hμ le_rfl hφ hx, mul_nonneg (mul_pos hφ hμ).le
    (nsfdStep_living_nonneg hβ hσ hγ hμ le_rfl hφ hx (by decide : (2 : Fin 5) ≠ 4))]

/-- Unconditional forward invariance of `simplexDelta` under `nsfdStep` when `α = 0` (permanent
immunity), valid for all admissible rates `β, σ, γ, μ > 0` and all step denominators `φk > 0`. -/
theorem nsfdStep_mem_simplexDelta_of_alpha_zero {β σ γ μ φk : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hφ : 0 < φk)
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ simplexDelta) :
    nsfdStep β σ γ μ 0 φk x ∈ simplexDelta := by
  rw [nsfdStep_mem_simplexDelta_iff hβ hσ hγ hμ le_rfl hφ hx]
  linarith [(mem_simplexDelta_iff.mp hx).1 4, mul_nonneg (mul_pos hφ hμ).le
    (nsfdStep_living_nonneg hβ hσ hγ hμ le_rfl hφ hx (by decide : (2 : Fin 5) ≠ 4))]

/-- Discrete NSFD trajectory `x^n = (nsfdStep β σ γ μ α φk)^[n] x₀` starting from `x₀`. -/
noncomputable def nsfdTrajectory (β σ γ μ α φk : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 5)) (n : ℕ) : EuclideanSpace ℝ (Fin 5) :=
  (nsfdStep β σ γ μ α φk)^[n] x₀

@[simp]
theorem nsfdTrajectory_zero (β σ γ μ α φk : ℝ) (x₀ : EuclideanSpace ℝ (Fin 5)) :
    nsfdTrajectory β σ γ μ α φk x₀ 0 = x₀ := by rfl

/-- One-step recurrence for `nsfdTrajectory`. -/
theorem nsfdTrajectory_succ (β σ γ μ α φk : ℝ) (x₀ : EuclideanSpace ℝ (Fin 5)) (n : ℕ) :
    nsfdTrajectory β σ γ μ α φk x₀ (n + 1) =
      nsfdStep β σ γ μ α φk (nsfdTrajectory β σ γ μ α φk x₀ n) := by
  exact Function.iterate_succ_apply' (nsfdStep β σ γ μ α φk) n x₀

/-- Every iterate of `nsfdTrajectory` with permanent immunity `α = 0` remains in `simplexDelta` for
all `n : ℕ` and all positive step denominators `φk > 0`. -/
theorem nsfdTrajectory_mem_simplexDelta_of_alpha_zero {β σ γ μ φk : ℝ}
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hφ : 0 < φk)
    {x₀ : EuclideanSpace ℝ (Fin 5)} (hx₀ : x₀ ∈ simplexDelta) (n : ℕ) :
    nsfdTrajectory β σ γ μ 0 φk x₀ n ∈ simplexDelta := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    rw [nsfdTrajectory_succ]; exact nsfdStep_mem_simplexDelta_of_alpha_zero hβ hσ hγ hμ hφ ih

/-! ### First-order dynamical consistency with `normalizedField` -/

private lemma tendsto_of_coord {α : Type*} {l : Filter α}
    {f : α → EuclideanSpace ℝ (Fin 5)} {y : EuclideanSpace ℝ (Fin 5)}
    (h : ∀ j : Fin 5, Tendsto (fun a ↦ f a j) l (nhds (y j))) :
    Tendsto f l (nhds y) :=
  (PiLp.continuous_toLp 2 fun _ : Fin 5 ↦ ℝ).tendsto y.ofLp |>.comp (tendsto_pi_nhds.mpr h)

private lemma tendsto_nsfd_rat {l : Filter ℝ} {φ u : ℝ → ℝ} {a b c d : ℝ}
    (hφ : Tendsto φ l (nhds 0)) (hu : Tendsto u l (nhds b)) :
    Tendsto (fun k ↦ (a + d * φ k * u k) / (1 + c * φ k)) l (nhds a) := by
  have hnum : Tendsto (fun k ↦ a + d * φ k * u k) l (nhds a) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul hφ).mul hu)
  have hden : Tendsto (fun k ↦ 1 + c * φ k) l (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hφ)
  simpa [Pi.div_def] using hnum.div hden one_ne_zero

/-- First-order consistency of the NSFD discretization with the continuous normalized SEIRSD vector
field: for any `x ∈ simplexDelta`, `(nsfdDenom η k)⁻¹ • (nsfdStep ... (nsfdDenom η k) x - x)`
converges to `normalizedField β σ γ μ α x` as `k → 0⁺`. -/
theorem tendsto_nsfdStep_slope_normalizedField {β σ γ μ α : ℝ} (η : ℝ)
    (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 ≤ α)
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ simplexDelta) :
    Tendsto (fun k ↦ (nsfdDenom η k)⁻¹ • (nsfdStep β σ γ μ α (nsfdDenom η k) x - x))
      (nhdsWithin 0 (Ioi 0)) (nhds (normalizedField β σ γ μ α x)) := by
  have hmem := mem_simplexDelta_iff.mp hx
  let step (k : ℝ) := nsfdStep β σ γ μ α (nsfdDenom η k) x
  have hφ : Tendsto (fun k : ℝ ↦ nsfdDenom η k) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    by_cases hη : η = 0
    · simp only [hη, nsfdDenom_zero_left]; exact continuous_id.tendsto 0
    · simp only [nsfdDenom_of_ne_zero hη]
      simpa using (by fun_prop : Continuous fun k : ℝ ↦ (Real.exp (η * k) - 1) / η).tendsto 0
  have hc0 : Tendsto (fun k ↦ step k 0) (nhdsWithin 0 (Ioi 0)) (nhds (x 0)) := by
    simp only [step, nsfdStep_zero, show ∀ φ : ℝ, β * φ * (x 2 / (1 - x 4)) =
      β * (x 2 / (1 - x 4)) * φ from fun φ ↦ by ring]
    exact tendsto_nsfd_rat hφ (tendsto_const_nhds (x := x 3))
  have hc1 : Tendsto (fun k ↦ step k 1) (nhdsWithin 0 (Ioi 0)) (nhds (x 1)) := by
    simp only [step, nsfdStep_one]
    exact tendsto_nsfd_rat hφ ((hc0.mul tendsto_const_nhds).div_const (1 - x 4))
  have hc2 : Tendsto (fun k ↦ step k 2) (nhdsWithin 0 (Ioi 0)) (nhds (x 2)) := by
    simp only [step, nsfdStep_two]; exact tendsto_nsfd_rat hφ hc1
  have hc3 : Tendsto (fun k ↦ step k 3) (nhdsWithin 0 (Ioi 0)) (nhds (x 3)) := by
    simp only [step, nsfdStep_three]; exact tendsto_nsfd_rat hφ hc2
  have himp (k : ℝ) (hk : 0 < k) :=
    nsfdStep_isImplicitNSFDStep hβ hσ hγ hμ hα (nsfdDenom_pos η hk) (hmem.1 2) hmem.2.2
  refine tendsto_of_coord fun j ↦ ?_
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, inv_mul_eq_div]
  fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [normalizedField_zero]
    refine (((tendsto_const_nhds (x := -β)).mul ((hc0.mul tendsto_const_nhds).div_const _)).add
      tendsto_const_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk using (himp k hk).1.symm
  · rw [normalizedField_one]
    refine (((tendsto_const_nhds (x := β)).mul ((hc0.mul tendsto_const_nhds).div_const _)).sub
      ((tendsto_const_nhds (x := σ)).mul hc1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk using (himp k hk).2.1.symm
  · rw [normalizedField_two]
    refine (((tendsto_const_nhds (x := σ)).mul hc1).sub
      ((tendsto_const_nhds (x := γ + μ)).mul hc2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk using (himp k hk).2.2.1.symm
  · rw [normalizedField_three]
    refine (((tendsto_const_nhds (x := γ)).mul hc2).sub
      ((tendsto_const_nhds (x := α)).mul hc3)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk using (himp k hk).2.2.2.1.symm
  · rw [normalizedField_four]
    have ht := ((tendsto_const_nhds (x := μ)).mul hc2).sub
      ((tendsto_const_nhds (x := α)).mul ((tendsto_const_nhds (x := x 3)).sub hc3))
    rw [sub_self, mul_zero, sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hpos := nsfdDenom_pos η hk
    rw [eq_div_iff hpos.ne']; linarith [nsfdStep_four_sub hβ hσ hγ hμ hα hpos hx]

/-! ### Rational counterexample to unconditional `simplexDelta` invariance when `α > 0` -/

/-- Under the representative Mpox rates `β = 0.25`, `σ = 0.13`, `γ = 0.052`, `μ = 0.005` with
`α = 0.1 > 0` and step `φ(k) = nsfdDenom 0 (1 / 100) = 0.01 > 0`, the admissible initial state
`x₀ = (0.499998, 0.000001, 0.000001, 0.5, 0) ∈ simplexDelta` yields `d^1 < 0` and leaves `Δ`. -/
theorem nsfdStep_deceased_neg_counterexample :
    let x₀ := mkCompartments (499998 / 1000000) (1 / 1000000) (1 / 1000000) (1 / 2) 0
    IsAdmissibleInitial x₀ ∧ x₀ ∈ simplexDelta ∧
      nsfdStep (25 / 100) (13 / 100) (52 / 1000) (5 / 1000) (1 / 10)
        (nsfdDenom 0 (1 / 100)) x₀ 4 < 0 ∧
      nsfdStep (25 / 100) (13 / 100) (52 / 1000) (5 / 1000) (1 / 10)
        (nsfdDenom 0 (1 / 100)) x₀ ∉ simplexDelta := by
  dsimp only
  set x₀ := mkCompartments (499998 / 1000000) (1 / 1000000) (1 / 1000000) (1 / 2) 0
  have hadm : IsAdmissibleInitial x₀ := by
    rw [isAdmissibleInitial_iff]
    simp only [x₀, mkCompartments_zero, mkCompartments_one, mkCompartments_two,
      mkCompartments_three, mkCompartments_four]; norm_num
  have hmem : x₀ ∈ simplexDelta := by
    rw [mem_simplexDelta_iff]
    refine ⟨fun j ↦ hadm.coord_nonneg j, ?_, ?_⟩ <;>
      simp only [x₀, totalPop_mkCompartments, mkCompartments_four] <;> norm_num
  have hneg : nsfdStep (25 / 100) (13 / 100) (52 / 1000) (5 / 1000) (1 / 10)
      (nsfdDenom 0 (1 / 100)) x₀ 4 < 0 := by
    simp only [nsfdDenom_zero_left, nsfdStep_four, nsfdStep_three, nsfdStep_two, nsfdStep_one,
      nsfdStep_zero, x₀, mkCompartments_zero, mkCompartments_one, mkCompartments_two,
      mkCompartments_three, mkCompartments_four]; norm_num
  exact ⟨hadm, hmem, hneg, fun hc ↦ by linarith [(mem_simplexDelta_iff.mp hc).1 4]⟩

end Papers.arxiv_2606_15201
