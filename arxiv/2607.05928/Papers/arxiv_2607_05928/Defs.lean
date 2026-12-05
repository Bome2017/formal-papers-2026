module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Reversed
   inequality of the Herbst-type and the related Euler-Lagrange system", arXiv:2607.05928,
   https://arxiv.org/abs/2607.05928. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.05928/README.md.
-/

public import PaperLib.MeasureTheory.Function.ReverseHolder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Definitions for Reversed Herbst Inequality and Related Euler–Lagrange Systems

Core definitions, canonical carrier predicates, critical Sobolev-type exponent relations, and API
lemmas for `arXiv:2607.05928v1` (*Reversed inequality of the Herbst-type and the related
Euler–Lagrange system* by Tiantian Zhou and Yutian Lei), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.05928».IsReversedHerbstCritical`, `negConjugate`, `IsReversedELCritical`,
  `IsHerbstCritical`: Sobolev-type scaling conditions and conjugate exponent dictionary.
- `Papers.«arxiv-2607.05928».herbstPotential`, `realHerbstPotential`,
  `reversedHerbstBestConstant`: the weighted potential operator $V_\alpha(h)$ and sharp variational
  infimum $C_{n,\alpha,p,q'}$.
- `Papers.«arxiv-2607.05928».MemLocLpTop`, `IsRadiallySymmetric`, `IsRadiallyDecreasingOn`:
  local essential boundedness $L_{\mathrm{loc}}^\infty(\Omega)$ and radial symmetry/monotonicity on
  `EuclideanSpace ℝ (Fin n)`.
- `Papers.«arxiv-2607.05928».IsReversedHerbstELSolutionOn`, `IsPositiveEntireSolution`,
  `IsHerbstSystemSolution`, `IsHerbstSuperSolution`, `IsHerbstSubSolution`: pointwise integral
  system, super-solution, and lower-solution predicates guarded against non-integrable junk values,
  with Bochner integral equivalences.
- `Papers.«arxiv-2607.05928».remark_steinWeiss_zero_weight_excluded`,
  `remark_holder_conjugate_neg_product`: algebraic observations from the introductory remark.

## Source correspondence

- `20246.tex` (`arXiv:2607.05928v1`):
  - `\label{CRI}` (`L323-325`): `IsReversedHerbstCritical`.
  - Remark 1 (`L334-349`): `remark_steinWeiss_zero_weight_excluded`,
    `remark_holder_conjugate_neg_product`.
  - `V_\alpha` and `\label{cc1}` (`L353-360`): `herbstPotential`, `realHerbstPotential`,
    `negConjugate`, `reversedHerbstBestConstant`.
  - `\label{j3}` and `\label{105}` (`L390-411`): `IsReversedHerbstELSolutionOn`,
    `IsPositiveEntireSolution`, `IsReversedELCritical`.
  - `\label{j8}` and `\label{serrin}` (`L440-480`): `IsHerbstSystemSolution`,
    `IsHerbstSuperSolution`, `IsHerbstSubSolution`, `IsHerbstCritical`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_05928

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

/-! ### Part 1: Critical Sobolev-type conditions and introductory remark -/

/-- The Sobolev-type scaling relation `1 / p + 1 / q' - 2 * α / (q' * n) = 1` for the reversed
Herbst inequality on `ℝⁿ`. -/
def IsReversedHerbstCritical (n : ℕ) (α p q' : ℝ) : Prop :=
  1 / p + 1 / q' - 2 * α / (q' * (n : ℝ)) = 1

/-- Definitional unfolding of `IsReversedHerbstCritical`. -/
theorem isReversedHerbstCritical_def (n : ℕ) (α p q' : ℝ) :
    IsReversedHerbstCritical n α p q' = (1 / p + 1 / q' - 2 * α / (q' * (n : ℝ)) = 1) := by rfl

@[simp, grind =]
theorem isReversedHerbstCritical_iff (n : ℕ) (α p q' : ℝ) :
    IsReversedHerbstCritical n α p q' ↔ 1 / p + 1 / q' - 2 * α / (q' * (n : ℝ)) = 1 := by rfl

/-- The negative Hölder conjugate `q = (1 - 1 / q')⁻¹` associated to `q' ∈ (0, 1)`, satisfying
`1 / q + 1 / q' = 1`. -/
def negConjugate (q' : ℝ) : ℝ := (1 - 1 / q')⁻¹

/-- Definitional unfolding of `negConjugate`. -/
theorem negConjugate_def (q' : ℝ) : negConjugate q' = (1 - 1 / q')⁻¹ := by rfl

@[simp]
theorem negConjugate_apply (q' : ℝ) : negConjugate q' = (1 - 1 / q')⁻¹ := by rfl

/-- For `q' ∈ (0, 1)`, `negConjugate q'` is strictly negative. -/
theorem negConjugate_neg {q' : ℝ} (hq'0 : 0 < q') (hq'1 : q' < 1) : negConjugate q' < 0 := by
  rw [negConjugate_def, inv_lt_zero]
  linarith [(one_lt_div hq'0).2 hq'1]

/-- Reciprocal conjugate relation `1 / negConjugate q' + 1 / q' = 1`. -/
theorem one_div_negConjugate_add (q' : ℝ) :
    1 / negConjugate q' + 1 / q' = 1 := by
  rw [negConjugate_def, one_div, inv_inv]
  ring

/-- Any `q` satisfying `1 / q + 1 / q' = 1` equals `negConjugate q'`. -/
theorem eq_negConjugate_of_one_div_add {q q' : ℝ} (hqq' : 1 / q + 1 / q' = 1) :
    q = negConjugate q' := by
  have h1q : 1 / q = 1 - 1 / q' := by linarith
  rw [negConjugate_def, ← h1q, one_div, inv_inv]

/-- Positivity of the kernel exponent `α / q' - n > 0` when `q' ∈ (0, 1)` and `n < α`. -/
theorem alpha_div_q'_sub_n_pos {n : ℕ} {α q' : ℝ} (hq'0 : 0 < q') (hq'1 : q' < 1)
    (hα : (n : ℝ) < α) : 0 < α / q' - (n : ℝ) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hα0 : 0 < α := hn0.trans_lt hα
  have hgt : α < α / q' := by
    rw [lt_div_iff₀ hq'0]
    nlinarith
  linarith

/-- Under `IsReversedHerbstCritical`, `n < α` implies `1 + α / (n * q') < 1 / p`. -/
theorem one_add_alpha_div_lt_one_div_p {n : ℕ} {α p q' : ℝ} (hn : 1 ≤ n) (hq'0 : 0 < q')
    (hα : (n : ℝ) < α) (hcri : IsReversedHerbstCritical n α p q') :
    1 + α / ((n : ℝ) * q') < 1 / p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcri' : 1 / p + 1 / q' - 2 * α / (q' * (n : ℝ)) = 1 :=
    (isReversedHerbstCritical_iff n α p q').1 hcri
  have h1p : 1 / p = 1 - 1 / q' + 2 * α / (q' * (n : ℝ)) := by linarith
  have hdiff : (1 - 1 / q' + 2 * α / (q' * (n : ℝ))) - (1 + α / ((n : ℝ) * q')) =
      (α - (n : ℝ)) / (q' * (n : ℝ)) := by
    field_simp [hq'0.ne', hn_pos.ne']
    ring
  have hpos : 0 < (α - (n : ℝ)) / (q' * (n : ℝ)) :=
    div_pos (sub_pos.2 hα) (mul_pos hq'0 hn_pos)
  linarith

/-- Under `IsReversedHerbstCritical` and `q' ∈ (0, 1)`, one has `n < 2 * p * α / q'`. -/
theorem n_lt_two_mul_p_mul_alpha_div_q' {n : ℕ} {α p q' : ℝ} (hn : 1 ≤ n) (hp0 : 0 < p)
    (hq'0 : 0 < q') (hq'1 : q' < 1) (hcri : IsReversedHerbstCritical n α p q') :
    (n : ℝ) < 2 * p * α / q' := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcri' : 1 / p + 1 / q' - 2 * α / (q' * (n : ℝ)) = 1 :=
    (isReversedHerbstCritical_iff n α p q').1 hcri
  have h1q : 0 < 1 / q' - 1 := sub_pos.2 ((one_lt_div hq'0).2 hq'1)
  have hlt : 1 / p < 2 * α / (q' * (n : ℝ)) := by linarith
  rw [div_lt_div_iff₀ hp0 (mul_pos hq'0 hn_pos)] at hlt
  rw [lt_div_iff₀ hq'0]
  linarith

/-- The Sobolev-type critical relation `1 / (p₁ - 1) + 1 / (p₂ - 1) = 2 * β / n - 1` for the
reversed Herbst Euler–Lagrange system. -/
def IsReversedELCritical (n : ℕ) (β p₁ p₂ : ℝ) : Prop :=
  1 / (p₁ - 1) + 1 / (p₂ - 1) = 2 * β / (n : ℝ) - 1

/-- Definitional unfolding of `IsReversedELCritical`. -/
theorem isReversedELCritical_def (n : ℕ) (β p₁ p₂ : ℝ) :
    IsReversedELCritical n β p₁ p₂ = (1 / (p₁ - 1) + 1 / (p₂ - 1) = 2 * β / (n : ℝ) - 1) := by rfl

@[simp, grind =]
theorem isReversedELCritical_iff (n : ℕ) (β p₁ p₂ : ℝ) :
    IsReversedELCritical n β p₁ p₂ ↔ 1 / (p₁ - 1) + 1 / (p₂ - 1) = 2 * β / (n : ℝ) - 1 := by rfl

/-- Equivalence of `IsReversedHerbstCritical` and `IsReversedELCritical` under the Euler–Lagrange
change of exponents `p₁ = 1 / (1 - q')`, `p₂ = 1 / (1 - p)`, `β = α / q'`. -/
theorem isReversedHerbstCritical_iff_el {n : ℕ} {α p q' : ℝ} (hn : 1 ≤ n)
    (hp0 : 0 < p) (hp1 : p < 1) (hq'0 : 0 < q') (hq'1 : q' < 1) :
    IsReversedHerbstCritical n α p q' ↔
      IsReversedELCritical n (α / q') (1 / (1 - q')) (1 / (1 - p)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1q : 1 - q' ≠ 0 := sub_ne_zero.2 hq'1.ne'
  have h1p : 1 - p ≠ 0 := sub_ne_zero.2 hp1.ne'
  simp only [isReversedHerbstCritical_iff, isReversedELCritical_iff]
  have hp1_eq : 1 / (1 / (1 - q') - 1) = 1 / q' - 1 := by field_simp [h1q, hq'0.ne']; ring
  have hp2_eq : 1 / (1 / (1 - p) - 1) = 1 / p - 1 := by field_simp [h1p, hp0.ne']; ring
  have hb_eq : 2 * (α / q') / (n : ℝ) = 2 * α / (q' * (n : ℝ)) := by
    field_simp [hq'0.ne', hn0]
  rw [hp1_eq, hp2_eq, hb_eq]
  constructor <;> intro h <;> linarith

/-- The Sobolev/Serrin critical relation `1 / (q₁ + 1) + 1 / (q₂ + 1) = 1` for the Herbst-type
system. -/
def IsHerbstCritical (q₁ q₂ : ℝ) : Prop :=
  1 / (q₁ + 1) + 1 / (q₂ + 1) = 1

/-- Definitional unfolding of `IsHerbstCritical`. -/
theorem isHerbstCritical_def (q₁ q₂ : ℝ) :
    IsHerbstCritical q₁ q₂ = (1 / (q₁ + 1) + 1 / (q₂ + 1) = 1) := by rfl

@[simp, grind =]
theorem isHerbstCritical_iff (q₁ q₂ : ℝ) :
    IsHerbstCritical q₁ q₂ ↔ 1 / (q₁ + 1) + 1 / (q₂ + 1) = 1 := by rfl

/-- For `q₁ > -1` and `q₂ > -1` (in particular for `q₁, q₂ > 0`), `IsHerbstCritical q₁ q₂` is
equivalent to `q₁ * q₂ = 1`. -/
theorem isHerbstCritical_iff_mul_eq_one {q₁ q₂ : ℝ} (hq₁ : -1 < q₁) (hq₂ : -1 < q₂) :
    IsHerbstCritical q₁ q₂ ↔ q₁ * q₂ = 1 := by
  have h1 : q₁ + 1 ≠ 0 := by linarith
  have h2 : q₂ + 1 ≠ 0 := by linarith
  rw [isHerbstCritical_iff]
  field_simp [h1, h2]
  constructor <;> intro h <;> linarith

/-- Introductory Remark (i): under the reversed Stein–Weiss hypotheses `r, s > 0`, `λ < 0`,
`-n(1-r)/r < α`, `-n(1-s)/s < β`, and `1/r + 1/s + (λ + α + β)/n = 2`, the intervals
`(-n(1-r)/r, -n(1-r)/r - λ)` and `(-n(1-s)/s, -n(1-s)/s - λ)` are nonempty and contain `α` and
`β` respectively, so when `max r s < n / (n - λ)` neither `α = 0` nor `β = 0` is admissible. -/
theorem remark_steinWeiss_zero_weight_excluded {n : ℕ} {r s lam α β : ℝ} (hn : 1 ≤ n)
    (hr0 : 0 < r) (hs0 : 0 < s) (hlam : lam < 0)
    (hα_lo : -(n : ℝ) * (1 - r) / r < α)
    (hβ_lo : -(n : ℝ) * (1 - s) / s < β)
    (hsbv4 : 1 / r + 1 / s + (lam + α + β) / (n : ℝ) = 2) :
    -(n : ℝ) * (1 - r) / r < -(n : ℝ) * (1 - r) / r - lam ∧
      α < -(n : ℝ) * (1 - r) / r - lam ∧ β < -(n : ℝ) * (1 - s) / s - lam ∧
      (max r s < (n : ℝ) / ((n : ℝ) - lam) → α ≠ 0 ∧ β ≠ 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum : α + β = (-(n : ℝ) * (1 - r) / r) + (-(n : ℝ) * (1 - s) / s) - lam := by
    have h1 : (n : ℝ) * (1 / r + 1 / s + (lam + α + β) / (n : ℝ) - 2) = 0 := by
      rw [hsbv4, sub_self, mul_zero]
    have h2 : (n : ℝ) * (1 / r + 1 / s + (lam + α + β) / (n : ℝ) - 2) =
        α + β - (-(n : ℝ) * (1 - r) / r) - (-(n : ℝ) * (1 - s) / s) + lam := by
      field_simp [hr0.ne', hs0.ne', hn_pos.ne']
      ring
    linarith
  have hα_ub : α < -(n : ℝ) * (1 - r) / r - lam := by linarith
  have hβ_ub : β < -(n : ℝ) * (1 - s) / s - lam := by linarith
  have hlam' : 0 < -lam := neg_pos.2 hlam
  refine ⟨by linarith [hlam'], hα_ub, hβ_ub, fun hmax ↦ ⟨?_, ?_⟩⟩
  · have hr_lt : r < (n : ℝ) / ((n : ℝ) - lam) := (le_max_left r s).trans_lt hmax
    have hden : 0 < (n : ℝ) - lam := by linarith
    rw [lt_div_iff₀ hden] at hr_lt
    have hneg : -(n : ℝ) * (1 - r) / r - lam < 0 := by
      rw [sub_lt_zero, div_lt_iff₀ hr0]
      nlinarith
    exact (hα_ub.trans hneg).ne
  · have hs_lt : s < (n : ℝ) / ((n : ℝ) - lam) := (le_max_right r s).trans_lt hmax
    have hden : 0 < (n : ℝ) - lam := by linarith
    rw [lt_div_iff₀ hden] at hs_lt
    have hneg : -(n : ℝ) * (1 - s) / s - lam < 0 := by
      rw [sub_lt_zero, div_lt_iff₀ hs0]
      nlinarith
    exact (hβ_ub.trans hneg).ne

/-- Introductory Remark (ii): if `p ∈ (0, 1)` and `1 / p + 1 / q' = 1`, then `p * q' < 0`. -/
theorem remark_holder_conjugate_neg_product {p q' : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : 1 / p + 1 / q' = 1) : p * q' < 0 := by
  have hq' : q' = negConjugate p := eq_negConjugate_of_one_div_add (by linarith)
  rw [hq']
  exact mul_neg_of_pos_of_neg hp0 (negConjugate_neg hp0 hp1)

/-! ### Part 2: Weighted Herbst potential $V_\alpha$ and sharp constant $C_{n,\alpha,p,q'}$ -/

/-- The weighted Herbst potential operator
`V_α(h)(x) = ∫⁻ y, ‖x - y‖^{α/q' - n} h(y) ‖y‖^{α/q'} dy` on `ℝⁿ`. -/
def herbstPotential (n : ℕ) (α q' : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∫⁻ y : EuclideanSpace ℝ (Fin n),
    ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) * h y * ENNReal.ofReal (‖y‖ ^ (α / q'))

/-- Definitional unfolding of `herbstPotential`. -/
theorem herbstPotential_def (n : ℕ) (α q' : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    herbstPotential n α q' h = fun x ↦ ∫⁻ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) * h y * ENNReal.ofReal (‖y‖ ^ (α / q')) := by
  rfl

@[simp, grind =]
theorem herbstPotential_apply (n : ℕ) (α q' : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin n)) :
    herbstPotential n α q' h x = ∫⁻ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (‖x - y‖ ^ (α / q' - (n : ℝ))) * h y * ENNReal.ofReal (‖y‖ ^ (α / q')) := by
  rfl

/-- Measurability of `herbstPotential n α q' h` for measurable `h`. -/
theorem measurable_herbstPotential {n : ℕ} (α q' : ℝ) {h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hh : Measurable h) : Measurable (herbstPotential n α q' h) := by
  unfold herbstPotential
  have hm1 : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (‖p.1 - p.2‖ ^ (α / q' - (n : ℝ))) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_fst.sub continuous_snd).norm.measurable).pow_const _)
  have hm2 : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ h p.2 :=
    hh.comp measurable_snd
  have hm3 : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (‖p.2‖ ^ (α / q')) :=
    ENNReal.measurable_ofReal.comp ((continuous_snd.norm.measurable).pow_const _)
  exact ((hm1.mul hm2).mul hm3).lintegral_prod_right'

/-- Congruence of `herbstPotential` under `volume`-a.e. equality. -/
theorem herbstPotential_congr_ae {n : ℕ} (α q' : ℝ) {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (h : h₁ =ᵐ[volume] h₂) (x : EuclideanSpace ℝ (Fin n)) :
    herbstPotential n α q' h₁ x = herbstPotential n α q' h₂ x := by
  simp only [herbstPotential_apply]
  exact lintegral_congr_ae (h.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Almost-everywhere measurability of `herbstPotential` for `volume`-a.e. measurable `h`. -/
theorem aemeasurable_herbstPotential {n : ℕ} (α q' : ℝ) {h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hh : AEMeasurable h volume) : AEMeasurable (herbstPotential n α q' h) volume := by
  have heq : herbstPotential n α q' h = herbstPotential n α q' (hh.mk h) :=
    funext (herbstPotential_congr_ae α q' hh.ae_eq_mk)
  rw [heq]
  exact (measurable_herbstPotential α q' hh.measurable_mk).aemeasurable

/-- Real-input weighted Herbst potential `V_α(h)` on `ℝⁿ`. -/
def realHerbstPotential (n : ℕ) (α q' : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  herbstPotential n α q' (fun y ↦ ENNReal.ofReal (h y)) x

/-- Definitional unfolding of `realHerbstPotential`. -/
theorem realHerbstPotential_def (n : ℕ) (α q' : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    realHerbstPotential n α q' h = herbstPotential n α q' (fun y ↦ ENNReal.ofReal (h y)) := by rfl

@[simp, grind =]
theorem realHerbstPotential_apply (n : ℕ) (α q' : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    realHerbstPotential n α q' h x =
      herbstPotential n α q' (fun y ↦ ENNReal.ofReal (h y)) x := by rfl

/-- Almost-everywhere measurability of `realHerbstPotential` for `volume`-a.e. measurable `h`. -/
theorem aemeasurable_realHerbstPotential {n : ℕ} (α q' : ℝ) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : AEMeasurable h volume) : AEMeasurable (realHerbstPotential n α q' h) volume :=
  aemeasurable_herbstPotential α q' (ENNReal.measurable_ofReal.comp_aemeasurable hh)

/-- The sharp variational constant
`C_{n,α,p,q'} = inf { ‖V_α(h)‖_{L^q(ℝⁿ)} : h ≥ 0, ‖h‖_{L^p(ℝⁿ)} = 1 }` (`1 / q + 1 / q' = 1`). -/
def reversedHerbstBestConstant (n : ℕ) (α p q' : ℝ) : ℝ≥0∞ :=
  ⨅ (h : EuclideanSpace ℝ (Fin n) → ℝ) (_ : AEMeasurable h volume) (_ : ∀ x, 0 ≤ h x)
    (_ : realSignedLpNorm h p volume = 1),
    signedLpNorm (realHerbstPotential n α q' h) (negConjugate q') volume

/-- Definitional unfolding of `reversedHerbstBestConstant`. -/
theorem reversedHerbstBestConstant_def (n : ℕ) (α p q' : ℝ) :
    reversedHerbstBestConstant n α p q' =
      ⨅ (h : EuclideanSpace ℝ (Fin n) → ℝ) (_ : AEMeasurable h volume) (_ : ∀ x, 0 ≤ h x)
        (_ : realSignedLpNorm h p volume = 1),
        signedLpNorm (realHerbstPotential n α q' h) (negConjugate q') volume := by rfl

/-- Upper bound on `reversedHerbstBestConstant` from any normalized nonnegative test function. -/
theorem reversedHerbstBestConstant_le {n : ℕ} {α p q' : ℝ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_meas : AEMeasurable h volume) (hh_nn : ∀ x, 0 ≤ h x)
    (hh_norm : realSignedLpNorm h p volume = 1) :
    reversedHerbstBestConstant n α p q' ≤
      signedLpNorm (realHerbstPotential n α q' h) (negConjugate q') volume := by
  rw [reversedHerbstBestConstant_def]
  exact iInf₂_le_of_le h hh_meas (iInf₂_le hh_nn hh_norm)

/-! ### Part 3: Local essential boundedness $L_{\mathrm{loc}}^\infty$ and radial predicates -/

/-- Membership in $L_{\mathrm{loc}}^\infty(s)$ on `EuclideanSpace ℝ (Fin n)`: `u` has finite
essential supremum (`MemLp u ⊤`) on every compact subset `K ⊆ s`. -/
def MemLocLpTop {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ s → MemLp u ⊤ (volume.restrict K)

/-- Definitional unfolding of `MemLocLpTop`. -/
theorem memLocLpTop_def {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemLocLpTop s u =
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ s →
        MemLp u ⊤ (volume.restrict K)) := by rfl

@[simp, grind =]
theorem memLocLpTop_iff {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemLocLpTop s u ↔
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ s →
        MemLp u ⊤ (volume.restrict K) := by rfl

/-- Every function continuous on `s` belongs to `MemLocLpTop s`. -/
theorem MemLocLpTop.of_continuousOn {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u s) : MemLocLpTop s u := by
  rw [memLocLpTop_iff]
  intro K hK hKs
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · obtain ⟨x₀, _, hmax⟩ :=
      hK.exists_isMaxOn hKne (continuous_norm.comp_continuousOn (hu.mono hKs))
    refine memLp_top_of_bound ((hu.mono hKs).aestronglyMeasurable hK.measurableSet) ‖u x₀‖ ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hmax hx

/-- Every function in `MemLocLpTop s` is almost everywhere bounded on each compact `K ⊆ s`. -/
theorem MemLocLpTop.exists_ae_bound {n : ℕ} {s K : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLocLpTop s u) (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂(volume.restrict K), ‖u x‖ ≤ M := by
  have hm : MemLp u ⊤ (volume.restrict K) := (memLocLpTop_iff s u).1 hu K hK hKs
  refine ⟨(eLpNormEssSup u (volume.restrict K)).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume.restrict K)] with x hx
  have htop : eLpNormEssSup u (volume.restrict K) ≠ ⊤ := by
    have hlt := hm.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable] at hlt
    exact hlt.ne
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop,
    ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  simpa [eNorm_eq_nnNorm] using hx

/-- Every `u` in `MemLocLpTop Set.univ` is `volume`-a.e. strongly measurable on `ℝⁿ`. -/
theorem MemLocLpTop.aestronglyMeasurable_univ {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLocLpTop Set.univ u) : AEStronglyMeasurable u volume := by
  have hcover : (⋃ k : ℕ, closedBall (0 : EuclideanSpace ℝ (Fin n)) (k + 1 : ℝ)) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_closedBall, dist_zero_right, mem_univ, iff_true]
    exact ⟨⌈‖x‖⌉₊, by linarith [Nat.le_ceil ‖x‖]⟩
  rw [← Measure.restrict_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))),
    ← hcover, aestronglyMeasurable_iUnion_iff]
  intro k
  exact ((memLocLpTop_iff _ u).1 hu _ (isCompact_closedBall _ _)
    (subset_univ _)).aestronglyMeasurable

/-- Every `u` in `MemLocLpTop {0}ᶜ` (`n ≥ 1`) is `volume`-a.e. strongly measurable on `ℝⁿ`. -/
theorem MemLocLpTop.aestronglyMeasurable_compl_zero {n : ℕ} (hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLocLpTop {(0 : EuclideanSpace ℝ (Fin n))}ᶜ u) : AEStronglyMeasurable u volume := by
  have : NeZero n := ⟨by omega⟩
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ closedBall 0 (k + 1 : ℝ) ∩ {x | ((k : ℝ) + 1)⁻¹ ≤ ‖x‖}
  have hA_comp : ∀ k, IsCompact (A k) := fun k ↦
    (isCompact_closedBall 0 (k + 1 : ℝ)).inter_right (isClosed_le continuous_const continuous_norm)
  have hA_sub : ∀ k, A k ⊆ {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := fun k x hx ↦ by
    simp only [mem_compl_iff, mem_singleton_iff]
    rintro rfl
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
    have hle : ((k : ℝ) + 1)⁻¹ ≤ 0 := by simpa using hx.2
    linarith
  have hcover : (⋃ k : ℕ, A k) = {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨k, hx⟩
      exact hA_sub k hx
    · intro hx0
      rw [mem_compl_iff, mem_singleton_iff] at hx0
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖⁻¹
      let k : ℕ := max ⌈‖x‖⌉₊ m
      refine ⟨k, Set.mem_inter ?_ ?_⟩
      · rw [mem_closedBall, dist_zero_right]
        have h1 : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil ‖x‖
        have h2 : (⌈‖x‖⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left ⌈‖x‖⌉₊ m
        linarith
      · rw [mem_ofPred_eq]
        have hkm : (m : ℝ) < (k : ℝ) + 1 := by
          have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right ⌈‖x‖⌉₊ m
          linarith
        exact inv_le_of_inv_le₀ hx_pos (hm.trans hkm).le
  have hCompl : AEStronglyMeasurable u (volume.restrict {(0 : EuclideanSpace ℝ (Fin n))}ᶜ) := by
    rw [← hcover, aestronglyMeasurable_iUnion_iff]
    intro k
    exact ((memLocLpTop_iff _ u).1 hu (A k) (hA_comp k) (hA_sub k)).aestronglyMeasurable
  have hrest : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ = volume :=
    Measure.restrict_eq_self_of_ae_mem ((volume : Measure (EuclideanSpace ℝ (Fin n))).ae_ne 0)
  rwa [hrest] at hCompl

/-- Radial symmetry of `u : ℝⁿ → ℝ`: `u x = u y` whenever `‖x‖ = ‖y‖`. -/
def IsRadiallySymmetric {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ = ‖y‖ → u x = u y

@[simp, grind =]
theorem isRadiallySymmetric_iff {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRadiallySymmetric u ↔ ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ = ‖y‖ → u x = u y := by rfl

/-- Radial nonincreasing monotonicity of `u : ℝⁿ → ℝ` on a domain `s`: `u y ≤ u x` whenever
`x, y ∈ s` and `‖x‖ ≤ ‖y‖`. -/
def IsRadiallyDecreasingOn {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ‖x‖ ≤ ‖y‖ → u y ≤ u x

@[simp, grind =]
theorem isRadiallyDecreasingOn_iff {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRadiallyDecreasingOn s u ↔ ∀ x ∈ s, ∀ y ∈ s, ‖x‖ ≤ ‖y‖ → u y ≤ u x := by rfl

/-! ### Part 4: Pointwise Euler–Lagrange and Herbst integral system predicates -/

/-- Positive solution of the reversed Herbst Euler–Lagrange system on `ℝⁿ \ {0}` belonging to
$L_{\mathrm{loc}}^\infty(\mathbb{R}^n \setminus \{0\})$. -/
def IsReversedHerbstELSolutionOn (n : ℕ) (β p₁ p₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x, x ≠ 0 → 0 < u x) ∧
    (∀ x, x ≠ 0 → 0 < v x) ∧
    MemLocLpTop {(0 : EuclideanSpace ℝ (Fin n))}ᶜ u ∧
    MemLocLpTop {(0 : EuclideanSpace ℝ (Fin n))}ᶜ v ∧
    (∀ x, x ≠ 0 → ENNReal.ofReal (u x) =
      ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖x - y‖ ^ (β - (n : ℝ)) * v y ^ (-p₂) * ‖y‖ ^ β)) ∧
    (∀ x, x ≠ 0 → ENNReal.ofReal (v x) =
      ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖x - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁) * ‖x‖ ^ β))

/-- Definitional unfolding of `IsReversedHerbstELSolutionOn`. -/
theorem isReversedHerbstELSolutionOn_def (n : ℕ) (β p₁ p₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsReversedHerbstELSolutionOn n β p₁ p₂ u v ↔
      (∀ x, x ≠ 0 → 0 < u x) ∧
      (∀ x, x ≠ 0 → 0 < v x) ∧
      MemLocLpTop {(0 : EuclideanSpace ℝ (Fin n))}ᶜ u ∧
      MemLocLpTop {(0 : EuclideanSpace ℝ (Fin n))}ᶜ v ∧
      (∀ x, x ≠ 0 → ENNReal.ofReal (u x) =
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖x - y‖ ^ (β - (n : ℝ)) * v y ^ (-p₂) * ‖y‖ ^ β)) ∧
      (∀ x, x ≠ 0 → ENNReal.ofReal (v x) =
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖x - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁) * ‖x‖ ^ β)) := by rfl

/-- Positive entire solution of the reversed Herbst Euler–Lagrange system on `ℝⁿ`: `u, v` belong to
$L_{\mathrm{loc}}^\infty(\mathbb{R}^n)$, `u > 0` on `ℝⁿ`, `v > 0` on `ℝⁿ \ {0}`, `v 0 = 0`, and
`(u, v)` solves the integral system pointwise on `ℝⁿ`. -/
def IsPositiveEntireSolution (n : ℕ) (β p₁ p₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x, 0 < u x) ∧
    (∀ x, x ≠ 0 → 0 < v x) ∧
    v 0 = 0 ∧
    MemLocLpTop Set.univ u ∧
    MemLocLpTop Set.univ v ∧
    (∀ x, ENNReal.ofReal (u x) =
      ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖x - y‖ ^ (β - (n : ℝ)) * v y ^ (-p₂) * ‖y‖ ^ β)) ∧
    (∀ x, ENNReal.ofReal (v x) =
      ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖x - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁) * ‖x‖ ^ β))

/-- Definitional unfolding of `IsPositiveEntireSolution`. -/
theorem isPositiveEntireSolution_def (n : ℕ) (β p₁ p₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPositiveEntireSolution n β p₁ p₂ u v ↔
      (∀ x, 0 < u x) ∧
      (∀ x, x ≠ 0 → 0 < v x) ∧
      v 0 = 0 ∧
      MemLocLpTop Set.univ u ∧
      MemLocLpTop Set.univ v ∧
      (∀ x, ENNReal.ofReal (u x) =
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖x - y‖ ^ (β - (n : ℝ)) * v y ^ (-p₂) * ‖y‖ ^ β)) ∧
      (∀ x, ENNReal.ofReal (v x) =
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖x - y‖ ^ (β - (n : ℝ)) * u y ^ (-p₁) * ‖x‖ ^ β)) := by rfl

/-- Positive pointwise solution `(u, v)` of the Herbst-type integral system on `ℝⁿ \ {0}`. -/
def IsHerbstSystemSolution (n : ℕ) (γ q₁ q₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x, x ≠ 0 → 0 < u x) ∧
    (∀ x, x ≠ 0 → 0 < v x) ∧
    (∀ x, x ≠ 0 → ENNReal.ofReal (u x) =
      ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (v y ^ q₂ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ))) ∧
    (∀ x, x ≠ 0 → ENNReal.ofReal (v x) =
      ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ)))

/-- Definitional unfolding of `IsHerbstSystemSolution`. -/
theorem isHerbstSystemSolution_def (n : ℕ) (γ q₁ q₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsHerbstSystemSolution n γ q₁ q₂ u v ↔
      (∀ x, x ≠ 0 → 0 < u x) ∧
      (∀ x, x ≠ 0 → 0 < v x) ∧
      (∀ x, x ≠ 0 → ENNReal.ofReal (u x) =
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (v y ^ q₂ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ))) ∧
      (∀ x, x ≠ 0 → ENNReal.ofReal (v x) =
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ))) := by rfl

/-- Positive super-solution `(u, v)` of the Herbst-type integral system on `ℝⁿ \ {0}` with
constants `c₁, c₂`. -/
def IsHerbstSuperSolution (n : ℕ) (γ q₁ q₂ c₁ c₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x, x ≠ 0 → 0 < u x) ∧
    (∀ x, x ≠ 0 → 0 < v x) ∧
    (∀ x, x ≠ 0 → ENNReal.ofReal c₁ *
        (∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (v y ^ q₂ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ))) ≤
      ENNReal.ofReal (u x)) ∧
    (∀ x, x ≠ 0 → ENNReal.ofReal c₂ *
        (∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ))) ≤
      ENNReal.ofReal (v x))

/-- Definitional unfolding of `IsHerbstSuperSolution`. -/
theorem isHerbstSuperSolution_def (n : ℕ) (γ q₁ q₂ c₁ c₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsHerbstSuperSolution n γ q₁ q₂ c₁ c₂ u v ↔
      (∀ x, x ≠ 0 → 0 < u x) ∧
      (∀ x, x ≠ 0 → 0 < v x) ∧
      (∀ x, x ≠ 0 → ENNReal.ofReal c₁ *
          (∫⁻ y : EuclideanSpace ℝ (Fin n),
            ENNReal.ofReal (v y ^ q₂ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ))) ≤
        ENNReal.ofReal (u x)) ∧
      (∀ x, x ≠ 0 → ENNReal.ofReal c₂ *
          (∫⁻ y : EuclideanSpace ℝ (Fin n),
            ENNReal.ofReal (u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ))) ≤
        ENNReal.ofReal (v x)) := by rfl

/-- Every exact positive solution of the Herbst-type system is a positive super-solution with
`c₁ = 1` and `c₂ = 1`. -/
theorem IsHerbstSystemSolution.to_superSolution {n : ℕ} {γ q₁ q₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hsol : IsHerbstSystemSolution n γ q₁ q₂ u v) :
    IsHerbstSuperSolution n γ q₁ q₂ 1 1 u v := by
  rw [isHerbstSystemSolution_def] at hsol
  rw [isHerbstSuperSolution_def]
  rcases hsol with ⟨hu, hv, heq1, heq2⟩
  refine ⟨hu, hv, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp [heq1 x hx]
  · simp [heq2 x hx]

/-- Positive lower solution `(u, v)` of the Herbst-type integral system on `ℝⁿ \ {0}` with
constants `c₁, c₂`, requiring integrability of both kernel integrals at every `x ≠ 0`. -/
def IsHerbstSubSolution (n : ℕ) (γ q₁ q₂ c₁ c₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x, x ≠ 0 → 0 < u x) ∧
    (∀ x, x ≠ 0 → 0 < v x) ∧
    (∀ x, x ≠ 0 →
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        v y ^ q₂ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ)) volume ∧
      u x ≤ c₁ * ∫ y : EuclideanSpace ℝ (Fin n),
        v y ^ q₂ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ)) ∧
    (∀ x, x ≠ 0 →
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ)) volume ∧
      v x ≤ c₂ * ∫ y : EuclideanSpace ℝ (Fin n),
        u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ))

/-- Definitional unfolding of `IsHerbstSubSolution`. -/
theorem isHerbstSubSolution_def (n : ℕ) (γ q₁ q₂ c₁ c₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsHerbstSubSolution n γ q₁ q₂ c₁ c₂ u v ↔
      (∀ x, x ≠ 0 → 0 < u x) ∧
      (∀ x, x ≠ 0 → 0 < v x) ∧
      (∀ x, x ≠ 0 →
        Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          v y ^ q₂ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ)) volume ∧
        u x ≤ c₁ * ∫ y : EuclideanSpace ℝ (Fin n),
          v y ^ q₂ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ)) ∧
      (∀ x, x ≠ 0 →
        Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ)) volume ∧
        v x ≤ c₂ * ∫ y : EuclideanSpace ℝ (Fin n),
          u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ)) := by rfl

/-- Equivalence between `ENNReal.ofReal val = ∫⁻ y, ENNReal.ofReal (F y)` and Bochner integrability
plus `val = ∫ y, F y` for an a.e.-nonnegative, a.e.-measurable real integrand `F` and `0 ≤ val`. -/
theorem ofReal_eq_lintegral_ofReal_iff_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ} {val : ℝ} (hval : 0 ≤ val) (hF_meas : AEMeasurable F μ) (hF_nn : 0 ≤ᵐ[μ] F) :
    ENNReal.ofReal val = (∫⁻ y, ENNReal.ofReal (F y) ∂μ) ↔
      Integrable F μ ∧ val = ∫ y, F y ∂μ := by
  constructor
  · intro heq
    have hlt : ∫⁻ y, ENNReal.ofReal (F y) ∂μ < ⊤ := heq ▸ ENNReal.ofReal_lt_top
    have hint : Integrable F μ := ⟨hF_meas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal hF_nn]
      exact hlt⟩
    refine ⟨hint, ?_⟩
    have hof := ofReal_integral_eq_lintegral_ofReal hint hF_nn
    rw [← heq] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff hval (integral_nonneg_of_ae hF_nn)).1 hof.symm
  · rintro ⟨hint, rfl⟩
    exact ofReal_integral_eq_lintegral_ofReal hint hF_nn

end Papers.arxiv_2607_05928

end
