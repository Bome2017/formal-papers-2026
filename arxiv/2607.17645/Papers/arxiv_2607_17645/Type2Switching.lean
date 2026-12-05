module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Bîrdac, Alexandru Fikl, Eva
   Kaslik, Raluca Mureșan, "Macroscopic Multistability and Bifurcations in Theta-Neuron
   Networks with Distributed Delays", arXiv:2607.17645, https://arxiv.org/abs/2607.17645.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17645.DiracRootCount
public import Papers.arxiv_2607_17645.Type2DelayFree

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability Switching and Delay-Induced Stabilization for the Type 2 Center (Dirac Kernel)

Complete stability-switching (`κ > 0`) and delay-induced stabilization (`κ < 0`) theorems for the
type 2 delay-free center `z_c⋆` under the Dirac delay kernel, proved under standard Lean axioms
using the right-half-plane root-multiplicity formula from `DiracRootCount`.

## Main declarations

* `Papers.arxiv_2607_17645.diracCritDelay2_one_lt_of_ge_two`,
  `Papers.arxiv_2607_17645.diracCritDelay2_two_lt_three_iff`,
  `Papers.arxiv_2607_17645.diracCritDelay2_three_lt_of_ge_four`,
  `Papers.arxiv_2607_17645.diracCritDelay2_one_lt_two_iff`,
  `Papers.arxiv_2607_17645.diracCritDelay2_two_lt_of_ge_three`.
* `Papers.arxiv_2607_17645.type2SwitchPosKappa`,
  `Papers.arxiv_2607_17645.type2SwitchPosEta`,
  `Papers.arxiv_2607_17645.type2SwitchPosCurve`,
  `Papers.arxiv_2607_17645.type2SwitchPosCurve_iff`,
  `Papers.arxiv_2607_17645.type2SwitchPosCurve_pos_center`,
  `Papers.arxiv_2607_17645.type2SwitchNegKappa`,
  `Papers.arxiv_2607_17645.type2SwitchNegEta`,
  `Papers.arxiv_2607_17645.type2SwitchNegCurve`,
  `Papers.arxiv_2607_17645.type2SwitchNegCurve_iff`,
  `Papers.arxiv_2607_17645.type2SwitchNegCurve_neg_center`.
* `Papers.arxiv_2607_17645.type2_dirac_kappa_pos_stable_first`,
  `Papers.arxiv_2607_17645.type2_dirac_kappa_pos_unstable_between`,
  `Papers.arxiv_2607_17645.type2_dirac_kappa_pos_restabilization`,
  `Papers.arxiv_2607_17645.type2_dirac_kappa_pos_four_roots_after_tau3`,
  `Papers.arxiv_2607_17645.type2_dirac_kappa_pos_regain_stability_iff`,
  `Papers.arxiv_2607_17645.type2_dirac_kappa_neg_unstable_first`,
  `Papers.arxiv_2607_17645.type2_dirac_kappa_neg_stabilization`,
  `Papers.arxiv_2607_17645.type2_dirac_kappa_neg_stabilization_iff`.

## Source correspondence

* `article_theta.tex` (`arXiv:2607.17645`):
  Section 5.5.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Complex

namespace Papers.arxiv_2607_17645

private noncomputable abbrev diracTwo (a b τ : ℝ) (w : ℂ) : ℂ :=
  charDelta 2 a b (laplaceStieltjes diracRefMeasure) w τ

private lemma neg_one_pow_odd (k : ℕ) : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
  rw [pow_succ, pow_mul]; norm_num

private lemma neg_one_pow_even (k : ℕ) : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
  rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num

private lemma diracCritDelay2_odd_apply (a b : ℝ) (k : ℕ) :
    diracCritDelay2 a b (2 * k + 1) = ((2 * k + 1 : ℕ) : ℝ) * Real.pi / Real.sqrt (a + b) := by
  rw [diracCritDelay2_apply, neg_one_pow_odd]; norm_num [sub_neg_eq_add]

private lemma diracCritDelay2_even_apply (a b : ℝ) (k : ℕ) :
    diracCritDelay2 a b (2 * k + 2) = ((2 * k + 2 : ℕ) : ℝ) * Real.pi / Real.sqrt (a - b) := by
  rw [diracCritDelay2_apply, neg_one_pow_even]; norm_num

private lemma seqDelay_strictMono {c : ℝ} (hc : 0 < c) (shift : ℕ) :
    StrictMono (fun k : ℕ ↦ ((2 * k + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c) :=
  fun _ _ hij ↦ by
    dsimp only; rw [div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hc)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 2 * _ + shift < 2 * _ + shift))
      Real.pi_pos

/-! ### Part 2: Critical delay orderings and boundary curves `Γ_sw^{(2,±)}` -/

private lemma mul_pi_div_sqrt_lt_iff {c₁ c₂ x₁ x₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    c₁ * Real.pi / Real.sqrt x₁ < c₂ * Real.pi / Real.sqrt x₂ ↔ c₁ ^ 2 * x₂ < c₂ ^ 2 * x₁ := by
  rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hx₁) (Real.sqrt_pos.mpr hx₂)]
  have hpi : c₁ * Real.pi * Real.sqrt x₂ < c₂ * Real.pi * Real.sqrt x₁ ↔
      c₁ * Real.sqrt x₂ < c₂ * Real.sqrt x₁ :=
    ⟨fun h ↦ by nlinarith [Real.pi_pos], fun h ↦ by nlinarith [Real.pi_pos]⟩
  rw [hpi]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq := pow_lt_pow_left₀ h (by positivity) (by norm_num : 2 ≠ 0)
    rwa [mul_pow, mul_pow, Real.sq_sqrt hx₂.le, Real.sq_sqrt hx₁.le] at hsq
  · have hsq : (c₁ * Real.sqrt x₂) ^ 2 < (c₂ * Real.sqrt x₁) ^ 2 := by
      rwa [mul_pow, mul_pow, Real.sq_sqrt hx₂.le, Real.sq_sqrt hx₁.le]
    nlinarith [mul_nonneg hc₁ (Real.sqrt_nonneg x₂), mul_nonneg hc₂ (Real.sqrt_nonneg x₁)]

private lemma mul_pi_div_sqrt_le_iff {c₁ c₂ x₁ x₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    c₁ * Real.pi / Real.sqrt x₁ ≤ c₂ * Real.pi / Real.sqrt x₂ ↔ c₁ ^ 2 * x₂ ≤ c₂ ^ 2 * x₁ := by
  rw [← not_lt, ← not_lt, mul_pi_div_sqrt_lt_iff hc₂ hc₁ hx₂ hx₁]

private lemma diracCritDelay2_odd_lt_of_gt {a b : ℝ} (hb : 0 < b) (hab : b < a) {k n : ℕ}
    (hkn : 2 * k + 1 < n) : diracCritDelay2 a b (2 * k + 1) < diracCritDelay2 a b n := by
  have hsub : 0 < a - b := sub_pos.mpr hab; have hadd : 0 < a + b := by linarith
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [diracCritDelay2_odd_apply, show j + j = 2 * (j - 1) + 2 by omega,
      diracCritDelay2_even_apply,
      mul_pi_div_sqrt_lt_iff (by positivity) (by positivity) hadd hsub]
    have hlt : ((2 * k + 1 : ℕ) : ℝ) < ((2 * (j - 1) + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hsq : ((2 * k + 1 : ℕ) : ℝ) ^ 2 < ((2 * (j - 1) + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((2 * k + 1 : ℕ) : ℝ)]
  · rw [diracCritDelay2_odd_apply, diracCritDelay2_odd_apply]
    exact seqDelay_strictMono hadd 1 (by omega)

/-- For `0 < b < a`, the first critical delay `τ₁` is strictly smaller than `τ_n` for every
`n ≥ 2`. -/
theorem diracCritDelay2_one_lt_of_ge_two {a b : ℝ} (hb : 0 < b) (hab : b < a) {n : ℕ}
    (hn : 2 ≤ n) : diracCritDelay2 a b 1 < diracCritDelay2 a b n :=
  diracCritDelay2_odd_lt_of_gt hb hab (k := 0) (by omega)

/-- For `0 < b < a`, `τ₂ < τ₃` holds if and only if `13 b < 5 a`. -/
theorem diracCritDelay2_two_lt_three_iff {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    diracCritDelay2 a b 2 < diracCritDelay2 a b 3 ↔ 13 * b < 5 * a := by
  change diracCritDelay2 a b (2 * 0 + 2) < diracCritDelay2 a b (2 * 1 + 1) ↔ 13 * b < 5 * a
  rw [diracCritDelay2_even_apply, diracCritDelay2_odd_apply,
    mul_pi_div_sqrt_lt_iff (by positivity) (by positivity) (sub_pos.mpr hab) (by linarith)]
  push_cast; constructor <;> intro h <;> linarith

/-- For `0 < b < a`, `τ₃ < τ_n` holds for every `n ≥ 4`. -/
theorem diracCritDelay2_three_lt_of_ge_four {a b : ℝ} (hb : 0 < b) (hab : b < a) {n : ℕ}
    (hn : 4 ≤ n) : diracCritDelay2 a b 3 < diracCritDelay2 a b n :=
  diracCritDelay2_odd_lt_of_gt hb hab (k := 1) (by omega)

/-- For `b < 0` and `0 < a + b`, `τ₁ < τ₂` holds if and only if `-5 b < 3 a`. -/
theorem diracCritDelay2_one_lt_two_iff {a b : ℝ} (hb : b < 0) (hab : 0 < a + b) :
    diracCritDelay2 a b 1 < diracCritDelay2 a b 2 ↔ -5 * b < 3 * a := by
  change diracCritDelay2 a b (2 * 0 + 1) < diracCritDelay2 a b (2 * 0 + 2) ↔ -5 * b < 3 * a
  rw [diracCritDelay2_odd_apply, diracCritDelay2_even_apply,
    mul_pi_div_sqrt_lt_iff (by positivity) (by positivity) hab (by linarith)]
  push_cast; constructor <;> intro h <;> linarith

/-- For `b < 0` and `0 < a + b`, `τ₂ < τ_n` holds for every `n ≥ 3`. -/
theorem diracCritDelay2_two_lt_of_ge_three {a b : ℝ} (hb : b < 0) (hab : 0 < a + b) {n : ℕ}
    (hn : 3 ≤ n) : diracCritDelay2 a b 2 < diracCritDelay2 a b n := by
  have hsub : 0 < a - b := by linarith
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · change diracCritDelay2 a b (2 * 0 + 2) < diracCritDelay2 a b (k + k)
    rw [show k + k = 2 * (k - 1) + 2 by omega, diracCritDelay2_even_apply,
      diracCritDelay2_even_apply]
    exact seqDelay_strictMono hsub 2 (by omega)
  · change diracCritDelay2 a b (2 * 0 + 2) < diracCritDelay2 a b (2 * k + 1)
    rw [diracCritDelay2_even_apply, diracCritDelay2_odd_apply,
      mul_pi_div_sqrt_lt_iff (by positivity) (by positivity) hsub hab]
    have hge : (3 : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hn
    have hsq : (9 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
    push_cast; nlinarith

/-! ### Parametric boundary curves `Γ_sw^{(2,+)}` and `Γ_sw^{(2,-)}` -/

private lemma type2_ratio_curve_iff {η κ u p q : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) (hp : p ≠ 0) :
    IsType2Equilibrium η κ u ∧ p * b2Coeff κ u = q * a2Coeff u ↔
      κ = 4 * q * (1 - u) / (p * (1 + u) ^ 3 * (2 - u)) ∧
      η = (1 - u) ^ 2 * (p * (1 + u) * (2 - u) - 2 * q * (3 - u)) /
        (p * (1 + u) ^ 3 * (2 - u)) := by
  have h1u : 1 + u ≠ 0 := by linarith [hu.1]
  have h1mu : 1 - u ≠ 0 := by linarith [hu.2]
  have h2mu : 2 - u ≠ 0 := by linarith [hu.2]
  have hden : p * (1 + u) ^ 3 * (2 - u) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp (pow_ne_zero 3 h1u)) h2mu
  rw [isType2Equilibrium_iff_type2EquilFn hu, type2EquilFn_apply, a2Coeff_apply, b2Coeff_apply]
  refine ⟨fun ⟨hη, hrel⟩ ↦ ?_,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; constructor <;> (field_simp [hp, h1u, h2mu]; ring)⟩
  have hκ : κ = 4 * q * (1 - u) / (p * (1 + u) ^ 3 * (2 - u)) := by
    rw [eq_div_iff hden]
    have h1 : p * (κ * (1 - u ^ 2) * (2 - u)) * (1 + u) ^ 2 = q * (4 * (1 - u) ^ 2) := by
      have := congrArg (fun x ↦ x * (1 + u) ^ 2) hrel; field_simp [h1u] at this; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show
      (1 - u) * (κ * (p * (1 + u) ^ 3 * (2 - u)) - 4 * q * (1 - u)) = 0 by
        linear_combination h1)).resolve_left h1mu)
  exact ⟨hκ, by rw [← hη, hκ]; field_simp [hp, h1u, h2mu]; ring⟩

/-- Parametric `κ`-coordinate of `Γ_sw^{(2,+)}`: `κ(u) = 20 (1 - u) / (13 (1 + u)³ (2 - u))`. -/
noncomputable def type2SwitchPosKappa (u : ℝ) : ℝ := 20 * (1 - u) / (13 * (1 + u) ^ 3 * (2 - u))

lemma type2SwitchPosKappa_def :
    type2SwitchPosKappa = fun u ↦ 20 * (1 - u) / (13 * (1 + u) ^ 3 * (2 - u)) := by rfl

@[simp] lemma type2SwitchPosKappa_apply (u : ℝ) :
    type2SwitchPosKappa u = 20 * (1 - u) / (13 * (1 + u) ^ 3 * (2 - u)) := by rfl

/-- Parametric `η`-coordinate of `Γ_sw^{(2,+)}`:
`η(u) = -(1 - u)² (13 u² - 23 u + 4) / (13 (1 + u)³ (2 - u))`. -/
noncomputable def type2SwitchPosEta (u : ℝ) : ℝ :=
  -(1 - u) ^ 2 * (13 * u ^ 2 - 23 * u + 4) / (13 * (1 + u) ^ 3 * (2 - u))

lemma type2SwitchPosEta_def :
    type2SwitchPosEta =
      fun u ↦ -(1 - u) ^ 2 * (13 * u ^ 2 - 23 * u + 4) / (13 * (1 + u) ^ 3 * (2 - u)) := by rfl

@[simp] lemma type2SwitchPosEta_apply (u : ℝ) :
    type2SwitchPosEta u =
      -(1 - u) ^ 2 * (13 * u ^ 2 - 23 * u + 4) / (13 * (1 + u) ^ 3 * (2 - u)) := by rfl

/-- Positive-coupling stability-switching boundary curve `Γ_sw^{(2,+)} ⊆ ℝ × ℝ`. -/
def type2SwitchPosCurve : Set (ℝ × ℝ) :=
  {p | ∃ u ∈ Ioo (-1 : ℝ) 1, p = (type2SwitchPosKappa u, type2SwitchPosEta u)}

lemma type2SwitchPosCurve_def :
    type2SwitchPosCurve =
      {p | ∃ u ∈ Ioo (-1 : ℝ) 1, p = (type2SwitchPosKappa u, type2SwitchPosEta u)} := by rfl

@[simp] lemma mem_type2SwitchPosCurve_iff (p : ℝ × ℝ) :
    p ∈ type2SwitchPosCurve ↔
      ∃ u ∈ Ioo (-1 : ℝ) 1, p = (type2SwitchPosKappa u, type2SwitchPosEta u) := by rfl

/-- Parametric characterization of `Γ_sw^{(2,+)}`: for `u ∈ (-1, 1)`, `u` is a type 2 equilibrium
satisfying `13 b₂(κ, u) = 5 a₂(u)` iff `κ = type2SwitchPosKappa u` and `η = type2SwitchPosEta u`.
-/
theorem type2SwitchPosCurve_iff {η κ u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    IsType2Equilibrium η κ u ∧ 13 * b2Coeff κ u = 5 * a2Coeff u ↔
      κ = type2SwitchPosKappa u ∧ η = type2SwitchPosEta u := by
  rw [type2_ratio_curve_iff hu (by norm_num : (13 : ℝ) ≠ 0), type2SwitchPosKappa_apply,
    type2SwitchPosEta_apply]
  exact and_congr (by apply Eq.congr_right; ring) (by apply Eq.congr_right; ring)

/-- Every point on `Γ_sw^{(2,+)}` has `0 < κ` and is a delay-free type 2 center. -/
theorem type2SwitchPosCurve_pos_center {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    0 < type2SwitchPosKappa u ∧ IsDelayFreeType2Center (type2SwitchPosKappa u) u := by
  have : 0 < 1 + u := by linarith [hu.1]
  have : 0 < 1 - u := by linarith [hu.2]
  have : 0 < 2 - u := by linarith [hu.2]
  have hrel := ((type2SwitchPosCurve_iff (η := type2SwitchPosEta u)
    (κ := type2SwitchPosKappa u) hu).mpr ⟨rfl, rfl⟩).2
  have ha_pos : 0 < a2Coeff u := by rw [a2Coeff_apply]; positivity
  rw [isDelayFreeType2Center_iff]
  exact ⟨by rw [type2SwitchPosKappa_apply]; positivity, hu, by linarith⟩

/-- Parametric `κ`-coordinate of `Γ_sw^{(2,-)}`: `κ(u) = -12 (1 - u) / (5 (1 + u)³ (2 - u))`. -/
noncomputable def type2SwitchNegKappa (u : ℝ) : ℝ := -12 * (1 - u) / (5 * (1 + u) ^ 3 * (2 - u))

lemma type2SwitchNegKappa_def :
    type2SwitchNegKappa = fun u ↦ -12 * (1 - u) / (5 * (1 + u) ^ 3 * (2 - u)) := by rfl

@[simp] lemma type2SwitchNegKappa_apply (u : ℝ) :
    type2SwitchNegKappa u = -12 * (1 - u) / (5 * (1 + u) ^ 3 * (2 - u)) := by rfl

/-- Parametric `η`-coordinate of `Γ_sw^{(2,-)}`:
`η(u) = (1 - u)² (28 - u - 5 u²) / (5 (1 + u)³ (2 - u))`. -/
noncomputable def type2SwitchNegEta (u : ℝ) : ℝ :=
  (1 - u) ^ 2 * (28 - u - 5 * u ^ 2) / (5 * (1 + u) ^ 3 * (2 - u))

lemma type2SwitchNegEta_def :
    type2SwitchNegEta =
      fun u ↦ (1 - u) ^ 2 * (28 - u - 5 * u ^ 2) / (5 * (1 + u) ^ 3 * (2 - u)) := by rfl

@[simp] lemma type2SwitchNegEta_apply (u : ℝ) :
    type2SwitchNegEta u =
      (1 - u) ^ 2 * (28 - u - 5 * u ^ 2) / (5 * (1 + u) ^ 3 * (2 - u)) := by rfl

/-- Negative-coupling delay-induced stabilization boundary curve `Γ_sw^{(2,-)} ⊆ ℝ × ℝ`. -/
def type2SwitchNegCurve : Set (ℝ × ℝ) :=
  {p | ∃ u ∈ Ioo (-1 : ℝ) 1, p = (type2SwitchNegKappa u, type2SwitchNegEta u)}

lemma type2SwitchNegCurve_def :
    type2SwitchNegCurve =
      {p | ∃ u ∈ Ioo (-1 : ℝ) 1, p = (type2SwitchNegKappa u, type2SwitchNegEta u)} := by rfl

@[simp] lemma mem_type2SwitchNegCurve_iff (p : ℝ × ℝ) :
    p ∈ type2SwitchNegCurve ↔
      ∃ u ∈ Ioo (-1 : ℝ) 1, p = (type2SwitchNegKappa u, type2SwitchNegEta u) := by rfl

/-- Parametric characterization of `Γ_sw^{(2,-)}`: for `u ∈ (-1, 1)`, `u` is a type 2 equilibrium
satisfying `3 a₂(u) = -5 b₂(κ, u)` iff `κ = type2SwitchNegKappa u` and `η = type2SwitchNegEta u`.
-/
theorem type2SwitchNegCurve_iff {η κ u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    IsType2Equilibrium η κ u ∧ 3 * a2Coeff u = -5 * b2Coeff κ u ↔
      κ = type2SwitchNegKappa u ∧ η = type2SwitchNegEta u := by
  have heq : (3 * a2Coeff u = -5 * b2Coeff κ u) ↔ (5 * b2Coeff κ u = -3 * a2Coeff u) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq, type2_ratio_curve_iff hu (by norm_num : (5 : ℝ) ≠ 0), type2SwitchNegKappa_apply,
    type2SwitchNegEta_apply]
  exact and_congr (by apply Eq.congr_right; ring) (by apply Eq.congr_right; ring)

/-- Every point on `Γ_sw^{(2,-)}` has `κ < 0` and is a delay-free type 2 center. -/
theorem type2SwitchNegCurve_neg_center {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    type2SwitchNegKappa u < 0 ∧ IsDelayFreeType2Center (type2SwitchNegKappa u) u := by
  have : 0 < 1 + u := by linarith [hu.1]
  have : 0 < 1 - u := by linarith [hu.2]
  have h2mu : 0 < 2 - u := by linarith [hu.2]
  have hκ_neg : type2SwitchNegKappa u < 0 := by
    rw [type2SwitchNegKappa_apply]; exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have hb_neg : b2Coeff (type2SwitchNegKappa u) u < 0 := by
    rw [b2Coeff_apply, mul_assoc]
    exact mul_neg_of_neg_of_pos hκ_neg (mul_pos (by nlinarith [hu.1, hu.2]) h2mu)
  have ha_pos : 0 < a2Coeff u := by rw [a2Coeff_apply]; positivity
  rw [isDelayFreeType2Center_iff]; exact ⟨hκ_neg, hu, lt_trans hb_neg ha_pos⟩

/-! ### Stability switching and delay-induced stabilization for the type 2 center -/

private lemma cartesianCharDet_type2_dirac_eq {η κ z : ℝ} (heq : IsType2Equilibrium η κ z)
    (τ : ℝ) :
    (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ) =
      diracTwo (a2Coeff z) (b2Coeff κ z) τ := by
  ext s; rw [cartesianCharDet_type2_eq heq, type2CharDelta_def]

private lemma type2_center_coeffs_pos {κ z : ℝ} (hc : IsDelayFreeType2Center κ z) (hκ : 0 < κ) :
    0 < b2Coeff κ z ∧ b2Coeff κ z < a2Coeff z := by
  obtain ⟨hz, hab⟩ := (isDelayFreeType2Center_iff κ z).mp hc
  have : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have : 0 < 2 - z := by linarith [hz.2]
  exact ⟨by rw [b2Coeff_apply]; positivity, hab⟩

private lemma type2_center_coeffs_neg {κ z : ℝ} (hc : IsDelayFreeType2Center κ z) (hκ : κ < 0) :
    b2Coeff κ z < 0 ∧ 0 < a2Coeff z ∧ b2Coeff κ z < a2Coeff z := by
  obtain ⟨hz, hab⟩ := (isDelayFreeType2Center_iff κ z).mp hc
  have : 0 < 1 + z := by linarith [hz.1]
  have : 0 < 1 - z := by linarith [hz.2]
  have hprod : 0 < (1 - z ^ 2) * (2 - z) :=
    mul_pos (by nlinarith [hz.1, hz.2]) (by linarith [hz.2])
  exact ⟨by rw [b2Coeff_apply, mul_assoc]; exact mul_neg_of_neg_of_pos hκ hprod,
    by rw [a2Coeff_apply]; positivity, hab⟩

private lemma diracCritDelay2_odd_pos {a b : ℝ} (hadd : 0 < a + b) (k : ℕ) :
    0 < diracCritDelay2 a b (2 * k + 1) := by
  rw [diracCritDelay2_odd_apply]
  exact div_pos (mul_pos (by positivity) Real.pi_pos) (Real.sqrt_pos.mpr hadd)

private lemma diracCritDelay2_even_pos {a b : ℝ} (hab : b < a) (k : ℕ) :
    0 < diracCritDelay2 a b (2 * k + 2) := by
  rw [diracCritDelay2_even_apply]
  exact div_pos (mul_pos (by positivity) Real.pi_pos) (Real.sqrt_pos.mpr (sub_pos.mpr hab))

private lemma diracTwoSeqFinset_card_eq_of_bounds {c τ : ℝ} {shift m : ℕ} {strict : Bool}
    (hc : 0 < c) (hlo : ∀ k < m, ((2 * k + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c < τ)
    (hhi : τ < ((2 * m + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c) :
    (diracTwoSeqFinset c shift strict τ).card = m := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hlo _ hlt
    have h2 :
        (diracTwoSeqFinset c shift strict τ).card < (diracTwoSeqFinset c shift strict τ).card :=
      (diracTwoSeqFinset_card_lt_iff hc _).mpr (by
        cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact h1.le
        · exact h1)
    exact lt_irrefl _ h2
  · have h2 := (diracTwoSeqFinset_card_lt_iff (shift := shift) (strict := strict) hc m).mp hgt
    cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 <;> linarith

private lemma diracTwoRhpMult_of_strict_bounds {a b τ : ℝ} {o e : ℕ} (hab : b < a) (hb : b ≠ 0)
    (hadd : 0 < a + b) (hτ : 0 < τ)
    (ho_lo : ∀ k < o, diracCritDelay2 a b (2 * k + 1) < τ)
    (ho_hi : τ < diracCritDelay2 a b (2 * o + 1))
    (he_lo : ∀ k < e, diracCritDelay2 a b (2 * k + 2) < τ)
    (he_hi : τ < diracCritDelay2 a b (2 * e + 2)) :
    (∀ ω : ℝ, diracTwo a b τ (Complex.I * (ω : ℂ)) ≠ 0) ∧
    (diracTwoRhpMult a b τ : ℤ) =
      if 0 < b then 2 * (o : ℤ) - 2 * (e : ℤ) else 2 - 2 * (o : ℤ) + 2 * (e : ℤ) := by
  have hsub : 0 < a - b := sub_pos.mpr hab
  have hno : ∀ ω : ℝ, diracTwo a b τ (Complex.I * (ω : ℂ)) ≠ 0 := fun ω h0 ↦ by
    obtain ⟨n, hn, _, _, hτeq⟩ := (diracTwo_imag_eq_zero_iff_any hab hb hτ).mp h0
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hj : diracCritDelay2 a b (2 * (j - 1) + 2) = τ := by
        rw [show 2 * (j - 1) + 2 = j + j by omega, ← hτeq]
      rcases lt_or_ge (j - 1) e with hlt | hge
      · linarith [he_lo (j - 1) hlt]
      · have := (seqDelay_strictMono hsub 2).monotone hge
        rw [← diracCritDelay2_even_apply, ← diracCritDelay2_even_apply] at this; linarith
    · rcases lt_or_ge j o with hlt | hge
      · linarith [ho_lo j hlt]
      · have := (seqDelay_strictMono hadd 1).monotone hge
        rw [← diracCritDelay2_odd_apply, ← diracCritDelay2_odd_apply] at this; linarith
  have hO : ∀ st, (diracTwoSeqFinset (a + b) 1 st τ).card = o := fun _ ↦
    diracTwoSeqFinset_card_eq_of_bounds hadd
      (fun k hk ↦ by rw [← diracCritDelay2_odd_apply]; exact ho_lo k hk)
      (by rw [← diracCritDelay2_odd_apply]; exact ho_hi)
  have hE : ∀ st, (diracTwoSeqFinset (a - b) 2 st τ).card = e := fun _ ↦
    diracTwoSeqFinset_card_eq_of_bounds hsub
      (fun k hk ↦ by rw [← diracCritDelay2_even_apply]; exact he_lo k hk)
      (by rw [← diracCritDelay2_even_apply]; exact he_hi)
  have hform := diracTwoRhpMult_count_formula hab hb hτ
  rw [hO, hO, hE, hE] at hform; exact ⟨hno, hform⟩

private lemma type2_dirac_stable_of_mult_zero {η κ z τ : ℝ} (heq : IsType2Equilibrium η κ z)
    (hτ : 0 ≤ τ) (hno : ∀ ω : ℝ, diracTwo (a2Coeff z) (b2Coeff κ z) τ (Complex.I * (ω : ℂ)) ≠ 0)
    (hzero : diracTwoRhpMult (a2Coeff z) (b2Coeff κ z) τ = 0) :
    diracTwoRhpMult (a2Coeff z) (b2Coeff κ z) τ = 0 ∧
      IsSpectrallyAsympStable
        (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ) := by
  refine ⟨hzero, ?_⟩; rw [cartesianCharDet_type2_dirac_eq heq]
  exact (diracTwoRhpMult_eq_zero_iff_isSpectrallyAsympStable hτ hno).mp hzero

private lemma type2_dirac_unstable_of_mult_eq {η κ z τ : ℝ} {m : ℕ}
    (heq : IsType2Equilibrium η κ z) (hτ : 0 ≤ τ) (hm : 0 < m)
    (heqm : diracTwoRhpMult (a2Coeff z) (b2Coeff κ z) τ = m) :
    diracTwoRhpMult (a2Coeff z) (b2Coeff κ z) τ = m ∧
      IsSpectrallyUnstable
        (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ) := by
  refine ⟨heqm, ?_⟩; rw [cartesianCharDet_type2_dirac_eq heq]
  exact (diracTwoRhpMult_pos_iff_isSpectrallyUnstable hτ).mp (by omega)

private lemma type2_dirac_count_of_stable {η κ z τ : ℝ} (heq : IsType2Equilibrium η κ z)
    (hab : b2Coeff κ z < a2Coeff z) (hb : b2Coeff κ z ≠ 0) (hτ : 0 < τ)
    (hstab : IsSpectrallyAsympStable
      (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ)) :
    (∀ ω : ℝ, diracTwo (a2Coeff z) (b2Coeff κ z) τ (Complex.I * (ω : ℂ)) ≠ 0) ∧
    (0 : ℤ) = if 0 < b2Coeff κ z then
        2 * ((diracTwoSeqFinset (a2Coeff z + b2Coeff κ z) 1 true τ).card : ℤ) -
          2 * ((diracTwoSeqFinset (a2Coeff z - b2Coeff κ z) 2 false τ).card : ℤ)
      else
        2 - 2 * ((diracTwoSeqFinset (a2Coeff z + b2Coeff κ z) 1 false τ).card : ℤ) +
          2 * ((diracTwoSeqFinset (a2Coeff z - b2Coeff κ z) 2 true τ).card : ℤ) := by
  rw [cartesianCharDet_type2_dirac_eq heq] at hstab
  have hno : ∀ ω : ℝ, diracTwo (a2Coeff z) (b2Coeff κ z) τ (Complex.I * (ω : ℂ)) ≠ 0 :=
    fun ω h0 ↦ by have hre := (isSpectrallyAsympStable_iff _).mp hstab _ h0; simp at hre
  have hzero := (diracTwoRhpMult_eq_zero_iff_isSpectrallyAsympStable hτ.le hno).mpr hstab
  have hform := diracTwoRhpMult_count_formula hab hb hτ
  rw [hzero, Nat.cast_zero] at hform; exact ⟨hno, hform⟩

private lemma critDelay_lt_of_le_no_imag {a b τ : ℝ} {n : ℕ} (hab : b < a) (hb : b ≠ 0)
    (hτ : 0 < τ) (hn : 1 ≤ n) (hpos : 0 < a - (-1 : ℝ) ^ n * b)
    (hno : ∀ ω : ℝ, diracTwo a b τ (Complex.I * (ω : ℂ)) ≠ 0)
    (hle : diracCritDelay2 a b n ≤ τ) : diracCritDelay2 a b n < τ :=
  lt_of_le_of_ne hle fun heq ↦ hno (diracCritFreq2 a b n)
    ((diracTwo_imag_eq_zero_iff_any hab hb hτ).mpr ⟨n, hn, hpos, Or.inl rfl, heq.symm⟩)

/-- For `κ > 0`, a type 2 delay-free center under the Dirac kernel is spectrally asymptotically
stable on the nonempty initial interval `(0, τ₁^{(2)})` (`diracTwoRhpMult = 0`). -/
theorem type2_dirac_kappa_pos_stable_first {η κ z : ℝ} (heq : IsType2Equilibrium η κ z)
    (hc : IsDelayFreeType2Center κ z) (hκ : 0 < κ) :
    0 < diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 1 ∧
      ∀ τ ∈ Ioo 0 (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 1),
        diracTwoRhpMult (a2Coeff z) (b2Coeff κ z) τ = 0 ∧
          IsSpectrallyAsympStable
            (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ) := by
  obtain ⟨hb, hab⟩ := type2_center_coeffs_pos hc hκ
  have hadd : 0 < a2Coeff z + b2Coeff κ z := by linarith
  refine ⟨diracCritDelay2_odd_pos hadd 0, fun τ hτ ↦ ?_⟩
  obtain ⟨hno, hform⟩ := diracTwoRhpMult_of_strict_bounds (o := 0) (e := 0) hab hb.ne' hadd hτ.1
    (by omega) hτ.2 (by omega) (lt_trans hτ.2 (diracCritDelay2_one_lt_of_ge_two hb hab le_rfl))
  simp only [hb, ↓reduceIte] at hform
  exact type2_dirac_stable_of_mult_zero heq hτ.1.le hno (by omega)

/-- For `κ > 0`, after losing stability at `τ₁^{(2)}`, the type 2 delay-free center is spectrally
unstable on the nonempty interval `(τ₁^{(2)}, min τ₂^{(2)} τ₃^{(2)})` (`diracTwoRhpMult = 2`). -/
theorem type2_dirac_kappa_pos_unstable_between {η κ z : ℝ} (heq : IsType2Equilibrium η κ z)
    (hc : IsDelayFreeType2Center κ z) (hκ : 0 < κ) :
    diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 1 <
        min (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 2)
          (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 3) ∧
      ∀ τ ∈ Ioo (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 1)
        (min (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 2)
          (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 3)),
        diracTwoRhpMult (a2Coeff z) (b2Coeff κ z) τ = 2 ∧
          IsSpectrallyUnstable
            (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ) := by
  obtain ⟨hb, hab⟩ := type2_center_coeffs_pos hc hκ
  have hadd : 0 < a2Coeff z + b2Coeff κ z := by linarith
  refine ⟨lt_min (diracCritDelay2_one_lt_of_ge_two hb hab le_rfl)
    (diracCritDelay2_one_lt_of_ge_two hb hab (by omega)), fun τ hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := lt_trans (diracCritDelay2_odd_pos hadd 0) hτ.1
  obtain ⟨_, hform⟩ := diracTwoRhpMult_of_strict_bounds (o := 1) (e := 0) hab hb.ne' hadd hτ_pos
    (fun k hk ↦ by rw [show k = 0 by omega]; exact hτ.1)
    (lt_of_lt_of_le hτ.2 (min_le_right _ _)) (by omega) (lt_of_lt_of_le hτ.2 (min_le_left _ _))
  simp only [hb, ↓reduceIte] at hform
  exact type2_dirac_unstable_of_mult_eq heq hτ_pos.le (by omega) (by omega)

/-- For `κ > 0`, whenever `13 b₂(κ, z) < 5 a₂(z)` (equivalently `τ₂^{(2)} < τ₃^{(2)}`), the type 2
delay-free center regains spectral asymptotic stability on the nonempty interval
`(τ₂^{(2)}, τ₃^{(2)})` (`diracTwoRhpMult = 0`). -/
theorem type2_dirac_kappa_pos_restabilization {η κ z : ℝ} (heq : IsType2Equilibrium η κ z)
    (hc : IsDelayFreeType2Center κ z) (hκ : 0 < κ) (hsw : 13 * b2Coeff κ z < 5 * a2Coeff z) :
    diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 2 < diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 3 ∧
      ∀ τ ∈ Ioo (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 2)
        (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 3),
        diracTwoRhpMult (a2Coeff z) (b2Coeff κ z) τ = 0 ∧
          IsSpectrallyAsympStable
            (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ) := by
  obtain ⟨hb, hab⟩ := type2_center_coeffs_pos hc hκ
  have hadd : 0 < a2Coeff z + b2Coeff κ z := by linarith
  refine ⟨(diracCritDelay2_two_lt_three_iff hb hab).mpr hsw, fun τ hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := lt_trans (diracCritDelay2_even_pos hab 0) hτ.1
  obtain ⟨hno, hform⟩ := diracTwoRhpMult_of_strict_bounds (o := 1) (e := 1) hab hb.ne' hadd hτ_pos
    (fun k hk ↦ by
      rw [show k = 0 by omega]
      exact lt_trans (diracCritDelay2_one_lt_of_ge_two hb hab le_rfl) hτ.1)
    hτ.2 (fun k hk ↦ by rw [show k = 0 by omega]; exact hτ.1)
    (lt_trans hτ.2 (diracCritDelay2_three_lt_of_ge_four hb hab (le_rfl : 4 ≤ 4)))
  simp only [hb, ↓reduceIte] at hform
  exact type2_dirac_stable_of_mult_zero heq hτ_pos.le hno (by omega)

/-- For `κ > 0`, when `5 a₂(z) < 13 b₂(κ, z)` (so `τ₃^{(2)} < τ₂^{(2)}`), crossing `τ₃^{(2)}`
adds another unstable conjugate pair, yielding `diracTwoRhpMult = 4` on the nonempty interval
`(τ₃^{(2)}, min τ₂^{(2)} τ₅^{(2)})`. -/
theorem type2_dirac_kappa_pos_four_roots_after_tau3 {η κ z : ℝ} (heq : IsType2Equilibrium η κ z)
    (hc : IsDelayFreeType2Center κ z) (hκ : 0 < κ) (hsw : 5 * a2Coeff z < 13 * b2Coeff κ z) :
    diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 3 <
        min (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 2)
          (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 5) ∧
      ∀ τ ∈ Ioo (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 3)
        (min (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 2)
          (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 5)),
        diracTwoRhpMult (a2Coeff z) (b2Coeff κ z) τ = 4 ∧
          IsSpectrallyUnstable
            (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ) := by
  obtain ⟨hb, hab⟩ := type2_center_coeffs_pos hc hκ
  have hadd : 0 < a2Coeff z + b2Coeff κ z := by linarith
  have h32 : diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 3 <
      diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 2 := by
    rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, diracCritDelay2_odd_apply,
      show (2 : ℕ) = 2 * 0 + 2 by rfl, diracCritDelay2_even_apply,
      mul_pi_div_sqrt_lt_iff (by positivity) (by positivity) hadd (sub_pos.mpr hab)]
    push_cast; linarith
  refine ⟨lt_min h32 (diracCritDelay2_three_lt_of_ge_four hb hab (by omega)), fun τ hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := lt_trans (diracCritDelay2_odd_pos hadd 1) hτ.1
  obtain ⟨_, hform⟩ := diracTwoRhpMult_of_strict_bounds (o := 2) (e := 0) hab hb.ne' hadd hτ_pos
    (fun k hk ↦ by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact lt_trans (diracCritDelay2_one_lt_of_ge_two hb hab (by omega)) hτ.1
      · exact hτ.1)
    (lt_of_lt_of_le hτ.2 (min_le_right _ _)) (by omega) (lt_of_lt_of_le hτ.2 (min_le_left _ _))
  simp only [hb, ↓reduceIte] at hform
  exact type2_dirac_unstable_of_mult_eq heq hτ_pos.le (by omega) (by omega)

/-- Exact stability-regain criterion for `κ > 0`: after the first Hopf destabilization at
`τ₁^{(2)}`, spectral asymptotic stability can be regained for some `τ > τ₁^{(2)}` if and only if
`13 b₂(κ, z) < 5 a₂(z)` (equivalently `τ₂^{(2)} < τ₃^{(2)}`). -/
theorem type2_dirac_kappa_pos_regain_stability_iff {η κ z : ℝ} (heq : IsType2Equilibrium η κ z)
    (hc : IsDelayFreeType2Center κ z) (hκ : 0 < κ) :
    (∃ τ : ℝ, diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 1 < τ ∧
      IsSpectrallyAsympStable
        (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ)) ↔
      13 * b2Coeff κ z < 5 * a2Coeff z := by
  obtain ⟨hb, hab⟩ := type2_center_coeffs_pos hc hκ
  have hadd : 0 < a2Coeff z + b2Coeff κ z := by linarith
  refine ⟨fun ⟨τ, hτ1, hstab⟩ ↦ ?_, fun hsw ↦ ?_⟩
  · by_contra hle; push Not at hle
    have hτ_pos : 0 < τ := lt_trans (diracCritDelay2_odd_pos hadd 0) hτ1
    obtain ⟨hno, hform⟩ := type2_dirac_count_of_stable heq hab hb.ne' hτ_pos hstab
    simp only [hb, ↓reduceIte] at hform
    set a := a2Coeff z; set b := b2Coeff κ z; set E := (diracTwoSeqFinset (a - b) 2 false τ).card
    have hEO : E < (diracTwoSeqFinset (a + b) 1 true τ).card := by
      rcases Nat.eq_zero_or_pos E with hE0 | hEpos
      · rw [hE0, diracTwoSeqFinset_card_lt_iff hadd]; simpa [← diracCritDelay2_odd_apply] using hτ1
      · have hle_E : diracCritDelay2 a b (2 * (E - 1) + 2) ≤ τ := by
          rw [diracCritDelay2_even_apply]
          simpa using (diracTwoSeqFinset_card_lt_iff (c := a - b) (shift := 2) (strict := false)
            (τ := τ) (sub_pos.mpr hab) (E - 1)).mp (by omega : E - 1 < E)
        have hlt_E := critDelay_lt_of_le_no_imag hab hb.ne' hτ_pos (by omega)
          (by rw [neg_one_pow_even]; linarith) hno hle_E
        rw [diracCritDelay2_even_apply] at hlt_E
        refine (diracTwoSeqFinset_card_lt_iff hadd E).mpr ?_; simp only [↓reduceIte]
        refine lt_of_le_of_lt ((mul_pi_div_sqrt_le_iff (by positivity) (by positivity) hadd
          (sub_pos.mpr hab)).mpr ?_) hlt_E
        have hnat : ((2 * (E - 1) + 2 : ℕ) : ℝ) = 2 * (E : ℝ) := by exact_mod_cast (by omega)
        have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hEpos
        rw [hnat]; push_cast
        have h1 : 0 ≤ (8 * (E : ℝ) ^ 2 + 4 * E + 1) * (13 * b - 5 * a) :=
          mul_nonneg (by nlinarith) (by linarith)
        have h2 : 0 ≤ 8 * ((E : ℝ) - 1) * (5 * E + 1) * a :=
          mul_nonneg (by nlinarith) (by linarith)
        linarith
    omega
  · obtain ⟨h23, hst⟩ := type2_dirac_kappa_pos_restabilization heq hc hκ hsw
    obtain ⟨τ, hτ⟩ := nonempty_Ioo.mpr h23
    exact ⟨τ, lt_trans (diracCritDelay2_one_lt_of_ge_two hb hab le_rfl) hτ.1, (hst τ hτ).2⟩

/-- For `κ < 0`, when `-5 b₂(κ, z) < 3 a₂(z)`, the type 2 delay-free center is spectrally
unstable on the nonempty initial interval `(0, τ₁^{(2)})` (`diracTwoRhpMult = 2`). -/
theorem type2_dirac_kappa_neg_unstable_first {η κ z : ℝ} (heq : IsType2Equilibrium η κ z)
    (hc : IsDelayFreeType2Center κ z) (hκ : κ < 0) (hsw : -5 * b2Coeff κ z < 3 * a2Coeff z) :
    0 < diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 1 ∧
      ∀ τ ∈ Ioo 0 (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 1),
        diracTwoRhpMult (a2Coeff z) (b2Coeff κ z) τ = 2 ∧
          IsSpectrallyUnstable
            (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ) := by
  obtain ⟨hb, _, hab⟩ := type2_center_coeffs_neg hc hκ
  have hadd : 0 < a2Coeff z + b2Coeff κ z := by linarith
  refine ⟨diracCritDelay2_odd_pos hadd 0, fun τ hτ ↦ ?_⟩
  obtain ⟨_, hform⟩ := diracTwoRhpMult_of_strict_bounds (o := 0) (e := 0) hab hb.ne hadd hτ.1
    (by omega) hτ.2 (by omega) (lt_trans hτ.2 ((diracCritDelay2_one_lt_two_iff hb hadd).mpr hsw))
  simp only [not_lt.mpr hb.le, ↓reduceIte] at hform
  exact type2_dirac_unstable_of_mult_eq heq hτ.1.le (by omega) (by omega)

/-- For `κ < 0`, when `-5 b₂(κ, z) < 3 a₂(z)` (so `0 < a₂ + b₂` and `τ₁^{(2)} < τ₂^{(2)}`), the
type 2 delay-free center undergoes delay-induced stabilization and is spectrally asymptotically
stable on the nonempty interval `(τ₁^{(2)}, τ₂^{(2)})` (`diracTwoRhpMult = 0`). -/
theorem type2_dirac_kappa_neg_stabilization {η κ z : ℝ} (heq : IsType2Equilibrium η κ z)
    (hc : IsDelayFreeType2Center κ z) (hκ : κ < 0) (hsw : -5 * b2Coeff κ z < 3 * a2Coeff z) :
    diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 1 < diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 2 ∧
      ∀ τ ∈ Ioo (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 1)
        (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 2),
        diracTwoRhpMult (a2Coeff z) (b2Coeff κ z) τ = 0 ∧
          IsSpectrallyAsympStable
            (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ) := by
  obtain ⟨hb, _, hab⟩ := type2_center_coeffs_neg hc hκ
  have hadd : 0 < a2Coeff z + b2Coeff κ z := by linarith
  refine ⟨(diracCritDelay2_one_lt_two_iff hb hadd).mpr hsw, fun τ hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := lt_trans (diracCritDelay2_odd_pos hadd 0) hτ.1
  obtain ⟨hno, hform⟩ := diracTwoRhpMult_of_strict_bounds (o := 1) (e := 0) hab hb.ne hadd hτ_pos
    (fun k hk ↦ by rw [show k = 0 by omega]; exact hτ.1)
    (lt_trans hτ.2 (diracCritDelay2_two_lt_of_ge_three hb hadd (le_rfl : 3 ≤ 3))) (by omega) hτ.2
  simp only [not_lt.mpr hb.le, ↓reduceIte] at hform
  exact type2_dirac_stable_of_mult_zero heq hτ_pos.le hno (by omega)

/-- Exact delay-induced stabilization criterion for `κ < 0`: there exists a positive Dirac delay
`τ > 0` stabilizing the type 2 delay-free center if and only if `-5 b₂(κ, z) < 3 a₂(z)`. -/
theorem type2_dirac_kappa_neg_stabilization_iff {η κ z : ℝ} (heq : IsType2Equilibrium η κ z)
    (hc : IsDelayFreeType2Center κ z) (hκ : κ < 0) :
    (∃ τ : ℝ, 0 < τ ∧
      IsSpectrallyAsympStable
        (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ)) ↔
      -5 * b2Coeff κ z < 3 * a2Coeff z := by
  obtain ⟨hb, _, hab⟩ := type2_center_coeffs_neg hc hκ
  refine ⟨fun ⟨τ, hτ_pos, hstab⟩ ↦ ?_, fun hsw ↦ ?_⟩
  · by_contra hle; push Not at hle
    obtain ⟨hno, hform⟩ := type2_dirac_count_of_stable heq hab hb.ne hτ_pos hstab
    simp only [not_lt.mpr hb.le, ↓reduceIte] at hform
    set a := a2Coeff z; set b := b2Coeff κ z; set O := (diracTwoSeqFinset (a + b) 1 false τ).card
    have hOE : O ≤ (diracTwoSeqFinset (a - b) 2 true τ).card := by
      rcases Nat.eq_zero_or_pos O with hO0 | hOpos
      · omega
      · obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp hOpos
        have hadd : 0 < a + b := ((mem_diracTwoSeqFinset_iff k₀).mp hk₀).1
        have hle_O : diracCritDelay2 a b (2 * (O - 1) + 1) ≤ τ := by
          rw [diracCritDelay2_odd_apply]
          simpa using (diracTwoSeqFinset_card_lt_iff (c := a + b) (shift := 1) (strict := false)
            (τ := τ) hadd (O - 1)).mp (by omega : O - 1 < O)
        have hlt_O := critDelay_lt_of_le_no_imag hab hb.ne hτ_pos (by omega)
          (by rw [neg_one_pow_odd]; linarith) hno hle_O
        rw [diracCritDelay2_odd_apply] at hlt_O
        have hlt_card : O - 1 < (diracTwoSeqFinset (a - b) 2 true τ).card := by
          refine (diracTwoSeqFinset_card_lt_iff (sub_pos.mpr hab) (O - 1)).mpr ?_
          simp only [↓reduceIte]
          refine lt_of_le_of_lt ((mul_pi_div_sqrt_le_iff (by positivity) (by positivity)
            (sub_pos.mpr hab) hadd).mpr ?_) hlt_O
          have hO1 : (1 : ℝ) ≤ (O : ℝ) := by exact_mod_cast hOpos
          have hnat1 : ((2 * (O - 1) + 2 : ℕ) : ℝ) = 2 * (O : ℝ) := by exact_mod_cast (by omega)
          have hnat2 : ((2 * (O - 1) + 1 : ℕ) : ℝ) = 2 * (O : ℝ) - 1 := by
            have : ((2 * (O - 1) + 1 : ℕ) : ℝ) + 1 = 2 * (O : ℝ) := by exact_mod_cast (by omega)
            linarith
          rw [hnat1, hnat2]
          have h1 : 0 ≤ (8 * (O : ℝ) ^ 2 - 4 * O + 1) * (-5 * b - 3 * a) :=
            mul_nonneg (by nlinarith) (by linarith)
          have h2 : 0 ≤ 8 * ((O : ℝ) - 1) * (3 * O - 1) * a :=
            mul_nonneg (by nlinarith) (by linarith)
          linarith
        omega
    omega
  · obtain ⟨h12, hst⟩ := type2_dirac_kappa_neg_stabilization heq hc hκ hsw
    obtain ⟨τ, hτ⟩ := nonempty_Ioo.mpr h12
    exact ⟨τ, lt_trans (diracCritDelay2_odd_pos (by linarith) 0) hτ.1, (hst τ hτ).2⟩

end Papers.arxiv_2607_17645
