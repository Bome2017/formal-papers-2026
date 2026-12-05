module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Search and Rescue on the Plane", arXiv:2608.12039,
   https://arxiv.org/abs/2608.12039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12039.Structure
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Competitive Ratio Analysis of the Algorithm Family `A_s`

This module formalizes Section 3.1 of *Search and Rescue on the Plane* (`arXiv:2608.12039`):
closed-form expressions for the competitive ratio of `A_s` on the two regimes `d ≤ s` and `d > s`,
strict monotonicity of the critical object distance `d_-(s, θ)`, and the combined theorem
`CR(A_s, θ) = max { CR_{d ≤ s}(s, θ), CR_{d > s}(s, θ) }`.

## Main definitions

* `alpha`: `α(s, θ) = ρ(θ, s) + s`.
* `crRatio`: `CR(s, d, θ) = (ρ(θ, s) + s + 2 d) / (ρ(θ, d) + d)` (Equation `eq:cr_d_gt_s`).
* `crLeq`: `CR_{d ≤ s}(s, θ)`, worst-case competitive ratio of `A_s` over `d ∈ (0, s]`.
* `crGt`: `CR_{d > s}(s, θ)`, worst-case competitive ratio of `A_s` over `d > s`.
* `crAs`: `max (crLeq s θ) (crGt s θ)`.
* `dMinusRaw`: the literal quotient formula for `d_-(s, θ)` in Lemma `lem:case_d_gt_s`.
* `dMinus`: the rationalized, singularity-free continuous extension of `d_-(s, θ)` across
  `θ = π / 2` (which agrees identically with `dMinusRaw` for all `θ ∈ (0, π) \ {π / 2}`).

## Main results

* `crLeq_eq_alpha` (Lemma `lem:case_d_leq_s`): `CR_{d ≤ s}(s, θ) = ρ(θ, s) + s` for `s > 0`.
* `dMinus_eq_dMinusRaw`: `dMinus s θ = dMinusRaw s θ` for `θ ∈ (0, π)`, `θ ≠ π / 2`.
* `crGt_eq` and `crGt_eq_dMinusRaw` (Lemma `lem:case_d_gt_s`): exact formula for `CR_{d > s}(s, θ)`.
* `dMinus_strictAntiOn` (Lemma `lem:d_minus_decreasing`): `d_-(s, θ)` is strictly decreasing in `s`.
* `competitiveRatio_algAs_eq` (Theorem `thm:as_competitive_ratio`):
  `CR(A_s, θ) = ENNReal.ofReal (max (crLeq s θ) (crGt s θ))`.
-/

public section

namespace Papers.arxiv_2608_12039

open scoped ENNReal

/-- Auxiliary quantity `α(s, θ) = ρ(θ, s) + s` (`main.tex`, Section 3). -/
public noncomputable def alpha (s θ : ℝ) : ℝ :=
  rho θ s + s

/-- Pointwise competitive ratio `CR(s, d, θ) = (ρ(θ, s) + s + 2 d) / (ρ(θ, d) + d)` for `d > s`
(`main.tex`, Equation `eq:cr_d_gt_s`). -/
public noncomputable def crRatio (s d θ : ℝ) : ℝ :=
  (rho θ s + s + 2 * d) / (rho θ d + d)

/-- Worst-case competitive ratio of `A_s` restricted to `d ∈ (0, s]` (`main.tex`, Section 3.1). -/
public noncomputable def crLeq (s θ : ℝ) : ℝ :=
  sSup ((fun d ↦ (rho θ s + s) / (rho θ d + d)) '' Set.Ioc 0 s)

/-- Worst-case competitive ratio of `A_s` restricted to `d > s` (`main.tex`, Section 3.1). -/
public noncomputable def crGt (s θ : ℝ) : ℝ :=
  sSup ((fun d ↦ crRatio s d θ) '' Set.Ioi s)

/-- Combined real-valued competitive ratio `max { CR_{d ≤ s}(s, θ), CR_{d > s}(s, θ) }`
(`main.tex`, Theorem `thm:as_competitive_ratio`). -/
public noncomputable def crAs (s θ : ℝ) : ℝ :=
  max (crLeq s θ) (crGt s θ)

/-- Literal quotient formula for `d_-(s, θ)` from `main.tex`, Lemma `lem:case_d_gt_s`:
`(α (1 + γ²) + 2 γ - α √((1 - γ²)(1 + α γ))) / (2 γ (α + γ))`. -/
public noncomputable def dMinusRaw (s θ : ℝ) : ℝ :=
  let a := alpha s θ
  let g := Real.cos θ
  (a * (1 + g ^ 2) + 2 * g - a * Real.sqrt ((1 - g ^ 2) * (1 + a * g))) / (2 * g * (a + g))

/-- Singularity-free rationalized formula for `d_-(s, θ)`, extending `dMinusRaw` continuously
across `θ = π / 2` (`cos θ = 0`):
`(4 + 4 α γ - α² (1 - γ²)) / (2 (α (1 + γ²) + 2 γ + α √((1 - γ²)(1 + α γ))))`. -/
public noncomputable def dMinus (s θ : ℝ) : ℝ :=
  let a := alpha s θ
  let g := Real.cos θ
  (4 + 4 * a * g - a ^ 2 * (1 - g ^ 2)) /
    (2 * (a * (1 + g ^ 2) + 2 * g + a * Real.sqrt ((1 - g ^ 2) * (1 + a * g))))

section BasicProperties

/-- `alpha s θ = rho θ s + s`. -/
public theorem alpha_eq (s θ : ℝ) : alpha s θ = rho θ s + s := by rfl

/-- `crRatio s d θ = (alpha s θ + 2 * d) / (rho θ d + d)`. -/
public theorem crRatio_eq (s d θ : ℝ) :
    crRatio s d θ = (alpha s θ + 2 * d) / (rho θ d + d) := by rfl

/-- `crAs s θ = max (crLeq s θ) (crGt s θ)`. -/
public theorem crAs_eq_max (s θ : ℝ) : crAs s θ = max (crLeq s θ) (crGt s θ) := by rfl

@[simp] public theorem alpha_zero (θ : ℝ) : alpha 0 θ = 1 := by
  simp [alpha]

@[simp] public theorem crRatio_zero (s θ : ℝ) : crRatio s 0 θ = alpha s θ := by
  simp [crRatio, alpha]

/-- `1 ≤ alpha s θ` for all `s ≥ 0`. -/
public theorem one_le_alpha {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) : 1 ≤ alpha s θ :=
  one_le_rho_add θ hs

/-- `0 < alpha s θ` for all `s ≥ 0`. -/
public theorem alpha_pos {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) : 0 < alpha s θ :=
  lt_of_lt_of_le one_pos (one_le_alpha hs θ)

/-- Continuity of `s ↦ alpha s θ`. -/
@[fun_prop] public theorem continuous_alpha (θ : ℝ) : Continuous (fun s ↦ alpha s θ) := by
  unfold alpha
  fun_prop

/-- Continuity of `d ↦ crRatio s d θ` on `[0, ∞)`. -/
public theorem continuousOn_crRatio (s θ : ℝ) :
    ContinuousOn (fun d ↦ crRatio s d θ) (Set.Ici 0) := by
  unfold crRatio
  refine ContinuousOn.div ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro d hd
    exact ne_of_gt (lt_of_lt_of_le one_pos (one_le_rho_add θ hd))

/-- Derivative of `q ↦ ρ(θ, q)` when `sin θ ≠ 0`. -/
public theorem hasDerivAt_rho {θ : ℝ} (hsin : Real.sin θ ≠ 0) (q : ℝ) :
    HasDerivAt (fun x ↦ rho θ x) ((q - Real.cos θ) / rho θ q) q := by
  have hrad_pos : 0 < 1 - 2 * q * Real.cos θ + q ^ 2 := by
    rw [rho_radicand_eq]
    have h1 : 0 ≤ (q - Real.cos θ) ^ 2 := sq_nonneg _
    have h2 : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hsin
    linarith
  have hpoly : HasDerivAt (fun x ↦ 1 - 2 * x * Real.cos θ + x ^ 2)
      (-2 * Real.cos θ + 2 * q) q := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x * Real.cos θ) (0 - 2 * 1 * Real.cos θ) q :=
      (hasDerivAt_const q (1 : ℝ)).fun_sub
        (((hasDerivAt_id q).const_mul 2).mul_const (Real.cos θ))
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * q ^ (2 - 1)) q := hasDerivAt_pow 2 q
    simpa [pow_one] using h1.fun_add h2
  have hsqrt := hpoly.sqrt (ne_of_gt hrad_pos)
  have hfun : (fun x ↦ rho θ x) = (fun x ↦ Real.sqrt (1 - 2 * x * Real.cos θ + x ^ 2)) := by
    ext x; exact rho_eq θ x
  have heq : (-2 * Real.cos θ + 2 * q) / (2 * Real.sqrt (1 - 2 * q * Real.cos θ + q ^ 2)) =
      (q - Real.cos θ) / rho θ q := by
    rw [← rho_eq]
    have hrne : rho θ q ≠ 0 := ne_of_gt (rho_pos_of_sin_ne_zero hsin q)
    field_simp
    ring
  rw [hfun, ← heq]
  exact hsqrt

/-- Derivative of `s ↦ α(s, θ) = ρ(θ, s) + s` when `sin θ ≠ 0`. -/
public theorem hasDerivAt_alpha {θ : ℝ} (hsin : Real.sin θ ≠ 0) (s : ℝ) :
    HasDerivAt (fun x ↦ alpha x θ) ((rho θ s + s - Real.cos θ) / rho θ s) s := by
  have h := (hasDerivAt_rho hsin s).fun_add (hasDerivAt_id s)
  have hrne : rho θ s ≠ 0 := ne_of_gt (rho_pos_of_sin_ne_zero hsin s)
  have heq : (s - Real.cos θ) / rho θ s + 1 = (rho θ s + s - Real.cos θ) / rho θ s := by
    field_simp
    ring
  have hfun : (fun x ↦ alpha x θ) = (fun x ↦ rho θ x + x) := by ext x; rfl
  rw [hfun, ← heq]
  exact h

/-- For `sin θ ≠ 0`, `ρ(θ, s) + s - cos θ > 0` for all `s : ℝ`. -/
public theorem rho_add_sub_cos_pos {θ : ℝ} (hsin : Real.sin θ ≠ 0) (s : ℝ) :
    0 < rho θ s + s - Real.cos θ := by
  have hsq : (s - Real.cos θ) ^ 2 < rho θ s ^ 2 := by
    rw [rho_sq, rho_radicand_eq]
    linarith [sq_pos_of_ne_zero hsin]
  have habs : |s - Real.cos θ| < rho θ s := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (rho_nonneg θ s)] at h
  linarith [neg_abs_le (s - Real.cos θ)]

/-- `s ↦ α(s, θ)` is strictly increasing on `ℝ` whenever `sin θ ≠ 0`. -/
public theorem alpha_strictMono {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    StrictMono (fun s ↦ alpha s θ) := by
  refine strictMono_of_deriv_pos fun s ↦ ?_
  rw [(hasDerivAt_alpha hsin s).deriv]
  exact div_pos (rho_add_sub_cos_pos hsin s) (rho_pos_of_sin_ne_zero hsin s)

/-- `s ↦ ρ(θ, s) + s` is strictly increasing for `θ ∈ (0, π)`. -/
public theorem alpha_strictMono_Ioo {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    StrictMono (fun s ↦ alpha s θ) :=
  alpha_strictMono (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ))

/-- For `θ ∈ (0, π)` and `s ≥ 0`, `alpha s θ + cos θ > 0`. -/
public theorem alpha_add_cos_pos {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hs : 0 ≤ s) :
    0 < alpha s θ + Real.cos θ := by
  have hcos : -1 < Real.cos θ := by
    have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_of_lt hθ0, le_of_lt hθπ⟩)
      (Set.mem_Icc.mpr ⟨le_of_lt Real.pi_pos, le_rfl⟩) hθπ
    simpa [Real.cos_pi] using hlt
  linarith [one_le_alpha hs θ]

/-- Denominator positivity for the rationalized formula `dMinus`:
`0 < α (1 + γ²) + 2 γ` whenever `θ ∈ (0, π)` and `s ≥ 0`. -/
public theorem dMinus_base_pos {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hs : 0 ≤ s) :
    0 < alpha s θ * (1 + Real.cos θ ^ 2) + 2 * Real.cos θ := by
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  have hcs := Real.cos_sq_add_sin_sq θ
  have hsin2 : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hsin
  have hcos_lt : Real.cos θ ^ 2 < 1 := by linarith
  have ha : 1 ≤ alpha s θ := one_le_alpha hs θ
  nlinarith [sq_nonneg (1 + Real.cos θ), sq_nonneg (1 - Real.cos θ)]

/-- Full denominator of `dMinus` is strictly positive for `θ ∈ (0, π)` and `s ≥ 0`. -/
public theorem dMinus_denom_pos {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hs : 0 ≤ s) :
    0 < 2 * (alpha s θ * (1 + Real.cos θ ^ 2) + 2 * Real.cos θ +
      alpha s θ * Real.sqrt ((1 - Real.cos θ ^ 2) * (1 + alpha s θ * Real.cos θ))) := by
  have h1 := dMinus_base_pos hθ0 hθπ hs
  have h2 : 0 ≤ alpha s θ * Real.sqrt ((1 - Real.cos θ ^ 2) * (1 + alpha s θ * Real.cos θ)) :=
    mul_nonneg (le_of_lt (alpha_pos hs θ)) (Real.sqrt_nonneg _)
  linarith

/-- Equivalence of `dMinus` and `dMinusRaw` whenever `θ ∈ (0, π)`, `cos θ ≠ 0`, and
`0 ≤ 1 + α cos θ`. -/
public theorem dMinus_eq_dMinusRaw {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hs : 0 ≤ s)
    (hcos : Real.cos θ ≠ 0) (hrad : 0 ≤ 1 + alpha s θ * Real.cos θ) :
    dMinus s θ = dMinusRaw s θ := by
  unfold dMinus dMinusRaw
  set a := alpha s θ
  set g := Real.cos θ
  set R := Real.sqrt ((1 - g ^ 2) * (1 + a * g))
  have h1mg2 : 0 ≤ 1 - g ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_nonneg (Real.sin θ)]
  have hR2 : R ^ 2 = (1 - g ^ 2) * (1 + a * g) := Real.sq_sqrt (mul_nonneg h1mg2 hrad)
  have hden1 : 2 * (a * (1 + g ^ 2) + 2 * g + a * R) ≠ 0 :=
    ne_of_gt (dMinus_denom_pos hθ0 hθπ hs)
  have hden2 : 2 * g * (a + g) ≠ 0 := by
    have hag : 0 < a + g := alpha_add_cos_pos hθ0 hθπ hs
    exact mul_ne_zero (mul_ne_zero two_ne_zero hcos) (ne_of_gt hag)
  rw [div_eq_div_iff hden1 hden2]
  have hdiff : (a * (1 + g ^ 2) + 2 * g + a * R) * (a * (1 + g ^ 2) + 2 * g - a * R) =
      (a * (1 + g ^ 2) + 2 * g) ^ 2 - a ^ 2 * R ^ 2 := by ring
  calc (4 + 4 * a * g - a ^ 2 * (1 - g ^ 2)) * (2 * g * (a + g))
      = 2 * ((a * (1 + g ^ 2) + 2 * g) ^ 2 - a ^ 2 * ((1 - g ^ 2) * (1 + a * g))) := by ring
    _ = 2 * ((a * (1 + g ^ 2) + 2 * g) ^ 2 - a ^ 2 * R ^ 2) := by rw [hR2]
    _ = (a * (1 + g ^ 2) + 2 * g - a * R) * (2 * (a * (1 + g ^ 2) + 2 * g + a * R)) := by
        linear_combination -2 * hdiff

/-- Explicit rationalized formula for `dMinus s θ`. -/
public theorem dMinus_eq (s θ : ℝ) :
    dMinus s θ =
      (4 + 4 * alpha s θ * Real.cos θ - alpha s θ ^ 2 * (1 - Real.cos θ ^ 2)) /
        (2 * (alpha s θ * (1 + Real.cos θ ^ 2) + 2 * Real.cos θ +
          alpha s θ * Real.sqrt ((1 - Real.cos θ ^ 2) * (1 + alpha s θ * Real.cos θ)))) := by
  rfl

/-- At `θ = π / 2` (`cos θ = 0`), the literal fraction `dMinusRaw s (π / 2)` divides by `0`,
totalizing to `0`. -/
public theorem dMinusRaw_pi_div_two (s : ℝ) : dMinusRaw s (Real.pi / 2) = 0 := by
  unfold dMinusRaw
  simp

/-- Upper-bound characterization of `crGt s θ`: if `CR(s, d, θ) ≤ M` for all `d > s`, then
`crGt s θ ≤ M`. -/
public theorem crGt_le_of_forall {s θ M : ℝ} (h : ∀ d : ℝ, s < d → crRatio s d θ ≤ M) :
    crGt s θ ≤ M := by
  unfold crGt
  refine csSup_le ⟨crRatio s (s + 1) θ, s + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩ ?_
  rintro y ⟨d, hd, rfl⟩
  exact h d hd

/-- At `θ = π / 2` (`cos θ = 0`), `dMinus s (π / 2) = (4 - α²) / (4 α)`. -/
public theorem dMinus_pi_div_two {s : ℝ} (hs : 0 ≤ s) :
    dMinus s (Real.pi / 2) = (4 - alpha s (Real.pi / 2) ^ 2) / (4 * alpha s (Real.pi / 2)) := by
  unfold dMinus
  simp only [Real.cos_pi_div_two, mul_zero, add_zero, zero_pow two_ne_zero, sub_zero, mul_one,
    Real.sqrt_one]
  have ha : alpha s (Real.pi / 2) ≠ 0 := ne_of_gt (alpha_pos hs _)
  field_simp
  ring

end BasicProperties

section Lemma31

/-- **Lemma 3.1 (`lem:case_d_leq_s`)**: For `s > 0` and any `θ : ℝ`,
`CR_{d ≤ s}(s, θ) = ρ(θ, s) + s`. -/
public theorem crLeq_eq_alpha {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    crLeq s θ = alpha s θ := by
  unfold crLeq alpha
  set S : Set ℝ := (fun d ↦ (rho θ s + s) / (rho θ d + d)) '' Set.Ioc 0 s
  have hS_ne : S.Nonempty := ⟨(rho θ s + s) / (rho θ s + s), s, ⟨hs, le_rfl⟩, rfl⟩
  have ha_nonneg : 0 ≤ rho θ s + s := by linarith [rho_nonneg θ s]
  have hS_ub : ∀ y ∈ S, y ≤ rho θ s + s := by
    rintro y ⟨d, hd, rfl⟩
    have hge : 1 ≤ rho θ d + d := one_le_rho_add θ (le_of_lt hd.1)
    exact div_le_self ha_nonneg hge
  apply le_antisymm (csSup_le hS_ne hS_ub)
  -- Approach `0⁺` via `d_n = s / (n + 1)`
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ (rho θ s + s) / (rho θ (s / ((n : ℝ) + 1)) + s / ((n : ℝ) + 1)))
      Filter.atTop (nhds ((rho θ s + s) / (rho θ 0 + 0))) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ s / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hden : Filter.Tendsto
        (fun n : ℕ ↦ rho θ (s / ((n : ℝ) + 1)) + s / ((n : ℝ) + 1))
        Filter.atTop (nhds (rho θ 0 + 0)) :=
      ((continuous_rho θ).tendsto 0 |>.comp h0).add h0
    exact tendsto_const_nhds.div hden (by simp)
  have hle_ev : ∀ n : ℕ,
      (rho θ s + s) / (rho θ (s / ((n : ℝ) + 1)) + s / ((n : ℝ) + 1)) ≤ sSup S := by
    intro n
    refine le_csSup ⟨rho θ s + s, hS_ub⟩ ?_
    refine ⟨s / ((n : ℝ) + 1), ⟨by positivity, ?_⟩, rfl⟩
    exact div_le_self (le_of_lt hs) (by linarith)
  have hlim := le_of_tendsto' htend hle_ev
  simpa [rho_zero] using hlim

/-- At `s = 0`, `crLeq 0 θ = 0`. -/
public theorem crLeq_zero (θ : ℝ) : crLeq 0 θ = 0 := by
  simp [crLeq]

end Lemma31

section Lemma32

/-- Derivative of `d ↦ CR(s, d, θ)` for `θ ∈ (0, π)` and `d ≥ 0` (`main.tex`, proof of Lemma
`lem:case_d_gt_s`). -/
public theorem hasDerivAt_crRatio {θ s d : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hd : 0 ≤ d) :
    HasDerivAt (fun x ↦ crRatio s x θ)
      ((2 + alpha s θ * Real.cos θ - d * (alpha s θ + 2 * Real.cos θ) -
        alpha s θ * rho θ d) / (rho θ d * (rho θ d + d) ^ 2)) d := by
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  have hr_pos : 0 < rho θ d := rho_pos_of_sin_ne_zero hsin d
  have hd_pos : 0 < rho θ d + d := lt_of_lt_of_le one_pos (one_le_rho_add θ hd)
  have hnum : HasDerivAt (fun x ↦ alpha s θ + 2 * x) 2 d := by
    have h1 := (hasDerivAt_const d (alpha s θ)).fun_add ((hasDerivAt_id d).const_mul 2)
    simpa using h1
  have hden : HasDerivAt (fun x ↦ rho θ x + x) ((d - Real.cos θ) / rho θ d + 1) d :=
    (hasDerivAt_rho hsin d).fun_add (hasDerivAt_id d)
  have hq := hnum.fun_div hden (ne_of_gt hd_pos)
  have hval : (2 * (rho θ d + d) - (alpha s θ + 2 * d) * ((d - Real.cos θ) / rho θ d + 1)) /
        (rho θ d + d) ^ 2 =
      (2 + alpha s θ * Real.cos θ - d * (alpha s θ + 2 * Real.cos θ) - alpha s θ * rho θ d) /
        (rho θ d * (rho θ d + d) ^ 2) := by
    have hrne : rho θ d ≠ 0 := ne_of_gt hr_pos
    have hdne : rho θ d + d ≠ 0 := ne_of_gt hd_pos
    have hsq := rho_sq θ d
    field_simp
    nlinarith
  have hfun : (fun x ↦ crRatio s x θ) = (fun x ↦ (alpha s θ + 2 * x) / (rho θ x + x)) := by
    ext x; exact crRatio_eq s x θ
  rw [hfun, ← hval]
  exact hq

/-- Key algebraic factorization relating the derivative numerator `L(d) - R(d)` to the quadratic
`Q(d) = 4 γ (α + γ) d² - 4 (α (1 + γ²) + 2 γ) d + (4 + 4 α γ - α² (1 - γ²))`. -/
private theorem crit_quad_eq (θ s d : ℝ) :
    (2 + alpha s θ * Real.cos θ - d * (alpha s θ + 2 * Real.cos θ)) ^ 2 -
      (alpha s θ * rho θ d) ^ 2 =
      4 * Real.cos θ * (alpha s θ + Real.cos θ) * d ^ 2 -
        4 * (alpha s θ * (1 + Real.cos θ ^ 2) + 2 * Real.cos θ) * d +
        (4 + 4 * alpha s θ * Real.cos θ - alpha s θ ^ 2 * (1 - Real.cos θ ^ 2)) := by
  have hsq : rho θ d ^ 2 = 1 - 2 * d * Real.cos θ + d ^ 2 := rho_sq θ d
  linear_combination -(alpha s θ ^ 2) * hsq

/-- Sign of the derivative numerator of `d ↦ CR(s, d, θ)` when `1 + α cos θ ≤ 0`:
nonpositive for all `d ≥ 0`. -/
private theorem crRatio_deriv_nonpos_of_disc_nonpos {θ s d : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hs : 0 ≤ s) (hrad : 1 + alpha s θ * Real.cos θ ≤ 0) :
    2 + alpha s θ * Real.cos θ - d * (alpha s θ + 2 * Real.cos θ) - alpha s θ * rho θ d ≤ 0 := by
  set a := alpha s θ
  set g := Real.cos θ
  set L := 2 + a * g - d * (a + 2 * g)
  set R := a * rho θ d
  have hR_nonneg : 0 ≤ R := mul_nonneg (le_of_lt (alpha_pos hs θ)) (rho_nonneg θ d)
  by_cases hL : L ≤ 0
  · linarith
  · push Not at hL
    have ha_pos : 0 < a := alpha_pos hs θ
    have hg_neg : g < 0 := by nlinarith
    have hag_pos : 0 < a + g := alpha_add_cos_pos hθ0 hθπ hs
    have hA_neg : 4 * g * (a + g) < 0 := by nlinarith
    have h1mg2 : 0 ≤ 1 - g ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq θ
      nlinarith [sq_nonneg (Real.sin θ)]
    -- Complete the square in `d`: `4 * A * Q(d) = (2*A*d + B)^2 - Δ` where `Δ ≤ 0` and `A < 0`
    have hcomp : (4 * g * (a + g)) * (L ^ 2 - R ^ 2) =
        (4 * g * (a + g) * d - 2 * (a * (1 + g ^ 2) + 2 * g)) ^ 2 -
          4 * a ^ 2 * (1 - g ^ 2) * (1 + a * g) := by
      rw [crit_quad_eq]
      ring
    have hRHS_nonneg : 0 ≤ (4 * g * (a + g) * d - 2 * (a * (1 + g ^ 2) + 2 * g)) ^ 2 -
        4 * a ^ 2 * (1 - g ^ 2) * (1 + a * g) := by
      have h1 : 0 ≤ (4 * g * (a + g) * d - 2 * (a * (1 + g ^ 2) + 2 * g)) ^ 2 := sq_nonneg _
      have h2 : 4 * a ^ 2 * (1 - g ^ 2) * (1 + a * g) ≤ 0 := by
        have hpos : 0 ≤ 4 * a ^ 2 * (1 - g ^ 2) := by positivity
        nlinarith
      linarith
    have hQ_nonpos : L ^ 2 - R ^ 2 ≤ 0 := by nlinarith
    nlinarith

/-- Sign of the derivative numerator of `d ↦ CR(s, d, θ)` when `1 + α cos θ ≥ 0` and `d ≥ 0`:
positive for `0 ≤ d < dMinus s θ`, nonpositive for `d ≥ dMinus s θ`. -/
private theorem crRatio_deriv_sign {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hs : 0 ≤ s)
    (hrad : 0 ≤ 1 + alpha s θ * Real.cos θ) :
    (∀ d : ℝ, 0 ≤ d → d < dMinus s θ →
      0 < 2 + alpha s θ * Real.cos θ - d * (alpha s θ + 2 * Real.cos θ) -
        alpha s θ * rho θ d) ∧
    (∀ d : ℝ, 0 ≤ d → dMinus s θ ≤ d →
      2 + alpha s θ * Real.cos θ - d * (alpha s θ + 2 * Real.cos θ) -
        alpha s θ * rho θ d ≤ 0) := by
  set a := alpha s θ
  set g := Real.cos θ
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
  have ha_pos : 0 < a := alpha_pos hs θ
  have hag_pos : 0 < a + g := alpha_add_cos_pos hθ0 hθπ hs
  have h1mg2 : 1 - g ^ 2 = Real.sin θ ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq θ; linarith
  by_cases hg0 : g = 0
  · -- Case `θ = π / 2` (`g = 0`): `Q(d) = 4 - a² - 4 a d`
    have hdm : dMinus s θ = (4 - a ^ 2) / (4 * a) := by
      unfold dMinus
      simp only [show alpha s θ = a from rfl, show Real.cos θ = g from rfl, hg0, mul_zero,
        add_zero, zero_pow two_ne_zero, sub_zero, mul_one, Real.sqrt_one]
      have hane : a ≠ 0 := ne_of_gt ha_pos
      field_simp
      ring
    constructor
    · intro d _ hlt
      have hQ : (2 + a * g - d * (a + 2 * g)) ^ 2 - (a * rho θ d) ^ 2 = 4 - a ^ 2 - 4 * a * d := by
        rw [crit_quad_eq]; simp only [show alpha s θ = a from rfl, show Real.cos θ = g from rfl,
          hg0]; ring
      have hQpos : 0 < 4 - a ^ 2 - 4 * a * d := by
        rw [hdm, lt_div_iff₀ (by positivity)] at hlt
        linarith
      have hLpos : 0 < 2 + a * g - d * (a + 2 * g) := by
        rw [hdm, lt_div_iff₀ (by positivity)] at hlt
        rw [hg0]; nlinarith [sq_nonneg a]
      have hRpos : 0 ≤ a * rho θ d := mul_nonneg (le_of_lt ha_pos) (rho_nonneg θ d)
      nlinarith
    · intro d _ hge
      have hQ : (2 + a * g - d * (a + 2 * g)) ^ 2 - (a * rho θ d) ^ 2 = 4 - a ^ 2 - 4 * a * d := by
        rw [crit_quad_eq]; simp only [show alpha s θ = a from rfl, show Real.cos θ = g from rfl,
          hg0]; ring
      have hQle : 4 - a ^ 2 - 4 * a * d ≤ 0 := by
        rw [hdm, div_le_iff₀ (by positivity)] at hge
        linarith
      have hRpos : 0 ≤ a * rho θ d := mul_nonneg (le_of_lt ha_pos) (rho_nonneg θ d)
      nlinarith
  · -- Case `g ≠ 0`: factor `Q(d) = 4 g (a + g) (d - d_-) (d - d_+)`
    set R := Real.sqrt ((1 - g ^ 2) * (1 + a * g))
    have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
    have hR2 : R ^ 2 = (1 - g ^ 2) * (1 + a * g) :=
      Real.sq_sqrt (mul_nonneg (by rw [h1mg2]; positivity) hrad)
    set dm := dMinus s θ
    set dp := (a * (1 + g ^ 2) + 2 * g + a * R) / (2 * g * (a + g))
    have hdm_raw : dm = (a * (1 + g ^ 2) + 2 * g - a * R) / (2 * g * (a + g)) :=
      dMinus_eq_dMinusRaw hθ0 hθπ hs hg0 hrad
    have hQ_fact : ∀ d : ℝ,
        (2 + a * g - d * (a + 2 * g)) ^ 2 - (a * rho θ d) ^ 2 =
          4 * g * (a + g) * (d - dm) * (d - dp) := by
      intro d
      rw [crit_quad_eq]
      simp only [show alpha s θ = a from rfl, show Real.cos θ = g from rfl, hdm_raw, dp]
      have hden : 2 * g * (a + g) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hg0) (ne_of_gt hag_pos)
      field_simp
      ring_nf
      rw [hR2]
      ring
    rcases lt_or_gt_of_ne hg0 with hg_neg | hg_pos
    · -- Subcase `g < 0`: `4 g (a + g) < 0`, `dp < 0`, `dp ≤ dm`
      have hA_neg : 4 * g * (a + g) < 0 := by nlinarith
      have hbase : 0 < a * (1 + g ^ 2) + 2 * g := dMinus_base_pos hθ0 hθπ hs
      have hdp_neg : dp < 0 := by
        exact div_neg_of_pos_of_neg (by nlinarith) (by nlinarith)
      have hdp_le_dm : dp ≤ dm := by
        rw [hdm_raw]
        have hsub : (a * (1 + g ^ 2) + 2 * g - a * R) / (2 * g * (a + g)) -
            (a * (1 + g ^ 2) + 2 * g + a * R) / (2 * g * (a + g)) =
            (-2 * a * R) / (2 * g * (a + g)) := by ring
        have hnonneg : 0 ≤ (-2 * a * R) / (2 * g * (a + g)) :=
          div_nonneg_of_nonpos (by nlinarith) (by nlinarith)
        linarith
      constructor
      · intro d hd hlt
        have hQpos : 0 < (2 + a * g - d * (a + 2 * g)) ^ 2 - (a * rho θ d) ^ 2 := by
          rw [hQ_fact d]
          have h1 : d - dm < 0 := by linarith
          have h2 : 0 < d - dp := by linarith
          have h3 : (d - dm) * (d - dp) < 0 := mul_neg_of_neg_of_pos h1 h2
          nlinarith
        -- Show `L(d) > 0` by IVT on `[0, d]`: `L(0) > 0` and `L` cannot vanish on `[0, d]`
        have hLpos : 0 < 2 + a * g - d * (a + 2 * g) := by
          by_contra hLle
          push Not at hLle
          have hL0 : 0 < 2 + a * g - 0 * (a + 2 * g) := by linarith
          have hcontL : ContinuousOn (fun x : ℝ ↦ 2 + a * g - x * (a + 2 * g)) (Set.Icc 0 d) := by
            fun_prop
          rcases intermediate_value_Icc' hd hcontL ⟨hLle, le_of_lt hL0⟩ with ⟨x₀, hx₀, hLx₀⟩
          dsimp only at hLx₀
          have hQ0 : (2 + a * g - x₀ * (a + 2 * g)) ^ 2 - (a * rho θ x₀) ^ 2 < 0 := by
            rw [hLx₀, zero_pow two_ne_zero, zero_sub]
            have hpos := mul_pos ha_pos (rho_pos_of_sin_ne_zero hsin_ne x₀)
            exact neg_lt_zero.mpr (sq_pos_of_pos hpos)
          have hQ0' : 0 < (2 + a * g - x₀ * (a + 2 * g)) ^ 2 - (a * rho θ x₀) ^ 2 := by
            rw [hQ_fact x₀]
            have h1 : x₀ - dm < 0 := by linarith [hx₀.2]
            have h2 : 0 < x₀ - dp := by linarith [hx₀.1]
            have h3 : (x₀ - dm) * (x₀ - dp) < 0 := mul_neg_of_neg_of_pos h1 h2
            nlinarith
          linarith
        have hRpos : 0 ≤ a * rho θ d := mul_nonneg (le_of_lt ha_pos) (rho_nonneg θ d)
        nlinarith
      · intro d hd hge
        have hQle : (2 + a * g - d * (a + 2 * g)) ^ 2 - (a * rho θ d) ^ 2 ≤ 0 := by
          rw [hQ_fact d]
          have h1 : 0 ≤ d - dm := by linarith
          have h2 : 0 ≤ d - dp := by linarith
          have h3 : 0 ≤ (d - dm) * (d - dp) := mul_nonneg h1 h2
          nlinarith
        have hRpos : 0 ≤ a * rho θ d := mul_nonneg (le_of_lt ha_pos) (rho_nonneg θ d)
        nlinarith
    · -- Subcase `g > 0`: `4 g (a + g) > 0`, `dm < d₀ < dp` where `L(d₀) = 0`
      have hA_pos : 0 < 4 * g * (a + g) := by nlinarith
      have hR_pos : 0 < R := Real.sqrt_pos.mpr (mul_pos (by rw [h1mg2]; positivity) (by nlinarith))
      have hdm_lt_dp : dm < dp := by
        rw [hdm_raw]
        have hsub : dp - (a * (1 + g ^ 2) + 2 * g - a * R) / (2 * g * (a + g)) =
            (2 * a * R) / (2 * g * (a + g)) := by ring
        have hpos : 0 < (2 * a * R) / (2 * g * (a + g)) :=
          div_pos (by positivity) (by nlinarith)
        linarith
      set d₀ : ℝ := (2 + a * g) / (a + 2 * g)
      have ha2g : 0 < a + 2 * g := by linarith
      have hLd₀ : 2 + a * g - d₀ * (a + 2 * g) = 0 := by
        dsimp only [d₀]
        rw [div_mul_cancel₀ _ (ne_of_gt ha2g), sub_self]
      have hQd₀ : 4 * g * (a + g) * (d₀ - dm) * (d₀ - dp) < 0 := by
        rw [← hQ_fact d₀, hLd₀, zero_pow two_ne_zero, zero_sub]
        exact neg_lt_zero.mpr (sq_pos_of_pos (mul_pos ha_pos (rho_pos_of_sin_ne_zero hsin_ne d₀)))
      have hdm_lt_d₀ : dm < d₀ := by
        by_contra hle
        push Not at hle
        have h1 : d₀ - dm ≤ 0 := by linarith
        have h2 : d₀ - dp < 0 := by linarith
        have h3 : 0 ≤ (d₀ - dm) * (d₀ - dp) := mul_nonneg_of_nonpos_of_nonpos h1 (le_of_lt h2)
        have h4 : 0 ≤ 4 * g * (a + g) * (d₀ - dm) * (d₀ - dp) := by
          rw [mul_assoc (4 * g * (a + g))]
          exact mul_nonneg (le_of_lt hA_pos) h3
        linarith
      have hd₀_lt_dp : d₀ < dp := by
        by_contra hle
        push Not at hle
        have h1 : 0 < d₀ - dm := by linarith
        have h2 : 0 ≤ d₀ - dp := by linarith
        have h3 : 0 ≤ (d₀ - dm) * (d₀ - dp) := mul_nonneg (le_of_lt h1) h2
        have h4 : 0 ≤ 4 * g * (a + g) * (d₀ - dm) * (d₀ - dp) := by
          rw [mul_assoc (4 * g * (a + g))]
          exact mul_nonneg (le_of_lt hA_pos) h3
        linarith
      constructor
      · intro d _ hlt
        have hQpos : 0 < (2 + a * g - d * (a + 2 * g)) ^ 2 - (a * rho θ d) ^ 2 := by
          rw [hQ_fact d, mul_assoc (4 * g * (a + g))]
          exact mul_pos hA_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        have hLpos : 0 < 2 + a * g - d * (a + 2 * g) := by
          have hd_lt : d < d₀ := lt_trans hlt hdm_lt_d₀
          have hmul : d * (a + 2 * g) < d₀ * (a + 2 * g) :=
            mul_lt_mul_of_pos_right hd_lt ha2g
          linarith
        have hRpos : 0 ≤ a * rho θ d := mul_nonneg (le_of_lt ha_pos) (rho_nonneg θ d)
        have hsq : (a * rho θ d) ^ 2 < (2 + a * g - d * (a + 2 * g)) ^ 2 := by linarith
        nlinarith only [hLpos, hRpos, hsq]
      · intro d _ hge
        have hRpos : 0 ≤ a * rho θ d := mul_nonneg (le_of_lt ha_pos) (rho_nonneg θ d)
        by_cases hdp : d ≤ dp
        · have hQle : (2 + a * g - d * (a + 2 * g)) ^ 2 - (a * rho θ d) ^ 2 ≤ 0 := by
            rw [hQ_fact d, mul_assoc (4 * g * (a + g))]
            exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hA_pos)
              (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
          have hsq : (2 + a * g - d * (a + 2 * g)) ^ 2 ≤ (a * rho θ d) ^ 2 := by linarith
          nlinarith only [hRpos, hsq]
        · push Not at hdp
          have hd_gt : d₀ < d := lt_trans hd₀_lt_dp hdp
          have hmul : d₀ * (a + 2 * g) < d * (a + 2 * g) :=
            mul_lt_mul_of_pos_right hd_gt ha2g
          have hLneg : 2 + a * g - d * (a + 2 * g) < 0 := by linarith
          linarith

/-- Helper: if `f` is continuous on `[a, ∞)` and antitone on `[a, ∞)`, then
`sSup (f '' Set.Ioi a) = f a`. -/
private theorem sSup_image_Ioi_of_antitoneOn {f : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousWithinAt f (Set.Ioi a) a) (hanti : AntitoneOn f (Set.Ici a)) :
    sSup (f '' Set.Ioi a) = f a := by
  have hne : (f '' Set.Ioi a).Nonempty := ⟨f (a + 1), a + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩
  have hub : ∀ y ∈ f '' Set.Ioi a, y ≤ f a := by
    rintro y ⟨x, hx, rfl⟩
    exact hanti le_rfl (le_of_lt hx) (le_of_lt hx)
  apply le_antisymm (csSup_le hne hub)
  have htend : Filter.Tendsto (fun n : ℕ ↦ f (a + 1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds (f a)) := by
    refine hcont.tendsto.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add h0
    · exact Filter.Eventually.of_forall fun n ↦
        Set.mem_Ioi.mpr (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  exact le_of_tendsto' htend fun n ↦
    le_csSup ⟨f a, hub⟩
      ⟨a + 1 / ((n : ℝ) + 1),
        Set.mem_Ioi.mpr (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]), rfl⟩

/-- Strict monotonicity of `d ↦ CR(s, d, θ)` on `[0, dMinus s θ]` when `1 + α cos θ ≥ 0`. -/
public theorem crRatio_strictMonoOn_le_dMinus {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hs : 0 ≤ s) (hrad : 0 ≤ 1 + alpha s θ * Real.cos θ) :
    StrictMonoOn (fun d ↦ crRatio s d θ) (Set.Icc 0 (dMinus s θ)) := by
  have hsign := (crRatio_deriv_sign hθ0 hθπ hs hrad).1
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (dMinus s θ))
    ((continuousOn_crRatio s θ).mono fun d hd ↦ hd.1) ?_
  intro d hd
  rw [interior_Icc] at hd
  rw [(hasDerivAt_crRatio hθ0 hθπ (le_of_lt hd.1)).deriv]
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  have hden : 0 < rho θ d * (rho θ d + d) ^ 2 :=
    mul_pos (rho_pos_of_sin_ne_zero hsin d)
      (sq_pos_of_pos (lt_of_lt_of_le one_pos (one_le_rho_add θ (le_of_lt hd.1))))
  exact div_pos (hsign d (le_of_lt hd.1) hd.2) hden

/-- Monotonicity of `d ↦ CR(s, d, θ)` on `[0, dMinus s θ]` when `1 + α cos θ ≥ 0`. -/
public theorem crRatio_monotoneOn_le_dMinus {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hs : 0 ≤ s) (hrad : 0 ≤ 1 + alpha s θ * Real.cos θ) :
    MonotoneOn (fun d ↦ crRatio s d θ) (Set.Icc 0 (dMinus s θ)) :=
  (crRatio_strictMonoOn_le_dMinus hθ0 hθπ hs hrad).monotoneOn

/-- Antitonicity of `d ↦ CR(s, d, θ)` on `[max 0 (dMinus s θ), ∞)` when `1 + α cos θ ≥ 0`. -/
public theorem crRatio_antitoneOn_ge_dMinus {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hs : 0 ≤ s) (hrad : 0 ≤ 1 + alpha s θ * Real.cos θ) :
    AntitoneOn (fun d ↦ crRatio s d θ) (Set.Ici (max 0 (dMinus s θ))) := by
  have hsign := (crRatio_deriv_sign hθ0 hθπ hs hrad).2
  set a := max 0 (dMinus s θ)
  refine antitoneOn_of_deriv_nonpos (convex_Ici a)
    ((continuousOn_crRatio s θ).mono fun d hd ↦ le_trans (le_max_left _ _) hd) ?_ ?_
  · intro d hd
    rw [interior_Ici] at hd
    have hhd : 0 ≤ d := le_trans (le_max_left _ _) (le_of_lt hd)
    exact (hasDerivAt_crRatio hθ0 hθπ hhd).differentiableAt.differentiableWithinAt
  · intro d hd
    rw [interior_Ici] at hd
    have hhd : 0 ≤ d := le_trans (le_max_left _ _) (le_of_lt hd)
    have hdm : dMinus s θ ≤ d := le_trans (le_max_right _ _) (le_of_lt hd)
    rw [(hasDerivAt_crRatio hθ0 hθπ hhd).deriv]
    have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
    have hden : 0 < rho θ d * (rho θ d + d) ^ 2 :=
      mul_pos (rho_pos_of_sin_ne_zero hsin d)
        (sq_pos_of_pos (lt_of_lt_of_le one_pos (one_le_rho_add θ hhd)))
    exact div_nonpos_of_nonpos_of_nonneg (hsign d hhd hdm) (le_of_lt hden)

/-- Global maximum property of `dMinus s θ` on `[0, ∞)` when `0 ≤ 1 + α cos θ` and
`0 ≤ dMinus s θ`. -/
public theorem crRatio_le_crRatio_dMinus {θ s d : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hs : 0 ≤ s) (hrad : 0 ≤ 1 + alpha s θ * Real.cos θ) (hdm : 0 ≤ dMinus s θ) (hd : 0 ≤ d) :
    crRatio s d θ ≤ crRatio s (dMinus s θ) θ := by
  rcases le_total d (dMinus s θ) with hle | hge
  · exact crRatio_monotoneOn_le_dMinus hθ0 hθπ hs hrad ⟨hd, hle⟩ ⟨hdm, le_rfl⟩ hle
  · have hmax : max 0 (dMinus s θ) = dMinus s θ := max_eq_right hdm
    have hanti := crRatio_antitoneOn_ge_dMinus hθ0 hθπ hs hrad
    rw [hmax] at hanti
    exact hanti le_rfl hge hge

/-- **Lemma 3.2 (`lem:case_d_gt_s`, continuous-extension form)**: For all `θ ∈ (0, π)` and `s ≥ 0`,
`CR_{d > s}(s, θ) = CR(s, d_-(s, θ), θ)` if `1 + α cos θ ≥ 0` and `d_-(s, θ) > s`, and
`CR(s, s, θ)` otherwise. -/
public theorem crGt_eq {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hs : 0 ≤ s) :
    crGt s θ = if 0 ≤ 1 + alpha s θ * Real.cos θ ∧ s < dMinus s θ
      then crRatio s (dMinus s θ) θ
      else crRatio s s θ := by
  unfold crGt
  split_ifs with hcond
  · rcases hcond with ⟨hrad, hlt⟩
    have hdm_nonneg : 0 ≤ dMinus s θ := le_of_lt (lt_of_le_of_lt hs hlt)
    have hne : ((fun d ↦ crRatio s d θ) '' Set.Ioi s).Nonempty :=
      ⟨crRatio s (dMinus s θ) θ, dMinus s θ, hlt, rfl⟩
    have hub : ∀ y ∈ (fun d ↦ crRatio s d θ) '' Set.Ioi s, y ≤ crRatio s (dMinus s θ) θ := by
      rintro y ⟨d, hd, rfl⟩
      exact crRatio_le_crRatio_dMinus hθ0 hθπ hs hrad hdm_nonneg (le_of_lt (lt_of_le_of_lt hs hd))
    exact le_antisymm (csSup_le hne hub)
      (le_csSup ⟨crRatio s (dMinus s θ) θ, hub⟩ ⟨dMinus s θ, hlt, rfl⟩)
  · have hcont_s : ContinuousWithinAt (fun d ↦ crRatio s d θ) (Set.Ioi s) s :=
      ((continuousOn_crRatio s θ).mono (fun d hd ↦ le_trans hs hd) s le_rfl).mono
        Set.Ioi_subset_Ici_self
    by_cases hrad : 0 ≤ 1 + alpha s θ * Real.cos θ
    · have hle : dMinus s θ ≤ s := by
        by_contra hgt
        exact hcond ⟨hrad, not_le.mp hgt⟩
      have hmax_le : max 0 (dMinus s θ) ≤ s := max_le hs hle
      have hanti : AntitoneOn (fun d ↦ crRatio s d θ) (Set.Ici s) :=
        (crRatio_antitoneOn_ge_dMinus hθ0 hθπ hs hrad).mono (Set.Ici_subset_Ici.mpr hmax_le)
      exact sSup_image_Ioi_of_antitoneOn hcont_s hanti
    · push Not at hrad
      have hanti : AntitoneOn (fun d ↦ crRatio s d θ) (Set.Ici s) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici s)
          ((continuousOn_crRatio s θ).mono fun d hd ↦ le_trans hs hd) ?_ ?_
        · intro d hd
          rw [interior_Ici] at hd
          have hhd : 0 ≤ d := le_trans hs (le_of_lt hd)
          exact (hasDerivAt_crRatio hθ0 hθπ hhd).differentiableAt.differentiableWithinAt
        · intro d hd
          rw [interior_Ici] at hd
          have hhd : 0 ≤ d := le_trans hs (le_of_lt hd)
          rw [(hasDerivAt_crRatio hθ0 hθπ hhd).deriv]
          have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
          have hden : 0 < rho θ d * (rho θ d + d) ^ 2 :=
            mul_pos (rho_pos_of_sin_ne_zero hsin d)
              (sq_pos_of_pos (lt_of_lt_of_le one_pos (one_le_rho_add θ hhd)))
          exact div_nonpos_of_nonpos_of_nonneg
            (crRatio_deriv_nonpos_of_disc_nonpos hθ0 hθπ hs (le_of_lt hrad)) (le_of_lt hden)
      exact sSup_image_Ioi_of_antitoneOn hcont_s hanti

/-- **Lemma 3.2 (`lem:case_d_gt_s`, literal `dMinusRaw` form)**: For `θ ∈ (0, π)` with
`θ ≠ π / 2` (`cos θ ≠ 0`) and `s ≥ 0`, `CR_{d > s}(s, θ)` equals the literal piecewise formula
using `dMinusRaw`. -/
public theorem crGt_eq_dMinusRaw {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hcos : Real.cos θ ≠ 0) (hs : 0 ≤ s) :
    crGt s θ = if 0 ≤ 1 + alpha s θ * Real.cos θ ∧ s < dMinusRaw s θ
      then crRatio s (dMinusRaw s θ) θ
      else crRatio s s θ := by
  rw [crGt_eq hθ0 hθπ hs]
  by_cases hrad : 0 ≤ 1 + alpha s θ * Real.cos θ
  · rw [dMinus_eq_dMinusRaw hθ0 hθπ hs hcos hrad]
  · simp [hrad]

/-- Lower bound `crRatio s s θ ≤ crGt s θ` for all `θ ∈ (0, π)` and `s ≥ 0`. -/
public theorem crRatio_self_le_crGt {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hs : 0 ≤ s) :
    crRatio s s θ ≤ crGt s θ := by
  rw [crGt_eq hθ0 hθπ hs]
  split_ifs with h
  · exact crRatio_le_crRatio_dMinus hθ0 hθπ hs h.1 (le_of_lt (lt_of_le_of_lt hs h.2)) hs
  · exact le_rfl

/-- Boundedness above of the `d > s` ratio image. -/
public theorem bddAbove_crRatio_Ioi {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hs : 0 ≤ s) :
    BddAbove ((fun d ↦ crRatio s d θ) '' Set.Ioi s) := by
  refine ⟨crGt s θ, ?_⟩
  rintro y ⟨d, hd, rfl⟩
  rw [crGt_eq hθ0 hθπ hs]
  split_ifs with hcond
  · exact crRatio_le_crRatio_dMinus hθ0 hθπ hs hcond.1
      (le_of_lt (lt_of_le_of_lt hs hcond.2)) (le_of_lt (lt_of_le_of_lt hs hd))
  · by_cases hrad : 0 ≤ 1 + alpha s θ * Real.cos θ
    · have hle : dMinus s θ ≤ s := by
        by_contra hgt
        exact hcond ⟨hrad, not_le.mp hgt⟩
      have hanti := crRatio_antitoneOn_ge_dMinus hθ0 hθπ hs hrad
      exact hanti (max_le hs hle) (le_trans (max_le hs hle) (le_of_lt hd)) (le_of_lt hd)
    · push Not at hrad
      have hanti : AntitoneOn (fun d ↦ crRatio s d θ) (Set.Ici s) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici s)
          ((continuousOn_crRatio s θ).mono fun x hx ↦ le_trans hs hx) ?_ ?_
        · intro x hx
          rw [interior_Ici] at hx
          have hhx : 0 ≤ x := le_trans hs (le_of_lt hx)
          exact (hasDerivAt_crRatio hθ0 hθπ hhx).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          have hhx : 0 ≤ x := le_trans hs (le_of_lt hx)
          rw [(hasDerivAt_crRatio hθ0 hθπ hhx).deriv]
          have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
          have hden : 0 < rho θ x * (rho θ x + x) ^ 2 :=
            mul_pos (rho_pos_of_sin_ne_zero hsin x)
              (sq_pos_of_pos (lt_of_lt_of_le one_pos (one_le_rho_add θ hhx)))
          exact div_nonpos_of_nonpos_of_nonneg
            (crRatio_deriv_nonpos_of_disc_nonpos hθ0 hθπ hs (le_of_lt hrad)) (le_of_lt hden)
      exact hanti le_rfl (le_of_lt hd) (le_of_lt hd)

/-- Pointwise upper bound `crRatio s d θ ≤ crGt s θ` for `d > s`. -/
public theorem crRatio_le_crGt {θ s d : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hs : 0 ≤ s)
    (hsd : s < d) :
    crRatio s d θ ≤ crGt s θ :=
  le_csSup (bddAbove_crRatio_Ioi hθ0 hθπ hs) ⟨d, hsd, rfl⟩

end Lemma32

section Lemma33

/-- Derivative of `α ↦ d_-(α, θ)` (`main.tex`, proof of Lemma `lem:d_minus_decreasing`). -/
private theorem hasDerivAt_dMinus_alpha {θ a : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (ha_ge : 1 ≤ a) (hrad : 0 < 1 + a * Real.cos θ) :
    HasDerivAt
      (fun x ↦ (4 + 4 * x * Real.cos θ - x ^ 2 * (1 - Real.cos θ ^ 2)) /
        (2 * (x * (1 + Real.cos θ ^ 2) + 2 * Real.cos θ +
          x * Real.sqrt ((1 - Real.cos θ ^ 2) * (1 + x * Real.cos θ)))))
      (-(Real.sin θ * (a ^ 2 + 3 * a * Real.cos θ + 2 +
          2 * Real.sin θ * Real.sqrt (1 + a * Real.cos θ))) /
        (4 * (a + Real.cos θ) ^ 2 * Real.sqrt (1 + a * Real.cos θ))) a := by
  set g := Real.cos θ
  set s := Real.sin θ
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have h1mg2 : 1 - g ^ 2 = s ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq θ; linarith
  have hag_pos : 0 < a + g := by
    have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_of_lt hθ0, le_of_lt hθπ⟩)
      (Set.mem_Icc.mpr ⟨le_of_lt Real.pi_pos, le_rfl⟩) hθπ
    rw [Real.cos_pi] at hlt
    linarith
  have hu_pos : 0 < Real.sqrt (1 + a * g) := Real.sqrt_pos.mpr hrad
  by_cases hg0 : g = 0
  · have hs1 : s = 1 := by
      have hcs := Real.cos_sq_add_sin_sq θ
      have hsq : s ^ 2 = 1 := by nlinarith
      nlinarith
    have hfn : ∀ᶠ x in nhds a,
        (4 + 4 * x * g - x ^ 2 * (1 - g ^ 2)) /
          (2 * (x * (1 + g ^ 2) + 2 * g + x * Real.sqrt ((1 - g ^ 2) * (1 + x * g)))) =
        (4 - x ^ 2) / (4 * x) := by
      filter_upwards [eventually_gt_nhds (by linarith : (0 : ℝ) < a)] with x hx
      simp only [hg0, mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_one, Real.sqrt_one]
      have hxne : x ≠ 0 := ne_of_gt hx
      field_simp
      ring
    have hderiv : HasDerivAt (fun x : ℝ ↦ (4 - x ^ 2) / (4 * x))
        (-(a ^ 2 + 4) / (4 * a ^ 2)) a := by
      have hnum : HasDerivAt (fun x : ℝ ↦ 4 - x ^ 2) (-2 * a) a := by
        have h := (hasDerivAt_const a (4 : ℝ)).fun_sub (hasDerivAt_pow 2 a)
        simpa [pow_one] using h
      have hden : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 a := by
        simpa using (hasDerivAt_id a).const_mul 4
      have hq := hnum.fun_div hden (by linarith)
      have heq : ((-2 * a) * (4 * a) - (4 - a ^ 2) * 4) / (4 * a) ^ 2 =
          -(a ^ 2 + 4) / (4 * a ^ 2) := by
        have hane : a ≠ 0 := by linarith
        field_simp
        ring
      rwa [heq] at hq
    have htarget : -(s * (a ^ 2 + 3 * a * g + 2 + 2 * s * Real.sqrt (1 + a * g))) /
        (4 * (a + g) ^ 2 * Real.sqrt (1 + a * g)) = -(a ^ 2 + 4) / (4 * a ^ 2) := by
      simp only [hg0, hs1, mul_zero, add_zero, mul_one, Real.sqrt_one, one_mul]
      ring
    rw [htarget]
    exact hderiv.congr_of_eventuallyEq hfn
  · -- `g ≠ 0`: locally equal to `(x (1 + g²) + 2 g - x s √(1 + x g)) / (2 g (x + g))`
    have hfn : ∀ᶠ x in nhds a,
        (4 + 4 * x * g - x ^ 2 * (1 - g ^ 2)) /
          (2 * (x * (1 + g ^ 2) + 2 * g + x * Real.sqrt ((1 - g ^ 2) * (1 + x * g)))) =
        (x * (1 + g ^ 2) + 2 * g - x * s * Real.sqrt (1 + x * g)) / (2 * g * (x + g)) := by
      have hev1 : ∀ᶠ x in nhds a, 0 < 1 + x * g :=
        (Continuous.continuousAt (by fun_prop)).eventually (Ioi_mem_nhds hrad)
      have hev2 : ∀ᶠ x in nhds a, 0 < x + g :=
        (Continuous.continuousAt (by fun_prop)).eventually (Ioi_mem_nhds hag_pos)
      have hev3 : ∀ᶠ x in nhds a, 0 < x * (1 + g ^ 2) + 2 * g := by
        have hbase : 0 < a * (1 + g ^ 2) + 2 * g := by
          have hcos_lt : g ^ 2 < 1 := by nlinarith [sq_pos_of_pos hs_pos]
          nlinarith [sq_nonneg (1 + g), sq_nonneg (1 - g)]
        exact (Continuous.continuousAt (by fun_prop)).eventually (Ioi_mem_nhds hbase)
      have hev4 : ∀ᶠ x in nhds a, 0 < x :=
        eventually_gt_nhds (by linarith : (0 : ℝ) < a)
      filter_upwards [hev1, hev2, hev3, hev4] with x hx1 hx2 hx3 hx4
      have hR : Real.sqrt ((1 - g ^ 2) * (1 + x * g)) = s * Real.sqrt (1 + x * g) := by
        rw [h1mg2, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq (le_of_lt hs_pos)]
      rw [hR]
      set u := Real.sqrt (1 + x * g)
      have hu2 : u ^ 2 = 1 + x * g := Real.sq_sqrt (le_of_lt hx1)
      have hd1 : 2 * (x * (1 + g ^ 2) + 2 * g + x * (s * u)) ≠ 0 := by
        have : 0 ≤ x * (s * u) := by positivity
        linarith
      have hd2 : 2 * g * (x + g) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hg0) (ne_of_gt hx2)
      rw [div_eq_div_iff hd1 hd2]
      have hsq_s : s ^ 2 = 1 - g ^ 2 := h1mg2.symm
      calc (4 + 4 * x * g - x ^ 2 * (1 - g ^ 2)) * (2 * g * (x + g))
          = 2 * ((x * (1 + g ^ 2) + 2 * g) ^ 2 - x ^ 2 * (1 - g ^ 2) * (1 + x * g)) := by ring
        _ = 2 * ((x * (1 + g ^ 2) + 2 * g) ^ 2 - x ^ 2 * s ^ 2 * u ^ 2) := by
            rw [← hsq_s, ← hu2]
        _ = (x * (1 + g ^ 2) + 2 * g - x * s * u) *
              (2 * (x * (1 + g ^ 2) + 2 * g + x * (s * u))) := by ring
    have hu_deriv : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x * g))
        (g / (2 * Real.sqrt (1 + a * g))) a := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x * g) g a := by
        have h := (hasDerivAt_const a (1 : ℝ)).fun_add ((hasDerivAt_id a).mul_const g)
        simpa using h
      exact hlin.sqrt (ne_of_gt hrad)
    have hprod : HasDerivAt (fun x : ℝ ↦ x * s * Real.sqrt (1 + x * g))
        (s * Real.sqrt (1 + a * g) + a * s * (g / (2 * Real.sqrt (1 + a * g)))) a := by
      have hxs : HasDerivAt (fun x : ℝ ↦ x * s) s a := by
        simpa using (hasDerivAt_id a).mul_const s
      exact hxs.fun_mul hu_deriv
    have hnum : HasDerivAt (fun x : ℝ ↦ x * (1 + g ^ 2) + 2 * g - x * s * Real.sqrt (1 + x * g))
        ((1 + g ^ 2) -
          (s * Real.sqrt (1 + a * g) + a * s * (g / (2 * Real.sqrt (1 + a * g))))) a := by
      have hl : HasDerivAt (fun x : ℝ ↦ x * (1 + g ^ 2) + 2 * g) (1 + g ^ 2) a := by
        have h := ((hasDerivAt_id a).mul_const (1 + g ^ 2)).fun_add (hasDerivAt_const a (2 * g))
        simpa using h
      exact hl.fun_sub hprod
    have hden : HasDerivAt (fun x : ℝ ↦ 2 * g * (x + g)) (2 * g) a := by
      simpa using ((hasDerivAt_id a).add_const g).const_mul (2 * g)
    have hq := hnum.fun_div hden (mul_ne_zero (mul_ne_zero two_ne_zero hg0) (ne_of_gt hag_pos))
    have hEq : (((1 + g ^ 2) -
          (s * Real.sqrt (1 + a * g) + a * s * (g / (2 * Real.sqrt (1 + a * g))))) *
          (2 * g * (a + g)) -
          (a * (1 + g ^ 2) + 2 * g - a * s * Real.sqrt (1 + a * g)) * (2 * g)) /
          (2 * g * (a + g)) ^ 2 =
        -(s * (a ^ 2 + 3 * a * g + 2 + 2 * s * Real.sqrt (1 + a * g))) /
          (4 * (a + g) ^ 2 * Real.sqrt (1 + a * g)) := by
      set u := Real.sqrt (1 + a * g)
      have hu2 : u ^ 2 = 1 + a * g := Real.sq_sqrt (le_of_lt hrad)
      have hune : u ≠ 0 := ne_of_gt hu_pos
      have hagne : a + g ≠ 0 := ne_of_gt hag_pos
      have hs2 : s ^ 2 = 1 - g ^ 2 := h1mg2.symm
      field_simp
      ring_nf
      rw [hs2, hu2]
      ring
    rw [hEq] at hq
    exact hq.congr_of_eventuallyEq hfn

/-- Whenever `0 ≤ 1 + α cos θ` and `0 < dMinus s θ`, we actually have strict inequality
`0 < 1 + α cos θ`. -/
public theorem one_add_alpha_cos_pos_of_dMinus_pos {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hs : 0 ≤ s) (hrad : 0 ≤ 1 + alpha s θ * Real.cos θ) (hdm : 0 < dMinus s θ) :
    0 < 1 + alpha s θ * Real.cos θ := by
  refine lt_of_le_of_ne hrad fun hEq ↦ ?_
  have hden := dMinus_denom_pos hθ0 hθπ hs
  have hnum_pos : 0 < 4 + 4 * alpha s θ * Real.cos θ - alpha s θ ^ 2 * (1 - Real.cos θ ^ 2) := by
    unfold dMinus at hdm
    exact (div_pos_iff_of_pos_right hden).mp hdm
  have h1mg2 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq θ; linarith
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have ha_pos : 0 < alpha s θ := alpha_pos hs θ
  rw [h1mg2] at hnum_pos
  have hneg : 4 + 4 * alpha s θ * Real.cos θ - alpha s θ ^ 2 * Real.sin θ ^ 2 < 0 := by
    nlinarith [sq_pos_of_pos ha_pos, sq_pos_of_pos hsin_pos]
  linarith

/-- Continuity of `s ↦ dMinus s θ` on `{s | 0 ≤ s ∧ 0 ≤ 1 + α(s, θ) cos θ}`. -/
public theorem continuousOn_dMinus {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    ContinuousOn (fun s ↦ dMinus s θ) {s : ℝ | 0 ≤ s ∧ 0 ≤ 1 + alpha s θ * Real.cos θ} := by
  unfold dMinus
  refine ContinuousOn.div ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro s hs
    exact ne_of_gt (dMinus_denom_pos hθ0 hθπ hs.1)

/-- **Lemma 3.3 (`lem:d_minus_decreasing`)**: For `θ ∈ (0, π)`, `s ↦ d_-(s, θ)` is strictly
decreasing on `{s ≥ 0 | 0 < 1 + α(s, θ) cos θ}`, and in particular wherever `d_-(s, θ) > 0`. -/
public theorem dMinus_strictAntiOn {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    StrictAntiOn (fun s ↦ dMinus s θ) {s : ℝ | 0 ≤ s ∧ 0 < 1 + alpha s θ * Real.cos θ} := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
  have hconv : Convex ℝ {s : ℝ | 0 ≤ s ∧ 0 < 1 + alpha s θ * Real.cos θ} := by
    intro x hx y hy a b ha hb hab
    have hxy_min : min x y ≤ a * x + b * y := by
      calc min x y = a * min x y + b * min x y := by rw [← add_mul, hab, one_mul]
        _ ≤ a * x + b * y := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
    have hxy_max : a * x + b * y ≤ max x y := by
      calc a * x + b * y ≤ a * max x y + b * max x y :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
        _ = max x y := by rw [← add_mul, hab, one_mul]
    refine ⟨by simpa [smul_eq_mul] using le_trans (le_min hx.1 hy.1) hxy_min, ?_⟩
    simp only [smul_eq_mul]
    rcases le_total 0 (Real.cos θ) with hg | hg
    · have : 0 ≤ alpha (a * x + b * y) θ * Real.cos θ :=
        mul_nonneg (le_of_lt (alpha_pos (le_trans (le_min hx.1 hy.1) hxy_min) θ)) hg
      linarith
    · have hmono := (alpha_strictMono hsin_ne).monotone hxy_max
      have hmax_rad : 0 < 1 + alpha (max x y) θ * Real.cos θ := by
        rcases le_total x y with hle | hle
        · rw [max_eq_right hle]; exact hy.2
        · rw [max_eq_left hle]; exact hx.2
      nlinarith
  have hderiv : ∀ s ∈ {s : ℝ | 0 ≤ s ∧ 0 < 1 + alpha s θ * Real.cos θ},
      ∃ dval < 0, HasDerivAt (fun x ↦ dMinus x θ) dval s := by
    intro s hs
    have hd_a := hasDerivAt_dMinus_alpha hθ0 hθπ (one_le_alpha hs.1 θ) hs.2
    have hd_s := hasDerivAt_alpha hsin_ne s
    have hcomp0 := HasDerivAt.comp (h := fun x ↦ alpha x θ) s hd_a hd_s
    have hcomp : HasDerivAt (fun x ↦ dMinus x θ)
        ((-(Real.sin θ * (alpha s θ ^ 2 + 3 * alpha s θ * Real.cos θ + 2 +
            2 * Real.sin θ * Real.sqrt (1 + alpha s θ * Real.cos θ))) /
          (4 * (alpha s θ + Real.cos θ) ^ 2 * Real.sqrt (1 + alpha s θ * Real.cos θ))) *
          ((rho θ s + s - Real.cos θ) / rho θ s)) s := by
      simpa only [Function.comp_def, dMinus] using hcomp0
    set a := alpha s θ
    set g := Real.cos θ
    have hag : 0 < a + g := alpha_add_cos_pos hθ0 hθπ hs.1
    have hu : 0 < Real.sqrt (1 + a * g) := Real.sqrt_pos.mpr hs.2
    have ha_pos : 0 < a := alpha_pos hs.1 θ
    have hpoly : 0 < a ^ 2 + 3 * a * g + 2 + 2 * Real.sin θ * Real.sqrt (1 + a * g) := by
      have hrew : a ^ 2 + 3 * a * g + 2 = a * (a + g) + 2 * (1 + a * g) := by ring
      have h1 : 0 < a * (a + g) := mul_pos ha_pos hag
      have h2 : 0 < 2 * (1 + a * g) := by linarith [hs.2]
      have h3 : 0 < 2 * Real.sin θ * Real.sqrt (1 + a * g) := by positivity
      linarith
    have hfac1 : -(Real.sin θ * (a ^ 2 + 3 * a * g + 2 +
        2 * Real.sin θ * Real.sqrt (1 + a * g))) /
        (4 * (a + g) ^ 2 * Real.sqrt (1 + a * g)) < 0 := by
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hsin_pos hpoly)) (by positivity)
    have hfac2 : 0 < (rho θ s + s - g) / rho θ s :=
      div_pos (rho_add_sub_cos_pos hsin_ne s) (rho_pos_of_sin_ne_zero hsin_ne s)
    exact ⟨_, mul_neg_of_neg_of_pos hfac1 hfac2, hcomp⟩
  refine strictAntiOn_of_deriv_neg hconv ?_ ?_
  · exact (continuousOn_dMinus hθ0 hθπ).mono fun s hs ↦ ⟨hs.1, le_of_lt hs.2⟩
  · intro s hs
    have hs_mem : s ∈ {s : ℝ | 0 ≤ s ∧ 0 < 1 + alpha s θ * Real.cos θ} := interior_subset hs
    rcases hderiv s hs_mem with ⟨dval, hdneg, hd⟩
    rwa [hd.deriv]

/-- **Lemma 3.3 (`lem:d_minus_decreasing`, positivity-domain form)**: `d_-(s, θ)` is strictly
decreasing in `s` wherever `d_-(s, θ) > 0`. -/
public theorem dMinus_strictAntiOn_pos {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    StrictAntiOn (fun s ↦ dMinus s θ)
      {s : ℝ | 0 ≤ s ∧ 0 ≤ 1 + alpha s θ * Real.cos θ ∧ 0 < dMinus s θ} :=
  (dMinus_strictAntiOn hθ0 hθπ).mono fun _ hs ↦
    ⟨hs.1, one_add_alpha_cos_pos_of_dMinus_pos hθ0 hθπ hs.1 hs.2.1 hs.2.2⟩

end Lemma33

section Theorem34

/-- At `s = 0`, `1 ≤ crGt 0 θ` for all `θ ∈ (0, π)`. -/
public theorem one_le_crGt_zero {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    1 ≤ crGt 0 θ := by
  have h := crRatio_self_le_crGt hθ0 hθπ le_rfl
  simpa [crRatio, rho_zero] using h

/-- For `θ ∈ (0, π)` and `s ≥ 0`, `crAs s θ = max (alpha s θ) (crGt s θ)`. -/
public theorem crAs_eq_max_alpha {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hs : 0 ≤ s) :
    crAs s θ = max (alpha s θ) (crGt s θ) := by
  unfold crAs
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [crLeq_zero, alpha_zero]
    have h1 := one_le_crGt_zero hθ0 hθπ
    rw [max_eq_right (le_trans zero_le_one h1), max_eq_right h1]
  · rw [crLeq_eq_alpha hs_pos θ]

/-- `crAs s θ ≥ 1` for `θ ∈ (0, π)` and `s ≥ 0`. -/
public theorem one_le_crAs {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hs : 0 ≤ s) :
    1 ≤ crAs s θ := by
  rw [crAs_eq_max_alpha hθ0 hθπ hs]
  exact le_trans (one_le_alpha hs θ) (le_max_left _ _)

/-- **Theorem 3.4 (`thm:as_competitive_ratio`)**: For all `θ ∈ (0, π)` and `s ≥ 0`, the competitive
ratio of Algorithm `A_s` equals `max { CR_{d ≤ s}(s, θ), CR_{d > s}(s, θ) }`. -/
public theorem competitiveRatio_algAs_eq {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hs : 0 ≤ s) :
    competitiveRatio (algAs s hs θ) = ENNReal.ofReal (crAs s θ) := by
  have hcr_nonneg : 0 ≤ crAs s θ := le_trans zero_le_one (one_le_crAs hθ0 hθπ hs)
  apply le_antisymm
  · rw [competitiveRatio_le_iff]
    intro d hd
    have hoff_pos : 0 < unitOfflineTime d θ := unitOfflineTime_pos hd θ
    rw [offlineTime_one]
    by_cases hds : d ≤ s
    · rw [deliveryTime_algAs_of_le hs hθ0 hθπ hd hds,
        ← ENNReal.ofReal_div_of_pos hoff_pos]
      apply ENNReal.ofReal_le_ofReal
      have hs_pos : 0 < s := lt_of_lt_of_le hd hds
      have hge1 : 1 ≤ unitOfflineTime d θ := by
        rw [unitOfflineTime_eq]; exact one_le_rho_add θ (le_of_lt hd)
      calc (rho θ s + s) / unitOfflineTime d θ
          ≤ rho θ s + s := div_le_self (by linarith [rho_nonneg θ s]) hge1
        _ = crLeq s θ := (crLeq_eq_alpha hs_pos θ).symm
        _ ≤ crAs s θ := le_max_left _ _
    · push Not at hds
      rw [deliveryTime_algAs_of_gt hs hθ0 hθπ hd hds,
        ← ENNReal.ofReal_div_of_pos hoff_pos]
      apply ENNReal.ofReal_le_ofReal
      calc (rho θ s + s + 2 * d) / unitOfflineTime d θ
          = crRatio s d θ := by rw [unitOfflineTime_eq, crRatio_eq, alpha_eq]
        _ ≤ crGt s θ := crRatio_le_crGt hθ0 hθπ hs hds
        _ ≤ crAs s θ := le_max_right _ _
  · rw [crAs_eq_max, Monotone.map_max ENNReal.ofReal_mono]
    refine max_le ?_ ?_
    · -- `ENNReal.ofReal (crLeq s θ) ≤ competitiveRatio (algAs s hs θ)`
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · simp [crLeq_zero]
      · rw [crLeq_eq_alpha hs_pos θ]
        by_cases htop : competitiveRatio (algAs s hs θ) = ⊤
        · rw [htop]; exact le_top
        set C := (competitiveRatio (algAs s hs θ)).toReal
        have hC_eq : ENNReal.ofReal C = competitiveRatio (algAs s hs θ) :=
          ENNReal.ofReal_toReal htop
        rw [← hC_eq]
        apply ENNReal.ofReal_le_ofReal
        have hle_ev : ∀ n : ℕ,
            (rho θ s + s) / (rho θ (s / ((n : ℝ) + 1)) + s / ((n : ℝ) + 1)) ≤ C := by
          intro n
          set d := s / ((n : ℝ) + 1)
          have hd : 0 < d := by positivity
          have hds : d ≤ s := div_le_self (le_of_lt hs_pos) (by linarith)
          have hsup := ratio_le_competitiveRatio (algAs s hs θ) hd
          rw [offlineTime_one, deliveryTime_algAs_of_le hs hθ0 hθπ hd hds,
            ← ENNReal.ofReal_div_of_pos (unitOfflineTime_pos hd θ), unitOfflineTime_eq,
            ← hC_eq] at hsup
          exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hsup
        have htend : Filter.Tendsto
            (fun n : ℕ ↦ (rho θ s + s) / (rho θ (s / ((n : ℝ) + 1)) + s / ((n : ℝ) + 1)))
            Filter.atTop (nhds ((rho θ s + s) / (rho θ 0 + 0))) := by
          have h0 : Filter.Tendsto (fun n : ℕ ↦ s / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
          have hden := ((continuous_rho θ).tendsto 0 |>.comp h0).add h0
          exact tendsto_const_nhds.div hden (by simp)
        have hlim := le_of_tendsto' htend hle_ev
        simpa [alpha, rho_zero] using hlim
    · -- `ENNReal.ofReal (crGt s θ) ≤ competitiveRatio (algAs s hs θ)`
      by_cases htop : competitiveRatio (algAs s hs θ) = ⊤
      · rw [htop]; exact le_top
      set C := (competitiveRatio (algAs s hs θ)).toReal
      have hC_eq : ENNReal.ofReal C = competitiveRatio (algAs s hs θ) :=
        ENNReal.ofReal_toReal htop
      rw [← hC_eq]
      apply ENNReal.ofReal_le_ofReal
      refine csSup_le ⟨crRatio s (s + 1) θ, s + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩ ?_
      rintro y ⟨d, hsd, rfl⟩
      have hd : 0 < d := lt_of_le_of_lt hs hsd
      have hsup := ratio_le_competitiveRatio (algAs s hs θ) hd
      rw [offlineTime_one, deliveryTime_algAs_of_gt hs hθ0 hθπ hd hsd,
        ← ENNReal.ofReal_div_of_pos (unitOfflineTime_pos hd θ), unitOfflineTime_eq, ← hC_eq] at hsup
      have hcr : crRatio s d θ = (rho θ s + s + 2 * d) / (rho θ d + d) := by
        rw [crRatio_eq, alpha_eq]
      dsimp only
      rw [hcr]
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hsup

end Theorem34

end Papers.arxiv_2608_12039
