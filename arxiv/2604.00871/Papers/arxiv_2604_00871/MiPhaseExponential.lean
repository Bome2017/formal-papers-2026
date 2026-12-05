module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes G. Borgqvist, "Analytical
   characterisation of the Mi- and To-phases in HeMiTo dynamics: exponential growth and logistic
   saturation of toxic prion-like proteins", arXiv:2604.00871 (v1),
   https://arxiv.org/abs/2604.00871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00871.MiPhaseInner
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Growth Approximation of the Toxic Species in the Mi-Phase

Analytical characterisation of early-time exponential growth of the toxic prion-like species during
the mixed (Mi) phase in Borgqvist (`arXiv:2604.00871v1`, Section 3.3, Theorem 2):

1. **Exponential growth rate and approximation (`toxicGrowthRate`, `innerToxicExpApprox`,
   `innerToxicExpApprox_zero`, `hasDerivAt_innerToxicExpApprox`)**:
   definition of the exponential growth rate `λ = f(v₀) * u₀ - 1` (Eq. 24) and the exponential
   approximation `v₀ * exp(λ * τ)` (Eq. 26) to the inner toxic solution `v_Mi(τ)` (Eq. 23).
2. **Second-order Taylor expansions and $\mathcal{O}(\tau^2)$ error bound
   (`innerToxic_second_order_expansion`, `innerToxicExpApprox_second_order_expansion`,
   `innerToxic_sub_expApprox_second_order_coeff`, `innerToxic_sub_expApprox_bound`,
   `innerToxic_sub_expApprox_isBigO`, `innerToxic_theorem_two`)**:
   rigorous third-order Taylor remainder bounds on `[-R, R]` and as `τ → 0` for both `v_Mi(τ)`
   and `v₀ * exp(λ * τ)`, yielding the explicit $\tau^2$ discrepancy coefficient
   `(v₀ / 2) * (f(v₀) * (c₁ - c₂ * u₀) - λ ^ 2)` (Eq. 30) and the $\mathcal{O}(\tau^2)$
   approximation theorem (Theorem 2, Eq. 25).
3. **Positivity condition for exponential growth (`toxicGrowthRate_pos_iff`,
   `strictMono_innerToxicExpApprox`, `tendsto_innerToxicExpApprox_atTop`)**:
   equivalence `0 < λ ↔ 1 / f(v₀) < u₀` (Eq. 31) and resulting strict monotonicity and unbounded
   exponential growth of `v₀ * exp(λ * τ)` as `τ → ∞`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2604.00871».toxicGrowthRate`,
  `Papers.«arxiv-2604.00871».innerToxicExpApprox`,
  `Papers.«arxiv-2604.00871».innerToxicExpApprox_zero`,
  `Papers.«arxiv-2604.00871».hasDerivAt_innerToxicExpApprox`.
- `Papers.«arxiv-2604.00871».innerToxic_second_order_bound`,
  `Papers.«arxiv-2604.00871».innerToxic_second_order_expansion`,
  `Papers.«arxiv-2604.00871».innerToxicExpApprox_second_order_bound`,
  `Papers.«arxiv-2604.00871».innerToxicExpApprox_second_order_expansion`,
  `Papers.«arxiv-2604.00871».innerToxic_sub_expApprox_second_order_bound`,
  `Papers.«arxiv-2604.00871».innerToxic_sub_expApprox_second_order_coeff`,
  `Papers.«arxiv-2604.00871».innerToxic_sub_expApprox_bound`,
  `Papers.«arxiv-2604.00871».innerToxic_sub_expApprox_isBigO`,
  `Papers.«arxiv-2604.00871».innerToxic_theorem_two`.
- `Papers.«arxiv-2604.00871».toxicGrowthRate_pos_iff`,
  `Papers.«arxiv-2604.00871».strictMono_innerToxicExpApprox`,
  `Papers.«arxiv-2604.00871».tendsto_innerToxicExpApprox_atTop`.

## Source correspondence

- `2026_Borgqvist_HeMiTo_exponential_logistic_arxiv.tex`
  (`arXiv:2604.00871v1`, Section 3.3):
  - Eq. `\eqref{eq:v_Mi_thm_2}`: `innerToxicAlt` and `innerToxic_eq_innerToxicAlt` in
    `MiPhaseInner.lean`.
  - Eq. `\eqref{eq:lambda}`: `toxicGrowthRate`.
  - Eq. `\eqref{eq:exp_approx}`: `innerToxicExpApprox`, `innerToxicExpApprox_zero`,
    `hasDerivAt_innerToxicExpApprox`.
  - Theorem `\ref{thm:exp}` and Eqs. `(25)`, `(27)`–`(30)` (`\eqref{eq:expansion_1}`,
    `\eqref{eq:expansion_2}`): `innerToxic_second_order_bound`,
    `innerToxic_second_order_expansion`, `innerToxicExpApprox_second_order_bound`,
    `innerToxicExpApprox_second_order_expansion`, `innerToxic_sub_expApprox_second_order_bound`,
    `innerToxic_sub_expApprox_second_order_coeff`, `innerToxic_sub_expApprox_bound`,
    `innerToxic_sub_expApprox_isBigO`, `innerToxic_theorem_two`.
  - Eq. `\eqref{eq:u0_large}`: `toxicGrowthRate_pos_iff`, `strictMono_innerToxicExpApprox`,
    `tendsto_innerToxicExpApprox_atTop`.
-/

public section

open Asymptotics Filter Set Topology

namespace Papers.arxiv_2604_00871

/-! ### 1. Exponential Growth Rate and Approximation (Eqs. 23–26) -/

section ExponentialApprox

/-- Exponential growth rate `λ := f(v₀) * u₀ - 1` of the toxic species during the Mi-phase
(Eq. 24). -/
def toxicGrowthRate (f : ℝ → ℝ) (u₀ v₀ : ℝ) : ℝ :=
  f v₀ * u₀ - 1

theorem toxicGrowthRate_def (f : ℝ → ℝ) (u₀ : ℝ) :
    toxicGrowthRate f u₀ = fun v₀ ↦ f v₀ * u₀ - 1 := by
  unfold toxicGrowthRate; rfl

@[simp, grind =] theorem toxicGrowthRate_apply (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    toxicGrowthRate f u₀ v₀ = f v₀ * u₀ - 1 := by
  unfold toxicGrowthRate; rfl

/-- Early-time exponential approximation `v₀ * exp((f(v₀) * u₀ - 1) * τ)` to the inner toxic
solution `v_Mi(τ)` during the Mi-phase (Eq. 26). -/
noncomputable def innerToxicExpApprox (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) : ℝ :=
  v₀ * Real.exp (toxicGrowthRate f u₀ v₀ * τ)

theorem innerToxicExpApprox_def (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    innerToxicExpApprox f u₀ v₀ = fun τ ↦ v₀ * Real.exp (toxicGrowthRate f u₀ v₀ * τ) := by
  unfold innerToxicExpApprox; rfl

@[simp, grind =] theorem innerToxicExpApprox_apply (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) :
    innerToxicExpApprox f u₀ v₀ τ = v₀ * Real.exp (toxicGrowthRate f u₀ v₀ * τ) := by
  unfold innerToxicExpApprox; rfl

/-- At `τ = 0`, the exponential approximation agrees with the initial value `v₀`. -/
theorem innerToxicExpApprox_zero (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    innerToxicExpApprox f u₀ v₀ 0 = v₀ := by
  simp only [innerToxicExpApprox_apply, mul_zero, Real.exp_zero, mul_one]

/-- Pointwise derivative of `innerToxicExpApprox`: `d/dτ (v₀ exp(λ τ)) = λ * (v₀ exp(λ τ))`. -/
theorem hasDerivAt_innerToxicExpApprox (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) :
    HasDerivAt (innerToxicExpApprox f u₀ v₀)
      (toxicGrowthRate f u₀ v₀ * innerToxicExpApprox f u₀ v₀ τ) τ := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (toxicGrowthRate f u₀ v₀ * t))
      (Real.exp (toxicGrowthRate f u₀ v₀ * τ) * toxicGrowthRate f u₀ v₀) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (toxicGrowthRate f u₀ v₀)).exp
  refine (hexp.const_mul v₀).congr_deriv ?_
  simp only [innerToxicExpApprox_apply]
  ring

end ExponentialApprox

/-! ### 2. Second-Order Expansions and Theorem 2 (Eqs. 25, 27–30) -/

section SecondOrderExpansion

private lemma abs_exp_sub_quadratic_le {A x : ℝ} (hA : 0 ≤ A) (hx : x ∈ Icc (-A) A) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ (Real.exp A / 6) * |x| ^ 3 := by
  let g₂ : ℝ → ℝ := fun t ↦ Real.exp t - 1
  let g₁ : ℝ → ℝ := fun t ↦ Real.exp t - (1 + t)
  let g : ℝ → ℝ := fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2)
  have hg₂ : ∀ t, HasDerivAt g₂ (Real.exp t) t := fun t ↦ by
    simpa only [g₂, sub_zero] using (Real.hasDerivAt_exp t).fun_sub (hasDerivAt_const t (1 : ℝ))
  have hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    simpa only [g₁, g₂] using (Real.hasDerivAt_exp t).fun_sub hlin
  have hg : ∀ t, HasDerivAt g (g₁ t) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      have h2 := ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
      refine h2.congr_deriv ?_
      norm_num
    have hpoly : HasDerivAt (fun s : ℝ ↦ 1 + s + s ^ 2 / 2) (1 + t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      exact hlin.fun_add hsq
    simpa only [g, g₁] using (Real.hasDerivAt_exp t).fun_sub hpoly
  have h0_mem : (0 : ℝ) ∈ Icc (-A) A := ⟨by linarith, hA⟩
  have hg₂_bound : ∀ t ∈ Icc (-A) A, |g₂ t| ≤ Real.exp A * |t| := by
    intro t ht
    have hmvt := (convex_Icc (-A) A).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hg₂ s).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
        exact Real.exp_le_exp.mpr hs.2)
      h0_mem ht
    have hg₂0 : g₂ 0 = 0 := by simp [g₂]
    rw [hg₂0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    exact hmvt
  have hg₁_bound : ∀ t ∈ Icc (-A) A, |g₁ t| ≤ (Real.exp A / 2) * t ^ 2 := by
    intro t ht
    have hsq : ∀ s, HasDerivAt (fun u : ℝ ↦ (Real.exp A / 2) * u ^ 2) (Real.exp A * s) s :=
      fun s ↦ ((hasDerivAt_pow 2 s).const_mul (Real.exp A / 2)).congr_deriv (by ring)
    have hderiv_add : ∀ s, HasDerivAt (fun u ↦ g₁ u + (Real.exp A / 2) * u ^ 2)
        (g₂ s + Real.exp A * s) s := fun s ↦ (hg₁ s).add (hsq s)
    have hderiv_sub : ∀ s, HasDerivAt (fun u ↦ g₁ u - (Real.exp A / 2) * u ^ 2)
        (g₂ s - Real.exp A * s) s := fun s ↦ (hg₁ s).sub (hsq s)
    rcases le_total 0 t with ht0 | ht0
    · have hmono : MonotoneOn (fun u ↦ g₁ u + (Real.exp A / 2) * u ^ 2) (Icc 0 A) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 A)
          (fun u _ ↦ (hderiv_add u).continuousAt.continuousWithinAt)
          (fun u hu ↦ (hderiv_add u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
        rw [interior_Icc] at hu
        rw [(hderiv_add u).deriv]
        have hu_mem : u ∈ Icc (-A) A := ⟨by linarith [hu.1], hu.2.le⟩
        have hb := neg_le_of_abs_le (hg₂_bound u hu_mem)
        rw [abs_of_pos hu.1] at hb
        linarith
      have hanti : AntitoneOn (fun u ↦ g₁ u - (Real.exp A / 2) * u ^ 2) (Icc 0 A) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 A)
          (fun u _ ↦ (hderiv_sub u).continuousAt.continuousWithinAt)
          (fun u hu ↦ (hderiv_sub u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
        rw [interior_Icc] at hu
        rw [(hderiv_sub u).deriv]
        have hu_mem : u ∈ Icc (-A) A := ⟨by linarith [hu.1], hu.2.le⟩
        have hb := le_of_abs_le (hg₂_bound u hu_mem)
        rw [abs_of_pos hu.1] at hb
        linarith
      have hlo := hmono ⟨le_rfl, hA⟩ ⟨ht0, ht.2⟩ ht0
      have hhi := hanti ⟨le_rfl, hA⟩ ⟨ht0, ht.2⟩ ht0
      have hg₁0 : g₁ 0 = 0 := by simp [g₁]
      dsimp only at hlo hhi
      rw [hg₁0] at hlo hhi
      norm_num at hlo hhi
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hanti : AntitoneOn (fun u ↦ g₁ u + (Real.exp A / 2) * u ^ 2) (Icc (-A) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-A) 0)
          (fun u _ ↦ (hderiv_add u).continuousAt.continuousWithinAt)
          (fun u hu ↦ (hderiv_add u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
        rw [interior_Icc] at hu
        rw [(hderiv_add u).deriv]
        have hu_mem : u ∈ Icc (-A) A := ⟨hu.1.le, by linarith [hu.2]⟩
        have hb := le_of_abs_le (hg₂_bound u hu_mem)
        rw [abs_of_neg hu.2] at hb
        linarith
      have hmono : MonotoneOn (fun u ↦ g₁ u - (Real.exp A / 2) * u ^ 2) (Icc (-A) 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (-A) 0)
          (fun u _ ↦ (hderiv_sub u).continuousAt.continuousWithinAt)
          (fun u hu ↦ (hderiv_sub u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
        rw [interior_Icc] at hu
        rw [(hderiv_sub u).deriv]
        have hu_mem : u ∈ Icc (-A) A := ⟨hu.1.le, by linarith [hu.2]⟩
        have hb := neg_le_of_abs_le (hg₂_bound u hu_mem)
        rw [abs_of_neg hu.2] at hb
        linarith
      have hlo := hanti ⟨ht.1, ht0⟩ ⟨by linarith, le_rfl⟩ ht0
      have hhi := hmono ⟨ht.1, ht0⟩ ⟨by linarith, le_rfl⟩ ht0
      have hg₁0 : g₁ 0 = 0 := by simp [g₁]
      dsimp only at hlo hhi
      rw [hg₁0] at hlo hhi
      norm_num at hlo hhi
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  let φ_sub : ℝ → ℝ := fun u ↦ g u - (Real.exp A / 6) * u ^ 3
  let φ_add : ℝ → ℝ := fun u ↦ g u + (Real.exp A / 6) * u ^ 3
  have hcube : ∀ u, HasDerivAt (fun s : ℝ ↦ (Real.exp A / 6) * s ^ 3)
      ((Real.exp A / 2) * u ^ 2) u :=
    fun u ↦ ((hasDerivAt_pow 3 u).const_mul (Real.exp A / 6)).congr_deriv (by ring)
  have hφ_sub_deriv : ∀ u, HasDerivAt φ_sub (g₁ u - (Real.exp A / 2) * u ^ 2) u :=
    fun u ↦ (hg u).sub (hcube u)
  have hφ_add_deriv : ∀ u, HasDerivAt φ_add (g₁ u + (Real.exp A / 2) * u ^ 2) u :=
    fun u ↦ (hg u).add (hcube u)
  have hφ_sub_anti : AntitoneOn φ_sub (Icc (-A) A) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (-A) A)
      (fun u _ ↦ (hφ_sub_deriv u).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hφ_sub_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [(hφ_sub_deriv u).deriv]
    have hb := le_of_abs_le (hg₁_bound u (interior_subset hu))
    linarith
  have hφ_add_mono : MonotoneOn φ_add (Icc (-A) A) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-A) A)
      (fun u _ ↦ (hφ_add_deriv u).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hφ_add_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [(hφ_add_deriv u).deriv]
    have hb := neg_le_of_abs_le (hg₁_bound u (interior_subset hu))
    linarith
  have hφ_sub0 : φ_sub 0 = 0 := by simp [φ_sub, g]
  have hφ_add0 : φ_add 0 = 0 := by simp [φ_add, g]
  change |g x| ≤ (Real.exp A / 6) * |x| ^ 3
  rcases le_total 0 x with hx0 | hx0
  · have h1 := hφ_sub_anti h0_mem hx hx0
    have h2 := hφ_add_mono h0_mem hx hx0
    rw [hφ_sub0] at h1
    rw [hφ_add0] at h2
    dsimp only [φ_sub, φ_add] at h1 h2
    rw [abs_of_nonneg hx0]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h1 := hφ_sub_anti hx h0_mem hx0
    have h2 := hφ_add_mono hx h0_mem hx0
    rw [hφ_sub0] at h1
    rw [hφ_add0] at h2
    dsimp only [φ_sub, φ_add] at h1 h2
    have habs3 : |x| ^ 3 = -x ^ 3 := by
      rw [abs_of_nonpos hx0]
      ring
    rw [habs3]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_exp_mul_sub_quadratic_le {R : ℝ} (hR : 0 ≤ R) (a : ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc (-R) R) :
    |Real.exp (a * τ) - (1 + a * τ + (a * τ) ^ 2 / 2)| ≤
      (|a| ^ 3 * Real.exp (|a| * R) / 6) * |τ| ^ 3 := by
  have hA : 0 ≤ |a| * R := by positivity
  have hx : a * τ ∈ Icc (-(|a| * R)) (|a| * R) := by
    rw [mem_Icc, ← abs_le, abs_mul]
    rw [mem_Icc, ← abs_le] at hτ
    exact mul_le_mul_of_nonneg_left hτ (abs_nonneg a)
  have h := abs_exp_sub_quadratic_le hA hx
  have habs : |a * τ| ^ 3 = |a| ^ 3 * |τ| ^ 3 := by
    rw [abs_mul, mul_pow]
  rw [habs] at h
  calc |Real.exp (a * τ) - (1 + a * τ + (a * τ) ^ 2 / 2)|
    _ ≤ (Real.exp (|a| * R) / 6) * (|a| ^ 3 * |τ| ^ 3) := h
    _ = (|a| ^ 3 * Real.exp (|a| * R) / 6) * |τ| ^ 3 := by ring

private lemma isBigO_nhds_zero_of_bound_Icc {h : ℝ → ℝ} {k : ℕ}
    (hb : ∃ C ≥ (0 : ℝ), ∀ τ ∈ Icc (-1) 1, |h τ| ≤ C * |τ| ^ k) :
    h =O[𝓝 0] (fun τ ↦ τ ^ k) := by
  obtain ⟨C, _, hC⟩ := hb
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  have hnhds : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hnhds] with τ hτ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  exact hC τ hτ

/-- Explicit third-order Taylor remainder bound for the inner toxic solution `v_Mi(τ)` on
`[-R, R]` (Eq. 27). -/
theorem innerToxic_second_order_bound {c₁ c₂ R : ℝ} (hc₂ : c₂ ≠ 0) (hR : 0 ≤ R)
    (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ τ ∈ Icc (-R) R,
      |innerToxic c₁ c₂ f u₀ v₀ τ -
        (v₀ + v₀ * toxicGrowthRate f u₀ v₀ * τ +
          (v₀ * f v₀ * (c₁ - c₂ * u₀) / 2) * τ ^ 2)| ≤ C * |τ| ^ 3 := by
  set K := (v₀ * f v₀ / c₂) * (c₁ / c₂ - u₀)
  refine ⟨|K| * (|-c₂| ^ 3 * Real.exp (|-c₂| * R) / 6), by positivity, fun τ hτ ↦ ?_⟩
  have hid : innerToxic c₁ c₂ f u₀ v₀ τ -
      (v₀ + v₀ * toxicGrowthRate f u₀ v₀ * τ +
        (v₀ * f v₀ * (c₁ - c₂ * u₀) / 2) * τ ^ 2) =
      K * (Real.exp (-c₂ * τ) - (1 + (-c₂) * τ + ((-c₂) * τ) ^ 2 / 2)) := by
    simp only [innerToxic_apply, toxicGrowthRate_apply, K]
    field_simp [hc₂]
    ring
  rw [hid, abs_mul]
  have hexp := mul_le_mul_of_nonneg_left
    (abs_exp_mul_sub_quadratic_le hR (-c₂) hτ) (abs_nonneg K)
  linarith [show |K| * ((|-c₂| ^ 3 * Real.exp (|-c₂| * R) / 6) * |τ| ^ 3) =
    (|K| * (|-c₂| ^ 3 * Real.exp (|-c₂| * R) / 6)) * |τ| ^ 3 by ring]

/-- Second-order Taylor expansion of `v_Mi(τ)` as `τ → 0` with $\mathcal{O}(\tau^3)$ remainder
(Eq. 27, `\label{eq:expansion_1}`). -/
theorem innerToxic_second_order_expansion {c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    (fun τ ↦ innerToxic c₁ c₂ f u₀ v₀ τ -
      (v₀ + v₀ * toxicGrowthRate f u₀ v₀ * τ +
        (v₀ * f v₀ * (c₁ - c₂ * u₀) / 2) * τ ^ 2)) =O[𝓝 0] (fun τ ↦ τ ^ 3) :=
  isBigO_nhds_zero_of_bound_Icc (innerToxic_second_order_bound hc₂ zero_le_one f u₀ v₀)

/-- Explicit third-order Taylor remainder bound for the exponential approximation
`v₀ * exp(λ * τ)` on `[-R, R]` (Eq. 29). -/
theorem innerToxicExpApprox_second_order_bound {R : ℝ} (hR : 0 ≤ R) (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ τ ∈ Icc (-R) R,
      |innerToxicExpApprox f u₀ v₀ τ -
        (v₀ + v₀ * toxicGrowthRate f u₀ v₀ * τ +
          (v₀ * toxicGrowthRate f u₀ v₀ ^ 2 / 2) * τ ^ 2)| ≤ C * |τ| ^ 3 := by
  set lam := toxicGrowthRate f u₀ v₀
  refine ⟨|v₀| * (|lam| ^ 3 * Real.exp (|lam| * R) / 6), by positivity, fun τ hτ ↦ ?_⟩
  have hid : innerToxicExpApprox f u₀ v₀ τ -
      (v₀ + v₀ * lam * τ + (v₀ * lam ^ 2 / 2) * τ ^ 2) =
      v₀ * (Real.exp (lam * τ) - (1 + lam * τ + (lam * τ) ^ 2 / 2)) := by
    simp only [innerToxicExpApprox_apply, lam]
    ring
  rw [hid, abs_mul]
  have hexp := mul_le_mul_of_nonneg_left
    (abs_exp_mul_sub_quadratic_le hR lam hτ) (abs_nonneg v₀)
  linarith [show |v₀| * ((|lam| ^ 3 * Real.exp (|lam| * R) / 6) * |τ| ^ 3) =
    (|v₀| * (|lam| ^ 3 * Real.exp (|lam| * R) / 6)) * |τ| ^ 3 by ring]

/-- Second-order Taylor expansion of `v₀ * exp(λ * τ)` as `τ → 0` with $\mathcal{O}(\tau^3)$
remainder (Eq. 29, `\label{eq:expansion_2}`). -/
theorem innerToxicExpApprox_second_order_expansion (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    (fun τ ↦ innerToxicExpApprox f u₀ v₀ τ -
      (v₀ + v₀ * toxicGrowthRate f u₀ v₀ * τ +
        (v₀ * toxicGrowthRate f u₀ v₀ ^ 2 / 2) * τ ^ 2)) =O[𝓝 0] (fun τ ↦ τ ^ 3) :=
  isBigO_nhds_zero_of_bound_Icc (innerToxicExpApprox_second_order_bound zero_le_one f u₀ v₀)

/-- Explicit third-order remainder bound on `[-R, R]` for the leading quadratic discrepancy
between `v_Mi(τ)` and `v₀ * exp(λ * τ)` (Eq. 30). -/
theorem innerToxic_sub_expApprox_second_order_bound {c₁ c₂ R : ℝ} (hc₂ : c₂ ≠ 0) (hR : 0 ≤ R)
    (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ τ ∈ Icc (-R) R,
      |(innerToxic c₁ c₂ f u₀ v₀ τ - innerToxicExpApprox f u₀ v₀ τ) -
        (v₀ / 2) * (f v₀ * (c₁ - c₂ * u₀) - toxicGrowthRate f u₀ v₀ ^ 2) * τ ^ 2| ≤
        C * |τ| ^ 3 := by
  obtain ⟨C₁, hC₁_nonneg, hC₁⟩ := innerToxic_second_order_bound hc₂ hR f u₀ v₀
  obtain ⟨C₂, hC₂_nonneg, hC₂⟩ := innerToxicExpApprox_second_order_bound hR f u₀ v₀
  refine ⟨C₁ + C₂, add_nonneg hC₁_nonneg hC₂_nonneg, fun τ hτ ↦ ?_⟩
  set r₁ := innerToxic c₁ c₂ f u₀ v₀ τ -
    (v₀ + v₀ * toxicGrowthRate f u₀ v₀ * τ + (v₀ * f v₀ * (c₁ - c₂ * u₀) / 2) * τ ^ 2)
  set r₂ := innerToxicExpApprox f u₀ v₀ τ -
    (v₀ + v₀ * toxicGrowthRate f u₀ v₀ * τ + (v₀ * toxicGrowthRate f u₀ v₀ ^ 2 / 2) * τ ^ 2)
  have hsplit : (innerToxic c₁ c₂ f u₀ v₀ τ - innerToxicExpApprox f u₀ v₀ τ) -
      (v₀ / 2) * (f v₀ * (c₁ - c₂ * u₀) - toxicGrowthRate f u₀ v₀ ^ 2) * τ ^ 2 =
      r₁ - r₂ := by
    simp only [r₁, r₂]; ring
  rw [hsplit]
  have h1 := hC₁ τ hτ
  have h2 := hC₂ τ hτ
  have htri : |r₁ - r₂| ≤ |r₁| + |r₂| := abs_sub _ _
  linarith

/-- Leading quadratic discrepancy `v_Mi(τ) - v₀ * exp(λ * τ) = (v₀ / 2) * (f(v₀)(c₁ - c₂ u₀) - λ²)
* τ² + O(τ³)` as `τ → 0` (Eq. 30). -/
theorem innerToxic_sub_expApprox_second_order_coeff {c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0)
    (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    (fun τ ↦ (innerToxic c₁ c₂ f u₀ v₀ τ - innerToxicExpApprox f u₀ v₀ τ) -
      (v₀ / 2) * (f v₀ * (c₁ - c₂ * u₀) - toxicGrowthRate f u₀ v₀ ^ 2) * τ ^ 2) =O[𝓝 0]
      (fun τ ↦ τ ^ 3) :=
  isBigO_nhds_zero_of_bound_Icc
    (innerToxic_sub_expApprox_second_order_bound hc₂ zero_le_one f u₀ v₀)

/-- Explicit quadratic error bound `|v_Mi(τ) - v₀ * exp(λ * τ)| ≤ C * τ²` on `[-R, R]`
(Theorem 2, Eq. 25). -/
theorem innerToxic_sub_expApprox_bound {c₁ c₂ R : ℝ} (hc₂ : c₂ ≠ 0) (hR : 0 ≤ R)
    (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ τ ∈ Icc (-R) R,
      |innerToxic c₁ c₂ f u₀ v₀ τ - innerToxicExpApprox f u₀ v₀ τ| ≤ C * τ ^ 2 := by
  obtain ⟨C₃, hC₃_nonneg, hC₃⟩ := innerToxic_sub_expApprox_second_order_bound hc₂ hR f u₀ v₀
  set q := (v₀ / 2) * (f v₀ * (c₁ - c₂ * u₀) - toxicGrowthRate f u₀ v₀ ^ 2)
  refine ⟨|q| + C₃ * R, by positivity, fun τ hτ ↦ ?_⟩
  set d := innerToxic c₁ c₂ f u₀ v₀ τ - innerToxicExpApprox f u₀ v₀ τ
  have hτ_abs : |τ| ≤ R := abs_le.mpr hτ
  have hcube : C₃ * |τ| ^ 3 ≤ C₃ * (R * τ ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hC₃_nonneg
    calc |τ| ^ 3 = |τ| * |τ| ^ 2 := by ring
      _ ≤ R * |τ| ^ 2 := mul_le_mul_of_nonneg_right hτ_abs (sq_nonneg _)
      _ = R * τ ^ 2 := by rw [sq_abs]
  have htri : |d| ≤ |d - q * τ ^ 2| + |q * τ ^ 2| := by
    have hd : d = (d - q * τ ^ 2) + q * τ ^ 2 := by ring
    conv_lhs => rw [hd]
    exact abs_add_le _ _
  have hq : |q * τ ^ 2| = |q| * τ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg τ)]
  have h3 := hC₃ τ hτ
  linarith [show C₃ * (R * τ ^ 2) + |q| * τ ^ 2 = (|q| + C₃ * R) * τ ^ 2 by ring]

/-- Theorem 2 (`\label{thm:exp}`, Eq. 25): `v_Mi(τ) - v₀ * exp(λ * τ) = O(τ²)` as `τ → 0`. -/
theorem innerToxic_sub_expApprox_isBigO {c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    (fun τ ↦ innerToxic c₁ c₂ f u₀ v₀ τ - innerToxicExpApprox f u₀ v₀ τ) =O[𝓝 0]
      (fun τ ↦ τ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := innerToxic_sub_expApprox_bound (c₁ := c₁) hc₂ zero_le_one f u₀ v₀
  exact isBigO_nhds_zero_of_bound_Icc
    ⟨C, hC0, fun τ hτ ↦ by simpa only [sq_abs] using hC τ hτ⟩

/-- Combined statement of Theorem 2 (`\label{thm:exp}`, Eqs. 25 and 30): the inner toxic solution
`v_Mi(τ)` matches `v₀ * exp(λ * τ)` up to $\mathcal{O}(\tau^2)$, with explicit quadratic
discrepancy `(v₀ / 2) * (f(v₀)(c₁ - c₂ u₀) - λ²) * τ² + O(τ³)`. -/
theorem innerToxic_theorem_two {c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    ((fun τ ↦ innerToxic c₁ c₂ f u₀ v₀ τ - innerToxicExpApprox f u₀ v₀ τ) =O[𝓝 0]
      (fun τ ↦ τ ^ 2)) ∧
      ((fun τ ↦ (innerToxic c₁ c₂ f u₀ v₀ τ - innerToxicExpApprox f u₀ v₀ τ) -
        (v₀ / 2) * (f v₀ * (c₁ - c₂ * u₀) - toxicGrowthRate f u₀ v₀ ^ 2) * τ ^ 2) =O[𝓝 0]
        (fun τ ↦ τ ^ 3)) :=
  ⟨innerToxic_sub_expApprox_isBigO hc₂ f u₀ v₀,
    innerToxic_sub_expApprox_second_order_coeff hc₂ f u₀ v₀⟩

end SecondOrderExpansion

/-! ### 3. Exponential Growth Positivity Condition (Eq. 31) -/

section ExponentialGrowthCondition

/-- Positivity of the Mi-phase growth rate `λ = f(v₀) * u₀ - 1` is equivalent to the initial
healthy concentration exceeding the threshold `1 / f(v₀)` when `f(v₀) > 0` (Eq. 31,
`\label{eq:u0_large}`). -/
theorem toxicGrowthRate_pos_iff {f : ℝ → ℝ} {u₀ v₀ : ℝ} (hf₀ : 0 < f v₀) :
    0 < toxicGrowthRate f u₀ v₀ ↔ 1 / f v₀ < u₀ := by
  simp only [toxicGrowthRate_apply, sub_pos]
  rw [div_lt_iff₀' hf₀]

/-- When `0 < v₀`, `0 < f(v₀)`, and `1 / f(v₀) < u₀`, the exponential approximation
`v₀ * exp(λ * τ)` is strictly increasing on `ℝ`. -/
theorem strictMono_innerToxicExpApprox {f : ℝ → ℝ} {u₀ v₀ : ℝ}
    (hv₀ : 0 < v₀) (hf₀ : 0 < f v₀) (hu₀ : 1 / f v₀ < u₀) :
    StrictMono (innerToxicExpApprox f u₀ v₀) := by
  have hlam : 0 < toxicGrowthRate f u₀ v₀ := (toxicGrowthRate_pos_iff hf₀).mpr hu₀
  intro τ₁ τ₂ hτ
  simp only [innerToxicExpApprox_apply]
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hτ hlam)) hv₀

/-- When `0 < v₀`, `0 < f(v₀)`, and `1 / f(v₀) < u₀`, the exponential approximation
`v₀ * exp(λ * τ)` tends to `+∞` as `τ → +∞`. -/
theorem tendsto_innerToxicExpApprox_atTop {f : ℝ → ℝ} {u₀ v₀ : ℝ}
    (hv₀ : 0 < v₀) (hf₀ : 0 < f v₀) (hu₀ : 1 / f v₀ < u₀) :
    Tendsto (innerToxicExpApprox f u₀ v₀) atTop atTop := by
  have hlam : 0 < toxicGrowthRate f u₀ v₀ := (toxicGrowthRate_pos_iff hf₀).mpr hu₀
  have hlin : Tendsto (fun τ ↦ toxicGrowthRate f u₀ v₀ * τ) atTop atTop :=
    tendsto_id.const_mul_atTop hlam
  exact (Real.tendsto_exp_atTop.comp hlin).const_mul_atTop hv₀

end ExponentialGrowthCondition

end Papers.arxiv_2604_00871
