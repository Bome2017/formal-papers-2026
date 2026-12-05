module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Ba Khiet Le, "Stationarity
   Floors and Vanishing Perturbations in Sharpness-Aware Minimization", arXiv:2608.06692,
   https://arxiv.org/abs/2608.06692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06692.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Constant-$\rho$ $\mathrm{SAM}_\alpha$ Stationarity Floors and Unnormalized SAM

Section 3 convergence and complexity analysis for constant-$\rho$ $\mathrm{SAM}_\alpha$ from
Samir Adly and Ba Khiet Le, *Stationarity Floors and Vanishing Perturbations in Sharpness-Aware
Minimization* (`arXiv:2608.06692`, 2026-08-07), formalized on real Hilbert spaces under standard
Lean axioms.

## Main declarations

All declarations live in `Papers.arxiv_2608_06692`:

* Stationarity floor and transient constant: `samFloor`, `samFloor_def`, `samFloor_one`,
  `samFloor_zero_alpha`, `samFloor_nonneg`, `samFloor_pos`, `samFloor_rpow_alpha`,
  `samFloor_rpow_two_mul_alpha`, `samBestGradConst`, `samBestGradConst_def`,
  `samBestGradConst_one`, `samBestGradConst_zero_alpha`, `samBestGradConst_nonneg`,
  `samBestGradConst_pos`, `samFloor_rpow_two_mul_one_sub`.
* Fundamental descent: `samAlpha_descent_step`, `samAlpha_descent_seq`.
* Complexity above the stationarity floor: `epsilon_complexity_of_le`, `epsilon_complexity`.
* Best-iterate gradient norm bound: `best_gradient_bound_of_le`, `best_gradient_bound`.
* Exponent comparison in the `L * ρ < 1` regime: `samFloor_mono_alpha`,
  `samBestGradConst_mono_alpha`, `samBestGradConst_inv_antitone_alpha`.
* Unnormalized SAM (`α = 0`): `usam_descent_step`, `usam_descent_seq`,
  `usam_sum_norm_sq_le_of_le`, `usam_sum_norm_sq_le`, `usam_minGradNorm_le_of_le`,
  `usam_minGradNorm_le`, `usam_summable_sq_of_le`, `usam_summable_sq`,
  `usam_tsum_sq_le_of_le`, `usam_tsum_sq_le`, `usam_tendsto_gradient_zero_of_le`,
  `usam_tendsto_gradient_zero`, `usam_convergence`.

## Source correspondence

From `Adly_Le_2026.tex` (`arXiv:2608.06692`, 2026-08-07),
Section :

* : `samAlpha_descent_step`, `samAlpha_descent_seq`.
* : `samFloor`.
* , :
  `epsilon_complexity_of_le`, `epsilon_complexity`.
* , :
  `samBestGradConst`, `best_gradient_bound_of_le`, `best_gradient_bound`.
* : `samFloor_mono_alpha`,
  `samBestGradConst_inv_antitone_alpha`.
* , : `usam_descent_step`, `usam_sum_norm_sq_le`,
  `usam_minGradNorm_le`, `usam_summable_sq`, `usam_tsum_sq_le`,
  `usam_tendsto_gradient_zero`, `usam_convergence`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set TauCeti Topology

namespace Papers.arxiv_2608_06692

/-! ### Stationarity floor and transient constant -/

/-- Stationarity floor $\varepsilon_\alpha = (L \rho)^{1/\alpha}$ for constant-$\rho$
$\mathrm{SAM}_\alpha$ with $\alpha \in (0, 1]$. -/
def samFloor (L ρ α : ℝ) : ℝ :=
  (L * ρ) ^ (1 / α)

/-- Definitional formula for `samFloor`. -/
theorem samFloor_def (L ρ α : ℝ) : samFloor L ρ α = (L * ρ) ^ (1 / α) := by rfl

/-- At `α = 1`, `samFloor L ρ 1` equals `L * ρ`. -/
@[simp, grind =]
theorem samFloor_one (L ρ : ℝ) : samFloor L ρ 1 = L * ρ := by
  rw [samFloor_def, div_one, Real.rpow_one]

/-- At `α = 0`, `samFloor L ρ 0` evaluates to `1`. -/
@[simp, grind =]
theorem samFloor_zero_alpha (L ρ : ℝ) : samFloor L ρ 0 = 1 := by
  rw [samFloor_def, div_zero, Real.rpow_zero]

/-- Nonnegativity of `samFloor` when `0 ≤ L` and `0 ≤ ρ`. -/
theorem samFloor_nonneg {L ρ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (α : ℝ) :
    0 ≤ samFloor L ρ α := by
  rw [samFloor_def]
  exact Real.rpow_nonneg (mul_nonneg hL hρ) _

/-- Positivity of `samFloor` when `0 < L` and `0 < ρ`. -/
theorem samFloor_pos {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (α : ℝ) :
    0 < samFloor L ρ α := by
  rw [samFloor_def]
  exact Real.rpow_pos_of_pos (mul_pos hL hρ) _

/-- Raising `samFloor L ρ α` to the power `α` recovers `L * ρ` when `0 ≤ L`, `0 ≤ ρ`, and
`α ≠ 0`. -/
theorem samFloor_rpow_alpha {L ρ α : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hα : α ≠ 0) :
    samFloor L ρ α ^ α = L * ρ := by
  rw [samFloor_def, ← Real.rpow_mul (mul_nonneg hL hρ), one_div_mul_cancel hα, Real.rpow_one]

/-- Raising `samFloor L ρ α` to the power `2 * α` recovers `L ^ 2 * ρ ^ 2` when `0 ≤ L`,
`0 ≤ ρ`, and `α ≠ 0`. -/
theorem samFloor_rpow_two_mul_alpha {L ρ α : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hα : α ≠ 0) :
    samFloor L ρ α ^ (2 * α) = L ^ 2 * ρ ^ 2 := by
  rw [samFloor_def, ← Real.rpow_mul (mul_nonneg hL hρ)]
  have hexp : 1 / α * (2 * α) = (2 : ℝ) := by
    field_simp
  rw [hexp, Real.rpow_two]
  ring

/-- Transient constant $c_\alpha = (L \rho)^{2(1 - \alpha)/\alpha}$ in the best-gradient bound
for constant-$\rho$ $\mathrm{SAM}_\alpha$. -/
def samBestGradConst (L ρ α : ℝ) : ℝ :=
  (L * ρ) ^ (2 * (1 - α) / α)

/-- Definitional formula for `samBestGradConst`. -/
theorem samBestGradConst_def (L ρ α : ℝ) :
    samBestGradConst L ρ α = (L * ρ) ^ (2 * (1 - α) / α) := by rfl

/-- At `α = 1`, `samBestGradConst L ρ 1` equals `1`. -/
@[simp, grind =]
theorem samBestGradConst_one (L ρ : ℝ) : samBestGradConst L ρ 1 = 1 := by
  rw [samBestGradConst_def, sub_self, mul_zero, zero_div, Real.rpow_zero]

/-- At `α = 0`, `samBestGradConst L ρ 0` evaluates to `1`. -/
@[simp, grind =]
theorem samBestGradConst_zero_alpha (L ρ : ℝ) : samBestGradConst L ρ 0 = 1 := by
  rw [samBestGradConst_def, div_zero, Real.rpow_zero]

/-- Nonnegativity of `samBestGradConst` when `0 ≤ L` and `0 ≤ ρ`. -/
theorem samBestGradConst_nonneg {L ρ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (α : ℝ) :
    0 ≤ samBestGradConst L ρ α := by
  rw [samBestGradConst_def]
  exact Real.rpow_nonneg (mul_nonneg hL hρ) _

/-- Positivity of `samBestGradConst` when `0 < L` and `0 < ρ`. -/
theorem samBestGradConst_pos {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (α : ℝ) :
    0 < samBestGradConst L ρ α := by
  rw [samBestGradConst_def]
  exact Real.rpow_pos_of_pos (mul_pos hL hρ) _

/-- Identity `samFloor L ρ α ^ (2 * (1 - α)) = samBestGradConst L ρ α` for `0 ≤ L, ρ`. -/
theorem samFloor_rpow_two_mul_one_sub {L ρ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (α : ℝ) :
    samFloor L ρ α ^ (2 * (1 - α)) = samBestGradConst L ρ α := by
  rw [samFloor_def, samBestGradConst_def, ← Real.rpow_mul (mul_nonneg hL hρ)]
  congr 1
  ring

/-! ### Exponent comparison for `L * ρ < 1` -/

/-- **Monotonicity of the stationarity floor in `α`.**
When `0 < L * ρ < 1`, decreasing `α` decreases `(L * ρ) ^ (1 / α)`. -/
theorem samFloor_mono_alpha {L ρ α₁ α₂ : ℝ} (h0 : 0 < L * ρ) (h1 : L * ρ < 1)
    (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) :
    samFloor L ρ α₁ ≤ samFloor L ρ α₂ := by
  rw [samFloor_def, samFloor_def]
  exact Real.rpow_le_rpow_of_exponent_ge h0 h1.le (one_div_le_one_div_of_le hα₁ hα)

/-- Monotonicity of `samBestGradConst` in `α` when `0 < L * ρ < 1`. -/
theorem samBestGradConst_mono_alpha {L ρ α₁ α₂ : ℝ} (h0 : 0 < L * ρ) (h1 : L * ρ < 1)
    (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) :
    samBestGradConst L ρ α₁ ≤ samBestGradConst L ρ α₂ := by
  rw [samBestGradConst_def, samBestGradConst_def]
  have hα₂ : 0 < α₂ := hα₁.trans_le hα
  have hdiv : 1 / α₂ ≤ 1 / α₁ := one_div_le_one_div_of_le hα₁ hα
  have hexp : 2 * (1 - α₂) / α₂ ≤ 2 * (1 - α₁) / α₁ := by
    have hEq₁ : 2 * (1 - α₁) / α₁ = 2 * (1 / α₁) - 2 := by
      field_simp
    have hEq₂ : 2 * (1 - α₂) / α₂ = 2 * (1 / α₂) - 2 := by
      field_simp
    rw [hEq₁, hEq₂]
    linarith
  exact Real.rpow_le_rpow_of_exponent_ge h0 h1.le hexp

/-- **Antitonicity of the inverse transient constant in `α`.**
When `0 < L * ρ < 1`, decreasing `α` increases `(samBestGradConst L ρ α)⁻¹`. -/
theorem samBestGradConst_inv_antitone_alpha {L ρ α₁ α₂ : ℝ} (h0 : 0 < L * ρ)
    (h1 : L * ρ < 1) (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) :
    (samBestGradConst L ρ α₂)⁻¹ ≤ (samBestGradConst L ρ α₁)⁻¹ := by
  have hpos : 0 < samBestGradConst L ρ α₁ := by
    rw [samBestGradConst_def]
    exact Real.rpow_pos_of_pos h0 _
  exact inv_anti₀ hpos (samBestGradConst_mono_alpha h0 h1 hα₁ hα)

/-! ### Constant-`ρ` `SAM_α` descent, complexity, and best-gradient bounds -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma rpow_one_sub_sq_eq {s : ℝ} (hs : 0 ≤ s) (α : ℝ) :
    (s ^ (1 - α)) ^ 2 = s ^ (2 * (1 - α)) := by
  rw [← Real.rpow_mul_natCast hs, show (1 - α) * ((2 : ℕ) : ℝ) = 2 * (1 - α) by norm_num; ring]

/-- **Fundamental one-step descent estimate for constant-`ρ` `SAM_α`.** -/
theorem samAlpha_descent_step {L h ρ α : ℝ} {f : H → ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f (gradient f)) (hρ : 0 ≤ ρ) (hh0 : 0 < h)
    (hhL : h ≤ 1 / L) (x : H) :
    f (samAlphaStep f h ρ α x) ≤
      f x - h / 2 * (‖gradient f x‖ ^ 2 - L ^ 2 * ρ ^ 2 * ‖gradient f x‖ ^ (2 * (1 - α))) := by
  rw [samAlphaStep_eq_sub]
  have hdesc := perturbed_descent_radius hL hsmooth hh0 hhL x (samAlphaPerturb f ρ α x)
  have hpert : ‖samAlphaPerturb f ρ α x - x‖ ^ 2 ≤
      ρ ^ 2 * ‖gradient f x‖ ^ (2 * (1 - α)) := by
    have hnorm := norm_samAlphaPerturb_sub_le (f := f) (α := α) hρ x
    have hsq : ‖samAlphaPerturb f ρ α x - x‖ ^ 2 ≤
        (ρ * ‖gradient f x‖ ^ (1 - α)) ^ 2 := by
      have hnn : 0 ≤ ‖samAlphaPerturb f ρ α x - x‖ := norm_nonneg _
      nlinarith
    calc ‖samAlphaPerturb f ρ α x - x‖ ^ 2
        ≤ (ρ * ‖gradient f x‖ ^ (1 - α)) ^ 2 := hsq
      _ = ρ ^ 2 * (‖gradient f x‖ ^ (1 - α)) ^ 2 := by ring
      _ = ρ ^ 2 * ‖gradient f x‖ ^ (2 * (1 - α)) := by
          rw [rpow_one_sub_sq_eq (norm_nonneg _) α]
  have hmul : h / 2 * (L ^ 2 * ‖samAlphaPerturb f ρ α x - x‖ ^ 2) ≤
      h / 2 * (L ^ 2 * (ρ ^ 2 * ‖gradient f x‖ ^ (2 * (1 - α)))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpert (sq_nonneg L))
      (div_nonneg hh0.le zero_le_two)
  linarith

/-- **Fundamental sequence descent estimate along constant-`ρ` `SAM_α` iterates.** -/
theorem samAlpha_descent_seq {L h ρ α : ℝ} {f : H → ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f (gradient f)) (hρ : 0 ≤ ρ) (hh0 : 0 < h)
    (hhL : h ≤ 1 / L) (x₀ : H) (k : ℕ) :
    f (samAlphaIter f h ρ α x₀ (k + 1)) ≤
      f (samAlphaIter f h ρ α x₀ k) - h / 2 *
        (‖gradient f (samAlphaIter f h ρ α x₀ k)‖ ^ 2 -
          L ^ 2 * ρ ^ 2 * ‖gradient f (samAlphaIter f h ρ α x₀ k)‖ ^ (2 * (1 - α))) := by
  rw [samAlphaIter_succ]
  exact samAlpha_descent_step hL hsmooth hρ hh0 hhL (samAlphaIter f h ρ α x₀ k)

private lemma rpow_two_sub_factor {s L ρ α : ℝ} (hs : 0 < s) :
    s ^ 2 - L ^ 2 * ρ ^ 2 * s ^ (2 * (1 - α)) =
      s ^ (2 * (1 - α)) * (s ^ (2 * α) - L ^ 2 * ρ ^ 2) := by
  have hadd : s ^ (2 * (1 - α)) * s ^ (2 * α) = s ^ 2 := by
    rw [← Real.rpow_add hs, show 2 * (1 - α) + 2 * α = (2 : ℝ) by ring, Real.rpow_two]
  linear_combination -hadd

/-- **Complexity above the stationarity floor (arbitrary lower bound).**
For `0 < α ≤ 1` and target `ε > samFloor L ρ α`, some iterate `k < T` satisfies
`‖gradient f (x k)‖ ≤ ε` once `T` exceeds the explicit threshold. -/
theorem epsilon_complexity_of_le {L h ρ α fLow ε : ℝ} {f : H → ℝ} {T : ℕ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f)) (hf_lb : ∀ y, fLow ≤ f y)
    (hρ : 0 < ρ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hh0 : 0 < h) (hhL : h ≤ 1 / L)
    (hε : samFloor L ρ α < ε) {x₀ : H}
    (hT : 2 * (f x₀ - fLow) /
        (h * ε ^ (2 * (1 - α)) * (ε ^ (2 * α) - L ^ 2 * ρ ^ 2)) < (T : ℝ)) :
    ∃ k < T, ‖gradient f (samAlphaIter f h ρ α x₀ k)‖ ≤ ε := by
  have hfloor_pos : 0 < samFloor L ρ α := samFloor_pos hL hρ α
  have hε_pos : 0 < ε := hfloor_pos.trans hε
  have hgap_pos : 0 < ε ^ (2 * α) - L ^ 2 * ρ ^ 2 := by
    have hlt : samFloor L ρ α ^ (2 * α) < ε ^ (2 * α) :=
      Real.rpow_lt_rpow hfloor_pos.le hε (by positivity)
    rw [samFloor_rpow_two_mul_alpha hL.le hρ.le hα0.ne'] at hlt
    linarith
  have hε_pow_pos : 0 < ε ^ (2 * (1 - α)) := Real.rpow_pos_of_pos hε_pos _
  have hden_pos : 0 < h * ε ^ (2 * (1 - α)) * (ε ^ (2 * α) - L ^ 2 * ρ ^ 2) := by positivity
  have hΔ_nn : 0 ≤ f x₀ - fLow := sub_nonneg.2 (hf_lb x₀)
  have hT_pos : 0 < T := by
    have hT_real : (0 : ℝ) < (T : ℝ) := lt_of_le_of_lt (div_nonneg (by positivity) hden_pos.le) hT
    exact Nat.cast_pos.1 hT_real
  by_contra! hgt
  set x := samAlphaIter f h ρ α x₀
  have hstep : ∀ k ∈ Finset.range T,
      h / 2 * (ε ^ (2 * (1 - α)) * (ε ^ (2 * α) - L ^ 2 * ρ ^ 2)) <
        f (x k) - f (x (k + 1)) := by
    intro k hk
    have hkT : k < T := Finset.mem_range.1 hk
    have hsk : ε < ‖gradient f (x k)‖ := hgt k hkT
    have hsk_pos : 0 < ‖gradient f (x k)‖ := hε_pos.trans hsk
    have hpow1 : ε ^ (2 * (1 - α)) ≤ ‖gradient f (x k)‖ ^ (2 * (1 - α)) :=
      Real.rpow_le_rpow hε_pos.le hsk.le (by linarith)
    have hpow2 : ε ^ (2 * α) < ‖gradient f (x k)‖ ^ (2 * α) :=
      Real.rpow_lt_rpow hε_pos.le hsk (by positivity)
    have hsub_lt :
        ε ^ (2 * α) - L ^ 2 * ρ ^ 2 < ‖gradient f (x k)‖ ^ (2 * α) - L ^ 2 * ρ ^ 2 := by
      linarith
    have hmul : ε ^ (2 * (1 - α)) * (ε ^ (2 * α) - L ^ 2 * ρ ^ 2) <
        ‖gradient f (x k)‖ ^ (2 * (1 - α)) * (‖gradient f (x k)‖ ^ (2 * α) - L ^ 2 * ρ ^ 2) :=
      mul_lt_mul' hpow1 hsub_lt hgap_pos.le (Real.rpow_pos_of_pos hsk_pos _)
    have hdesc := samAlpha_descent_seq (α := α) hL hsmooth hρ.le hh0 hhL x₀ k
    rw [rpow_two_sub_factor hsk_pos] at hdesc
    have hlt_step : h / 2 * (ε ^ (2 * (1 - α)) * (ε ^ (2 * α) - L ^ 2 * ρ ^ 2)) <
        h / 2 * (‖gradient f (x k)‖ ^ (2 * (1 - α)) *
          (‖gradient f (x k)‖ ^ (2 * α) - L ^ 2 * ρ ^ 2)) :=
      mul_lt_mul_of_pos_left hmul (by positivity)
    linarith
  have hsum_lt :
      ∑ k ∈ Finset.range T, h / 2 * (ε ^ (2 * (1 - α)) * (ε ^ (2 * α) - L ^ 2 * ρ ^ 2)) <
        ∑ k ∈ Finset.range T, (f (x k) - f (x (k + 1))) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hT_pos.ne') hstep
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub' (fun k ↦ f (x k)) T] at hsum_lt
  have htele : f (x 0) - f (x T) ≤ f x₀ - fLow := by
    have hx0 : x 0 = x₀ := samAlphaIter_zero f h ρ α x₀
    have hlb : fLow ≤ f (x T) := hf_lb (x T)
    rw [hx0]
    linarith
  have hcontra : (T : ℝ) * (h * ε ^ (2 * (1 - α)) * (ε ^ (2 * α) - L ^ 2 * ρ ^ 2)) <
      2 * (f x₀ - fLow) := by
    linarith
  have hcontra' : (T : ℝ) < 2 * (f x₀ - fLow) /
      (h * ε ^ (2 * (1 - α)) * (ε ^ (2 * α) - L ^ 2 * ρ ^ 2)) :=
    (lt_div_iff₀ hden_pos).2 hcontra
  linarith

/-- **Complexity above the stationarity floor.**
Under global boundedness below of `f`, for `0 < α ≤ 1` and `ε > samFloor L ρ α`, some iterate
`k < T` satisfies `‖gradient f (x k)‖ ≤ ε` once `T` exceeds the explicit complexity bound. -/
theorem epsilon_complexity {L h ρ α ε : ℝ} {f : H → ℝ} {T : ℕ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 < ρ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (hε : samFloor L ρ α < ε) {x₀ : H}
    (hT : 2 * (f x₀ - sInf (Set.range f)) /
        (h * ε ^ (2 * (1 - α)) * (ε ^ (2 * α) - L ^ 2 * ρ ^ 2)) < (T : ℝ)) :
    ∃ k < T, ‖gradient f (samAlphaIter f h ρ α x₀ k)‖ ≤ ε :=
  epsilon_complexity_of_le hL hsmooth (fun y ↦ csInf_le hbdd ⟨y, rfl⟩)
    hρ hα0 hα1 hh0 hhL hε hT

/-- **Best-iterate gradient norm bound for constant-`ρ` `SAM_α` (arbitrary lower bound).** -/
theorem best_gradient_bound_of_le {L h ρ α fLow : ℝ} {f : H → ℝ} {T : ℕ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f)) (hf_lb : ∀ y, fLow ≤ f y)
    (hρ : 0 < ρ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hh0 : 0 < h) (hhL : h ≤ 1 / L)
    (x₀ : H) (hT : 0 < T) :
    minGradNorm f (samAlphaIter f h ρ α x₀) T ≤
      (L ^ 2 * ρ ^ 2 + 2 * (f x₀ - fLow) /
        (h * samBestGradConst L ρ α * (T : ℝ))) ^ (1 / (2 * α)) := by
  set x := samAlphaIter f h ρ α x₀
  set b := minGradNorm f x T
  have hb_nn : 0 ≤ b := minGradNorm_nonneg f x T
  have hc_pos : 0 < samBestGradConst L ρ α := samBestGradConst_pos hL hρ α
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hΔ_nn : 0 ≤ f x₀ - fLow := sub_nonneg.2 (hf_lb x₀)
  have hpow_le : b ^ (2 * α) ≤
      L ^ 2 * ρ ^ 2 + 2 * (f x₀ - fLow) / (h * samBestGradConst L ρ α * (T : ℝ)) := by
    by_cases hbf : b ≤ samFloor L ρ α
    · have hfloor_le : b ^ (2 * α) ≤ samFloor L ρ α ^ (2 * α) :=
        Real.rpow_le_rpow hb_nn hbf (by positivity)
      rw [samFloor_rpow_two_mul_alpha hL.le hρ.le hα0.ne'] at hfloor_le
      have hrem_nn : 0 ≤ 2 * (f x₀ - fLow) / (h * samBestGradConst L ρ α * (T : ℝ)) := by
        positivity
      linarith
    · push Not at hbf
      have hfloor_pos : 0 < samFloor L ρ α := samFloor_pos hL hρ α
      have hb_pos : 0 < b := hfloor_pos.trans hbf
      have hgap_nn : 0 ≤ b ^ (2 * α) - L ^ 2 * ρ ^ 2 := by
        have hlt : samFloor L ρ α ^ (2 * α) < b ^ (2 * α) :=
          Real.rpow_lt_rpow hfloor_pos.le hbf (by positivity)
        rw [samFloor_rpow_two_mul_alpha hL.le hρ.le hα0.ne'] at hlt
        linarith
      have hstep : ∀ k ∈ Finset.range T,
          h / 2 * (samBestGradConst L ρ α * (b ^ (2 * α) - L ^ 2 * ρ ^ 2)) ≤
            f (x k) - f (x (k + 1)) := by
        intro k hk
        have hbk : b ≤ ‖gradient f (x k)‖ := minGradNorm_le (Finset.mem_range.1 hk)
        have hsk_pos : 0 < ‖gradient f (x k)‖ := hb_pos.trans_le hbk
        have hfk : samFloor L ρ α ≤ ‖gradient f (x k)‖ := hbf.le.trans hbk
        have hc_le : samBestGradConst L ρ α ≤ ‖gradient f (x k)‖ ^ (2 * (1 - α)) := by
          rw [← samFloor_rpow_two_mul_one_sub hL.le hρ.le α]
          exact Real.rpow_le_rpow hfloor_pos.le hfk (by linarith)
        have hpow_b : b ^ (2 * α) ≤ ‖gradient f (x k)‖ ^ (2 * α) :=
          Real.rpow_le_rpow hb_nn hbk (by positivity)
        have hmul : samBestGradConst L ρ α * (b ^ (2 * α) - L ^ 2 * ρ ^ 2) ≤
            ‖gradient f (x k)‖ ^ (2 * (1 - α)) * (‖gradient f (x k)‖ ^ (2 * α) - L ^ 2 * ρ ^ 2) :=
          mul_le_mul hc_le (by linarith) hgap_nn (Real.rpow_nonneg hsk_pos.le _)
        have hdesc := samAlpha_descent_seq (α := α) hL hsmooth hρ.le hh0 hhL x₀ k
        rw [rpow_two_sub_factor hsk_pos] at hdesc
        have hmul' := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ h / 2)
        linarith
      have hsum_le :
          ∑ k ∈ Finset.range T,
            h / 2 * (samBestGradConst L ρ α * (b ^ (2 * α) - L ^ 2 * ρ ^ 2)) ≤
            ∑ k ∈ Finset.range T, (f (x k) - f (x (k + 1))) :=
        Finset.sum_le_sum hstep
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_range_sub' (fun k ↦ f (x k)) T] at hsum_le
      have htele : f (x 0) - f (x T) ≤ f x₀ - fLow := by
        have hx0 : x 0 = x₀ := samAlphaIter_zero f h ρ α x₀
        have hlb : fLow ≤ f (x T) := hf_lb (x T)
        rw [hx0]
        linarith
      have hden_pos : 0 < h * samBestGradConst L ρ α * (T : ℝ) := by positivity
      have hmul_le : (b ^ (2 * α) - L ^ 2 * ρ ^ 2) * (h * samBestGradConst L ρ α * (T : ℝ)) ≤
          2 * (f x₀ - fLow) := by
        linarith
      have hdiv_le : b ^ (2 * α) - L ^ 2 * ρ ^ 2 ≤
          2 * (f x₀ - fLow) / (h * samBestGradConst L ρ α * (T : ℝ)) :=
        (le_div_iff₀ hden_pos).2 hmul_le
      linarith
  have hrpow :=
    Real.rpow_le_rpow (Real.rpow_nonneg hb_nn _) hpow_le (by positivity : 0 ≤ 1 / (2 * α))
  rwa [← Real.rpow_mul hb_nn, mul_one_div_cancel (by positivity), Real.rpow_one] at hrpow

/-- **Best-iterate gradient norm bound for constant-`ρ` `SAM_α`.** -/
theorem best_gradient_bound {L h ρ α : ℝ} {f : H → ℝ} {T : ℕ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 < ρ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) (hT : 0 < T) :
    minGradNorm f (samAlphaIter f h ρ α x₀) T ≤
      (L ^ 2 * ρ ^ 2 + 2 * (f x₀ - sInf (Set.range f)) /
        (h * samBestGradConst L ρ α * (T : ℝ))) ^ (1 / (2 * α)) :=
  best_gradient_bound_of_le hL hsmooth (fun y ↦ csInf_le hbdd ⟨y, rfl⟩)
    hρ hα0 hα1 hh0 hhL x₀ hT

/-! ### The unnormalized endpoint (`α = 0`, USAM) -/

/-- **One-step descent estimate for unnormalized SAM (`α = 0`).** -/
theorem usam_descent_step {L h ρ : ℝ} {f : H → ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f (gradient f)) (hρ : 0 ≤ ρ) (hh0 : 0 < h)
    (hhL : h ≤ 1 / L) (x : H) :
    f (samAlphaStep f h ρ 0 x) ≤ f x - h / 2 * (1 - L ^ 2 * ρ ^ 2) * ‖gradient f x‖ ^ 2 := by
  have hdesc := samAlpha_descent_step (α := 0) hL hsmooth hρ hh0 hhL x
  have hexp : (2 : ℝ) * (1 - 0) = 2 := by norm_num
  rw [hexp, Real.rpow_two] at hdesc
  linarith

/-- **Sequence descent estimate for unnormalized SAM (`α = 0`).** -/
theorem usam_descent_seq {L h ρ : ℝ} {f : H → ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f (gradient f)) (hρ : 0 ≤ ρ) (hh0 : 0 < h)
    (hhL : h ≤ 1 / L) (x₀ : H) (k : ℕ) :
    f (samAlphaIter f h ρ 0 x₀ (k + 1)) ≤
      f (samAlphaIter f h ρ 0 x₀ k) -
        h / 2 * (1 - L ^ 2 * ρ ^ 2) * ‖gradient f (samAlphaIter f h ρ 0 x₀ k)‖ ^ 2 := by
  rw [samAlphaIter_succ]
  exact usam_descent_step hL hsmooth hρ hh0 hhL (samAlphaIter f h ρ 0 x₀ k)

private lemma one_sub_sq_mul_sq_pos {L ρ : ℝ} (hL : 0 < L) (hρ : 0 ≤ ρ) (hLρ : L * ρ < 1) :
    0 < 1 - L ^ 2 * ρ ^ 2 := by
  have hsq : L ^ 2 * ρ ^ 2 = (L * ρ) ^ 2 := by ring
  have hnn : 0 ≤ L * ρ := mul_nonneg hL.le hρ
  have hlt1 : (L * ρ) ^ 2 < 1 := by nlinarith
  linarith

/-- **Finite-horizon gradient-norm-squared sum bound for unnormalized SAM (arbitrary lower
bound).** -/
theorem usam_sum_norm_sq_le_of_le {L h ρ fLow : ℝ} {f : H → ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f)) (hf_lb : ∀ y, fLow ≤ f y)
    (hρ : 0 ≤ ρ) (hLρ : L * ρ < 1) (hh0 : 0 < h) (hhL : h ≤ 1 / L)
    (x₀ : H) (T : ℕ) :
    ∑ k ∈ Finset.range T, ‖gradient f (samAlphaIter f h ρ 0 x₀ k)‖ ^ 2 ≤
      2 * (f x₀ - fLow) / (h * (1 - L ^ 2 * ρ ^ 2)) := by
  set x := samAlphaIter f h ρ 0 x₀
  have hcoef : 0 < h / 2 * (1 - L ^ 2 * ρ ^ 2) :=
    mul_pos (by positivity) (one_sub_sq_mul_sq_pos hL hρ hLρ)
  have hterm : ∀ k ∈ Finset.range T,
      h / 2 * (1 - L ^ 2 * ρ ^ 2) * ‖gradient f (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := by
    intro k _
    have hdesc := usam_descent_seq hL hsmooth hρ hh0 hhL x₀ k
    linarith
  have hsum :
      h / 2 * (1 - L ^ 2 * ρ ^ 2) * ∑ k ∈ Finset.range T, ‖gradient f (x k)‖ ^ 2 ≤
        f x₀ - fLow := by
    calc h / 2 * (1 - L ^ 2 * ρ ^ 2) * ∑ k ∈ Finset.range T, ‖gradient f (x k)‖ ^ 2
        = ∑ k ∈ Finset.range T, h / 2 * (1 - L ^ 2 * ρ ^ 2) * ‖gradient f (x k)‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range T, (f (x k) - f (x (k + 1))) := Finset.sum_le_sum hterm
      _ = f (x 0) - f (x T) := Finset.sum_range_sub' (fun k ↦ f (x k)) T
      _ ≤ f x₀ - fLow := by
          have hx0 : x 0 = x₀ := samAlphaIter_zero f h ρ 0 x₀
          have hlb : fLow ≤ f (x T) := hf_lb (x T)
          rw [hx0]
          linarith
  have hden_pos : 0 < h * (1 - L ^ 2 * ρ ^ 2) := by
    exact mul_pos hh0 (one_sub_sq_mul_sq_pos hL hρ hLρ)
  refine (le_div_iff₀ hden_pos).2 ?_
  linarith

/-- **Finite-horizon gradient-norm-squared sum bound for unnormalized SAM.** -/
theorem usam_sum_norm_sq_le {L h ρ : ℝ} {f : H → ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hLρ : L * ρ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) (T : ℕ) :
    ∑ k ∈ Finset.range T, ‖gradient f (samAlphaIter f h ρ 0 x₀ k)‖ ^ 2 ≤
      2 * (f x₀ - sInf (Set.range f)) / (h * (1 - L ^ 2 * ρ ^ 2)) :=
  usam_sum_norm_sq_le_of_le hL hsmooth (fun y ↦ csInf_le hbdd ⟨y, rfl⟩)
    hρ hLρ hh0 hhL x₀ T

/-- **Best-iterate gradient norm bound for unnormalized SAM (arbitrary lower bound).** -/
theorem usam_minGradNorm_le_of_le {L h ρ fLow : ℝ} {f : H → ℝ} {T : ℕ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f)) (hf_lb : ∀ y, fLow ≤ f y)
    (hρ : 0 ≤ ρ) (hLρ : L * ρ < 1) (hh0 : 0 < h) (hhL : h ≤ 1 / L)
    (x₀ : H) (hT : 0 < T) :
    minGradNorm f (samAlphaIter f h ρ 0 x₀) T ≤
      Real.sqrt (2 * (f x₀ - fLow) / (h * (1 - L ^ 2 * ρ ^ 2) * (T : ℝ))) := by
  set x := samAlphaIter f h ρ 0 x₀
  set b := minGradNorm f x T
  have hb_nn : 0 ≤ b := minGradNorm_nonneg f x T
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hsum_lb : (T : ℝ) * b ^ 2 ≤ ∑ k ∈ Finset.range T, ‖gradient f (x k)‖ ^ 2 := by
    calc (T : ℝ) * b ^ 2
        = ∑ _k ∈ Finset.range T, b ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range T, ‖gradient f (x k)‖ ^ 2 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hbk : b ≤ ‖gradient f (x k)‖ := minGradNorm_le (Finset.mem_range.1 hk)
          nlinarith
  have hsum_ub := usam_sum_norm_sq_le_of_le hL hsmooth hf_lb hρ hLρ hh0 hhL x₀ T
  have hden_pos : 0 < h * (1 - L ^ 2 * ρ ^ 2) :=
    mul_pos hh0 (one_sub_sq_mul_sq_pos hL hρ hLρ)
  have hsq_le : b ^ 2 ≤ 2 * (f x₀ - fLow) / (h * (1 - L ^ 2 * ρ ^ 2) * (T : ℝ)) := by
    have h1 : b ^ 2 ≤ (2 * (f x₀ - fLow) / (h * (1 - L ^ 2 * ρ ^ 2))) / (T : ℝ) :=
      (le_div_iff₀ hT_pos).2 (by linarith)
    simpa [div_div] using h1
  calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb_nn).symm
    _ ≤ Real.sqrt (2 * (f x₀ - fLow) / (h * (1 - L ^ 2 * ρ ^ 2) * (T : ℝ))) :=
      Real.sqrt_le_sqrt hsq_le

/-- **Best-iterate gradient norm bound for unnormalized SAM.** -/
theorem usam_minGradNorm_le {L h ρ : ℝ} {f : H → ℝ} {T : ℕ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hLρ : L * ρ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) (hT : 0 < T) :
    minGradNorm f (samAlphaIter f h ρ 0 x₀) T ≤
      Real.sqrt (2 * (f x₀ - sInf (Set.range f)) / (h * (1 - L ^ 2 * ρ ^ 2) * (T : ℝ))) :=
  usam_minGradNorm_le_of_le hL hsmooth (fun y ↦ csInf_le hbdd ⟨y, rfl⟩)
    hρ hLρ hh0 hhL x₀ hT

/-- **Square-summability of gradients for unnormalized SAM (arbitrary lower bound).** -/
theorem usam_summable_sq_of_le {L h ρ fLow : ℝ} {f : H → ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f)) (hf_lb : ∀ y, fLow ≤ f y)
    (hρ : 0 ≤ ρ) (hLρ : L * ρ < 1) (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    Summable fun k ↦ ‖gradient f (samAlphaIter f h ρ 0 x₀ k)‖ ^ 2 :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (fun T ↦ usam_sum_norm_sq_le_of_le hL hsmooth hf_lb hρ hLρ hh0 hhL x₀ T)

/-- **Square-summability of gradients for unnormalized SAM.** -/
theorem usam_summable_sq {L h ρ : ℝ} {f : H → ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hLρ : L * ρ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    Summable fun k ↦ ‖gradient f (samAlphaIter f h ρ 0 x₀ k)‖ ^ 2 :=
  usam_summable_sq_of_le hL hsmooth (fun y ↦ csInf_le hbdd ⟨y, rfl⟩)
    hρ hLρ hh0 hhL x₀

/-- **Infinite-sum gradient-norm-squared bound for unnormalized SAM (arbitrary lower bound).** -/
theorem usam_tsum_sq_le_of_le {L h ρ fLow : ℝ} {f : H → ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f)) (hf_lb : ∀ y, fLow ≤ f y)
    (hρ : 0 ≤ ρ) (hLρ : L * ρ < 1) (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    ∑' k, ‖gradient f (samAlphaIter f h ρ 0 x₀ k)‖ ^ 2 ≤
      2 * (f x₀ - fLow) / (h * (1 - L ^ 2 * ρ ^ 2)) :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (fun T ↦ usam_sum_norm_sq_le_of_le hL hsmooth hf_lb hρ hLρ hh0 hhL x₀ T)

/-- **Infinite-sum gradient-norm-squared bound for unnormalized SAM.** -/
theorem usam_tsum_sq_le {L h ρ : ℝ} {f : H → ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hLρ : L * ρ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    ∑' k, ‖gradient f (samAlphaIter f h ρ 0 x₀ k)‖ ^ 2 ≤
      2 * (f x₀ - sInf (Set.range f)) / (h * (1 - L ^ 2 * ρ ^ 2)) :=
  usam_tsum_sq_le_of_le hL hsmooth (fun y ↦ csInf_le hbdd ⟨y, rfl⟩)
    hρ hLρ hh0 hhL x₀

/-- **Convergence of gradient norms to zero for unnormalized SAM (arbitrary lower bound).** -/
theorem usam_tendsto_gradient_zero_of_le {L h ρ fLow : ℝ} {f : H → ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f)) (hf_lb : ∀ y, fLow ≤ f y)
    (hρ : 0 ≤ ρ) (hLρ : L * ρ < 1) (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    Tendsto (fun k ↦ ‖gradient f (samAlphaIter f h ρ 0 x₀ k)‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖gradient f (samAlphaIter f h ρ 0 x₀ k)‖ ^ 2) atTop (𝓝 0) :=
    (usam_summable_sq_of_le hL hsmooth hf_lb hρ hLρ hh0 hhL x₀).tendsto_atTop_zero
  simpa [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)

/-- **Convergence of gradient norms to zero for unnormalized SAM.** -/
theorem usam_tendsto_gradient_zero {L h ρ : ℝ} {f : H → ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hLρ : L * ρ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    Tendsto (fun k ↦ ‖gradient f (samAlphaIter f h ρ 0 x₀ k)‖) atTop (𝓝 0) :=
  usam_tendsto_gradient_zero_of_le hL hsmooth (fun y ↦ csInf_le hbdd ⟨y, rfl⟩)
    hρ hLρ hh0 hhL x₀

/-- **Full convergence theorem for unnormalized SAM (`α = 0`).**
Combines the `O(T⁻¹/²)` best-gradient bound for every `0 < T` with `‖gradient f (x k)‖ → 0`. -/
theorem usam_convergence {L h ρ : ℝ} {f : H → ℝ}
    (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (hbdd : BddBelow (Set.range f)) (hρ : 0 ≤ ρ) (hLρ : L * ρ < 1)
    (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x₀ : H) :
    (∀ T : ℕ, 0 < T →
      minGradNorm f (samAlphaIter f h ρ 0 x₀) T ≤
        Real.sqrt (2 * (f x₀ - sInf (Set.range f)) / (h * (1 - L ^ 2 * ρ ^ 2) * (T : ℝ)))) ∧
      Tendsto (fun k ↦ ‖gradient f (samAlphaIter f h ρ 0 x₀ k)‖) atTop (𝓝 0) :=
  ⟨fun _ hT ↦ usam_minGradNorm_le hL hsmooth hbdd hρ hLρ hh0 hhL x₀ hT,
    usam_tendsto_gradient_zero hL hsmooth hbdd hρ hLρ hh0 hhL x₀⟩

end Hilbert

end Papers.arxiv_2608_06692

end
