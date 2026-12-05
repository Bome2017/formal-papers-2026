module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Carles Falcó, Ruth E.
   Baker, "An Optimal Control Approach to Nonlinear Wave Speed Selection in Reaction-Diffusion
   Equations", arXiv:2603.17601 (v1), https://arxiv.org/abs/2603.17601v1, DOI:
   https://doi.org/10.1137/26m186345x. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17601.VariationalPrinciple

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Scalar Reaction–Diffusion Benchmarks: Epidermal Wound Healing, Porous–Fisher, and Allee Models

This module formalizes Subsections 3.2 ("A model of epidermal wound healing", lines 511–555) and
3.3 ("A model with degenerate density-dependent diffusion and the Allee effect", lines 557–585) of
`arXiv:2603.17601v1` (`main.tex`) under standard Lean axioms,
applying the one-species Benguria–Depassier variational principle of `VariationalPrinciple.lean` to
degenerate reaction–diffusion models with Richards, logistic (Porous–Fisher), power-law, and
bistable Allee kinetics.

## Main declarations

- `woundDiffusivity`, `richardsReaction`, `woundVariationalFormula`, `woundPrintedBetaFormula`,
  `betaVariationalFunctional_wound_eq_beta`,
  `betaVariationalFunctional_wound_eq_woundVariationalFormula`,
  `woundPrintedBetaFormula_one_right`, `woundPrintedBetaFormula_lt_betaVariationalFunctional`,
  `betaVariationalFunctional_wound_ne_printed`,
  `not_forall_betaVariationalFunctional_wound_eq_printed`, `woundVariationalFormula_nonneg`,
  `bddAbove_woundVariationalFormula`, `sSup_woundVariationalFormula_le_half_sq_speed`: epidermal
  wound-healing diffusivity `D(u) = u ^ m` and Richards reaction `f(u) = u * (1 - u ^ n)`, exact
  Beta and Gamma evaluations of `betaVariationalFunctional`, disproofs of the printed second-term
  Beta shift (**README.md#formalization-notes Item 3**), unconditional boundedness on `[0, 2)`, and
  wave-speed lower
  bound.
- `betaVariationalFunctional_porousFisher_eq_beta`,
  `betaVariationalFunctional_porousFisher_eq_gamma`,
  `betaVariationalFunctional_rpow_eq_sub_one`, `betaVariationalFunctional_rpow_add_one_eq`,
  `betaVariationalFunctional_rpow_eq_gamma`, `betaVariationalFunctional_rpow_sum_lt`,
  `betaVariationalFunctional_rpow_ne_sum`,
  `betaVariationalFunctional_rpow_one_one_ne_porousFisher_two`,
  `not_forall_betaVariationalFunctional_rpow_eq_sum`: Porous–Fisher (`n = 1`) Beta and Gamma
  reductions, repaired real-exponent `(p, q)` reduction (`m = p + q - 1`), and disproofs of the
  `m = p + q` exponent claim (**README.md#formalization-notes Item 5**).
- `betaVariationalFunctional_porousFisher_zero`, `sSup_betaVariationalFunctional_porousFisher_zero`,
  `two_le_speed_of_porousFisher_zero`, `betaVariationalFunctional_porousFisher_one`,
  `sSup_betaVariationalFunctional_porousFisher_one`,
  `one_div_sqrt_two_le_speed_of_porousFisher_one`, `porousFisher_one_exact_wave_witness`,
  `betaVariationalFunctional_porousFisher_two`,
  `betaVariationalFunctional_porousFisher_two_maximizer`,
  `sSup_betaVariationalFunctional_porousFisher_two`, `sqrt_porousFisher_two_le_speed`,
  `sqrt_two_mul_sSup_porousFisher_two`, `sqrt_printed_lt_sqrt_two_mul_sSup_porousFisher_two`,
  `sqrt_two_mul_sSup_porousFisher_two_ne_printed`, `sqrt_printed_porousFisher_two_le_speed`:
  explicit Fisher–KPP (`m = 0`) and Porous–Fisher (`m = 1, 2`) polynomials, exact suprema and
  wave-speed bounds, exact phase-plane attainment witness at `m = 1` (`c = 1 / √2`), and sharp
  `m = 2` bound `√((10 + 7√7) / 135)` vs the printed `√((10 + 7√7) / 270)`
  (**README.md#formalization-notes Item 4**).
- `alleeDiffusivity`, `alleeReaction`, `alleeVariationalGamma`, `alleeVariationalPoly`,
  `betaVariationalFunctional_allee_eq_gamma`, `alleeVariationalGamma_eq_poly`,
  `betaVariationalFunctional_allee_eq_poly`, `bddAbove_alleeVariationalPoly`,
  `sSup_alleeVariationalPoly_le_half_sq_speed`, `allee_phasePlane_wave_of_mem_Ioc`,
  `allee_intended_domain_benchmark`: degenerate Allee diffusivity `D(u) = α u + u²` and cubic
  reaction `f(u) = u(1 - u)(u - a)`, exact Gamma and polynomial closed forms, wave-speed lower
  bound, and explicit classical phase-plane travelling-wave witnesses on the intended regime
  `α > 0`, `a ∈ [0, 1 / 2]`.

## Source correspondence

- `\label{eq:wound}`, and wave-speed bound (lines 511–525):
  `woundDiffusivity`, `richardsReaction`, `woundVariationalFormula`,
  `betaVariationalFunctional_wound_eq_beta`,
  `betaVariationalFunctional_wound_eq_woundVariationalFormula`,
  `sSup_woundVariationalFormula_le_half_sq_speed`.
- `\label{eq:F_n1}`, explicit `m = 0, 1, 2` Porous–Fisher bounds, and `(p, q)` power-law extension
  (lines 544–554):
  `betaVariationalFunctional_porousFisher_eq_beta`,
  `betaVariationalFunctional_porousFisher_eq_gamma`, `betaVariationalFunctional_porousFisher_zero`,
  `sSup_betaVariationalFunctional_porousFisher_zero`, `two_le_speed_of_porousFisher_zero`,
  `betaVariationalFunctional_porousFisher_one`, `sSup_betaVariationalFunctional_porousFisher_one`,
  `one_div_sqrt_two_le_speed_of_porousFisher_one`, `porousFisher_one_exact_wave_witness`,
  `betaVariationalFunctional_porousFisher_two`, `sSup_betaVariationalFunctional_porousFisher_two`,
  `sqrt_porousFisher_two_le_speed`, `betaVariationalFunctional_rpow_eq_sub_one`,
  `betaVariationalFunctional_rpow_eq_gamma`.
- `\label{eq:allee}`, and Allee wave-speed bound (lines 557–585):
  `alleeDiffusivity`, `alleeReaction`, `alleeVariationalGamma`, `alleeVariationalPoly`,
  `betaVariationalFunctional_allee_eq_gamma`, `alleeVariationalGamma_eq_poly`,
  `sSup_alleeVariationalPoly_le_half_sq_speed`, `allee_phasePlane_wave_of_mem_Ioc`,
  `allee_intended_domain_benchmark`.

## Formalization Notes

- **README.md#formalization-notes Item 3 (first line of `\label{eq:F_wound}`, line 521 of
  `arXiv:2603.17601v1`)**:
  Line 521 prints `B(m + n - β + 1, β + 1)` instead of `B(m + n - β + 2, β + 1)` in the
  intermediate Beta expression (whereas the Gamma reduction on line 522 correctly has
  `Γ(m + n - β + 2)`). At `n = 1` the printed formula (`woundPrintedBetaFormula`) vanishes
  identically (`woundPrintedBetaFormula_one_right`), and for every `n ≥ 1` and `β ∈ (0, 2)` it is
  strictly smaller than `betaVariationalFunctional` for `(woundDiffusivity m)` and
  `(richardsReaction n)` (`woundPrintedBetaFormula_lt_betaVariationalFunctional`,
  `betaVariationalFunctional_wound_ne_printed`,
  `not_forall_betaVariationalFunctional_wound_eq_printed`), whereas the repaired
  `B(m + n - β + 2, β + 1)` formula and `woundVariationalFormula` hold on all `[0, 2)`
  (`betaVariationalFunctional_wound_eq_beta`,
  `betaVariationalFunctional_wound_eq_woundVariationalFormula`).
- **README.md#formalization-notes Item 4 (`m = 2` Porous–Fisher speed on line 552 of
  `arXiv:2603.17601v1`)**: Since
  `sSup (F '' [0, 2)) = (10 + 7√7) / 270` (`sSup_betaVariationalFunctional_porousFisher_two`)
  bounds `1 / 2 * c ^ 2` rather than `c ^ 2`, solving `1 / 2 * c ^ 2 ≥ (10 + 7√7) / 270` yields
  the sharp variational bound `c ≥ √((10 + 7√7) / 135)` (`sqrt_porousFisher_two_le_speed`,
  `sqrt_two_mul_sSup_porousFisher_two`), strictly exceeding the printed `√((10 + 7√7) / 270)`
  (`sqrt_printed_lt_sqrt_two_mul_sSup_porousFisher_two`,
  `sqrt_two_mul_sSup_porousFisher_two_ne_printed`), which holds a fortiori as a non-sharp lower
  bound (`sqrt_printed_porousFisher_two_le_speed`).
- **README.md#formalization-notes Item 5 (`(p, q)` power-law exponent on line 553 of
  `arXiv:2603.17601v1`)**: For
  `D(u) = u ^ p` and `f(u) = u ^ q * (1 - u)`, one has
  `D(u) * f(u) = u ^ (p + q) * (1 - u) = u ^ (p + q - 1) * (u * (1 - u))`, corresponding to
  Porous–Fisher parameter `m = p + q - 1` (`betaVariationalFunctional_rpow_eq_sub_one`,
  `betaVariationalFunctional_rpow_eq_gamma`), or equivalently `m = p + q` when
  `f(u) = u ^ (q + 1) * (1 - u)` (`betaVariationalFunctional_rpow_add_one_eq`). Setting
  `m = p + q` for `f(u) = u ^ q * (1 - u)` fails for every `p + q ≥ 1` and `β ∈ (0, 2)` (in
  particular at `p = 1, q = 1, β = 1`, giving `1 / 10` instead of `1 / 4`; see
  `betaVariationalFunctional_rpow_sum_lt`, `betaVariationalFunctional_rpow_ne_sum`,
  `betaVariationalFunctional_rpow_one_one_ne_porousFisher_two`,
  `not_forall_betaVariationalFunctional_rpow_eq_sum`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2603_17601

/-! ### Private Euler Beta and Gamma reduction helpers -/

section BetaGammaHelpers

private lemma rpow_one_sub_rpow_kernel_eq {r s β u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    u ^ r * (1 - u) ^ s * u ^ (-β) * (1 - u) ^ β =
      u ^ ((r + 1 - β) - 1) * (1 - u) ^ ((s + 1 + β) - 1) := by
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  calc u ^ r * (1 - u) ^ s * u ^ (-β) * (1 - u) ^ β
      = (u ^ r * u ^ (-β)) * ((1 - u) ^ s * (1 - u) ^ β) := by ring
    _ = u ^ (r + -β) * (1 - u) ^ (s + β) := by rw [← Real.rpow_add hu0, ← Real.rpow_add hu1]
    _ = u ^ ((r + 1 - β) - 1) * (1 - u) ^ ((s + 1 + β) - 1) := by
        congr 1 <;> congr 1 <;> ring

private lemma integrableOn_rpow_one_sub_rpow_kernel {r s β : ℝ}
    (ha : 0 < r + 1 - β) (hb : 0 < s + 1 + β) :
    IntegrableOn (fun u : ℝ ↦ u ^ r * (1 - u) ^ s * u ^ (-β) * (1 - u) ^ β) (Ioo (0 : ℝ) 1) :=
  (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩).congr_fun
    (fun _ hu ↦ (rpow_one_sub_rpow_kernel_eq hu).symm) measurableSet_Ioo

private lemma integral_rpow_one_sub_rpow_kernel {r s β : ℝ}
    (ha : 0 < r + 1 - β) (hb : 0 < s + 1 + β) :
    ∫ u in Ioo (0 : ℝ) 1, u ^ r * (1 - u) ^ s * u ^ (-β) * (1 - u) ^ β =
      ProbabilityTheory.beta (r + 1 - β) (s + 1 + β) := by
  rw [setIntegral_congr_fun measurableSet_Ioo (fun _ hu ↦ rpow_one_sub_rpow_kernel_eq hu),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb]

private lemma gamma_four_eq : Real.Gamma 4 = 6 := by
  rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

private lemma beta_add_one_lt_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta (a + 1) b < ProbabilityTheory.beta a b := by
  have hpos : 0 < ProbabilityTheory.beta a b := ProbabilityTheory.beta_pos ha hb
  have hdiv_lt : a / (a + b) < 1 := (div_lt_one (add_pos ha hb)).mpr (by linarith)
  rw [ProbabilityTheory.beta_add_one_left ha.ne' (add_pos ha hb).ne']
  nlinarith

private lemma beta_add_one_div_beta_two_sub_two_add {c β : ℝ}
    (hc : 0 < c - β) (hβ : β ∈ Ioo (0 : ℝ) 2) :
    ProbabilityTheory.beta (c - β) (β + 1) / ProbabilityTheory.beta (2 - β) (2 + β) =
      6 / ((1 + β) * Real.Gamma (2 - β)) * (Real.Gamma (c - β) / Real.Gamma (c + 1)) := by
  have h1β : 0 < 1 + β := by linarith [hβ.1]
  have h2_sub : 0 < 2 - β := by linarith [hβ.2]
  have hc1 : 0 < c + 1 := by linarith [hc, hβ.1]
  have hΓ_1β : Real.Gamma (1 + β) ≠ 0 := (Real.Gamma_pos_of_pos h1β).ne'
  have hΓ_2sub : Real.Gamma (2 - β) ≠ 0 := (Real.Gamma_pos_of_pos h2_sub).ne'
  have hΓ_c1 : Real.Gamma (c + 1) ≠ 0 := (Real.Gamma_pos_of_pos hc1).ne'
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta, show c - β + (β + 1) = c + 1 by ring,
    show (2 - β) + (2 + β) = 4 by ring, show β + 1 = 1 + β by ring,
    show (2 : ℝ) + β = (1 + β) + 1 by ring, Real.Gamma_add_one h1β.ne', gamma_four_eq]
  field_simp [h1β.ne', hΓ_1β, hΓ_2sub, hΓ_c1]

private lemma beta_two_add_div_beta_two_sub_two_add {c β : ℝ}
    (hc : 0 < c - β) (hβ : β ∈ Ioo (0 : ℝ) 2) :
    ProbabilityTheory.beta (c - β) (2 + β) / ProbabilityTheory.beta (2 - β) (2 + β) =
      (Real.Gamma 4 / Real.Gamma (c + 2)) * (Real.Gamma (c - β) / Real.Gamma (2 - β)) := by
  have h2_add : 0 < 2 + β := by linarith [hβ.1]
  have h2_sub : 0 < 2 - β := by linarith [hβ.2]
  have hc2 : 0 < c + 2 := by linarith [hc, hβ.1]
  have hΓ_2add : Real.Gamma (2 + β) ≠ 0 := (Real.Gamma_pos_of_pos h2_add).ne'
  have hΓ_2sub : Real.Gamma (2 - β) ≠ 0 := (Real.Gamma_pos_of_pos h2_sub).ne'
  have hΓ_c2 : Real.Gamma (c + 2) ≠ 0 := (Real.Gamma_pos_of_pos hc2).ne'
  have hΓ_4 : Real.Gamma 4 ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta, show c - β + (2 + β) = c + 2 by ring,
    show (2 - β) + (2 + β) = 4 by ring]
  field_simp [hΓ_2add, hΓ_2sub, hΓ_c2, hΓ_4]

private lemma one_sub_pow_bounds {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    0 ≤ 1 - u ^ n ∧ 1 - u ^ n ≤ (n : ℝ) * (1 - u) := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hstep : 1 - u ^ (k + 1) = (1 - u) + u * (1 - u ^ k) := by rw [pow_succ']; ring
    have hmul : u * (1 - u ^ k) ≤ (k : ℝ) * (1 - u) := by
      calc u * (1 - u ^ k) ≤ 1 * ((k : ℝ) * (1 - u)) :=
            mul_le_mul hu.2.le ih2 ih1 zero_le_one
        _ = (k : ℝ) * (1 - u) := one_mul _
    refine ⟨by nlinarith [hu.1, hu.2], ?_⟩
    rw [hstep, Nat.cast_succ]
    linarith

private lemma le_of_sq_le_sq_nonneg {a c : ℝ} (hc : 0 ≤ c) (hsq : a ^ 2 ≤ c ^ 2) :
    a ≤ c := by
  nlinarith

end BetaGammaHelpers

/-! ### 1. Epidermal wound-healing model with Richards growth -/

section WoundHealingModel

/-- Power-law density-dependent diffusivity `D(u) = u ^ m` for the epidermal wound-healing and
Porous–Fisher reaction–diffusion models. -/
def woundDiffusivity (m : ℕ) (u : ℝ) : ℝ := u ^ m

/-- Definitional unfolding of `woundDiffusivity`. -/
theorem woundDiffusivity_def (m : ℕ) (u : ℝ) : woundDiffusivity m u = u ^ m := rfl

@[simp, grind =]
theorem woundDiffusivity_apply (m : ℕ) (u : ℝ) : woundDiffusivity m u = u ^ m := rfl

/-- Generalized logistic (Richards) reaction term `f(u) = u * (1 - u ^ n)`. -/
def richardsReaction (n : ℕ) (u : ℝ) : ℝ := u * (1 - u ^ n)

/-- Definitional unfolding of `richardsReaction`. -/
theorem richardsReaction_def (n : ℕ) (u : ℝ) : richardsReaction n u = u * (1 - u ^ n) := rfl

@[simp, grind =]
theorem richardsReaction_apply (n : ℕ) (u : ℝ) : richardsReaction n u = u * (1 - u ^ n) := rfl

/-- Exact Gamma closed form
`6 * β / ((1 + β) * Γ(2 - β)) * (Γ(m - β + 2) / Γ(m + 3) - Γ(m + n - β + 2) / Γ(m + n + 3))`
of the Benguria–Depassier Beta variational functional for `woundDiffusivity m` and
`richardsReaction n`. -/
noncomputable def woundVariationalFormula (m n : ℕ) (β : ℝ) : ℝ :=
  6 * β / ((1 + β) * Real.Gamma (2 - β)) *
    (Real.Gamma ((m : ℝ) - β + 2) / Real.Gamma ((m : ℝ) + 3) -
      Real.Gamma ((m : ℝ) + n - β + 2) / Real.Gamma ((m : ℝ) + n + 3))

/-- Definitional unfolding of `woundVariationalFormula`. -/
theorem woundVariationalFormula_def (m n : ℕ) (β : ℝ) :
    woundVariationalFormula m n β =
      6 * β / ((1 + β) * Real.Gamma (2 - β)) *
        (Real.Gamma ((m : ℝ) - β + 2) / Real.Gamma ((m : ℝ) + 3) -
          Real.Gamma ((m : ℝ) + n - β + 2) / Real.Gamma ((m : ℝ) + n + 3)) := rfl

@[simp, grind =]
theorem woundVariationalFormula_apply (m n : ℕ) (β : ℝ) :
    woundVariationalFormula m n β =
      6 * β / ((1 + β) * Real.Gamma (2 - β)) *
        (Real.Gamma ((m : ℝ) - β + 2) / Real.Gamma ((m : ℝ) + 3) -
          Real.Gamma ((m : ℝ) + n - β + 2) / Real.Gamma ((m : ℝ) + n + 3)) := rfl

/-- Exact Euler Beta difference evaluation of `betaVariationalFunctional` for
`woundDiffusivity m` and `richardsReaction n` across `β ∈ [0, 2)`: the second Beta term has first
parameter `m + n - β + 2`. -/
theorem betaVariationalFunctional_wound_eq_beta (m n : ℕ) {β : ℝ} (hβ : β ∈ Ico (0 : ℝ) 2) :
    betaVariationalFunctional (woundDiffusivity m) (richardsReaction n) β =
      β / ProbabilityTheory.beta (2 - β) (2 + β) *
        (ProbabilityTheory.beta ((m : ℝ) - β + 2) (β + 1) -
          ProbabilityTheory.beta ((m : ℝ) + n - β + 2) (β + 1)) := by
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · simp
  · have hm_pos : 0 < ((m : ℝ) + 1) + 1 - β := by
      linarith [sub_pos.mpr hβ.2, Nat.cast_nonneg (α := ℝ) m]
    have hmn_pos : 0 < ((m : ℝ) + n + 1) + 1 - β := by
      linarith [sub_pos.mpr hβ.2, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    have hb_pos : 0 < (0 : ℝ) + 1 + β := by linarith [hβ_pos]
    have hint1 := integrableOn_rpow_one_sub_rpow_kernel (r := (m : ℝ) + 1) (s := 0) hm_pos hb_pos
    have hint2 :=
      integrableOn_rpow_one_sub_rpow_kernel (r := (m : ℝ) + n + 1) (s := 0) hmn_pos hb_pos
    have hcongr :
        (∫ u in Ioo (0 : ℝ) 1,
          woundDiffusivity m u * richardsReaction n u * u ^ (-β) * (1 - u) ^ β) =
        ∫ u in Ioo (0 : ℝ) 1,
          (u ^ ((m : ℝ) + 1) * (1 - u) ^ (0 : ℝ) * u ^ (-β) * (1 - u) ^ β -
            u ^ ((m : ℝ) + n + 1) * (1 - u) ^ (0 : ℝ) * u ^ (-β) * (1 - u) ^ β) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      have hpow1 : u ^ m * u = u ^ ((m : ℝ) + 1) := by
        rw [← pow_succ, ← Real.rpow_natCast u (m + 1)]; push_cast; rfl
      have hpow2 : u ^ m * (u * u ^ n) = u ^ ((m : ℝ) + n + 1) := by
        have hnat : u ^ m * (u * u ^ n) = u ^ (m + n + 1) := by
          rw [← mul_assoc, ← pow_succ, ← pow_add, show m + 1 + n = m + n + 1 by omega]
        rw [hnat, ← Real.rpow_natCast u (m + n + 1)]; push_cast; rfl
      rw [woundDiffusivity_apply, richardsReaction_apply, Real.rpow_zero]
      calc u ^ m * (u * (1 - u ^ n)) * u ^ (-β) * (1 - u) ^ β
          = (u ^ m * u) * 1 * u ^ (-β) * (1 - u) ^ β -
              (u ^ m * (u * u ^ n)) * 1 * u ^ (-β) * (1 - u) ^ β := by ring
        _ = _ := by rw [hpow1, hpow2]
    rw [betaVariationalFunctional_apply, hcongr, integral_sub hint1 hint2,
      integral_rpow_one_sub_rpow_kernel hm_pos hb_pos,
      integral_rpow_one_sub_rpow_kernel hmn_pos hb_pos,
      show ((m : ℝ) + 1) + 1 - β = (m : ℝ) - β + 2 by ring,
      show ((m : ℝ) + n + 1) + 1 - β = (m : ℝ) + n - β + 2 by ring,
      show (0 : ℝ) + 1 + β = β + 1 by ring]
    ring

/-- Exact equality between `betaVariationalFunctional (woundDiffusivity m) (richardsReaction n)` and
`woundVariationalFormula m n` across all `m n : ℕ` and `β ∈ [0, 2)`. -/
theorem betaVariationalFunctional_wound_eq_woundVariationalFormula
    (m n : ℕ) {β : ℝ} (hβ : β ∈ Ico (0 : ℝ) 2) :
    betaVariationalFunctional (woundDiffusivity m) (richardsReaction n) β =
      woundVariationalFormula m n β := by
  rw [betaVariationalFunctional_wound_eq_beta m n hβ, woundVariationalFormula_apply]
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · simp
  · have hβ_Ioo : β ∈ Ioo (0 : ℝ) 2 := ⟨hβ_pos, hβ.2⟩
    have hm_pos : 0 < ((m : ℝ) + 2) - β := by
      linarith [sub_pos.mpr hβ.2, Nat.cast_nonneg (α := ℝ) m]
    have hmn_pos : 0 < ((m : ℝ) + n + 2) - β := by
      linarith [sub_pos.mpr hβ.2, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    have hr1 := beta_add_one_div_beta_two_sub_two_add (c := (m : ℝ) + 2) hm_pos hβ_Ioo
    have hr2 := beta_add_one_div_beta_two_sub_two_add (c := (m : ℝ) + n + 2) hmn_pos hβ_Ioo
    rw [show (m : ℝ) - β + 2 = ((m : ℝ) + 2) - β by ring,
      show (m : ℝ) + n - β + 2 = ((m : ℝ) + n + 2) - β by ring,
      show (m : ℝ) + 3 = ((m : ℝ) + 2) + 1 by ring,
      show (m : ℝ) + n + 3 = ((m : ℝ) + n + 2) + 1 by ring]
    calc β / ProbabilityTheory.beta (2 - β) (2 + β) *
          (ProbabilityTheory.beta (((m : ℝ) + 2) - β) (β + 1) -
            ProbabilityTheory.beta (((m : ℝ) + n + 2) - β) (β + 1))
        = β * (ProbabilityTheory.beta (((m : ℝ) + 2) - β) (β + 1) /
              ProbabilityTheory.beta (2 - β) (2 + β) -
            ProbabilityTheory.beta (((m : ℝ) + n + 2) - β) (β + 1) /
              ProbabilityTheory.beta (2 - β) (2 + β)) := by ring
      _ = _ := by rw [hr1, hr2]; ring

/-- The intermediate Beta formula with shifted second parameter `B(m + n - β + 1, β + 1)` printed
before the Gamma reduction (`README.md#formalization-notes` Item 3). -/
noncomputable def woundPrintedBetaFormula (m n : ℕ) (β : ℝ) : ℝ :=
  β / ProbabilityTheory.beta (2 - β) (2 + β) *
    (ProbabilityTheory.beta ((m : ℝ) - β + 2) (β + 1) -
      ProbabilityTheory.beta ((m : ℝ) + n - β + 1) (β + 1))

/-- Definitional unfolding of `woundPrintedBetaFormula`. -/
theorem woundPrintedBetaFormula_def (m n : ℕ) (β : ℝ) :
    woundPrintedBetaFormula m n β =
      β / ProbabilityTheory.beta (2 - β) (2 + β) *
        (ProbabilityTheory.beta ((m : ℝ) - β + 2) (β + 1) -
          ProbabilityTheory.beta ((m : ℝ) + n - β + 1) (β + 1)) := rfl

@[simp, grind =]
theorem woundPrintedBetaFormula_apply (m n : ℕ) (β : ℝ) :
    woundPrintedBetaFormula m n β =
      β / ProbabilityTheory.beta (2 - β) (2 + β) *
        (ProbabilityTheory.beta ((m : ℝ) - β + 2) (β + 1) -
          ProbabilityTheory.beta ((m : ℝ) + n - β + 1) (β + 1)) := rfl

/-- At `n = 1` (the Porous–Fisher special case), `woundPrintedBetaFormula m 1 β` vanishes
identically because `(m : ℝ) + 1 - β + 1 = (m : ℝ) - β + 2`. -/
theorem woundPrintedBetaFormula_one_right (m : ℕ) (β : ℝ) :
    woundPrintedBetaFormula m 1 β = 0 := by
  rw [woundPrintedBetaFormula_apply, Nat.cast_one,
    show (m : ℝ) + 1 - β + 1 = (m : ℝ) - β + 2 by ring, sub_self, mul_zero]

/-- Strict inequality (`README.md#formalization-notes` Item 3): for all `m n : ℕ` with `1 ≤ n` and
all `β ∈ (0, 2)`,
`woundPrintedBetaFormula m n β` is strictly smaller than
`betaVariationalFunctional (woundDiffusivity m) (richardsReaction n) β`. -/
theorem woundPrintedBetaFormula_lt_betaVariationalFunctional
    {m n : ℕ} {β : ℝ} (hn : 1 ≤ n) (hβ : β ∈ Ioo (0 : ℝ) 2) :
    woundPrintedBetaFormula m n β <
      betaVariationalFunctional (woundDiffusivity m) (richardsReaction n) β := by
  rw [betaVariationalFunctional_wound_eq_beta m n ⟨hβ.1.le, hβ.2⟩, woundPrintedBetaFormula_apply]
  let a : ℝ := (m : ℝ) + n - β + 1
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha_pos : 0 < a := by dsimp [a]; linarith [hβ.2, Nat.cast_nonneg (α := ℝ) m]
  have hb_pos : 0 < β + 1 := by linarith [hβ.1]
  have hbeta_lt := beta_add_one_lt_beta ha_pos hb_pos
  have hpref_pos : 0 < β / ProbabilityTheory.beta (2 - β) (2 + β) :=
    div_pos hβ.1 (ProbabilityTheory.beta_pos (by linarith [hβ.2]) (by linarith [hβ.1]))
  rw [show (m : ℝ) + n - β + 2 = a + 1 by dsimp [a]; ring]
  exact mul_lt_mul_of_pos_left (by dsimp [a] at hbeta_lt; linarith) hpref_pos

/-- Pointwise disproof (`README.md#formalization-notes` Item 3): for all `m n : ℕ` with `1 ≤ n` and
all `β ∈ (0, 2)`,
`betaVariationalFunctional (woundDiffusivity m) (richardsReaction n) β` never equals
`woundPrintedBetaFormula m n β`. -/
theorem betaVariationalFunctional_wound_ne_printed
    {m n : ℕ} {β : ℝ} (hn : 1 ≤ n) (hβ : β ∈ Ioo (0 : ℝ) 2) :
    betaVariationalFunctional (woundDiffusivity m) (richardsReaction n) β ≠
      woundPrintedBetaFormula m n β :=
  (woundPrintedBetaFormula_lt_betaVariationalFunctional hn hβ).ne'

/-- Negated-universal disproof (`README.md#formalization-notes` Item 3) on positive integers
`m, n ≥ 1` and
`β ∈ (0, 2)`: `betaVariationalFunctional (woundDiffusivity m) (richardsReaction n) β` is not
universally equal to `woundPrintedBetaFormula m n β`. -/
theorem not_forall_betaVariationalFunctional_wound_eq_printed :
    ¬ ∀ (m n : ℕ) (β : ℝ), 1 ≤ m → 1 ≤ n → β ∈ Ioo (0 : ℝ) 2 →
      betaVariationalFunctional (woundDiffusivity m) (richardsReaction n) β =
        woundPrintedBetaFormula m n β := by
  intro hall
  exact betaVariationalFunctional_wound_ne_printed (m := 1) (n := 1) (β := 1) le_rfl
    ⟨by norm_num, by norm_num⟩ (hall 1 1 1 le_rfl le_rfl ⟨by norm_num, by norm_num⟩)

private lemma abs_woundDiffusivity_mul_richardsReaction_le
    (m n : ℕ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    |woundDiffusivity m u * richardsReaction n u| ≤ (n : ℝ) * (u * (1 - u)) := by
  rw [woundDiffusivity_apply, richardsReaction_apply]
  obtain ⟨h1un_nn, h1un_le⟩ := one_sub_pow_bounds hu n
  have hpow_le : u ^ m ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
  have hnonneg : 0 ≤ u ^ m * (u * (1 - u ^ n)) :=
    mul_nonneg (pow_nonneg hu.1.le m) (mul_nonneg hu.1.le h1un_nn)
  have hprod_le : u * (1 - u ^ n) ≤ (n : ℝ) * (u * (1 - u)) := by
    have hmul := mul_le_mul_of_nonneg_left h1un_le hu.1.le
    linarith
  rw [abs_of_nonneg hnonneg]
  calc u ^ m * (u * (1 - u ^ n))
      ≤ 1 * ((n : ℝ) * (u * (1 - u))) :=
        mul_le_mul hpow_le hprod_le (mul_nonneg hu.1.le h1un_nn) zero_le_one
    _ = (n : ℝ) * (u * (1 - u)) := one_mul _

/-- Nonnegativity `0 ≤ woundVariationalFormula m n β` on `β ∈ [0, 2)` for all `m n : ℕ`. -/
theorem woundVariationalFormula_nonneg (m n : ℕ) {β : ℝ} (hβ : β ∈ Ico (0 : ℝ) 2) :
    0 ≤ woundVariationalFormula m n β := by
  rw [← betaVariationalFunctional_wound_eq_woundVariationalFormula m n hβ,
    betaVariationalFunctional_apply]
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · simp
  · have hden_pos : 0 < ProbabilityTheory.beta (2 - β) (2 + β) :=
      ProbabilityTheory.beta_pos (by linarith [hβ.2]) (by linarith [hβ_pos])
    have hint_nonneg : 0 ≤ ∫ u in Ioo (0 : ℝ) 1,
        woundDiffusivity m u * richardsReaction n u * u ^ (-β) * (1 - u) ^ β := by
      refine setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_
      rw [woundDiffusivity_apply, richardsReaction_apply]
      have h1un := (one_sub_pow_bounds hu n).1
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (pow_nonneg hu.1.le m) (mul_nonneg hu.1.le h1un))
          (Real.rpow_nonneg hu.1.le _))
        (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
    exact div_nonneg (mul_nonneg hβ_pos.le hint_nonneg) hden_pos.le

/-- Unconditional upper boundedness of `woundVariationalFormula m n` on `[0, 2)` (bounded above by
`2 * n`), guarding `sSup`. -/
theorem bddAbove_woundVariationalFormula (m n : ℕ) :
    BddAbove (woundVariationalFormula m n '' Ico (0 : ℝ) 2) := by
  refine ⟨2 * (n : ℝ), ?_⟩
  rintro _ ⟨β, hβ, rfl⟩
  rw [← betaVariationalFunctional_wound_eq_woundVariationalFormula m n hβ]
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · rw [betaVariationalFunctional_zero]; positivity
  · rw [betaVariationalFunctional_apply]
    have hden_pos : 0 < ProbabilityTheory.beta (2 - β) (2 + β) :=
      ProbabilityTheory.beta_pos (sub_pos.mpr hβ.2) (by linarith [hβ_pos])
    have hmeas : AEStronglyMeasurable
        (fun u ↦ woundDiffusivity m u * richardsReaction n u)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine Continuous.aestronglyMeasurable ?_
      exact (by fun_prop : Continuous (fun u : ℝ ↦ u ^ m * (u * (1 - u ^ n)))).congr fun _ ↦ by simp
    have hint_lhs : IntegrableOn
        (fun u ↦ woundDiffusivity m u * richardsReaction n u * u ^ (-β) * (1 - u) ^ β)
        (Ioo (0 : ℝ) 1) :=
      integrableOn_mul_rpow_of_le_mul_one_sub hmeas
        (fun _ hu ↦ abs_woundDiffusivity_mul_richardsReaction_le m n hu)
        ⟨by linarith [hβ_pos], hβ.2⟩
    have hint_rhs : IntegrableOn
        (fun u : ℝ ↦ (n : ℝ) * (u ^ (1 : ℝ) * (1 - u) ^ (1 : ℝ) * u ^ (-β) * (1 - u) ^ β))
        (Ioo (0 : ℝ) 1) :=
      (integrableOn_rpow_one_sub_rpow_kernel
        (by linarith [hβ.2]) (by linarith [hβ_pos])).const_mul (n : ℝ)
    have hle_int : (∫ u in Ioo (0 : ℝ) 1,
        woundDiffusivity m u * richardsReaction n u * u ^ (-β) * (1 - u) ^ β) ≤
        (n : ℝ) * ProbabilityTheory.beta (2 - β) (2 + β) := by
      calc (∫ u in Ioo (0 : ℝ) 1,
            woundDiffusivity m u * richardsReaction n u * u ^ (-β) * (1 - u) ^ β)
          ≤ ∫ u in Ioo (0 : ℝ) 1,
              (n : ℝ) * (u ^ (1 : ℝ) * (1 - u) ^ (1 : ℝ) * u ^ (-β) * (1 - u) ^ β) := by
            refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun u hu ↦ ?_
            have hbound := (le_abs_self _).trans
              (abs_woundDiffusivity_mul_richardsReaction_le m n hu)
            have hrpow_nn : 0 ≤ u ^ (-β) * (1 - u) ^ β :=
              mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
            have hmul := mul_le_mul_of_nonneg_right hbound hrpow_nn
            rw [Real.rpow_one, Real.rpow_one]; linarith
        _ = (n : ℝ) * ProbabilityTheory.beta (2 - β) (2 + β) := by
            rw [integral_const_mul,
              integral_rpow_one_sub_rpow_kernel (by linarith [hβ.2]) (by linarith [hβ_pos]),
              show (1 : ℝ) + 1 - β = 2 - β by ring, show (1 : ℝ) + 1 + β = 2 + β by ring]
    rw [div_le_iff₀ hden_pos]
    calc β * (∫ u in Ioo (0 : ℝ) 1,
          woundDiffusivity m u * richardsReaction n u * u ^ (-β) * (1 - u) ^ β)
        ≤ β * ((n : ℝ) * ProbabilityTheory.beta (2 - β) (2 + β)) :=
          mul_le_mul_of_nonneg_left hle_int hβ_pos.le
      _ ≤ 2 * ((n : ℝ) * ProbabilityTheory.beta (2 - β) (2 + β)) := by gcongr; exact hβ.2.le
      _ = 2 * (n : ℝ) * ProbabilityTheory.beta (2 - β) (2 + β) := by ring

/-- Wave-speed lower bound for the epidermal wound-healing model: for any `m n : ℕ` and any
phase-plane travelling wave `v` solving
`IsScalarPhasePlaneODE c (woundDiffusivity m) (richardsReaction n) v` with linear endpoint flux
bound `|woundDiffusivity m u * v u| ≤ M_p * (u * (1 - u))` on `(0, 1)`, one has
`sSup (woundVariationalFormula m n '' [0, 2)) ≤ 1 / 2 * c ^ 2`. -/
theorem sSup_woundVariationalFormula_le_half_sq_speed
    {m n : ℕ} {c M_p : ℝ} {v : ℝ → ℝ}
    (hode : IsScalarPhasePlaneODE c (woundDiffusivity m) (richardsReaction n) v)
    (hp_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |woundDiffusivity m u * v u| ≤ M_p * (u * (1 - u))) :
    sSup (woundVariationalFormula m n '' Ico (0 : ℝ) 2) ≤ 1 / 2 * c ^ 2 := by
  have himg : woundVariationalFormula m n '' Ico (0 : ℝ) 2 =
      betaVariationalFunctional (woundDiffusivity m) (richardsReaction n) '' Ico (0 : ℝ) 2 :=
    Set.image_congr fun _ hβ ↦
      (betaVariationalFunctional_wound_eq_woundVariationalFormula m n hβ).symm
  have hmeas : AEStronglyMeasurable
      (fun u ↦ woundDiffusivity m u * richardsReaction n u)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Continuous.aestronglyMeasurable ?_
    exact (by fun_prop : Continuous (fun u : ℝ ↦ u ^ m * (u * (1 - u ^ n)))).congr fun _ ↦ by simp
  rw [himg]
  exact sSup_betaVariationalFunctional_le_half_sq_speed_of_flux_bound hode hmeas
    (fun _ hu ↦ abs_woundDiffusivity_mul_richardsReaction_le m n hu) hp_bound

end WoundHealingModel

/-! ### 2. Porous–Fisher (`n = 1`), `(p, q)` power-law extension, and `m = 0, 1, 2` speeds -/

section PorousFisher

private lemma sSup_porousFisher_le_half_sq_speed
    {m : ℕ} {c M_p : ℝ} {v : ℝ → ℝ}
    (hode : IsScalarPhasePlaneODE c (woundDiffusivity m) (richardsReaction 1) v)
    (hp_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |woundDiffusivity m u * v u| ≤ M_p * (u * (1 - u))) :
    sSup (betaVariationalFunctional (woundDiffusivity m) (richardsReaction 1) '' Ico (0 : ℝ) 2) ≤
      1 / 2 * c ^ 2 := by
  have hsSup := sSup_woundVariationalFormula_le_half_sq_speed hode hp_bound
  rwa [Set.image_congr fun _ hβ ↦
    (betaVariationalFunctional_wound_eq_woundVariationalFormula m 1 hβ).symm] at hsSup

/-- Porous–Fisher (`n = 1`) Euler Beta quotient representation of `betaVariationalFunctional`:
for all `m : ℕ` and `β ∈ [0, 2)`,
`F(β) = β * B(m + 2 - β, 2 + β) / B(2 - β, 2 + β)`. -/
theorem betaVariationalFunctional_porousFisher_eq_beta
    (m : ℕ) {β : ℝ} (hβ : β ∈ Ico (0 : ℝ) 2) :
    betaVariationalFunctional (woundDiffusivity m) (richardsReaction 1) β =
      β * ProbabilityTheory.beta ((m : ℝ) + 2 - β) (2 + β) /
        ProbabilityTheory.beta (2 - β) (2 + β) := by
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · simp
  · have hm_pos : 0 < ((m : ℝ) + 1) + 1 - β := by
      linarith [sub_pos.mpr hβ.2, Nat.cast_nonneg (α := ℝ) m]
    have hb_pos : 0 < (1 : ℝ) + 1 + β := by linarith [hβ_pos]
    have hcongr :
        (∫ u in Ioo (0 : ℝ) 1,
          woundDiffusivity m u * richardsReaction 1 u * u ^ (-β) * (1 - u) ^ β) =
        ∫ u in Ioo (0 : ℝ) 1,
          u ^ ((m : ℝ) + 1) * (1 - u) ^ (1 : ℝ) * u ^ (-β) * (1 - u) ^ β := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      have hpow : u ^ m * u = u ^ ((m : ℝ) + 1) := by
        rw [← pow_succ, ← Real.rpow_natCast u (m + 1)]; push_cast; rfl
      rw [woundDiffusivity_apply, richardsReaction_apply, pow_one, Real.rpow_one, ← mul_assoc, hpow]
    rw [betaVariationalFunctional_apply, hcongr, integral_rpow_one_sub_rpow_kernel hm_pos hb_pos,
      show ((m : ℝ) + 1) + 1 - β = (m : ℝ) + 2 - β by ring,
      show (1 : ℝ) + 1 + β = 2 + β by ring]

/-- Porous–Fisher (`n = 1`) Gamma quotient representation of `betaVariationalFunctional`:
for all `m : ℕ` and `β ∈ [0, 2)`,
`F(β) = β * (Γ(4) / Γ(4 + m)) * (Γ(2 - β + m) / Γ(2 - β))`. -/
theorem betaVariationalFunctional_porousFisher_eq_gamma
    (m : ℕ) {β : ℝ} (hβ : β ∈ Ico (0 : ℝ) 2) :
    betaVariationalFunctional (woundDiffusivity m) (richardsReaction 1) β =
      β * (Real.Gamma 4 / Real.Gamma (4 + (m : ℝ))) *
        (Real.Gamma (2 - β + (m : ℝ)) / Real.Gamma (2 - β)) := by
  rw [betaVariationalFunctional_porousFisher_eq_beta m hβ]
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · simp
  · have hm_pos : 0 < ((m : ℝ) + 2) - β := by
      linarith [sub_pos.mpr hβ.2, Nat.cast_nonneg (α := ℝ) m]
    have hratio := beta_two_add_div_beta_two_sub_two_add (c := (m : ℝ) + 2) hm_pos ⟨hβ_pos, hβ.2⟩
    rw [mul_div_assoc, hratio, show ((m : ℝ) + 2) + 2 = 4 + (m : ℝ) by ring,
      show ((m : ℝ) + 2) - β = 2 - β + (m : ℝ) by ring, mul_assoc]

/-- Repaired real-exponent `(p, q)` reduction (`README.md#formalization-notes` Item 5): for any
`p q β : ℝ`,
`D(u) = u ^ p` and `f(u) = u ^ q * (1 - u)` yield the same `betaVariationalFunctional` as
Porous–Fisher diffusivity `u ^ (p + q - 1)` with logistic reaction `richardsReaction 1`
(effective exponent `m = p + q - 1`, not `p + q`). -/
theorem betaVariationalFunctional_rpow_eq_sub_one (p q β : ℝ) :
    betaVariationalFunctional (fun u ↦ u ^ p) (fun u ↦ u ^ q * (1 - u)) β =
      betaVariationalFunctional (fun u ↦ u ^ (p + q - 1)) (richardsReaction 1) β := by
  rw [betaVariationalFunctional_apply, betaVariationalFunctional_apply]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [richardsReaction_apply, pow_one]
  have hpq : u ^ p * u ^ q = u ^ (p + q - 1) * u := by
    rw [← Real.rpow_add hu.1, ← Real.rpow_add_one hu.1.ne']; congr 1; ring
  calc u ^ p * (u ^ q * (1 - u)) * u ^ (-β) * (1 - u) ^ β
      = (u ^ p * u ^ q) * (1 - u) * u ^ (-β) * (1 - u) ^ β := by ring
    _ = u ^ (p + q - 1) * (u * (1 - u)) * u ^ (-β) * (1 - u) ^ β := by rw [hpq]; ring

/-- Equivalent repaired `(p, q)` identity with shifted reaction exponent: for `D(u) = u ^ p` and
`f(u) = u ^ (q + 1) * (1 - u)`, the effective Porous–Fisher exponent is `p + q`. -/
theorem betaVariationalFunctional_rpow_add_one_eq (p q β : ℝ) :
    betaVariationalFunctional (fun u ↦ u ^ p) (fun u ↦ u ^ (q + 1) * (1 - u)) β =
      betaVariationalFunctional (fun u ↦ u ^ (p + q)) (richardsReaction 1) β := by
  rw [betaVariationalFunctional_rpow_eq_sub_one, show p + (q + 1) - 1 = p + q by ring]

/-- Explicit Gamma formula for `D(u) = u ^ p` and `f(u) = u ^ q * (1 - u)` when `1 ≤ p + q` and
`β ∈ [0, 2)`: the Porous–Fisher Gamma formula holds with `m` replaced by `p + q - 1`
(`4 + m = 3 + p + q` and `2 - β + m = 1 - β + p + q`). -/
theorem betaVariationalFunctional_rpow_eq_gamma
    {p q β : ℝ} (hpq : 1 ≤ p + q) (hβ : β ∈ Ico (0 : ℝ) 2) :
    betaVariationalFunctional (fun u ↦ u ^ p) (fun u ↦ u ^ q * (1 - u)) β =
      β * (Real.Gamma 4 / Real.Gamma (3 + p + q)) *
        (Real.Gamma (1 - β + p + q) / Real.Gamma (2 - β)) := by
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · simp
  · have ha_pos : 0 < (p + q) + 1 - β := by linarith [hβ.2]
    have hb_pos : 0 < (1 : ℝ) + 1 + β := by linarith [hβ_pos]
    have hcongr :
        (∫ u in Ioo (0 : ℝ) 1, u ^ p * (u ^ q * (1 - u)) * u ^ (-β) * (1 - u) ^ β) =
        ∫ u in Ioo (0 : ℝ) 1, u ^ (p + q) * (1 - u) ^ (1 : ℝ) * u ^ (-β) * (1 - u) ^ β := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [← mul_assoc (u ^ p), ← Real.rpow_add hu.1, Real.rpow_one]
    have hratio := beta_two_add_div_beta_two_sub_two_add (c := p + q + 1) ha_pos ⟨hβ_pos, hβ.2⟩
    rw [betaVariationalFunctional_apply, hcongr, integral_rpow_one_sub_rpow_kernel ha_pos hb_pos,
      show (1 : ℝ) + 1 + β = 2 + β by ring, mul_div_assoc, hratio,
      show (p + q + 1) + 2 = 3 + p + q by ring, show (p + q + 1) - β = 1 - β + p + q by ring,
      mul_assoc]

/-- Strict inequality (`README.md#formalization-notes` Item 5): for all `p q : ℝ` with `1 ≤ p + q`
and all
`β ∈ (0, 2)`, evaluating Porous–Fisher at `u ^ (p + q)` (`m = p + q`) strictly underestimates
`betaVariationalFunctional (fun u ↦ u ^ p) (fun u ↦ u ^ q * (1 - u)) β`. -/
theorem betaVariationalFunctional_rpow_sum_lt
    {p q β : ℝ} (hpq : 1 ≤ p + q) (hβ : β ∈ Ioo (0 : ℝ) 2) :
    betaVariationalFunctional (fun u ↦ u ^ (p + q)) (richardsReaction 1) β <
      betaVariationalFunctional (fun u ↦ u ^ p) (fun u ↦ u ^ q * (1 - u)) β := by
  let a : ℝ := p + q + 1 - β
  have ha_pos : 0 < a := by dsimp [a]; linarith [hβ.2]
  have hb_pos : 0 < 2 + β := by linarith [hβ.1]
  have ha1_pos : 0 < (p + q + 1) + 1 - β := by linarith [ha_pos]
  have hb'_pos : 0 < (1 : ℝ) + 1 + β := by linarith [hβ.1]
  have hcongr_rhs :
      (∫ u in Ioo (0 : ℝ) 1, u ^ p * (u ^ q * (1 - u)) * u ^ (-β) * (1 - u) ^ β) =
      ∫ u in Ioo (0 : ℝ) 1, u ^ (p + q) * (1 - u) ^ (1 : ℝ) * u ^ (-β) * (1 - u) ^ β := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [← mul_assoc (u ^ p), ← Real.rpow_add hu.1, Real.rpow_one]
  have hcongr_lhs :
      (∫ u in Ioo (0 : ℝ) 1, u ^ (p + q) * richardsReaction 1 u * u ^ (-β) * (1 - u) ^ β) =
      ∫ u in Ioo (0 : ℝ) 1, u ^ (p + q + 1) * (1 - u) ^ (1 : ℝ) * u ^ (-β) * (1 - u) ^ β := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [richardsReaction_apply, pow_one, Real.rpow_one, Real.rpow_add_one hu.1.ne']; ring
  rw [betaVariationalFunctional_apply, betaVariationalFunctional_apply, hcongr_lhs, hcongr_rhs,
    integral_rpow_one_sub_rpow_kernel ha1_pos hb'_pos,
    integral_rpow_one_sub_rpow_kernel ha_pos hb'_pos,
    show (p + q + 1) + 1 - β = a + 1 by dsimp [a]; ring,
    show (p + q) + 1 - β = a by dsimp [a],
    show (1 : ℝ) + 1 + β = 2 + β by ring]
  have hden_pos : 0 < ProbabilityTheory.beta (2 - β) (2 + β) :=
    ProbabilityTheory.beta_pos (by linarith [hβ.2]) hb_pos
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (beta_add_one_lt_beta ha_pos hb_pos) hβ.1) hden_pos

/-- Pointwise disproof (`README.md#formalization-notes` Item 5): for `1 ≤ p + q` and `β ∈ (0, 2)`,
`betaVariationalFunctional (fun u ↦ u ^ p) (fun u ↦ u ^ q * (1 - u)) β` never equals the `m = p + q`
Porous–Fisher value `betaVariationalFunctional (fun u ↦ u ^ (p + q)) (richardsReaction 1) β`. -/
theorem betaVariationalFunctional_rpow_ne_sum
    {p q β : ℝ} (hpq : 1 ≤ p + q) (hβ : β ∈ Ioo (0 : ℝ) 2) :
    betaVariationalFunctional (fun u ↦ u ^ p) (fun u ↦ u ^ q * (1 - u)) β ≠
      betaVariationalFunctional (fun u ↦ u ^ (p + q)) (richardsReaction 1) β :=
  (betaVariationalFunctional_rpow_sum_lt hpq hβ).ne'

/-- Concrete counterexample (`README.md#formalization-notes` Item 5) at `p = 1`, `q = 1`, `β = 1`:
`D(u) = u ^ 1` and
`f(u) = u ^ 1 * (1 - u)` is literally the `m = 1` Porous–Fisher model, so its Beta functional at
`β = 1` does not equal the `m = 1 + 1 = 2` Porous–Fisher functional. -/
theorem betaVariationalFunctional_rpow_one_one_ne_porousFisher_two :
    betaVariationalFunctional (fun u ↦ u ^ (1 : ℝ)) (fun u ↦ u ^ (1 : ℝ) * (1 - u)) 1 ≠
      betaVariationalFunctional (woundDiffusivity (1 + 1)) (richardsReaction 1) 1 := by
  have hne := betaVariationalFunctional_rpow_ne_sum (p := 1) (q := 1) (β := 1)
    (by norm_num) ⟨by norm_num, by norm_num⟩
  have hrhs : betaVariationalFunctional (fun u ↦ u ^ ((1 : ℝ) + 1)) (richardsReaction 1) 1 =
      betaVariationalFunctional (woundDiffusivity (1 + 1)) (richardsReaction 1) 1 := by
    rw [betaVariationalFunctional_apply, betaVariationalFunctional_apply]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [woundDiffusivity_apply, show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rwa [hrhs] at hne

/-- Negated-universal disproof (`README.md#formalization-notes` Item 5) on positive exponents
`p, q > 0` and
`β ∈ (0, 2)`: `betaVariationalFunctional (fun u ↦ u ^ p) (fun u ↦ u ^ q * (1 - u)) β` is not
universally equal to `betaVariationalFunctional (fun u ↦ u ^ (p + q)) (richardsReaction 1) β`. -/
theorem not_forall_betaVariationalFunctional_rpow_eq_sum :
    ¬ ∀ (p q β : ℝ), 0 < p → 0 < q → β ∈ Ioo (0 : ℝ) 2 →
      betaVariationalFunctional (fun u ↦ u ^ p) (fun u ↦ u ^ q * (1 - u)) β =
        betaVariationalFunctional (fun u ↦ u ^ (p + q)) (richardsReaction 1) β := by
  intro hall
  exact betaVariationalFunctional_rpow_ne_sum (p := 1) (q := 1) (β := 1)
    (by norm_num) ⟨by norm_num, by norm_num⟩
    (hall 1 1 1 one_pos one_pos ⟨by norm_num, by norm_num⟩)

/-! #### Special case `m = 0` (Fisher–KPP) -/

/-- For `m = 0` and `n = 1` (the classical Fisher–KPP equation `D(u) = 1`, `f(u) = u(1 - u)`),
`betaVariationalFunctional` reduces to the linear function `F(β) = β` on `[0, 2)`. -/
theorem betaVariationalFunctional_porousFisher_zero {β : ℝ} (hβ : β ∈ Ico (0 : ℝ) 2) :
    betaVariationalFunctional (woundDiffusivity 0) (richardsReaction 1) β = β := by
  rw [betaVariationalFunctional_porousFisher_eq_gamma 0 hβ, Nat.cast_zero, add_zero, add_zero,
    div_self (Real.Gamma_pos_of_pos (by norm_num)).ne',
    div_self (Real.Gamma_pos_of_pos (sub_pos.mpr hβ.2)).ne', mul_one, mul_one]

/-- For `m = 0` and `n = 1`, the supremum of `betaVariationalFunctional` over `[0, 2)`
equals `2`. -/
theorem sSup_betaVariationalFunctional_porousFisher_zero :
    sSup (betaVariationalFunctional (woundDiffusivity 0) (richardsReaction 1) '' Ico (0 : ℝ) 2) =
      2 := by
  have himg :
      betaVariationalFunctional (woundDiffusivity 0) (richardsReaction 1) '' Ico (0 : ℝ) 2 =
        Ico (0 : ℝ) 2 := by
    rw [Set.image_congr fun _ hβ ↦ betaVariationalFunctional_porousFisher_zero hβ, Set.image_id']
  rw [himg]
  have hbdd : BddAbove (Ico (0 : ℝ) 2) := ⟨2, fun _ hx ↦ hx.2.le⟩
  refine le_antisymm (csSup_le (nonempty_Ico.mpr zero_lt_two) fun _ hx ↦ hx.2.le) ?_
  by_contra! hlt
  let β₀ : ℝ := max 0 ((sSup (Ico (0 : ℝ) 2) + 2) / 2)
  have hβ₀_le : β₀ ≤ sSup (Ico (0 : ℝ) 2) :=
    le_csSup hbdd ⟨le_max_left _ _, max_lt zero_lt_two (by linarith)⟩
  linarith [le_max_right 0 ((sSup (Ico (0 : ℝ) 2) + 2) / 2)]

/-- Variational recovery of the classical Fisher–KPP minimum wave speed `2 ≤ c` (`m = 0`, `n = 1`)
for non-negative speeds `c ≥ 0`. -/
theorem two_le_speed_of_porousFisher_zero
    {c M_p : ℝ} {v : ℝ → ℝ} (hc : 0 ≤ c)
    (hode : IsScalarPhasePlaneODE c (woundDiffusivity 0) (richardsReaction 1) v)
    (hp_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |woundDiffusivity 0 u * v u| ≤ M_p * (u * (1 - u))) :
    2 ≤ c := by
  have hsSup := sSup_porousFisher_le_half_sq_speed hode hp_bound
  rw [sSup_betaVariationalFunctional_porousFisher_zero] at hsSup
  exact le_of_sq_le_sq_nonneg hc (by linarith)

/-! #### Special case `m = 1` (linear Porous–Fisher diffusivity `D(u) = u`) -/

/-- For `m = 1` and `n = 1`, `betaVariationalFunctional` reduces to the quadratic
`F(β) = β * (2 - β) / 4` on `[0, 2)`. -/
theorem betaVariationalFunctional_porousFisher_one {β : ℝ} (hβ : β ∈ Ico (0 : ℝ) 2) :
    betaVariationalFunctional (woundDiffusivity 1) (richardsReaction 1) β =
      β * (2 - β) / 4 := by
  have h2_sub : 0 < 2 - β := sub_pos.mpr hβ.2
  have hΓ4 : Real.Gamma 4 ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hΓ2 : Real.Gamma (2 - β) ≠ 0 := (Real.Gamma_pos_of_pos h2_sub).ne'
  rw [betaVariationalFunctional_porousFisher_eq_gamma 1 hβ, Nat.cast_one,
    Real.Gamma_add_one (by norm_num : (4 : ℝ) ≠ 0), Real.Gamma_add_one h2_sub.ne']
  field_simp [hΓ4, hΓ2]

/-- For `m = 1` and `n = 1`, the supremum of `betaVariationalFunctional` over `[0, 2)` is attained
at `β = 1` and equals `1 / 4`. -/
theorem sSup_betaVariationalFunctional_porousFisher_one :
    sSup (betaVariationalFunctional (woundDiffusivity 1) (richardsReaction 1) '' Ico (0 : ℝ) 2) =
      1 / 4 := by
  have hle : ∀ β ∈ Ico (0 : ℝ) 2,
      betaVariationalFunctional (woundDiffusivity 1) (richardsReaction 1) β ≤ 1 / 4 := fun β hβ ↦ by
    rw [betaVariationalFunctional_porousFisher_one hβ]
    nlinarith [sq_nonneg (β - 1)]
  have hbdd : BddAbove
      (betaVariationalFunctional (woundDiffusivity 1) (richardsReaction 1) '' Ico (0 : ℝ) 2) :=
    ⟨1 / 4, by rintro _ ⟨β, hβ, rfl⟩; exact hle β hβ⟩
  refine le_antisymm (csSup_le ((nonempty_Ico.mpr zero_lt_two).image _) ?_) ?_
  · rintro _ ⟨β, hβ, rfl⟩; exact hle β hβ
  · have h1_mem : (1 : ℝ) ∈ Ico (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have hval : betaVariationalFunctional (woundDiffusivity 1) (richardsReaction 1) 1 = 1 / 4 := by
      rw [betaVariationalFunctional_porousFisher_one h1_mem]; norm_num
    exact hval ▸ le_csSup hbdd ⟨1, h1_mem, rfl⟩

/-- Variational recovery of the exact `m = 1` Porous–Fisher minimum wave speed `1 / √2 ≤ c` for
non-negative speeds `c ≥ 0`. -/
theorem one_div_sqrt_two_le_speed_of_porousFisher_one
    {c M_p : ℝ} {v : ℝ → ℝ} (hc : 0 ≤ c)
    (hode : IsScalarPhasePlaneODE c (woundDiffusivity 1) (richardsReaction 1) v)
    (hp_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |woundDiffusivity 1 u * v u| ≤ M_p * (u * (1 - u))) :
    1 / Real.sqrt 2 ≤ c := by
  have hsSup := sSup_porousFisher_le_half_sq_speed hode hp_bound
  rw [sSup_betaVariationalFunctional_porousFisher_one] at hsSup
  refine le_of_sq_le_sq_nonneg hc ?_
  rw [div_pow, one_pow, Real.sq_sqrt two_pos.le]; linarith

/-- Exact phase-plane attainment witness for `m = 1` Porous–Fisher (`D(u) = u`, `f(u) = u(1 - u)`):
the Aronson–Newman linear slope `v(u) = (1 - u) / √2` at wave speed `c = 1 / √2` solves
`IsScalarPhasePlaneODE`, satisfies the linear flux bound `|D u * v u| ≤ c * (u * (1 - u))` on
`(0, 1)`, and attains `1 / 2 * c ^ 2 = 1 / 4 = sSup (F '' [0, 2))` at `β = 1`. -/
theorem porousFisher_one_exact_wave_witness :
    let c : ℝ := 1 / Real.sqrt 2
    let v : ℝ → ℝ := fun u ↦ (1 - u) / Real.sqrt 2
    IsScalarPhasePlaneODE c (woundDiffusivity 1) (richardsReaction 1) v ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, |woundDiffusivity 1 u * v u| ≤ c * (u * (1 - u))) ∧
      sSup (betaVariationalFunctional (woundDiffusivity 1) (richardsReaction 1) '' Ico (0 : ℝ) 2) =
        1 / 2 * c ^ 2 ∧
      betaVariationalFunctional (woundDiffusivity 1) (richardsReaction 1) 1 = 1 / 2 * c ^ 2 := by
  dsimp only
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isScalarPhasePlaneODE_iff]
    intro u _
    have hd : HasDerivAt (fun r : ℝ ↦ woundDiffusivity 1 r * ((1 - r) / Real.sqrt 2))
        ((1 - 2 * u) / Real.sqrt 2) u := by
      have hquad : HasDerivAt (fun r : ℝ ↦ r * (1 - r)) (1 * (1 - u) + u * (-1)) u :=
        (hasDerivAt_id u).mul ((hasDerivAt_id u).const_sub 1)
      refine ((hquad.div_const (Real.sqrt 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp [woundDiffusivity_apply]; ring)).congr_deriv ?_
      ring
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv, richardsReaction_apply, pow_one, div_mul_div_comm, div_mul_div_comm,
      Real.mul_self_sqrt two_pos.le]
    ring
  · intro u hu
    rw [woundDiffusivity_apply, pow_one,
      abs_of_pos (mul_pos hu.1 (div_pos (sub_pos.mpr hu.2) hs2_pos))]
    exact le_of_eq (by ring)
  · rw [sSup_betaVariationalFunctional_porousFisher_one, div_pow, one_pow,
      Real.sq_sqrt two_pos.le]; norm_num
  · rw [betaVariationalFunctional_porousFisher_one ⟨by norm_num, by norm_num⟩,
      div_pow, one_pow, Real.sq_sqrt two_pos.le]; norm_num

/-! #### Special case `m = 2` (quadratic Porous–Fisher diffusivity `D(u) = u ^ 2`, Item 4) -/

/-- For `m = 2` and `n = 1`, `betaVariationalFunctional` reduces to the cubic
`F(β) = β * (2 - β) * (3 - β) / 20` on `[0, 2)`. -/
theorem betaVariationalFunctional_porousFisher_two {β : ℝ} (hβ : β ∈ Ico (0 : ℝ) 2) :
    betaVariationalFunctional (woundDiffusivity 2) (richardsReaction 1) β =
      β * (2 - β) * (3 - β) / 20 := by
  have h2_sub : 0 < 2 - β := sub_pos.mpr hβ.2
  have h3_sub : 0 < 3 - β := by linarith
  have hΓ2 : Real.Gamma (2 - β) ≠ 0 := (Real.Gamma_pos_of_pos h2_sub).ne'
  have hΓ6 : Real.Gamma 6 = 120 := by
    rw [show (6 : ℝ) = (5 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [betaVariationalFunctional_porousFisher_eq_gamma 2 hβ, Nat.cast_ofNat,
    show (4 : ℝ) + 2 = 6 by norm_num, gamma_four_eq, hΓ6,
    show 2 - β + (2 : ℝ) = (3 - β) + 1 by ring, Real.Gamma_add_one h3_sub.ne',
    show (3 : ℝ) - β = (2 - β) + 1 by ring, Real.Gamma_add_one h2_sub.ne']
  field_simp [hΓ2]; ring

private lemma porousFisher_two_cubic_gap (β : ℝ) :
    (10 + 7 * Real.sqrt 7) / 270 - β * (2 - β) * (3 - β) / 20 =
      ((5 + 2 * Real.sqrt 7) / 3 - β) * (β - (5 - Real.sqrt 7) / 3) ^ 2 / 20 := by
  have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 36 - Real.sqrt 7 / 270 - β / 60) * hs7

private lemma two_lt_sqrt_seven_lt_three : 2 < Real.sqrt 7 ∧ Real.sqrt 7 < 3 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The maximizer `β* = (5 - √7) / 3` of the `m = 2` Porous–Fisher Beta functional lies in `(0, 2)`
and achieves `(10 + 7 * √7) / 270`. -/
theorem betaVariationalFunctional_porousFisher_two_maximizer :
    (5 - Real.sqrt 7) / 3 ∈ Ioo (0 : ℝ) 2 ∧
      betaVariationalFunctional (woundDiffusivity 2) (richardsReaction 1)
        ((5 - Real.sqrt 7) / 3) = (10 + 7 * Real.sqrt 7) / 270 := by
  obtain ⟨h2, h3⟩ := two_lt_sqrt_seven_lt_three
  have hmem : (5 - Real.sqrt 7) / 3 ∈ Ioo (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
  refine ⟨hmem, ?_⟩
  rw [betaVariationalFunctional_porousFisher_two ⟨hmem.1.le, hmem.2⟩]
  have hgap := porousFisher_two_cubic_gap ((5 - Real.sqrt 7) / 3)
  rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_div] at hgap
  linarith

/-- For `m = 2` and `n = 1`, the exact supremum of `betaVariationalFunctional` over `[0, 2)` equals
`(10 + 7 * √7) / 270`. -/
theorem sSup_betaVariationalFunctional_porousFisher_two :
    sSup (betaVariationalFunctional (woundDiffusivity 2) (richardsReaction 1) '' Ico (0 : ℝ) 2) =
      (10 + 7 * Real.sqrt 7) / 270 := by
  obtain ⟨h2, _⟩ := two_lt_sqrt_seven_lt_three
  have hle : ∀ β ∈ Ico (0 : ℝ) 2,
      betaVariationalFunctional (woundDiffusivity 2) (richardsReaction 1) β ≤
        (10 + 7 * Real.sqrt 7) / 270 := fun β hβ ↦ by
    rw [betaVariationalFunctional_porousFisher_two hβ]
    have hgap := porousFisher_two_cubic_gap β
    have hfac_pos : 0 < (5 + 2 * Real.sqrt 7) / 3 - β := by linarith [hβ.2]
    have hnonneg : 0 ≤ ((5 + 2 * Real.sqrt 7) / 3 - β) * (β - (5 - Real.sqrt 7) / 3) ^ 2 / 20 :=
      div_nonneg (mul_nonneg hfac_pos.le (sq_nonneg _)) (by norm_num)
    linarith
  have hbdd : BddAbove
      (betaVariationalFunctional (woundDiffusivity 2) (richardsReaction 1) '' Ico (0 : ℝ) 2) :=
    ⟨(10 + 7 * Real.sqrt 7) / 270, by rintro _ ⟨β, hβ, rfl⟩; exact hle β hβ⟩
  refine le_antisymm (csSup_le ((nonempty_Ico.mpr zero_lt_two).image _) ?_) ?_
  · rintro _ ⟨β, hβ, rfl⟩; exact hle β hβ
  · obtain ⟨hmem, hval⟩ := betaVariationalFunctional_porousFisher_two_maximizer
    exact hval ▸ le_csSup hbdd ⟨(5 - Real.sqrt 7) / 3, ⟨hmem.1.le, hmem.2⟩, rfl⟩

/-- Sharp variational lower bound `√((10 + 7√7) / 135) ≤ c` (`README.md#formalization-notes` Item 4
repaired bound) for
any non-negative wave speed `c ≥ 0` of the `m = 2` Porous–Fisher equation (`n = 1`) with linear
endpoint flux bound. -/
theorem sqrt_porousFisher_two_le_speed
    {c M_p : ℝ} {v : ℝ → ℝ} (hc : 0 ≤ c)
    (hode : IsScalarPhasePlaneODE c (woundDiffusivity 2) (richardsReaction 1) v)
    (hp_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |woundDiffusivity 2 u * v u| ≤ M_p * (u * (1 - u))) :
    Real.sqrt ((10 + 7 * Real.sqrt 7) / 135) ≤ c := by
  have hsSup := sSup_porousFisher_le_half_sq_speed hode hp_bound
  rw [sSup_betaVariationalFunctional_porousFisher_two] at hsSup
  refine le_of_sq_le_sq_nonneg hc ?_
  rw [Real.sq_sqrt (by positivity)]; linarith

/-- Exact evaluation of the variational minimum-speed expression `√(2 * sSup (F '' [0, 2)))` at
`m = 2`, `n = 1` (`README.md#formalization-notes` Item 4): multiplying `(10 + 7√7) / 270` by `2`
gives
`√((10 + 7√7) / 135)`. -/
theorem sqrt_two_mul_sSup_porousFisher_two :
    Real.sqrt
      (2 * sSup (betaVariationalFunctional (woundDiffusivity 2) (richardsReaction 1) ''
        Ico (0 : ℝ) 2)) =
      Real.sqrt ((10 + 7 * Real.sqrt 7) / 135) := by
  rw [sSup_betaVariationalFunctional_porousFisher_two]; congr 1; ring

/-- Strict inequality (`README.md#formalization-notes` Item 4): the printed value
`√((10 + 7√7) / 270)` (which omits
the factor of `2` from `1 / 2 * c ^ 2`) is strictly smaller than the true variational speed bound
`√(2 * sSup (F '' [0, 2))) = √((10 + 7√7) / 135)`. -/
theorem sqrt_printed_lt_sqrt_two_mul_sSup_porousFisher_two :
    Real.sqrt ((10 + 7 * Real.sqrt 7) / 270) <
      Real.sqrt
        (2 * sSup (betaVariationalFunctional (woundDiffusivity 2) (richardsReaction 1) ''
          Ico (0 : ℝ) 2)) := by
  rw [sqrt_two_mul_sSup_porousFisher_two]
  have hnum_pos : 0 < 10 + 7 * Real.sqrt 7 := by positivity
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

/-- Disproof of equality (`README.md#formalization-notes` Item 4): the true variational speed bound
`√(2 * sSup (F '' [0, 2)))` at `m = 2`, `n = 1` does not equal `√((10 + 7√7) / 270)`. -/
theorem sqrt_two_mul_sSup_porousFisher_two_ne_printed :
    Real.sqrt
      (2 * sSup (betaVariationalFunctional (woundDiffusivity 2) (richardsReaction 1) ''
        Ico (0 : ℝ) 2)) ≠
      Real.sqrt ((10 + 7 * Real.sqrt 7) / 270) :=
  sqrt_printed_lt_sqrt_two_mul_sSup_porousFisher_two.ne'

/-- The weaker printed lower bound `√((10 + 7√7) / 270) ≤ c` holds a fortiori from the sharp
variational lower bound `sqrt_porousFisher_two_le_speed`. -/
theorem sqrt_printed_porousFisher_two_le_speed
    {c M_p : ℝ} {v : ℝ → ℝ} (hc : 0 ≤ c)
    (hode : IsScalarPhasePlaneODE c (woundDiffusivity 2) (richardsReaction 1) v)
    (hp_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |woundDiffusivity 2 u * v u| ≤ M_p * (u * (1 - u))) :
    Real.sqrt ((10 + 7 * Real.sqrt 7) / 270) ≤ c := by
  have hlt := sqrt_printed_lt_sqrt_two_mul_sSup_porousFisher_two
  rw [sqrt_two_mul_sSup_porousFisher_two] at hlt
  exact hlt.le.trans (sqrt_porousFisher_two_le_speed hc hode hp_bound)

end PorousFisher

/-! ### 3. Degenerate density-dependent diffusion with the Allee effect -/

section AlleeModel

/-- Degenerate quadratic density-dependent diffusivity `D(u) = α * u + u ^ 2`. -/
def alleeDiffusivity (α u : ℝ) : ℝ := α * u + u ^ 2

/-- Definitional unfolding of `alleeDiffusivity`. -/
theorem alleeDiffusivity_def (α u : ℝ) : alleeDiffusivity α u = α * u + u ^ 2 := rfl

@[simp, grind =]
theorem alleeDiffusivity_apply (α u : ℝ) : alleeDiffusivity α u = α * u + u ^ 2 := rfl

/-- Cubic Allee-effect reaction term `f(u) = u * (1 - u) * (u - a)`. -/
def alleeReaction (a u : ℝ) : ℝ := u * (1 - u) * (u - a)

/-- Definitional unfolding of `alleeReaction`. -/
theorem alleeReaction_def (a u : ℝ) : alleeReaction a u = u * (1 - u) * (u - a) := rfl

@[simp, grind =]
theorem alleeReaction_apply (a u : ℝ) : alleeReaction a u = u * (1 - u) * (u - a) := rfl

/-- Gamma closed form
`β / (120 * Γ(2 - β)) * (6 * (α - a) * Γ(4 - β) + Γ(5 - β) - 30 * α * a * Γ(3 - β))`
of the Beta variational functional for `alleeDiffusivity α` and `alleeReaction a`. -/
noncomputable def alleeVariationalGamma (α a β : ℝ) : ℝ :=
  β / (120 * Real.Gamma (2 - β)) *
    (6 * (α - a) * Real.Gamma (4 - β) + Real.Gamma (5 - β) - 30 * α * a * Real.Gamma (3 - β))

/-- Definitional unfolding of `alleeVariationalGamma`. -/
theorem alleeVariationalGamma_def (α a β : ℝ) :
    alleeVariationalGamma α a β =
      β / (120 * Real.Gamma (2 - β)) *
        (6 * (α - a) * Real.Gamma (4 - β) + Real.Gamma (5 - β) -
          30 * α * a * Real.Gamma (3 - β)) := rfl

@[simp, grind =]
theorem alleeVariationalGamma_apply (α a β : ℝ) :
    alleeVariationalGamma α a β =
      β / (120 * Real.Gamma (2 - β)) *
        (6 * (α - a) * Real.Gamma (4 - β) + Real.Gamma (5 - β) -
          30 * α * a * Real.Gamma (3 - β)) := rfl

/-- Quartic polynomial closed form
`β * (2 - β) / 120 * ((3 - β) * (4 - β + 6 * (α - a)) - 30 * α * a)`
of the Beta variational functional for `alleeDiffusivity α` and `alleeReaction a`. -/
noncomputable def alleeVariationalPoly (α a β : ℝ) : ℝ :=
  β * (2 - β) / 120 * ((3 - β) * (4 - β + 6 * (α - a)) - 30 * α * a)

/-- Definitional unfolding of `alleeVariationalPoly`. -/
theorem alleeVariationalPoly_def (α a β : ℝ) :
    alleeVariationalPoly α a β =
      β * (2 - β) / 120 * ((3 - β) * (4 - β + 6 * (α - a)) - 30 * α * a) := rfl

@[simp, grind =]
theorem alleeVariationalPoly_apply (α a β : ℝ) :
    alleeVariationalPoly α a β =
      β * (2 - β) / 120 * ((3 - β) * (4 - β + 6 * (α - a)) - 30 * α * a) := rfl

/-- Exact evaluation of `betaVariationalFunctional (alleeDiffusivity α) (alleeReaction a) β` as
`alleeVariationalGamma α a β` for all `α a : ℝ` and `β ∈ [0, 2)`. -/
theorem betaVariationalFunctional_allee_eq_gamma
    (α a : ℝ) {β : ℝ} (hβ : β ∈ Ico (0 : ℝ) 2) :
    betaVariationalFunctional (alleeDiffusivity α) (alleeReaction a) β =
      alleeVariationalGamma α a β := by
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · simp
  · have hβ_Ioo : β ∈ Ioo (0 : ℝ) 2 := ⟨hβ_pos, hβ.2⟩
    have hb : 0 < (1 : ℝ) + 1 + β := by linarith [hβ_pos]
    have ha3 : 0 < (2 : ℝ) + 1 - β := by linarith [hβ.2]
    have ha4 : 0 < (3 : ℝ) + 1 - β := by linarith [hβ.2]
    have ha5 : 0 < (4 : ℝ) + 1 - β := by linarith [hβ.2]
    have hint3 := (integrableOn_rpow_one_sub_rpow_kernel ha3 hb).const_mul (α * a)
    have hint4 := (integrableOn_rpow_one_sub_rpow_kernel ha4 hb).const_mul (α - a)
    have hint5 := integrableOn_rpow_one_sub_rpow_kernel ha5 hb
    have hcongr :
        (∫ u in Ioo (0 : ℝ) 1,
          alleeDiffusivity α u * alleeReaction a u * u ^ (-β) * (1 - u) ^ β) =
        ∫ u in Ioo (0 : ℝ) 1,
          (((α - a) * (u ^ (3 : ℝ) * (1 - u) ^ (1 : ℝ) * u ^ (-β) * (1 - u) ^ β) +
              u ^ (4 : ℝ) * (1 - u) ^ (1 : ℝ) * u ^ (-β) * (1 - u) ^ β) -
            (α * a) * (u ^ (2 : ℝ) * (1 - u) ^ (1 : ℝ) * u ^ (-β) * (1 - u) ^ β)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      rw [alleeDiffusivity_apply, alleeReaction_apply, Real.rpow_one,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have hΓ5 : Real.Gamma 5 = 24 := by
      rw [show (5 : ℝ) = (4 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have hΓ6 : Real.Gamma 6 = 120 := by
      rw [show (6 : ℝ) = (5 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have hΓ7 : Real.Gamma 7 = 720 := by
      rw [show (7 : ℝ) = (6 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have hr3 := beta_two_add_div_beta_two_sub_two_add (c := 3) (by linarith [hβ.2]) hβ_Ioo
    have hr4 := beta_two_add_div_beta_two_sub_two_add (c := 4) (by linarith [hβ.2]) hβ_Ioo
    have hr5 := beta_two_add_div_beta_two_sub_two_add (c := 5) (by linarith [hβ.2]) hβ_Ioo
    rw [show (3 : ℝ) + 2 = 5 by norm_num, gamma_four_eq, hΓ5] at hr3
    rw [show (4 : ℝ) + 2 = 6 by norm_num, gamma_four_eq, hΓ6] at hr4
    rw [show (5 : ℝ) + 2 = 7 by norm_num, gamma_four_eq, hΓ7] at hr5
    have hint45 : IntegrableOn
        (fun u ↦ (α - a) * (u ^ (3 : ℝ) * (1 - u) ^ (1 : ℝ) * u ^ (-β) * (1 - u) ^ β) +
          u ^ (4 : ℝ) * (1 - u) ^ (1 : ℝ) * u ^ (-β) * (1 - u) ^ β) (Ioo (0 : ℝ) 1) :=
      Integrable.add hint4 hint5
    rw [betaVariationalFunctional_apply, hcongr,
      integral_sub hint45 hint3, integral_add hint4 hint5,
      integral_const_mul, integral_const_mul,
      integral_rpow_one_sub_rpow_kernel ha4 hb, integral_rpow_one_sub_rpow_kernel ha5 hb,
      integral_rpow_one_sub_rpow_kernel ha3 hb,
      show (3 : ℝ) + 1 - β = 4 - β by norm_num, show (4 : ℝ) + 1 - β = 5 - β by norm_num,
      show (2 : ℝ) + 1 - β = 3 - β by norm_num, show (1 : ℝ) + 1 + β = 2 + β by ring,
      alleeVariationalGamma_apply]
    have hΓ2_ne : Real.Gamma (2 - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hβ.2])).ne'
    calc β * ((α - a) * ProbabilityTheory.beta (4 - β) (2 + β) +
            ProbabilityTheory.beta (5 - β) (2 + β) -
            α * a * ProbabilityTheory.beta (3 - β) (2 + β)) /
          ProbabilityTheory.beta (2 - β) (2 + β)
        = β * ((α - a) * (ProbabilityTheory.beta (4 - β) (2 + β) /
              ProbabilityTheory.beta (2 - β) (2 + β)) +
            ProbabilityTheory.beta (5 - β) (2 + β) /
              ProbabilityTheory.beta (2 - β) (2 + β) -
            α * a * (ProbabilityTheory.beta (3 - β) (2 + β) /
              ProbabilityTheory.beta (2 - β) (2 + β))) := by ring
      _ = _ := by rw [hr3, hr4, hr5]; field_simp [hΓ2_ne]; ring

/-- Gamma-recursion reduction `alleeVariationalGamma α a β = alleeVariationalPoly α a β` for all
`α a : ℝ` and `β ∈ [0, 2)`. -/
theorem alleeVariationalGamma_eq_poly
    (α a : ℝ) {β : ℝ} (hβ : β ∈ Ico (0 : ℝ) 2) :
    alleeVariationalGamma α a β = alleeVariationalPoly α a β := by
  have h2_sub : 0 < 2 - β := sub_pos.mpr hβ.2
  have h3_sub : 0 < 3 - β := by linarith
  have h4_sub : 0 < 4 - β := by linarith
  have hΓ2_ne : Real.Gamma (2 - β) ≠ 0 := (Real.Gamma_pos_of_pos h2_sub).ne'
  have hΓ3 : Real.Gamma (3 - β) = (2 - β) * Real.Gamma (2 - β) := by
    rw [show (3 : ℝ) - β = (2 - β) + 1 by ring, Real.Gamma_add_one h2_sub.ne']
  have hΓ4 : Real.Gamma (4 - β) = (3 - β) * (2 - β) * Real.Gamma (2 - β) := by
    rw [show (4 : ℝ) - β = (3 - β) + 1 by ring, Real.Gamma_add_one h3_sub.ne', hΓ3, mul_assoc]
  have hΓ5 : Real.Gamma (5 - β) = (4 - β) * (3 - β) * (2 - β) * Real.Gamma (2 - β) := by
    rw [show (5 : ℝ) - β = (4 - β) + 1 by ring, Real.Gamma_add_one h4_sub.ne', hΓ4]; ring
  rw [alleeVariationalGamma_apply, alleeVariationalPoly_apply, hΓ3, hΓ4, hΓ5]
  field_simp [hΓ2_ne]; ring

/-- Exact polynomial closed form `betaVariationalFunctional (alleeDiffusivity α) (alleeReaction a) β
= alleeVariationalPoly α a β` across all `α a : ℝ` and `β ∈ [0, 2)`. -/
theorem betaVariationalFunctional_allee_eq_poly
    (α a : ℝ) {β : ℝ} (hβ : β ∈ Ico (0 : ℝ) 2) :
    betaVariationalFunctional (alleeDiffusivity α) (alleeReaction a) β =
      alleeVariationalPoly α a β :=
  (betaVariationalFunctional_allee_eq_gamma α a hβ).trans (alleeVariationalGamma_eq_poly α a hβ)

/-- Unconditional upper boundedness of `alleeVariationalPoly α a` on `[0, 2)` for all `α a : ℝ`,
guarding `sSup`. -/
theorem bddAbove_alleeVariationalPoly (α a : ℝ) :
    BddAbove (alleeVariationalPoly α a '' Ico (0 : ℝ) 2) := by
  have hcont : Continuous (alleeVariationalPoly α a) := by
    have hc : Continuous (fun β : ℝ ↦
        β * (2 - β) / 120 * ((3 - β) * (4 - β + 6 * (α - a)) - 30 * α * a)) := by fun_prop
    exact hc.congr fun _ ↦ rfl
  exact (isCompact_Icc.image hcont).bddAbove.mono (Set.image_mono Ico_subset_Icc_self)

private lemma abs_alleeDiffusivity_mul_alleeReaction_le
    (α a : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    |alleeDiffusivity α u * alleeReaction a u| ≤
      ((|α| + 1) * (1 + |a|)) * (u * (1 - u)) := by
  rw [alleeDiffusivity_apply, alleeReaction_apply]
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hrew : (α * u + u ^ 2) * (u * (1 - u) * (u - a)) =
      ((α * u + u ^ 2) * (u - a)) * (u * (1 - u)) := by ring
  have hd : |α * u + u ^ 2| ≤ |α| + 1 := by
    calc |α * u + u ^ 2| ≤ |α * u| + |u ^ 2| := abs_add_le _ _
      _ = |α| * u + u ^ 2 := by rw [abs_mul, abs_of_pos hu0, abs_of_pos (sq_pos_of_pos hu0)]
      _ ≤ |α| * 1 + 1 := by gcongr; exacts [hu.2.le, pow_le_one₀ hu0.le hu.2.le]
      _ = |α| + 1 := by ring
  have hr : |u - a| ≤ 1 + |a| := by
    calc |u - a| = |u + (-a)| := by ring_nf
      _ ≤ |u| + |-a| := abs_add_le _ _
      _ = u + |a| := by rw [abs_of_pos hu0, abs_neg]
      _ ≤ 1 + |a| := by linarith [hu.2]
  rw [hrew, abs_mul, abs_mul, abs_of_pos (mul_pos hu0 hu1)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hd hr (abs_nonneg _) (by positivity)) (by positivity)

/-- Wave-speed lower bound for the degenerate Allee reaction–diffusion model: for any `α a : ℝ` and
any phase-plane travelling wave `v` solving
`IsScalarPhasePlaneODE c (alleeDiffusivity α) (alleeReaction a) v` with linear endpoint flux bound
`|alleeDiffusivity α u * v u| ≤ M_p * (u * (1 - u))` on `(0, 1)`, one has
`sSup (alleeVariationalPoly α a '' [0, 2)) ≤ 1 / 2 * c ^ 2`. -/
theorem sSup_alleeVariationalPoly_le_half_sq_speed
    {α a c M_p : ℝ} {v : ℝ → ℝ}
    (hode : IsScalarPhasePlaneODE c (alleeDiffusivity α) (alleeReaction a) v)
    (hp_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |alleeDiffusivity α u * v u| ≤ M_p * (u * (1 - u))) :
    sSup (alleeVariationalPoly α a '' Ico (0 : ℝ) 2) ≤ 1 / 2 * c ^ 2 := by
  have himg : alleeVariationalPoly α a '' Ico (0 : ℝ) 2 =
      betaVariationalFunctional (alleeDiffusivity α) (alleeReaction a) '' Ico (0 : ℝ) 2 :=
    Set.image_congr fun _ hβ ↦ (betaVariationalFunctional_allee_eq_poly α a hβ).symm
  have hmeas : AEStronglyMeasurable
      (fun u ↦ alleeDiffusivity α u * alleeReaction a u)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Continuous.aestronglyMeasurable ?_
    exact (by fun_prop : Continuous (fun u : ℝ ↦ (α * u + u ^ 2) * (u * (1 - u) * (u - a)))).congr
      fun _ ↦ by simp
  rw [himg]
  exact sSup_betaVariationalFunctional_le_half_sq_speed_of_flux_bound hode hmeas
    (fun _ hu ↦ abs_alleeDiffusivity_mul_alleeReaction_le α a hu) hp_bound

/-- Parametric family of classical phase-plane travelling waves for the degenerate Allee model
across `α ∈ (0, 1]`: with Allee threshold `a = 2 * (1 - α) / 3 ≥ 0` and wave speed `c = α / √3 > 0`,
the linear slope `v(u) = (1 - u) / √3` solves `IsScalarPhasePlaneODE`, satisfies the linear flux
bound `|alleeDiffusivity α u * v u| ≤ ((α + 1) / √3) * (u * (1 - u))` on `(0, 1)`, and satisfies
`sSup (alleeVariationalPoly α a '' [0, 2)) ≤ 1 / 2 * c ^ 2`. -/
theorem allee_phasePlane_wave_of_mem_Ioc {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) :
    let a : ℝ := 2 * (1 - α) / 3
    let c : ℝ := α / Real.sqrt 3
    let v : ℝ → ℝ := fun u ↦ (1 - u) / Real.sqrt 3
    0 < α ∧ 0 ≤ a ∧
      IsScalarPhasePlaneODE c (alleeDiffusivity α) (alleeReaction a) v ∧
      (∀ u ∈ Ioo (0 : ℝ) 1,
        |alleeDiffusivity α u * v u| ≤ ((α + 1) / Real.sqrt 3) * (u * (1 - u))) ∧
      sSup (alleeVariationalPoly α a '' Ico (0 : ℝ) 2) ≤ 1 / 2 * c ^ 2 := by
  dsimp only
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hode : IsScalarPhasePlaneODE (α / Real.sqrt 3)
      (alleeDiffusivity α) (alleeReaction (2 * (1 - α) / 3))
      (fun u ↦ (1 - u) / Real.sqrt 3) := by
    rw [isScalarPhasePlaneODE_iff]
    intro u _
    have hd : HasDerivAt (fun r : ℝ ↦ alleeDiffusivity α r * ((1 - r) / Real.sqrt 3))
        ((α + 2 * (1 - α) * u - 3 * u ^ 2) / Real.sqrt 3) u := by
      have hp1 : HasDerivAt (fun r : ℝ ↦ α * r + r ^ 2) (α * 1 + 2 * u ^ (2 - 1)) u :=
        ((hasDerivAt_id u).const_mul α).add (hasDerivAt_pow 2 u)
      have hp2 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) u := (hasDerivAt_id u).const_sub 1
      refine (((hp1.mul hp2).div_const (Real.sqrt 3)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp [alleeDiffusivity_apply]; ring)).congr_deriv ?_
      ring
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv, alleeReaction_apply, div_mul_div_comm, div_mul_div_comm,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have hp_bound : ∀ u ∈ Ioo (0 : ℝ) 1,
      |alleeDiffusivity α u * ((1 - u) / Real.sqrt 3)| ≤
        ((α + 1) / Real.sqrt 3) * (u * (1 - u)) := by
    intro u hu
    rw [alleeDiffusivity_apply]
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    rw [abs_of_pos (mul_pos (by nlinarith [hα.1]) (div_pos hu1 hs3_pos))]
    calc (α * u + u ^ 2) * ((1 - u) / Real.sqrt 3)
        = ((α + u) / Real.sqrt 3) * (u * (1 - u)) := by ring
      _ ≤ ((α + 1) / Real.sqrt 3) * (u * (1 - u)) := by gcongr; exact hu.2.le
  exact ⟨hα.1, by linarith [hα.2], hode, hp_bound,
    sSup_alleeVariationalPoly_le_half_sq_speed hode hp_bound⟩

/-- Concrete intended-domain joint non-vacuity benchmark for the degenerate Allee model at
`α = 1 / 2 > 0` and `a = 1 / 3 ∈ [0, 1 / 2]` with classical phase-plane wave `v(u) = (1 - u) / √3`
at speed `c = 1 / (2√3)`:
1. `α > 0` and `a ∈ [0, 1 / 2]`;
2. `v` solves `IsScalarPhasePlaneODE c (alleeDiffusivity α) (alleeReaction a) v` and satisfies the
   linear endpoint flux bound;
3. the variational bound `sSup (alleeVariationalPoly (1 / 2) (1 / 3) '' [0, 2))` is strictly
   positive (`≥ 1 / 40`) and bounded above by `1 / 2 * c ^ 2 = 1 / 24`. -/
theorem allee_intended_domain_benchmark :
    let α : ℝ := 1 / 2
    let a : ℝ := 1 / 3
    let c : ℝ := 1 / (2 * Real.sqrt 3)
    let v : ℝ → ℝ := fun u ↦ (1 - u) / Real.sqrt 3
    0 < α ∧ a ∈ Icc (0 : ℝ) (1 / 2) ∧
      IsScalarPhasePlaneODE c (alleeDiffusivity α) (alleeReaction a) v ∧
      (∀ u ∈ Ioo (0 : ℝ) 1,
        |alleeDiffusivity α u * v u| ≤ ((α + 1) / Real.sqrt 3) * (u * (1 - u))) ∧
      0 < sSup (alleeVariationalPoly α a '' Ico (0 : ℝ) 2) ∧
      sSup (alleeVariationalPoly α a '' Ico (0 : ℝ) 2) ≤ 1 / 2 * c ^ 2 ∧
      1 / 2 * c ^ 2 = 1 / 24 := by
  dsimp only
  have hfam := allee_phasePlane_wave_of_mem_Ioc (α := 1 / 2) ⟨by norm_num, by norm_num⟩
  dsimp only at hfam
  rw [show (2 : ℝ) * (1 - 1 / 2) / 3 = 1 / 3 by norm_num,
    show (1 / 2 : ℝ) / Real.sqrt 3 = 1 / (2 * Real.sqrt 3) by ring] at hfam
  obtain ⟨hα, _, hode, hp_bound, hsSup_le⟩ := hfam
  have h1_val : alleeVariationalPoly (1 / 2) (1 / 3) 1 = 1 / 40 := by
    rw [alleeVariationalPoly_apply]; norm_num
  have hsSup_pos : 0 < sSup (alleeVariationalPoly (1 / 2) (1 / 3) '' Ico (0 : ℝ) 2) := by
    have hle := le_csSup (bddAbove_alleeVariationalPoly (1 / 2) (1 / 3))
      ⟨1, ⟨by norm_num, by norm_num⟩, h1_val⟩
    linarith
  have hc_sq : 1 / 2 * (1 / (2 * Real.sqrt 3)) ^ 2 = 1 / 24 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨hα, ⟨by norm_num, by norm_num⟩, hode, hp_bound, hsSup_pos, hsSup_le, hc_sq⟩

end AlleeModel

end Papers.arxiv_2603_17601
