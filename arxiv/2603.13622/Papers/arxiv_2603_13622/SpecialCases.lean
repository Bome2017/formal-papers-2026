module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew LeDuc, "The Continuous Rank
   Probability Score of a Generalized Beta-Prime Distribution and Some Special Cases",
   arXiv:2603.13622 (v1), https://arxiv.org/abs/2603.13622. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GeneralizedBetaPrime
public import PaperLib.Statistics.GoodnessOfFit.ContinuousCrps
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Probability.Distributions.LogLogistic.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Papers.arxiv_2603_13622.Basic
import Papers.arxiv_2603_13622.GeneralCrps
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Special Cases of the Generalized Beta-Prime CRPS (`arXiv:2603.13622v1`)

Section 3 closed-form Continuous Ranked Probability Score (CRPS) specializations of the
generalized Beta-Prime formula (`gbp_crps`) from Matthew LeDuc, *"The Continuous Rank Probability
Score of a Generalized Beta-Prime Distribution and Some Special Cases"* (`arXiv:2603.13622v1`):

1. **Singh--Maddala distribution (`α = 1`, `singhMaddalaMeasure β p q`)**: closed-form CRPS for
   `0 < p, 0 < q, 1 < β * p, 0 ≤ y` (`singhMaddala_crps`), nonpositive-observation shift
   (`singhMaddala_crps_of_nonpos`), and exact witness (`singhMaddala_crps_witness`).
2. **Dagum distribution (`β = 1`, `dagumMeasure α p q`)**: closed-form CRPS for
   `0 < α, 1 < p, 0 < q, 0 ≤ y` (`dagum_crps`), nonpositive-observation shift
   (`dagum_crps_of_nonpos`), and exact witness (`dagum_crps_witness`).
3. **Log-logistic distribution (`α = β = 1`, `TauCeti.Probability.logLogisticMeasure q p`)**:
   independent derivations from both the Singh--Maddala formula (`logLogistic_crps_of_singhMaddala`)
   and the Dagum formula (`logLogistic_crps_of_dagum`), canonical public theorem
   (`logLogistic_crps`), nonpositive-observation shift (`logLogistic_crps_of_nonpos`), and exact
   zero-observation witness `π / 4` (`logLogistic_crps_witness`).

## Main declarations

- `Papers.arxiv_2603_13622.singhMaddala_crps`,
  `Papers.arxiv_2603_13622.singhMaddala_crps_of_nonpos`,
  `Papers.arxiv_2603_13622.singhMaddala_crps_witness`.
- `Papers.arxiv_2603_13622.dagum_crps`, `Papers.arxiv_2603_13622.dagum_crps_of_nonpos`,
  `Papers.arxiv_2603_13622.dagum_crps_witness`.
- `Papers.arxiv_2603_13622.logLogistic_crps_of_singhMaddala`,
  `Papers.arxiv_2603_13622.logLogistic_crps_of_dagum`,
  `Papers.arxiv_2603_13622.logLogistic_crps`,
  `Papers.arxiv_2603_13622.logLogistic_crps_of_nonpos`,
  `Papers.arxiv_2603_13622.logLogistic_crps_witness`.

## Source correspondence

From `main.tex` (`arXiv:2603.13622v1`), Section 3 (lines
181--310):

- Section 3.1 (`corr:sm_crps`, `eq:crps_sm`, lines 191--239): `singhMaddala_crps`,
  `singhMaddala_crps_of_nonpos`.
- Section 3.2 (`corr:dagum_crps`, lines 246--286): `dagum_crps`, `dagum_crps_of_nonpos`.
- Section 3.3 (`eq:loglog_crps`, lines 292--310): `logLogistic_crps_of_singhMaddala`,
  `logLogistic_crps_of_dagum`, `logLogistic_crps`, `logLogistic_crps_of_nonpos`,
  `logLogistic_crps_witness`.

## Formalization notes

In `main.tex` (`arXiv:2603.13622v1`):
- `eq:crps_sm` (lines 195--196) prints a stray lower argument `1` inside `{}_2F_1(1, \beta, 1;
  1 + 1/p; \dots)`, whereas lines 206 and 212 of the proof and the mathematical formula use
  ${}_2F_1(1, \beta; 1 + p^{-1}; w)$.
- In the proof of `corr:sm_crps`, lines 207, 216, and 220 omit a factor of $\beta$ from the
  prefactor $2 q \beta^2 B(2 + p^{-1}, 2\beta - p^{-1})$ (since $B(1, \beta)^{-2} = \beta^2$), and
  line 233 omits a compensating $\beta^{-1}$ when cancelling $\Gamma(2\beta + 1) =
  2\beta\,\Gamma(2\beta)$, so the final statement of `corr:sm_crps` holds verbatim once the
  ${}_2F_1$ argument list is corrected.
- As in Section 2, the Section 3 closed forms apply to nonnegative observations `0 ≤ y` (with
  `y ≤ 0` governed by `singhMaddala_crps_of_nonpos`, `dagum_crps_of_nonpos`, and
  `logLogistic_crps_of_nonpos`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Statistics

namespace Papers.arxiv_2603_13622

section Helpers

private lemma singhMaddala_const_alg {β q u v g1 gβ g2β gβmp g2βmp : ℝ}
    (hβ : β ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hgβ : gβ ≠ 0) (hg2β : g2β ≠ 0)
    (hg2βmp : g2βmp ≠ 0) :
    2 * (q * g1 * gβmp / gβ) -
        (2 * q / (1 * (1 / β) ^ 2)) * (u * g1 * g2βmp / (v * (2 * β * g2β))) *
          ((v / (β * u)) * (2 * β * g2β * gβmp / (β * gβ * g2βmp) - 1)) =
      q * (g2βmp * g1 / g2β) := by
  field_simp
  ring

private lemma singhMaddala_crps_const_term {β p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hβp : 1 < β * p) :
    2 * (∫ x, x ∂singhMaddalaMeasure β p q) -
        (2 * q / (1 * beta 1 β ^ 2)) * beta (2 * 1 + p⁻¹) (2 * β - p⁻¹) *
          Hypergeometric.generalized ![1 + β, 1, 2 * 1 + p⁻¹] ![1 + 1, 2 * 1 + 2 * β] 1 =
      q * (Real.Gamma (2 * β - p⁻¹) * Real.Gamma (1 + p⁻¹) / Real.Gamma (2 * β)) := by
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβp) hp.le
  have hpβ : p⁻¹ < β := (inv_lt_iff_one_lt_mul₀ hp).mpr hβp
  have h3f2 := Hypergeometric.generalized_three_two_one_two_eq (a := β) (b := 1 + p⁻¹)
    (c := 2 * β + 1) hβ.ne' (by positivity) (fun n ↦ by positivity) (by linarith)
  have hmat :
      Hypergeometric.generalized ![1 + β, 1, 2 * 1 + p⁻¹] ![1 + 1, 2 * 1 + 2 * β] (1 : ℝ) =
        ((2 * β + 1) / (β * (1 + p⁻¹))) *
          (Real.Gamma (2 * β + 1) * Real.Gamma (β - p⁻¹) /
            (Real.Gamma (β + 1) * Real.Gamma (2 * β - p⁻¹)) - 1) := by
    rw [show (1 + β : ℝ) = β + 1 by ring, show (2 * 1 + p⁻¹ : ℝ) = 1 + p⁻¹ + 1 by ring,
      show (1 + 1 : ℝ) = 2 by norm_num, show (2 * 1 + 2 * β : ℝ) = 2 * β + 1 + 1 by ring, h3f2,
      show (2 * β + 1) - β - (1 + p⁻¹) = β - p⁻¹ by ring,
      show (2 * β + 1) - β = β + 1 by ring,
      show (2 * β + 1) - (1 + p⁻¹) = 2 * β - p⁻¹ by ring]
  have hbeta_num :
      beta (2 * 1 + p⁻¹) (2 * β - p⁻¹) =
        ((1 + p⁻¹) * Real.Gamma (1 + p⁻¹)) * Real.Gamma (2 * β - p⁻¹) /
          ((2 * β + 1) * Real.Gamma (2 * β + 1)) := by
    rw [ProbabilityTheory.beta,
      show (2 * 1 + p⁻¹) + (2 * β - p⁻¹) = (2 * β + 1) + 1 by ring,
      show (2 * 1 + p⁻¹ : ℝ) = (1 + p⁻¹) + 1 by ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
  have hGβ1 : Real.Gamma (β + 1) = β * Real.Gamma β := Real.Gamma_add_one hβ.ne'
  have hG2β1 : Real.Gamma (2 * β + 1) = (2 * β) * Real.Gamma (2 * β) :=
    Real.Gamma_add_one (by positivity)
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hG2β : Real.Gamma (2 * β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2βmp : Real.Gamma (2 * β - p⁻¹) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [integral_id_singhMaddalaMeasure_eq_Gamma hp hq hβp, ProbabilityTheory.beta_one_left hβ,
    hbeta_num, hmat, hGβ1, hG2β1]
  exact singhMaddala_const_alg hβ.ne' (by positivity) (by positivity) hGβ hG2β hG2βmp

private lemma sm_y_alg {β y r f : ℝ} (hβ : β ≠ 0) :
    -y + (2 / (1 / β)) * (y * ((1 - r) / β) + (y / β) * r * (1 - f)) =
      y * (1 - 2 * r * f) := by
  field_simp
  ring

private lemma dagum_const_alg {α q g1mp g2α g2αp g2mp g2α2 : ℝ}
    (hα : α ≠ 0) (hg2α : g2α ≠ 0) (hg2mp : g2mp ≠ 0) (hg2α2 : g2α2 ≠ 0) :
    (2 * q / (α * (1 / α) ^ 2)) * (g2αp * g2mp / g2α2) *
        (g2α2 * g1mp / ((2 * α * g2α) * g2mp)) =
      q * (g1mp * g2αp / g2α) := by
  field_simp

private lemma dagum_crps_const_term {α p : ℝ} (q : ℝ) (hα : 0 < α) (hp : 1 < p) :
    (2 * q / (α * beta α 1 ^ 2)) * beta (2 * α + p⁻¹) (2 * 1 - p⁻¹) *
        Hypergeometric.generalized ![α + 1, 1, 2 * α + p⁻¹] ![α + 1, 2 * α + 2 * 1] 1 =
      q * (Real.Gamma (1 - p⁻¹) * Real.Gamma (2 * α + p⁻¹) / Real.Gamma (2 * α)) := by
  have hpinv : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have h1mp : 0 < 1 - p⁻¹ := sub_pos.mpr hpinv
  have h2mp : 0 < 2 - p⁻¹ := by linarith
  have h3f2 :
      Hypergeometric.generalized ![α + 1, 1, 2 * α + p⁻¹] ![α + 1, 2 * α + 2 * 1] (1 : ℝ) =
        Real.Gamma (2 * α + 2) * Real.Gamma (1 - p⁻¹) /
          (Real.Gamma (2 * α + 1) * Real.Gamma (2 - p⁻¹)) := by
    rw [Hypergeometric.generalized_three_two_cancel_left_eq_ordinaryHypergeometric_of_pos
        1 (2 * α + p⁻¹) (2 * α + 2 * 1) 1 (by positivity),
      ordinaryHypergeometric_eq_tsum]
    have hterm : ∀ n : ℕ,
        (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval 1 *
          (ascPochhammer ℝ n).eval (2 * α + p⁻¹) *
          ((ascPochhammer ℝ n).eval (2 * α + 2 * 1))⁻¹) • (1 : ℝ) ^ n) =
          ordinaryHypergeometricCoefficient 1 (2 * α + p⁻¹) (2 * α + 2) n := fun n ↦ by
      simp only [ordinaryHypergeometricCoefficient, smul_eq_mul, one_pow, mul_one]
    simp_rw [hterm]
    rw [Real.tsum_ordinaryHypergeometricCoefficient (fun n ↦ by positivity) (by linarith),
      show (2 * α + 2) - 1 - (2 * α + p⁻¹) = 1 - p⁻¹ by ring,
      show (2 * α + 2) - 1 = 2 * α + 1 by ring,
      show (2 * α + 2) - (2 * α + p⁻¹) = 2 - p⁻¹ by ring]
  have hbeta_num :
      beta (2 * α + p⁻¹) (2 * 1 - p⁻¹) =
        Real.Gamma (2 * α + p⁻¹) * Real.Gamma (2 - p⁻¹) / Real.Gamma (2 * α + 2) := by
    rw [ProbabilityTheory.beta, show 2 * (1 : ℝ) - p⁻¹ = 2 - p⁻¹ by ring,
      show 2 * α + p⁻¹ + (2 - p⁻¹) = 2 * α + 2 by ring]
  have hG2α1 : Real.Gamma (2 * α + 1) = (2 * α) * Real.Gamma (2 * α) :=
    Real.Gamma_add_one (by positivity)
  have hG2α : Real.Gamma (2 * α) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2α2 : Real.Gamma (2 * α + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2mp : Real.Gamma (2 - p⁻¹) ≠ 0 := (Real.Gamma_pos_of_pos h2mp).ne'
  rw [ProbabilityTheory.beta_one_right hα, hbeta_num, h3f2, hG2α1]
  exact dagum_const_alg hα.ne' hG2α hG2mp hG2α2

private lemma ordinaryHypergeometric_one_two_two_half :
    ordinaryHypergeometric (1 : ℝ) 2 2 (1 / 2 : ℝ) = (2 : ℝ) := by
  rw [ordinaryHypergeometric_symm (1 : ℝ) 2 2 (1 / 2 : ℝ), ordinaryHypergeometric_eq_tsum]
  have hterm : ∀ n : ℕ,
      (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval 2 * (ascPochhammer ℝ n).eval 1 *
        ((ascPochhammer ℝ n).eval 2)⁻¹) • (1 / 2 : ℝ) ^ n) = (1 / 2 : ℝ) ^ n := fun n ↦ by
    have h2 : (ascPochhammer ℝ n).eval (2 : ℝ) ≠ 0 := (ascPochhammer_pos n 2 two_pos).ne'
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [smul_eq_mul, ascPochhammer_eval_one]
    field_simp [h2, hnf]
  simp_rw [hterm]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

end Helpers

/-! ### 1. Singh--Maddala Distribution (`α = 1`) -/

/-- Closed-form CRPS of a finite-mean Singh--Maddala distribution (`0 < p`, `0 < q`,
`1 < β * p`, and `0 ≤ y`):
$$\mathrm{CRPS}(\mathrm{SM}(\beta, p, q) \mid y) =
q \frac{\Gamma(2\beta - p^{-1})\,\Gamma(1 + p^{-1})}{\Gamma(2\beta)} +
y \left(1 - \frac{2 q^{\beta p}}{(q^p + y^p)^\beta}
{}_2F_1\!\left(1, \beta; 1 + p^{-1}; \frac{y^p}{y^p + q^p}\right)\right).$$
-/
theorem singhMaddala_crps {β p q y : ℝ} (hp : 0 < p) (hq : 0 < q) (hβp : 1 < β * p)
    (hy : 0 ≤ y) :
    crps (singhMaddalaMeasure β p q) y =
      q * (Real.Gamma (2 * β - p⁻¹) * Real.Gamma (1 + p⁻¹) / Real.Gamma (2 * β)) +
        y * (1 - 2 * q ^ (β * p) / (q ^ p + y ^ p) ^ β *
          ordinaryHypergeometric 1 β (1 + p⁻¹) (y ^ p / (y ^ p + q ^ p))) := by
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβp) hp.le
  have hcrps := gbp_crps one_pos hp hq hβp (by linarith) hy
  dsimp only at hcrps
  rw [gbpMeasure_one_eq_singhMaddala] at hcrps
  let w := y ^ p / (q ^ p + y ^ p)
  have hqp : 0 < q ^ p := Real.rpow_pos_of_pos hq p
  have hyp : 0 ≤ y ^ p := Real.rpow_nonneg hy p
  have hden : 0 < q ^ p + y ^ p := by linarith
  have hw0 : 0 ≤ w := div_nonneg hyp hden.le
  have hw1 : w ≤ 1 := (div_le_one hden).mpr (by linarith)
  have h1mw : 1 - w = q ^ p / (q ^ p + y ^ p) := by
    dsimp only [w]
    field_simp [hden.ne']
    ring
  have h1mw_pow : (1 - w) ^ β = q ^ (β * p) / (q ^ p + y ^ p) ^ β := by
    rw [h1mw, Real.div_rpow hqp.le hden.le, ← Real.rpow_mul hq.le, mul_comm p β]
  have hy_part :
      -y + (2 / beta 1 β) * (y * incompleteBeta w 1 β +
          (y / (1 + β - 1)) * w ^ ((1 : ℝ) - 1) * (1 - w) ^ β *
            (1 - ordinaryHypergeometric 1 (1 + β - 1) (1 + p⁻¹) w)) =
        y * (1 - 2 * q ^ (β * p) / (q ^ p + y ^ p) ^ β *
          ordinaryHypergeometric 1 β (1 + p⁻¹) (y ^ p / (y ^ p + q ^ p))) := by
    rw [incompleteBeta_one_left hβ ⟨hw0, hw1⟩, ProbabilityTheory.beta_one_left hβ,
      show (1 : ℝ) + β - 1 = β by ring, sub_self, Real.rpow_zero, mul_one, h1mw_pow]
    have hw_comm : w = y ^ p / (y ^ p + q ^ p) := by
      dsimp only [w]
      rw [add_comm (q ^ p) (y ^ p)]
    rw [← hw_comm, sm_y_alg hβ.ne']
    ring
  rw [hcrps]
  change (2 * (∫ x, x ∂singhMaddalaMeasure β p q) - y +
      (2 / beta 1 β) * (y * incompleteBeta w 1 β +
        (y / (1 + β - 1)) * w ^ ((1 : ℝ) - 1) * (1 - w) ^ β *
          (1 - ordinaryHypergeometric 1 (1 + β - 1) (1 + p⁻¹) w)) -
      (2 * q / (1 * beta 1 β ^ 2)) * beta (2 * 1 + p⁻¹) (2 * β - p⁻¹) *
        Hypergeometric.generalized ![1 + β, 1, 2 * 1 + p⁻¹] ![1 + 1, 2 * 1 + 2 * β] 1) = _
  linear_combination singhMaddala_crps_const_term hp hq hβp + hy_part

/-- Nonpositive-observation shift for the Singh--Maddala CRPS (`y ≤ 0`):
$\mathrm{CRPS}(\mathrm{SM}(\beta, p, q) \mid y) =
\mathrm{CRPS}(\mathrm{SM}(\beta, p, q) \mid 0) - y$. -/
theorem singhMaddala_crps_of_nonpos {β p q y : ℝ} (hp : 0 < p) (hq : 0 < q) (hβp : 1 < β * p)
    (hy : y ≤ 0) :
    crps (singhMaddalaMeasure β p q) y = crps (singhMaddalaMeasure β p q) 0 - y := by
  rw [← gbpMeasure_one_eq_singhMaddala]
  exact crps_gbp_of_nonpos one_pos hp hq hβp hy

/-- Exact rational witness for the Singh--Maddala CRPS at `(β, p, q, y) = (2, 1, 1, 1)`:
`crps (singhMaddalaMeasure 2 1 1) 1 = 1 / 3`. -/
theorem singhMaddala_crps_witness :
    crps (singhMaddalaMeasure 2 1 1) 1 = 1 / 3 := by
  rw [singhMaddala_crps one_pos one_pos (by norm_num) zero_le_one]
  have hG3 : Real.Gamma (2 * 2 - (1 : ℝ)⁻¹) = 2 := by
    rw [show (2 : ℝ) * 2 - 1⁻¹ = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hG2 : Real.Gamma (1 + (1 : ℝ)⁻¹) = 1 := by
    rw [show (1 : ℝ) + 1⁻¹ = 2 by norm_num, Real.Gamma_two]
  have hG4 : Real.Gamma (2 * (2 : ℝ)) = 6 := by
    rw [show (2 : ℝ) * 2 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [hG3, hG2, hG4, show (1 : ℝ) + 1⁻¹ = 2 by norm_num,
    show (1 : ℝ) ^ (1 : ℝ) / (1 ^ (1 : ℝ) + 1 ^ (1 : ℝ)) = 1 / 2 by norm_num,
    ordinaryHypergeometric_one_two_two_half]
  norm_num

/-! ### 2. Dagum Distribution (`β = 1`) -/

/-- Closed-form CRPS of a finite-mean Dagum distribution (`0 < α`, `1 < p`, `0 < q`, and
`0 ≤ y`):
$$\mathrm{CRPS}(\mathrm{Dagum}(\alpha, p, q) \mid y) =
2\mu - q \frac{\Gamma(1 - p^{-1})\,\Gamma(2\alpha + p^{-1})}{\Gamma(2\alpha)} - y +
2 y w^{\alpha - 1}\left(1 - \frac{q^p}{q^p + y^p}
{}_2F_1(1, \alpha; \alpha + p^{-1}; w)\right)$$
where $\mu = \mathbb{E}[X]$ and $w = y^p / (q^p + y^p)$. -/
theorem dagum_crps {α p q y : ℝ} (hα : 0 < α) (hp : 1 < p) (hq : 0 < q) (hy : 0 ≤ y) :
    let μ := dagumMeasure α p q
    let w := y ^ p / (q ^ p + y ^ p)
    crps μ y =
      2 * (∫ x, x ∂μ) -
        q * (Real.Gamma (1 - p⁻¹) * Real.Gamma (2 * α + p⁻¹) / Real.Gamma (2 * α)) -
        y +
        2 * y * w ^ (α - 1) *
          (1 - (q ^ p / (q ^ p + y ^ p)) * ordinaryHypergeometric 1 α (α + p⁻¹) w) := by
  intro μ w
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcrps := gbp_crps (β := 1) hα hp0 hq (by simpa using hp) (by linarith) hy
  dsimp only at hcrps
  rw [gbpMeasure_one_right_eq_dagum] at hcrps
  change crps μ y = _ at hcrps
  rw [hcrps, dagum_crps_const_term q hα hp]
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp [μ, w, hp0.ne']
  · have hqp : 0 < q ^ p := Real.rpow_pos_of_pos hq p
    have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy_pos p
    have hden : 0 < q ^ p + y ^ p := add_pos hqp hyp
    have hw0 : 0 < w := div_pos hyp hden
    have hw1 : w ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hwa : w ^ α = w * w ^ (α - 1) := by
      calc
        w ^ α = w ^ (1 : ℝ) * w ^ (α - 1) := by
          rw [← Real.rpow_add hw0]
          congr 1
          ring
        _ = w * w ^ (α - 1) := by rw [Real.rpow_one]
    have h1mw : 1 - w = q ^ p / (q ^ p + y ^ p) := by
      dsimp only [w]
      field_simp [hden.ne']
      ring
    have hw_sum : w + q ^ p / (q ^ p + y ^ p) = 1 := by
      dsimp only [w]
      field_simp [hden.ne']
      ring
    rw [incompleteBeta_one_right hα ⟨hw0.le, hw1⟩, ProbabilityTheory.beta_one_right hα,
      show α + (1 : ℝ) - 1 = α by ring, Real.rpow_one, hwa, h1mw]
    set f := ordinaryHypergeometric 1 α (α + p⁻¹) w
    set r := q ^ p / (q ^ p + y ^ p)
    have hsplit :
        -y + (2 / (1 / α)) * (y * (w * w ^ (α - 1) / α) +
            (y / α) * w ^ (α - 1) * r * (1 - f)) =
          -y + 2 * y * w ^ (α - 1) * (w + r - r * f) := by
      field_simp [hα.ne']
      ring
    have hfinal :
        -y + 2 * y * w ^ (α - 1) * (w + r - r * f) =
          -y + 2 * y * w ^ (α - 1) * (1 - r * f) := by
      rw [show w + r = 1 from hw_sum]
    change _ = 2 * (∫ x, x ∂dagumMeasure α p q) -
        q * (Real.Gamma (1 - p⁻¹) * Real.Gamma (2 * α + p⁻¹) / Real.Gamma (2 * α)) - y +
        2 * y * w ^ (α - 1) * (1 - r * f)
    linear_combination hsplit + hfinal

/-- Nonpositive-observation shift for the Dagum CRPS (`y ≤ 0`):
$\mathrm{CRPS}(\mathrm{Dagum}(\alpha, p, q) \mid y) =
\mathrm{CRPS}(\mathrm{Dagum}(\alpha, p, q) \mid 0) - y$. -/
theorem dagum_crps_of_nonpos {α p q y : ℝ} (hα : 0 < α) (hp : 1 < p) (hq : 0 < q)
    (hy : y ≤ 0) :
    crps (dagumMeasure α p q) y = crps (dagumMeasure α p q) 0 - y := by
  rw [← gbpMeasure_one_right_eq_dagum]
  exact crps_gbp_of_nonpos hα (zero_lt_one.trans hp) hq (by simpa using hp) hy

/-- Exact `π`-multiple witness for the Dagum CRPS at `(α, p, q, y) = (2, 2, 1, 0)`:
`crps (dagumMeasure 2 2 1) 0 = 13 * Real.pi / 32`. -/
theorem dagum_crps_witness :
    crps (dagumMeasure 2 2 1) 0 = 13 * Real.pi / 32 := by
  rw [dagum_crps two_pos (by norm_num : (1 : ℝ) < 2) one_pos le_rfl]
  rw [integral_id_dagumMeasure_eq_Gamma two_pos (by norm_num) one_pos]
  have hG52 : Real.Gamma (2 + (2 : ℝ)⁻¹) = 3 / 4 * Real.sqrt Real.pi := by
    have h1 : (2 : ℝ) + 2⁻¹ = (3 / 2 : ℝ) + 1 := by norm_num
    have h2 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hG92 : Real.Gamma (2 * (2 : ℝ) + 2⁻¹) = 105 / 16 * Real.sqrt Real.pi := by
    have h1 : 2 * (2 : ℝ) + 2⁻¹ = (7 / 2 : ℝ) + 1 := by norm_num
    have h2 : (7 / 2 : ℝ) = (5 / 2 : ℝ) + 1 := by norm_num
    have h3 : (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 := by norm_num
    have h4 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num),
      h3, Real.Gamma_add_one (by norm_num), h4, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hG12 : Real.Gamma (1 - (2 : ℝ)⁻¹) = Real.sqrt Real.pi := by
    rw [show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
  have hG4 : Real.Gamma (2 * (2 : ℝ)) = 6 := by
    rw [show 2 * (2 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [hG52, hG92, hG12, hG4, Real.Gamma_two]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  nlinarith

/-! ### 3. Log-Logistic Distribution (`α = β = 1`) -/

/-- Closed-form CRPS of a finite-mean log-logistic distribution (`1 < p`, `0 < q`, `0 ≤ y`),
derived from the Singh--Maddala CRPS at `β = 1` via Euler's Gamma reflection formula:
$$\mathrm{CRPS}(\mathrm{LogLogistic}(q, p) \mid y) =
\frac{p - 1}{p^2} \frac{q\pi}{\sin(\pi / p)} +
y \left(1 - \frac{2 q^p}{q^p + y^p}
{}_2F_1\!\left(1, 1; 1 + p^{-1}; \frac{y^p}{q^p + y^p}\right)\right).$$
-/
theorem logLogistic_crps_of_singhMaddala {p q y : ℝ} (hp : 1 < p) (hq : 0 < q) (hy : 0 ≤ y) :
    crps (TauCeti.Probability.logLogisticMeasure q p) y =
      ((p - 1) / p ^ 2) * (q * Real.pi / Real.sin (Real.pi / p)) +
        y * (1 - (2 * q ^ p / (q ^ p + y ^ p)) *
          ordinaryHypergeometric 1 1 (1 + p⁻¹) (y ^ p / (q ^ p + y ^ p))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1mp : 0 < 1 - p⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  have hΓ_refl : Real.Gamma p⁻¹ * Real.Gamma (1 - p⁻¹) = Real.pi / Real.sin (Real.pi / p) := by
    simpa only [div_eq_mul_inv] using Real.Gamma_mul_Gamma_one_sub p⁻¹
  have hΓ_2m : Real.Gamma (2 * 1 - p⁻¹) = (1 - p⁻¹) * Real.Gamma (1 - p⁻¹) := by
    rw [show (2 : ℝ) * 1 - p⁻¹ = (1 - p⁻¹) + 1 by ring, Real.Gamma_add_one h1mp.ne']
  have hΓ_1p : Real.Gamma (1 + p⁻¹) = p⁻¹ * Real.Gamma p⁻¹ := by
    rw [add_comm, Real.Gamma_add_one (inv_ne_zero hp0.ne')]
  have hcoef : (1 - p⁻¹) * p⁻¹ = (p - 1) / p ^ 2 := by
    field_simp [hp0.ne']
  rw [← gbpMeasure_one_one_eq_logLogistic, gbpMeasure_one_eq_singhMaddala,
    singhMaddala_crps hp0 hq (by simpa using hp) hy,
    hΓ_2m, hΓ_1p, show (2 : ℝ) * 1 = 2 by norm_num, Real.Gamma_two, div_one,
    show (1 - p⁻¹) * Real.Gamma (1 - p⁻¹) * (p⁻¹ * Real.Gamma p⁻¹) =
      (1 - p⁻¹) * p⁻¹ * (Real.Gamma p⁻¹ * Real.Gamma (1 - p⁻¹)) by ring,
    hΓ_refl, hcoef, one_mul, Real.rpow_one, add_comm (y ^ p) (q ^ p)]
  ring

/-- Closed-form CRPS of a finite-mean log-logistic distribution (`1 < p`, `0 < q`, `0 ≤ y`),
derived independently from the Dagum CRPS at `α = 1` via `integral_id_dagumMeasure_eq_Gamma`
and Euler's Gamma reflection formula. -/
theorem logLogistic_crps_of_dagum {p q y : ℝ} (hp : 1 < p) (hq : 0 < q) (hy : 0 ≤ y) :
    crps (TauCeti.Probability.logLogisticMeasure q p) y =
      ((p - 1) / p ^ 2) * (q * Real.pi / Real.sin (Real.pi / p)) +
        y * (1 - (2 * q ^ p / (q ^ p + y ^ p)) *
          ordinaryHypergeometric 1 1 (1 + p⁻¹) (y ^ p / (q ^ p + y ^ p))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hΓ_refl : Real.Gamma p⁻¹ * Real.Gamma (1 - p⁻¹) = Real.pi / Real.sin (Real.pi / p) := by
    simpa only [div_eq_mul_inv] using Real.Gamma_mul_Gamma_one_sub p⁻¹
  have hΓ_2p : Real.Gamma (2 * 1 + p⁻¹) = (1 + p⁻¹) * Real.Gamma (1 + p⁻¹) := by
    rw [show (2 : ℝ) * 1 + p⁻¹ = (1 + p⁻¹) + 1 by ring, Real.Gamma_add_one (by positivity)]
  have hΓ_1p : Real.Gamma (1 + p⁻¹) = p⁻¹ * Real.Gamma p⁻¹ := by
    rw [add_comm, Real.Gamma_add_one (inv_ne_zero hp0.ne')]
  have hcoef : (1 - p⁻¹) * p⁻¹ = (p - 1) / p ^ 2 := by
    field_simp [hp0.ne']
  rw [← gbpMeasure_one_one_eq_logLogistic, gbpMeasure_one_right_eq_dagum,
    dagum_crps one_pos hp hq hy]
  rw [integral_id_dagumMeasure_eq_Gamma one_pos hp hq, Real.Gamma_one, div_one, hΓ_2p,
    show (2 : ℝ) * 1 = 2 by norm_num, Real.Gamma_two, div_one,
    show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero]
  have hconst :
      2 * (q * Real.Gamma (1 + p⁻¹) * Real.Gamma (1 - p⁻¹)) -
          q * (Real.Gamma (1 - p⁻¹) * ((1 + p⁻¹) * Real.Gamma (1 + p⁻¹))) =
        ((p - 1) / p ^ 2) * (q * Real.pi / Real.sin (Real.pi / p)) := by
    calc
      2 * (q * Real.Gamma (1 + p⁻¹) * Real.Gamma (1 - p⁻¹)) -
          q * (Real.Gamma (1 - p⁻¹) * ((1 + p⁻¹) * Real.Gamma (1 + p⁻¹)))
          = q * ((1 - p⁻¹) * (Real.Gamma (1 + p⁻¹) * Real.Gamma (1 - p⁻¹))) := by ring
      _ = q * ((1 - p⁻¹) * p⁻¹ * (Real.Gamma p⁻¹ * Real.Gamma (1 - p⁻¹))) := by
          rw [hΓ_1p]; ring
      _ = ((p - 1) / p ^ 2) * (q * Real.pi / Real.sin (Real.pi / p)) := by
          rw [hΓ_refl, hcoef]; ring
  linear_combination hconst

/-- Closed-form CRPS of a finite-mean log-logistic distribution (`1 < p`, `0 < q`, `0 ≤ y`):
$$\mathrm{CRPS}(\mathrm{LogLogistic}(q, p) \mid y) =
\frac{p - 1}{p^2} \frac{q\pi}{\sin(\pi / p)} +
y \left(1 - \frac{2 q^p}{q^p + y^p}
{}_2F_1\!\left(1, 1; 1 + p^{-1}; \frac{y^p}{q^p + y^p}\right)\right).$$
-/
theorem logLogistic_crps {p q y : ℝ} (hp : 1 < p) (hq : 0 < q) (hy : 0 ≤ y) :
    crps (TauCeti.Probability.logLogisticMeasure q p) y =
      ((p - 1) / p ^ 2) * (q * Real.pi / Real.sin (Real.pi / p)) +
        y * (1 - (2 * q ^ p / (q ^ p + y ^ p)) *
          ordinaryHypergeometric 1 1 (1 + p⁻¹) (y ^ p / (q ^ p + y ^ p))) :=
  logLogistic_crps_of_singhMaddala hp hq hy

/-- Nonpositive-observation shift for the log-logistic CRPS (`y ≤ 0`):
$\mathrm{CRPS}(\mathrm{LogLogistic}(q, p) \mid y) =
\mathrm{CRPS}(\mathrm{LogLogistic}(q, p) \mid 0) - y$. -/
theorem logLogistic_crps_of_nonpos {p q y : ℝ} (hp : 1 < p) (hq : 0 < q) (hy : y ≤ 0) :
    crps (TauCeti.Probability.logLogisticMeasure q p) y =
      crps (TauCeti.Probability.logLogisticMeasure q p) 0 - y := by
  rw [← gbpMeasure_one_one_eq_logLogistic]
  exact crps_gbp_of_nonpos one_pos (zero_lt_one.trans hp) hq (by simpa using hp) hy

/-- Exact `π`-multiple witness for the log-logistic CRPS at `(q, p, y) = (1, 2, 0)`:
`crps (TauCeti.Probability.logLogisticMeasure 1 2) 0 = Real.pi / 4`. -/
theorem logLogistic_crps_witness :
    crps (TauCeti.Probability.logLogisticMeasure 1 2) 0 = Real.pi / 4 := by
  rw [logLogistic_crps (by norm_num : (1 : ℝ) < 2) one_pos le_rfl]
  norm_num [Real.sin_pi_div_two]
  ring

end Papers.arxiv_2603_13622

end
