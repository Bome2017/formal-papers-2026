module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, Suijie Wang, "Log-Concavity of
   Conic Intrinsic Volumes", arXiv:2607.17278 (v1), https://arxiv.org/abs/2607.17278. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.MixedVolume.GrassmannRadon
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Gamma Duplication Factor $\rho_l$, Strict Log-Convexity, and Circular-Cone Bounds

This module formalizes the analytic and numerical ingredients from Section 4 (and the factor
$\rho_l$ introduced in Section 1) of Houshan Fu and Suijie Wang, *Log-Concavity of Conic Intrinsic
Volumes* (`arXiv:2607.17278v1`):

1. **Unit-ball volume and duplication sequence**:
   - `omega j := ConvexBody.unitBallVol j` (`\omega_j = \pi^{j/2}/\Gamma(j/2 + 1)`), with endpoint
     values, positivity, and closed-ball volume identification.
   - `rho l := ((l : ℝ) + 1) / (l : ℝ) * (omega (l - 1) * omega (l + 1) / omega l ^ 2)`.
   - `factorialMulOmega j := (Nat.factorial j : ℝ) * omega j` ($b_j = j! \omega_j$), with
     Legendre's duplication formula giving
     `b_j = 2^j \pi^{(j-1)/2} \Gamma((j+1)/2)` and `rho j = b_{j-1} b_{j+1} / b_j^2`.
2. **Strict log-convexity of `Real.Gamma` and `1 < rho j`**:
   - `strict_logConvex_Gamma_half_step`: strict Cauchy–Schwarz inequality on Euler's Gamma integral
     yielding `\Gamma(x)^2 < \Gamma(x - 1/2) \Gamma(x + 1/2)` for `1/2 < x`.
   - `factorialMulOmega_sq_lt_mul` and `one_lt_rho`: `1 < rho j` for all `j \ge 1`.
3. **Binomial ratio helper and circular-cone counterexample inequalities**:
   - `choose_sq_div_choose_pred_mul_succ` and `choose_ratio_mul_omega_ratio`: algebraic reduction
     of the binomial-and-ball-volume factor in the main theorem to `rho k * rho (n - k)`.
   - `circFourThirdPiV0`, `circFourThirdPiV1`, `circFourThirdPiV2`: the circular cone
     `\mathrm{Circ}_4(\pi/3)` intrinsic volumes `v_0, v_1, v_2`, their nonnegativity, exact
     Poisson deficit formula, rational lower bound `110453 / 217073`, and strict violation of
     both Poisson ultra-log-concavity and binomial `\mathrm{ULC}(4)`.

## Main declarations

- `Papers.arxiv_2607_17278.omega`, `Papers.arxiv_2607_17278.omega_eq_pi_rpow_div_gamma`
- `Papers.arxiv_2607_17278.rho`, `Papers.arxiv_2607_17278.factorialMulOmega`,
  `Papers.arxiv_2607_17278.factorialMulOmega_eq`,
  `Papers.arxiv_2607_17278.rho_eq_factorialMulOmega_ratio`
- `Papers.arxiv_2607_17278.strict_logConvex_Gamma_half_step`,
  `Papers.arxiv_2607_17278.factorialMulOmega_sq_lt_mul`,
  `Papers.arxiv_2607_17278.one_lt_rho`, `Papers.arxiv_2607_17278.one_lt_rho_mul_rho`
- `Papers.arxiv_2607_17278.choose_sq_div_choose_pred_mul_succ`,
  `Papers.arxiv_2607_17278.choose_ratio_mul_omega_ratio`
- `Papers.arxiv_2607_17278.circFourThirdPiV0`, `Papers.arxiv_2607_17278.circFourThirdPiV1`,
  `Papers.arxiv_2607_17278.circFourThirdPiV2`,
  `Papers.arxiv_2607_17278.circFourThirdPi_nonneg`,
  `Papers.arxiv_2607_17278.circFourThirdPi_poisson_violation_formula`,
  `Papers.arxiv_2607_17278.circFourThirdPi_rational_bound`,
  `Papers.arxiv_2607_17278.circFourThirdPi_poisson_violation`,
  `Papers.arxiv_2607_17278.poisson_le_binomialULC`,
  `Papers.arxiv_2607_17278.circFourThirdPi_ulc4_violation`

## Source correspondence

Formalizes `Manuscript.tex` Section 4 and the factor `\rho_l > 1` in
Section 1, proved in Lean with standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set

namespace Papers.arxiv_2607_17278

/-! ### Unit-ball volume and duplication sequence -/

section UnitBallAndDuplication

/-- Volume `\omega_j` of the `j`-dimensional Euclidean unit ball, defined as
`ConvexBody.unitBallVol j`. -/
def omega (j : ℕ) : ℝ :=
  ConvexBody.unitBallVol j

/-- Definitional unfolding of `omega`. -/
theorem omega_def (j : ℕ) : omega j = ConvexBody.unitBallVol j := rfl

/-- Closed Gamma-function formula for the `j`-dimensional unit-ball volume:
`\omega_j = \pi^{j / 2} / \Gamma(j / 2 + 1)`. -/
theorem omega_eq_pi_rpow_div_gamma (j : ℕ) :
    omega j = Real.pi ^ ((j : ℝ) / 2) / Real.Gamma ((j : ℝ) / 2 + 1) := by
  rw [omega_def, ConvexBody.unitBallVol_def, TauCeti.volume_real_unitBall,
    finrank_euclideanSpace_fin]

/-- The `0`-dimensional unit-ball volume is `\omega_0 = 1`. -/
@[simp, grind =]
theorem omega_zero : omega 0 = 1 := by
  rw [omega_def, ConvexBody.unitBallVol_zero]

/-- The `1`-dimensional unit-ball volume is `\omega_1 = 2`. -/
@[simp, grind =]
theorem omega_one : omega 1 = 2 := by
  rw [omega_def, ConvexBody.unitBallVol_one]

/-- Every unit-ball volume `\omega_j` is strictly positive. -/
theorem omega_pos (j : ℕ) : 0 < omega j := by
  rw [omega_def]
  exact ConvexBody.unitBallVol_pos j

/-- Every unit-ball volume `\omega_j` is nonzero. -/
theorem omega_ne_zero (j : ℕ) : omega j ≠ 0 :=
  (omega_pos j).ne'

/-- The unit-ball volume `\omega_j` equals the real Lebesgue measure of the closed unit ball in
`EuclideanSpace ℝ (Fin j)`. -/
theorem omega_eq_volumeReal_closedBall (j : ℕ) :
    omega j =
      (volume : Measure (EuclideanSpace ℝ (Fin j))).real
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin j)) 1) := by
  rw [omega_def, ConvexBody.unitBallVol_eq_closedBall]

/-- The strengthening factor `\rho_l = \frac{l + 1}{l} \frac{\omega_{l - 1} \omega_{l + 1}}
{\omega_l^2}` for `l \ge 1` (evaluating to `0` at `l = 0`). -/
def rho (l : ℕ) : ℝ :=
  ((l : ℝ) + 1) / (l : ℝ) * (omega (l - 1) * omega (l + 1) / omega l ^ 2)

/-- Definitional unfolding of `rho`. -/
theorem rho_def (l : ℕ) :
    rho l = ((l : ℝ) + 1) / (l : ℝ) * (omega (l - 1) * omega (l + 1) / omega l ^ 2) := rfl

/-- Boundary convention for `rho` at `l = 0`. -/
@[simp]
theorem rho_zero : rho 0 = 0 := by
  rw [rho_def]
  simp

/-- Positivity of `rho l` for `1 \le l`. -/
theorem rho_pos {l : ℕ} (hl : 1 ≤ l) : 0 < rho l := by
  rw [rho_def]
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  exact mul_pos (div_pos (by linarith) hl_pos)
    (div_pos (mul_pos (omega_pos (l - 1)) (omega_pos (l + 1))) (sq_pos_of_pos (omega_pos l)))

/-- The auxiliary sequence `b_j = j! \omega_j`. -/
def factorialMulOmega (j : ℕ) : ℝ :=
  (Nat.factorial j : ℝ) * omega j

/-- Definitional unfolding of `factorialMulOmega`. -/
theorem factorialMulOmega_def (j : ℕ) :
    factorialMulOmega j = (Nat.factorial j : ℝ) * omega j := rfl

/-- Positivity of `factorialMulOmega j` for every `j : ℕ`. -/
theorem factorialMulOmega_pos (j : ℕ) : 0 < factorialMulOmega j := by
  rw [factorialMulOmega_def]
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)) (omega_pos j)

/-- Duplication identity for `b_j = j! \omega_j`:
`b_j = 2^j \pi^{(j - 1) / 2} \Gamma((j + 1) / 2)`. -/
theorem factorialMulOmega_eq (j : ℕ) :
    factorialMulOmega j =
      (2 : ℝ) ^ j * Real.pi ^ (((j : ℝ) - 1) / 2) * Real.Gamma (((j : ℝ) + 1) / 2) := by
  rw [factorialMulOmega_def, omega_eq_pi_rpow_div_gamma]
  have hdup := Real.Gamma_mul_Gamma_add_half (((j : ℝ) + 1) / 2)
  have h2s : 2 * (((j : ℝ) + 1) / 2) = (j : ℝ) + 1 := by ring
  have hs_half : ((j : ℝ) + 1) / 2 + 1 / 2 = (j : ℝ) / 2 + 1 := by ring
  have h1_2s : 1 - 2 * (((j : ℝ) + 1) / 2) = -(j : ℝ) := by ring
  rw [h1_2s, h2s, hs_half, Real.Gamma_nat_eq_factorial j,
    Real.rpow_neg zero_le_two, Real.rpow_natCast] at hdup
  have hG_half : Real.Gamma ((j : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have hfact : (Nat.factorial j : ℝ) =
      (2 : ℝ) ^ j * (Real.Gamma (((j : ℝ) + 1) / 2) * Real.Gamma ((j : ℝ) / 2 + 1)) /
        Real.sqrt Real.pi := by
    rw [hdup]
    field_simp [h2j, hsqrt_pi]
  have hpi_pow : Real.pi ^ ((j : ℝ) / 2) / Real.sqrt Real.pi =
      Real.pi ^ (((j : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub Real.pi_pos]
    congr 1
    ring
  calc
    (Nat.factorial j : ℝ) * (Real.pi ^ ((j : ℝ) / 2) / Real.Gamma ((j : ℝ) / 2 + 1))
      = ((2 : ℝ) ^ j * (Real.Gamma (((j : ℝ) + 1) / 2) * Real.Gamma ((j : ℝ) / 2 + 1)) /
          Real.sqrt Real.pi) * (Real.pi ^ ((j : ℝ) / 2) / Real.Gamma ((j : ℝ) / 2 + 1)) := by
          rw [hfact]
    _ = (2 : ℝ) ^ j * (Real.pi ^ ((j : ℝ) / 2) / Real.sqrt Real.pi) *
          Real.Gamma (((j : ℝ) + 1) / 2) := by
          field_simp [hG_half, hsqrt_pi]
    _ = (2 : ℝ) ^ j * Real.pi ^ (((j : ℝ) - 1) / 2) * Real.Gamma (((j : ℝ) + 1) / 2) := by
          rw [hpi_pow]

/-- Ratio representation of `rho j` in terms of `b_j = factorialMulOmega j`:
`\rho_j = b_{j - 1} b_{j + 1} / b_j^2` for `1 \le j`. -/
theorem rho_eq_factorialMulOmega_ratio {j : ℕ} (hj : 1 ≤ j) :
    rho j = factorialMulOmega (j - 1) * factorialMulOmega (j + 1) / factorialMulOmega j ^ 2 := by
  rcases j with _ | m
  · omega
  · rw [rho_def, factorialMulOmega_def, factorialMulOmega_def, factorialMulOmega_def]
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmf : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hω : omega (m + 1) ≠ 0 := omega_ne_zero (m + 1)
    field_simp [hm1, hmf, hω]

end UnitBallAndDuplication

/-! ### Strict log-convexity of Gamma at half-steps and `1 < rho j` -/

section StrictLogConvexity

/-- Strict half-step log-convexity of the real Gamma function:
`\Gamma(x)^2 < \Gamma(x - 1/2) \Gamma(x + 1/2)` for all `1/2 < x`. -/
theorem strict_logConvex_Gamma_half_step {x : ℝ} (hx : 1 / 2 < x) :
    Real.Gamma x ^ 2 < Real.Gamma (x - 1 / 2) * Real.Gamma (x + 1 / 2) := by
  have hx0 : 0 < x := by linarith
  have hxm : 0 < x - 1 / 2 := by linarith
  have hxp : 0 < x + 1 / 2 := by linarith
  set c : ℝ := Real.Gamma x
  set d : ℝ := Real.Gamma (x - 1 / 2)
  have hc : 0 < c := Real.Gamma_pos_of_pos hx0
  have hd : 0 < d := Real.Gamma_pos_of_pos hxm
  let f : ℝ → ℝ := fun t ↦ (c - d * Real.sqrt t) ^ 2 * Real.exp (-t) * t ^ (x - 3 / 2)
  let g : ℝ → ℝ := fun t ↦
    c ^ 2 * (Real.exp (-t) * t ^ ((x - 1 / 2) - 1)) -
      (2 * c * d) * (Real.exp (-t) * t ^ (x - 1)) +
      d ^ 2 * (Real.exp (-t) * t ^ ((x + 1 / 2) - 1))
  have hfg : Set.EqOn f g (Set.Ioi 0) := fun t (ht : 0 < t) ↦ by
    have h1 : t ^ (x - 3 / 2) = t ^ ((x - 1 / 2) - 1) := by congr 1; ring
    have hsqrt : Real.sqrt t * t ^ (x - 3 / 2) = t ^ (x - 1) := by
      calc
        Real.sqrt t * t ^ (x - 3 / 2)
          = t ^ (1 / 2 : ℝ) * t ^ (x - 3 / 2) := by rw [Real.sqrt_eq_rpow]
        _ = t ^ (1 / 2 + (x - 3 / 2)) := (Real.rpow_add ht _ _).symm
        _ = t ^ (x - 1) := by congr 1; ring
    have hsq : Real.sqrt t ^ 2 * t ^ (x - 3 / 2) = t ^ ((x + 1 / 2) - 1) := by
      calc
        Real.sqrt t ^ 2 * t ^ (x - 3 / 2)
          = t ^ (1 : ℝ) * t ^ (x - 3 / 2) := by rw [Real.sq_sqrt ht.le, Real.rpow_one]
        _ = t ^ (1 + (x - 3 / 2)) := (Real.rpow_add ht _ _).symm
        _ = t ^ ((x + 1 / 2) - 1) := by congr 1; ring
    dsimp only [f, g]
    calc
      (c - d * Real.sqrt t) ^ 2 * Real.exp (-t) * t ^ (x - 3 / 2)
        = c ^ 2 * (Real.exp (-t) * t ^ (x - 3 / 2)) -
            (2 * c * d) * (Real.exp (-t) * (Real.sqrt t * t ^ (x - 3 / 2))) +
            d ^ 2 * (Real.exp (-t) * (Real.sqrt t ^ 2 * t ^ (x - 3 / 2))) := by ring
      _ = c ^ 2 * (Real.exp (-t) * t ^ ((x - 1 / 2) - 1)) -
            (2 * c * d) * (Real.exp (-t) * t ^ (x - 1)) +
            d ^ 2 * (Real.exp (-t) * t ^ ((x + 1 / 2) - 1)) := by rw [hsqrt, hsq, h1]
  have hg1 : IntegrableOn (fun t ↦ Real.exp (-t) * t ^ ((x - 1 / 2) - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent hxm
  have hg2 : IntegrableOn (fun t ↦ Real.exp (-t) * t ^ (x - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent hx0
  have hg3 : IntegrableOn (fun t ↦ Real.exp (-t) * t ^ ((x + 1 / 2) - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent hxp
  have hg : IntegrableOn g (Set.Ioi 0) :=
    ((hg1.const_mul (c ^ 2)).sub (hg2.const_mul (2 * c * d))).add (hg3.const_mul (d ^ 2))
  have hf_int : IntegrableOn f (Set.Ioi 0) :=
    hg.congr_fun (fun t ht ↦ (hfg ht).symm) measurableSet_Ioi
  have hf_eval : ∫ t in Set.Ioi 0, f t = d * (d * Real.Gamma (x + 1 / 2) - c ^ 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfg]
    have h_add := integral_add
      ((hg1.const_mul (c ^ 2)).sub (hg2.const_mul (2 * c * d))) (hg3.const_mul (d ^ 2))
    have h_sub := integral_sub (hg1.const_mul (c ^ 2)) (hg2.const_mul (2 * c * d))
    dsimp only [Pi.sub_apply] at h_add
    change ∫ t in Set.Ioi 0,
      (c ^ 2 * (Real.exp (-t) * t ^ ((x - 1 / 2) - 1)) -
        (2 * c * d) * (Real.exp (-t) * t ^ (x - 1)) +
        d ^ 2 * (Real.exp (-t) * t ^ ((x + 1 / 2) - 1))) = _
    rw [h_add, h_sub, integral_const_mul, integral_const_mul, integral_const_mul,
      ← Real.Gamma_eq_integral hxm, ← Real.Gamma_eq_integral hx0, ← Real.Gamma_eq_integral hxp]
    dsimp only [c, d]
    ring
  have hf_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] f :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t (ht : 0 < t) ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (Real.rpow_pos_of_pos ht _).le)
  let t0 : ℝ := (c / d + 1) ^ 2
  have ht0_pos : 0 < t0 := sq_pos_of_pos (by positivity)
  have hsub : Set.Ioi t0 ⊆ Function.support f ∩ Set.Ioi 0 := fun t (ht : t0 < t) ↦ by
    have ht_pos : 0 < t := ht0_pos.trans ht
    have hsqrt_lt : c / d + 1 < Real.sqrt t := by
      have hsq_eq : Real.sqrt t0 = c / d + 1 := Real.sqrt_sq (by positivity)
      rw [← hsq_eq]
      exact Real.sqrt_lt_sqrt ht0_pos.le ht
    have hdiff_ne : c - d * Real.sqrt t ≠ 0 := by
      have hmul : d * (c / d + 1) < d * Real.sqrt t := mul_lt_mul_of_pos_left hsqrt_lt hd
      have hcd : d * (c / d + 1) = c + d := by field_simp [hd.ne']
      linarith
    have hft_ne : f t ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hdiff_ne) (Real.exp_pos _).ne')
        (Real.rpow_pos_of_pos ht_pos _).ne'
    exact ⟨hft_ne, ht_pos⟩
  have hvol : 0 < volume (Function.support f ∩ Set.Ioi 0) :=
    lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono hsub)
  have hf_pos : 0 < ∫ t in Set.Ioi 0, f t :=
    (setIntegral_pos_iff_support_of_nonneg_ae hf_nonneg hf_int).mpr hvol
  rw [hf_eval] at hf_pos
  have hdiff_pos : 0 < d * Real.Gamma (x + 1 / 2) - c ^ 2 := pos_of_mul_pos_right hf_pos hd.le
  dsimp only [c, d] at hdiff_pos
  linarith

/-- Strict log-convexity of the sequence `b_j = factorialMulOmega j`:
`b_j^2 < b_{j - 1} b_{j + 1}` for all `1 \le j`. -/
theorem factorialMulOmega_sq_lt_mul {j : ℕ} (hj : 1 ≤ j) :
    factorialMulOmega j ^ 2 < factorialMulOmega (j - 1) * factorialMulOmega (j + 1) := by
  have hx : 1 / 2 < ((j : ℝ) + 1) / 2 := by
    have hj_real : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
    linarith
  have hGamma := strict_logConvex_Gamma_half_step hx
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
  have hGm : Real.Gamma (((j : ℝ) + 1) / 2 - 1 / 2) =
      Real.Gamma ((((j - 1 : ℕ) : ℝ) + 1) / 2) := by
    congr 1
    rw [hcast]
    ring
  have hGp : Real.Gamma (((j : ℝ) + 1) / 2 + 1 / 2) =
      Real.Gamma ((((j + 1 : ℕ) : ℝ) + 1) / 2) := by
    congr 1
    push_cast
    ring
  rw [hGm, hGp] at hGamma
  rw [factorialMulOmega_eq (j - 1), factorialMulOmega_eq (j + 1), factorialMulOmega_eq j]
  have h2pow : (2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (j + 1) = ((2 : ℝ) ^ j) ^ 2 := by
    rw [← pow_add, show j - 1 + (j + 1) = 2 * j by omega, mul_comm 2 j, pow_mul]
  have hpipow : Real.pi ^ ((((j - 1 : ℕ) : ℝ) - 1) / 2) *
        Real.pi ^ ((((j + 1 : ℕ) : ℝ) - 1) / 2) =
      (Real.pi ^ (((j : ℝ) - 1) / 2)) ^ 2 := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    rw [hcast]
    push_cast
    ring
  have hpref : ((2 : ℝ) ^ j * Real.pi ^ (((j : ℝ) - 1) / 2)) ^ 2 > 0 := by positivity
  calc
    ((2 : ℝ) ^ j * Real.pi ^ (((j : ℝ) - 1) / 2) * Real.Gamma (((j : ℝ) + 1) / 2)) ^ 2
      = ((2 : ℝ) ^ j * Real.pi ^ (((j : ℝ) - 1) / 2)) ^ 2 *
          Real.Gamma (((j : ℝ) + 1) / 2) ^ 2 := by ring
    _ < ((2 : ℝ) ^ j * Real.pi ^ (((j : ℝ) - 1) / 2)) ^ 2 *
          (Real.Gamma ((((j - 1 : ℕ) : ℝ) + 1) / 2) *
            Real.Gamma ((((j + 1 : ℕ) : ℝ) + 1) / 2)) :=
        mul_lt_mul_of_pos_left hGamma hpref
    _ = ((2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (j + 1)) *
          (Real.pi ^ ((((j - 1 : ℕ) : ℝ) - 1) / 2) *
            Real.pi ^ ((((j + 1 : ℕ) : ℝ) - 1) / 2)) *
          (Real.Gamma ((((j - 1 : ℕ) : ℝ) + 1) / 2) *
            Real.Gamma ((((j + 1 : ℕ) : ℝ) + 1) / 2)) := by
        rw [h2pow, hpipow]
        ring
    _ = ((2 : ℝ) ^ (j - 1) * Real.pi ^ ((((j - 1 : ℕ) : ℝ) - 1) / 2) *
            Real.Gamma ((((j - 1 : ℕ) : ℝ) + 1) / 2)) *
          ((2 : ℝ) ^ (j + 1) * Real.pi ^ ((((j + 1 : ℕ) : ℝ) - 1) / 2) *
            Real.Gamma ((((j + 1 : ℕ) : ℝ) + 1) / 2)) := by ring

/-- Strict lower bound `1 < rho j` for every `1 \le j`. -/
theorem one_lt_rho {j : ℕ} (hj : 1 ≤ j) : 1 < rho j := by
  rw [rho_eq_factorialMulOmega_ratio hj,
    one_lt_div (sq_pos_of_pos (factorialMulOmega_pos j))]
  exact factorialMulOmega_sq_lt_mul hj

/-- Strict lower bound `1 < rho k * rho (n - k)` for `1 \le k` and `k + 1 \le n`. -/
theorem one_lt_rho_mul_rho {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    1 < rho k * rho (n - k) := by
  have hk := one_lt_rho hk1
  have hnk := one_lt_rho (by omega : 1 ≤ n - k)
  nlinarith

end StrictLogConvexity

/-! ### Binomial ratio helper and circular-cone counterexample bounds -/

section BinomialAndCircularCone

/-- Binomial coefficient ratio identity:
`\binom{n}{k}^2 / (\binom{n}{k - 1} \binom{n}{k + 1}) = (k + 1)(n - k + 1) / (k (n - k))`
for `1 \le k` and `k + 1 \le n`. -/
theorem choose_sq_div_choose_pred_mul_succ {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    (Nat.choose n k : ℝ) ^ 2 /
        ((Nat.choose n (k - 1) : ℝ) * (Nat.choose n (k + 1) : ℝ)) =
      ((k : ℝ) + 1) * (((n - k : ℕ) : ℝ) + 1) / ((k : ℝ) * ((n - k : ℕ) : ℝ)) := by
  have hchoose : ∀ m ≤ n, (Nat.choose n m : ℝ) =
      (Nat.factorial n : ℝ) /
        ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ)) := by
    intro m hm
    have hcast : (Nat.choose n m : ℝ) * (Nat.factorial m : ℝ) *
        (Nat.factorial (n - m) : ℝ) = (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
    have hd1 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd2 : (Nat.factorial (n - m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hd1, hd2]
    linarith [hcast]
  have hkm_eq := hchoose (k - 1) (by omega)
  have hk_eq := hchoose k (by omega)
  have hkp_eq := hchoose (k + 1) hkn
  have hfk : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
    have hnat : Nat.factorial k = k * Nat.factorial (k - 1) :=
      (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
    exact_mod_cast hnat
  have hfkp : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hfnkm : (Nat.factorial (n - (k - 1)) : ℝ) =
      (((n - k : ℕ) : ℝ) + 1) * (Nat.factorial (n - k) : ℝ) := by
    have hsub : n - (k - 1) = (n - k) + 1 := by omega
    rw [hsub, Nat.factorial_succ]
    push_cast
    ring
  have hfnk : (Nat.factorial (n - k) : ℝ) =
      ((n - k : ℕ) : ℝ) * (Nat.factorial (n - (k + 1)) : ℝ) := by
    have hsub : n - k - 1 = n - (k + 1) := by omega
    have hnat : Nat.factorial (n - k) = (n - k) * Nat.factorial (n - k - 1) :=
      (Nat.mul_factorial_pred (by omega : n - k ≠ 0)).symm
    rw [hsub] at hnat
    exact_mod_cast hnat
  have hn_f : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_f : (Nat.factorial (k - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnk_f : (Nat.factorial (n - (k + 1)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hnk1_ne : ((n - k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  rw [hkm_eq, hk_eq, hkp_eq, hfkp, hfk, hfnkm, hfnk]
  field_simp [hn_f, hk_f, hnk_f, hk_ne, hnk_ne, hk1_ne, hnk1_ne]

/-- Product identity combining the binomial ratio and unit-ball volume ratios into
`rho k * rho (n - k)`. -/
theorem choose_ratio_mul_omega_ratio {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    ((Nat.choose n k : ℝ) ^ 2 /
        ((Nat.choose n (k - 1) : ℝ) * (Nat.choose n (k + 1) : ℝ))) *
        (omega (k - 1) * omega (k + 1) / omega k ^ 2) *
        (omega (n - k - 1) * omega (n - k + 1) / omega (n - k) ^ 2) =
      rho k * rho (n - k) := by
  rw [choose_sq_div_choose_pred_mul_succ hk1 hkn, rho_def k, rho_def (n - k)]
  ring

/-- Zeroth conic intrinsic volume of the 4-dimensional circular cone
`\mathrm{Circ}_4(\pi / 3)`: `v_0 = 1 / 6 - \sqrt{3} / (4 \pi)`. -/
def circFourThirdPiV0 : ℝ :=
  1 / 6 - Real.sqrt 3 / (4 * Real.pi)

/-- Definitional unfolding of `circFourThirdPiV0`. -/
theorem circFourThirdPiV0_def :
    circFourThirdPiV0 = 1 / 6 - Real.sqrt 3 / (4 * Real.pi) := rfl

/-- First conic intrinsic volume of `\mathrm{Circ}_4(\pi / 3)`: `v_1 = 1 / 8`. -/
def circFourThirdPiV1 : ℝ :=
  1 / 8

/-- Definitional unfolding of `circFourThirdPiV1`. -/
theorem circFourThirdPiV1_def : circFourThirdPiV1 = 1 / 8 := rfl

/-- Second conic intrinsic volume of `\mathrm{Circ}_4(\pi / 3)`:
`v_2 = \sqrt{3} / (2 \pi)`. -/
def circFourThirdPiV2 : ℝ :=
  Real.sqrt 3 / (2 * Real.pi)

/-- Definitional unfolding of `circFourThirdPiV2`. -/
theorem circFourThirdPiV2_def :
    circFourThirdPiV2 = Real.sqrt 3 / (2 * Real.pi) := rfl

/-- Nonnegativity of `v_0`, `v_1`, and `v_2` for `\mathrm{Circ}_4(\pi / 3)`. -/
theorem circFourThirdPi_nonneg :
    0 ≤ circFourThirdPiV0 ∧ 0 ≤ circFourThirdPiV1 ∧ 0 ≤ circFourThirdPiV2 := by
  rw [circFourThirdPiV0_def, circFourThirdPiV1_def, circFourThirdPiV2_def]
  have hsqrt : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hv0 : 0 ≤ 1 / 6 - Real.sqrt 3 / (4 * Real.pi) := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact ⟨hv0, by positivity, by positivity⟩

/-- Exact algebraic formula for the Poisson ultra-log-concavity deficit
`2 v_0 v_2 - v_1^2` at `\mathrm{Circ}_4(\pi / 3)`. -/
theorem circFourThirdPi_poisson_violation_formula :
    2 * circFourThirdPiV0 * circFourThirdPiV2 - circFourThirdPiV1 ^ 2 =
      (32 * Real.sqrt 3 * Real.pi - 3 * Real.pi ^ 2 - 144) / (192 * Real.pi ^ 2) := by
  rw [circFourThirdPiV0_def, circFourThirdPiV1_def, circFourThirdPiV2_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hpi]
  ring_nf
  rw [hsq]
  ring

/-- Explicit rational lower bound for `\pi (32 \sqrt{3} - 3 \pi) - 144` using
`333 / 106 < \pi < 355 / 113` and `265 / 153 < \sqrt{3}`. -/
theorem circFourThirdPi_rational_bound :
    (110453 : ℝ) / 217073 < Real.pi * (32 * Real.sqrt 3 - 3 * Real.pi) - 144 := by
  have hpi_lo : (333 : ℝ) / 106 < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (355 : ℝ) / 113 := by linarith [Real.pi_lt_d20]
  have hsqrt_lo : (265 : ℝ) / 153 < Real.sqrt 3 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have h1 : 32 * ((265 : ℝ) / 153) * ((333 : ℝ) / 106) < 32 * Real.sqrt 3 * Real.pi := by
    gcongr
  have h2 : 3 * Real.pi ^ 2 < 3 * ((355 : ℝ) / 113) ^ 2 := by gcongr
  have hrat : (110453 : ℝ) / 217073 =
      32 * ((265 : ℝ) / 153) * ((333 : ℝ) / 106) - 3 * ((355 : ℝ) / 113) ^ 2 - 144 := by
    norm_num
  have hid : Real.pi * (32 * Real.sqrt 3 - 3 * Real.pi) - 144 =
      32 * Real.sqrt 3 * Real.pi - 3 * Real.pi ^ 2 - 144 := by ring
  rw [hid, hrat]
  linarith

/-- Strict violation of the Poisson ultra-log-concavity inequality at `k = 1` for
`\mathrm{Circ}_4(\pi / 3)`: `v_1^2 < 2 v_0 v_2`. -/
theorem circFourThirdPi_poisson_violation :
    circFourThirdPiV1 ^ 2 < 2 * circFourThirdPiV0 * circFourThirdPiV2 := by
  have hnum : 0 < 32 * Real.sqrt 3 * Real.pi - 3 * Real.pi ^ 2 - 144 := by
    have hr := circFourThirdPi_rational_bound
    have hpos : (0 : ℝ) < 110453 / 217073 := by norm_num
    linarith
  have hden : 0 < 192 * Real.pi ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)
  have hdiff : 0 < 2 * circFourThirdPiV0 * circFourThirdPiV2 - circFourThirdPiV1 ^ 2 := by
    rw [circFourThirdPi_poisson_violation_formula]
    exact div_pos hnum hden
  linarith

/-- Monotonicity comparing binomial `\mathrm{ULC}(n)` with Poisson ultra-log-concavity:
for `1 \le k`, `k + 1 \le n`, and `a_{k-1}, a_{k+1} \ge 0`, the binomial `\mathrm{ULC}(n)`
threshold dominates the Poisson threshold. -/
theorem poisson_le_binomialULC {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    {aPrev aNext : ℝ} (hPrev : 0 ≤ aPrev) (hNext : 0 ≤ aNext) :
    (1 + 1 / (k : ℝ)) * aPrev * aNext ≤
      (1 + 1 / (k : ℝ)) * (1 + 1 / ((n - k : ℕ) : ℝ)) * aPrev * aNext := by
  have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have h1 : (1 : ℝ) ≤ 1 + 1 / ((n - k : ℕ) : ℝ) := by
    linarith [div_nonneg zero_le_one hnk.le]
  have hmul : (1 + 1 / (k : ℝ)) * (aPrev * aNext) ≤
      (1 + 1 / (k : ℝ)) * (1 + 1 / ((n - k : ℕ) : ℝ)) * (aPrev * aNext) := by
    calc
      (1 + 1 / (k : ℝ)) * (aPrev * aNext)
        = (1 + 1 / (k : ℝ)) * 1 * (aPrev * aNext) := by ring
      _ ≤ (1 + 1 / (k : ℝ)) * (1 + 1 / ((n - k : ℕ) : ℝ)) * (aPrev * aNext) := by
          gcongr
  linarith

/-- Strict violation of the binomial `\mathrm{ULC}(4)` inequality at `k = 1` for
`\mathrm{Circ}_4(\pi / 3)`. -/
theorem circFourThirdPi_ulc4_violation :
    circFourThirdPiV1 ^ 2 <
      (1 + 1 / (1 : ℝ)) * (1 + 1 / (3 : ℝ)) * circFourThirdPiV0 * circFourThirdPiV2 := by
  have hnonneg := circFourThirdPi_nonneg
  have hle := poisson_le_binomialULC (n := 4) (k := 1) (by omega) (by omega)
    hnonneg.1 hnonneg.2.2
  have hnorm : ((4 - 1 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
  rw [hnorm] at hle
  have hnorm2 : (1 + 1 / ((1 : ℕ) : ℝ)) * circFourThirdPiV0 * circFourThirdPiV2 =
      2 * circFourThirdPiV0 * circFourThirdPiV2 := by norm_num
  have hnorm3 : (1 + 1 / ((1 : ℕ) : ℝ)) * (1 + 1 / (3 : ℝ)) *
      circFourThirdPiV0 * circFourThirdPiV2 =
      (1 + 1 / (1 : ℝ)) * (1 + 1 / (3 : ℝ)) * circFourThirdPiV0 * circFourThirdPiV2 := by
    norm_num
  rw [hnorm2, hnorm3] at hle
  exact lt_of_lt_of_le circFourThirdPi_poisson_violation hle

end BinomialAndCircularCone

end Papers.arxiv_2607_17278
