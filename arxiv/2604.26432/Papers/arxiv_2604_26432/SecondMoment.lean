module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "Exact formula for the
   2-marginal second moment function of the multidimensional symmetric Markov random flight",
   arXiv:2604.26432 (v1), https://arxiv.org/abs/2604.26432. Original paper copyright (c) 2026
   Alexander D. Kolesnik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2604_26432.AppendixSeries
public import Papers.arxiv_2604_26432.PolynomialCoeffs
public import Papers.arxiv_2604_26432.CharacteristicMoments
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact `1`-Marginal and `2`-Marginal Second Moment Functions for Random Flights

Main results of Alexander D. Kolesnik, *Exact formula for the 2-marginal second moment function of
the multidimensional symmetric Markov random flight* (`arXiv:2604.26432v1`):

- **1-marginal second moment**:
  - `Papers.arxiv_2604_26432.oneMarginalSecondMoment`
  - `Papers.arxiv_2604_26432.oneMarginalSecondMoment_eq`
  - `Papers.arxiv_2604_26432.oneMarginalSecondMoment_three`
- **Main Theorem 1 — 2-marginal second moment**:
  - `Papers.arxiv_2604_26432.twoMarginalSecondMoment`
  - `Papers.arxiv_2604_26432.twoMarginalSecondMoment_eq`
  - `Papers.arxiv_2604_26432.twoMarginalSecondMoment_first_two`
- **Remark 1 — Kac diffusion scaling limit & Brownian coordinate variance product**:
  - `Papers.arxiv_2604_26432.tendsto_twoMarginalSecondMoment_kac`
  - `Papers.arxiv_2604_26432.twoMarginalSecondMoment_kac_eq_mul_variance_gaussianReal`
- **Remark 2 — Three-dimensional specialization & monotonicity**:
  - `Papers.arxiv_2604_26432.twoMarginalSecondMoment_three`
  - `Papers.arxiv_2604_26432.twoMarginalSecondMoment_nonneg`
  - `Papers.arxiv_2604_26432.strictMonoOn_twoMarginalSecondMoment`

## Source correspondence

Coverage in `MarginalMomentFunction.tex`:
- Section 1 (`\label{eq2900}`, lines 131–142):
  `Papers.arxiv_2604_26432.oneMarginalSecondMoment`,
  `Papers.arxiv_2604_26432.oneMarginalSecondMoment_eq`,
  `Papers.arxiv_2604_26432.oneMarginalSecondMoment_three`.
- Section 5 Theorem 1 (`\label{SecondMomentFunct}`, lines 566–652):
  `Papers.arxiv_2604_26432.twoMarginalSecondMoment`,
  `Papers.arxiv_2604_26432.twoMarginalSecondMoment_eq`,
  `Papers.arxiv_2604_26432.twoMarginalSecondMoment_first_two`.
- Section 5 Remark 1 (lines 656–675):
  `Papers.arxiv_2604_26432.tendsto_twoMarginalSecondMoment_kac`,
  `Papers.arxiv_2604_26432.twoMarginalSecondMoment_kac_eq_mul_variance_gaussianReal`.
- Section 5 Remark 2 (`\label{SecondMomentFunct3}`, lines 678–701):
  `Papers.arxiv_2604_26432.twoMarginalSecondMoment_three`,
  `Papers.arxiv_2604_26432.twoMarginalSecondMoment_nonneg`,
  `Papers.arxiv_2604_26432.strictMonoOn_twoMarginalSecondMoment`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2604_26432

/-! ### `1`-marginal second moment function -/

/-- The `1`-marginal second moment function `\mu_{(0,\dots,2,\dots,0)}(t) = \mathbb{E}[X_j^2(t)]`
of the `m`-dimensional symmetric Markov random flight. -/
def oneMarginalSecondMoment (m : ℕ) (c lam t : ℝ) (j : Fin m) : ℝ :=
  mixedMoment m c lam t (Function.update 0 j 2)

/-- **Equation :** for every dimension `m ≥ 1`, speed `c : ℝ`, switching rate
`lam > 0`, time `t ≥ 0`, and coordinate `j : Fin m`, the `1`-marginal second moment equals
`(2 / m) * (c^2 / lam^2) * (exp(-(lam * t)) + lam * t - 1)`. -/
theorem oneMarginalSecondMoment_eq {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) (j : Fin m) :
    oneMarginalSecondMoment m c lam t j =
      (2 / (m : ℝ)) * (c ^ 2 / lam ^ 2) * (Real.exp (-(lam * t)) + lam * t - 1) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  rw [oneMarginalSecondMoment, mixedMoment_single_two_eq_tsum hm c (le_of_lt hlam) ht j]
  have hterm :
      (fun n : ℕ ↦
        t ^ (n + 2) / ((n + 2).factorial : ℝ) *
          (-2 * (flightGammaPoly m c lam (n + 3)).coeff 1)) =
      fun n : ℕ ↦
        (2 * c ^ 2 / ((m : ℝ) * lam ^ 2)) *
          ((lam * t) ^ (n + 2) / ((n + 2).factorial : ℝ) *
            (((n + 2 : ℕ) : ℝ) - 1)) := by
    ext n
    rw [coeff_flightGammaPoly_one hm c lam (by omega : 3 ≤ n + 3)]
    have hsub : n + 3 - 3 = n := by omega
    rw [hsub]
    push_cast
    rw [mul_pow]
    field_simp [hm0, hlam0]
    ring
  rw [hterm, tsum_mul_left, tsum_pow_add_two_div_factorial_mul_sub_one (lam * t)]
  have hexp : Real.exp (-(lam * t)) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    Real.exp (-(lam * t)) *
        ((2 * c ^ 2 / ((m : ℝ) * lam ^ 2)) * ((lam * t - 1) * Real.exp (lam * t) + 1)) =
      (2 / (m : ℝ)) * (c ^ 2 / lam ^ 2) *
        ((lam * t - 1) * (Real.exp (-(lam * t)) * Real.exp (lam * t)) +
          Real.exp (-(lam * t))) := by
        field_simp [hm0, hlam0]
    _ = (2 / (m : ℝ)) * (c ^ 2 / lam ^ 2) * (Real.exp (-(lam * t)) + lam * t - 1) := by
        rw [hexp]
        ring

/-- **Equation :** in three dimensions (`m = 3`), the `1`-marginal second moment
equals `(2 / 3) * (c^2 / lam^2) * (exp(-(lam * t)) + lam * t - 1)`. -/
theorem oneMarginalSecondMoment_three (c : ℝ) {lam : ℝ} (hlam : 0 < lam) {t : ℝ}
    (ht : 0 ≤ t) (j : Fin 3) :
    oneMarginalSecondMoment 3 c lam t j =
      (2 / 3) * (c ^ 2 / lam ^ 2) * (Real.exp (-(lam * t)) + lam * t - 1) := by
  rw [oneMarginalSecondMoment_eq (by omega) c hlam ht j]
  norm_num

/-! ### Main Theorem 1: exact `2`-marginal second moment function -/

/-- The `2`-marginal second moment function
`\mu_{(0,\dots,2,\dots,2,\dots,0)}(t) = \mathbb{E}[X_{j_1}^2(t) X_{j_2}^2(t)]` (`j₁ ≠ j₂`)
of the `m`-dimensional symmetric Markov random flight. -/
def twoMarginalSecondMoment (m : ℕ) (c lam t : ℝ) (j₁ j₂ : Fin m) : ℝ :=
  mixedMoment m c lam t (Function.update (Function.update 0 j₁ 2) j₂ 2)

/-- **Theorem 1:** for every dimension `m ≥ 1` (in particular all
`m ≥ 3`), speed `c : ℝ`, switching intensity `lam > 0`, time `t ≥ 0`, and distinct coordinates
`j₁ ≠ j₂`, the `2`-marginal second moment function is given by
`(8 * c^4 / (m^2 * (m + 2) * lam^4)) * (m * (exp(-(lam * t)) * (lam^2 * t^2 + 3 * lam * t + 3) +
lam^2 * t^2 / 2 - 3) + (lam^2 * t^2 + 12) * (1 - exp(-(lam * t))) -
6 * lam * t * (1 + exp(-(lam * t))))`. -/
theorem twoMarginalSecondMoment_eq {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) :
    twoMarginalSecondMoment m c lam t j₁ j₂ =
      (8 * c ^ 4 / ((m : ℝ) ^ 2 * ((m : ℝ) + 2) * lam ^ 4)) *
        ((m : ℝ) * (Real.exp (-(lam * t)) * (lam ^ 2 * t ^ 2 + 3 * lam * t + 3) +
          lam ^ 2 * t ^ 2 / 2 - 3) +
          (lam ^ 2 * t ^ 2 + 12) * (1 - Real.exp (-(lam * t))) -
          6 * lam * t * (1 + Real.exp (-(lam * t)))) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  rw [twoMarginalSecondMoment, mixedMoment_pair_two_eq_tsum hm c (le_of_lt hlam) ht hj]
  let C : ℝ := 8 * c ^ 4 / ((m : ℝ) ^ 2 * ((m : ℝ) + 2) * lam ^ 4)
  let f₁ (n : ℕ) : ℝ :=
    (lam * t) ^ (n + 4) / ((n + 4).factorial : ℝ) *
      (((n + 4 : ℕ) : ℝ) - 3) * (((n + 4 : ℕ) : ℝ) + 2)
  let f₂ (n : ℕ) : ℝ :=
    (lam * t) ^ (n + 4) / ((n + 4).factorial : ℝ) *
      (((n + 4 : ℕ) : ℝ) - 3) * (((n + 4 : ℕ) : ℝ) - 4)
  have hterm :
      (fun n : ℕ ↦
        t ^ (n + 4) / ((n + 4).factorial : ℝ) *
          (8 * (flightGammaPoly m c lam (n + 5)).coeff 2)) =
      fun n : ℕ ↦ C * (((m : ℝ) / 2) * f₁ n + f₂ n) := by
    ext n
    rw [coeff_flightGammaPoly_two hm c lam (by omega : 5 ≤ n + 5)]
    have hsub : n + 5 - 5 = n := by omega
    rw [hsub]
    dsimp only [C, f₁, f₂]
    push_cast
    rw [mul_pow]
    field_simp [hm0, hm2, hlam0]
    ring
  have hs1 : Summable fun n : ℕ ↦ ((m : ℝ) / 2) * f₁ n :=
    (summable_pow_add_four_div_factorial_mul_sub_three_mul_add_two (lam * t)).mul_left _
  have hs2 : Summable f₂ :=
    summable_pow_add_four_div_factorial_mul_sub_three_mul_sub_four (lam * t)
  rw [hterm, tsum_mul_left, hs1.tsum_add hs2, tsum_mul_left]
  have hsum1 : ∑' n : ℕ, f₁ n =
      ((lam * t) ^ 2 - 6) * Real.exp (lam * t) + 2 * (lam * t) ^ 2 + 6 * (lam * t) + 6 :=
    tsum_pow_add_four_div_factorial_mul_sub_three_mul_add_two (lam * t)
  have hsum2 : ∑' n : ℕ, f₂ n =
      ((lam * t) ^ 2 + 12) * (Real.exp (lam * t) - 1) - 6 * (lam * t) * (Real.exp (lam * t) + 1) :=
    tsum_pow_add_four_div_factorial_mul_sub_three_mul_sub_four (lam * t)
  rw [hsum1, hsum2]
  have hexp : Real.exp (-(lam * t)) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  dsimp only [C]
  calc
    Real.exp (-(lam * t)) *
        ((8 * c ^ 4 / ((m : ℝ) ^ 2 * ((m : ℝ) + 2) * lam ^ 4)) *
          ((m : ℝ) / 2 *
              (((lam * t) ^ 2 - 6) * Real.exp (lam * t) +
                2 * (lam * t) ^ 2 + 6 * (lam * t) + 6) +
            (((lam * t) ^ 2 + 12) * (Real.exp (lam * t) - 1) -
              6 * (lam * t) * (Real.exp (lam * t) + 1)))) =
      (8 * c ^ 4 / ((m : ℝ) ^ 2 * ((m : ℝ) + 2) * lam ^ 4)) *
        (((m : ℝ) * (lam ^ 2 * t ^ 2 / 2 - 3) + (lam ^ 2 * t ^ 2 + 12) - 6 * lam * t) *
            (Real.exp (-(lam * t)) * Real.exp (lam * t)) +
          Real.exp (-(lam * t)) *
            ((m : ℝ) * (lam ^ 2 * t ^ 2 + 3 * lam * t + 3) -
              (lam ^ 2 * t ^ 2 + 12) - 6 * lam * t)) := by
        ring
    _ = (8 * c ^ 4 / ((m : ℝ) ^ 2 * ((m : ℝ) + 2) * lam ^ 4)) *
          ((m : ℝ) * (Real.exp (-(lam * t)) * (lam ^ 2 * t ^ 2 + 3 * lam * t + 3) +
            lam ^ 2 * t ^ 2 / 2 - 3) +
            (lam ^ 2 * t ^ 2 + 12) * (1 - Real.exp (-(lam * t))) -
            6 * lam * t * (1 + Real.exp (-(lam * t)))) := by
        rw [hexp]
        ring

/-- **Theorem 1 for `(2, 2, 0, ..., 0)` (`m ≥ 3`):**
specialization of `twoMarginalSecondMoment_eq` to the first two coordinates `0` and `1`. -/
theorem twoMarginalSecondMoment_first_two {m : ℕ} (hm : 3 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) :
    twoMarginalSecondMoment m c lam t ⟨0, by omega⟩ ⟨1, by omega⟩ =
      (8 * c ^ 4 / ((m : ℝ) ^ 2 * ((m : ℝ) + 2) * lam ^ 4)) *
        ((m : ℝ) * (Real.exp (-(lam * t)) * (lam ^ 2 * t ^ 2 + 3 * lam * t + 3) +
          lam ^ 2 * t ^ 2 / 2 - 3) +
          (lam ^ 2 * t ^ 2 + 12) * (1 - Real.exp (-(lam * t))) -
          6 * lam * t * (1 + Real.exp (-(lam * t)))) :=
  twoMarginalSecondMoment_eq (by omega) c hlam ht (by simp)

/-! ### Remark 1: Kac diffusion scaling limit and Brownian coordinate variance product -/

/-- **Remark 1 (Kac scaling limit):** as `lam → ∞` and `c^2 / lam → rho` (`t ≥ 0`), the
`2`-marginal second moment function converges to `(2 * rho * t / m)^2`. -/
theorem tendsto_twoMarginalSecondMoment_kac {ι : Type*} {l : Filter ι}
    {c lam : ι → ℝ} {rho t : ℝ} (ht : 0 ≤ t)
    (hlam_inf : Tendsto lam l atTop)
    (hrho : Tendsto (fun i ↦ c i ^ 2 / lam i) l (𝓝 rho))
    {m : ℕ} (hm : 1 ≤ m) {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) :
    Tendsto (fun i ↦ twoMarginalSecondMoment m (c i) (lam i) t j₁ j₂) l
      (𝓝 ((2 * rho * t / (m : ℝ)) ^ 2)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hev0 : ∀ᶠ i in l, twoMarginalSecondMoment m (c i) (lam i) 0 j₁ j₂ = 0 := by
      filter_upwards [hlam_inf.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
      rw [twoMarginalSecondMoment_eq hm (c i) hi (le_refl 0) hj]
      simp
    have hlim0 : (2 * rho * 0 / (m : ℝ)) ^ 2 = 0 := by simp
    rw [hlim0]
    exact tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)
  · have hinv1 : Tendsto (fun i ↦ (lam i)⁻¹) l (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlam_inf
    have hinv2 : Tendsto (fun i ↦ ((lam i)⁻¹) ^ 2) l (𝓝 0) := by
      simpa using hinv1.pow 2
    have hexp : Tendsto (fun i ↦ Real.exp (-(lam i * t))) l (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hlam_inf.atTop_mul_const ht_pos))
    have ht1 : Tendsto (fun i ↦ t ^ 2 + 3 * t * (lam i)⁻¹ + 3 * ((lam i)⁻¹) ^ 2) l
        (𝓝 (t ^ 2 + 3 * t * 0 + 3 * 0)) :=
      ((tendsto_const_nhds (x := t ^ 2)).add (hinv1.const_mul (3 * t))).add (hinv2.const_mul 3)
    have ht2 : Tendsto (fun i ↦ t ^ 2 / 2 - 3 * ((lam i)⁻¹) ^ 2) l (𝓝 (t ^ 2 / 2 - 3 * 0)) :=
      (tendsto_const_nhds (x := t ^ 2 / 2)).sub (hinv2.const_mul 3)
    have ht3 : Tendsto (fun i ↦ (t ^ 2 + 12 * ((lam i)⁻¹) ^ 2) * (1 - Real.exp (-(lam i * t)))) l
        (𝓝 ((t ^ 2 + 12 * 0) * (1 - 0))) :=
      ((tendsto_const_nhds (x := t ^ 2)).add (hinv2.const_mul 12)).mul
        ((tendsto_const_nhds (x := 1)).sub hexp)
    have ht4 : Tendsto (fun i ↦ 6 * t * (lam i)⁻¹ * (1 + Real.exp (-(lam i * t)))) l
        (𝓝 (6 * t * 0 * (1 + 0))) :=
      (hinv1.const_mul (6 * t)).mul ((tendsto_const_nhds (x := 1)).add hexp)
    have hbracket : Tendsto (fun i ↦
        (m : ℝ) * (Real.exp (-(lam i * t)) *
          (t ^ 2 + 3 * t * (lam i)⁻¹ + 3 * ((lam i)⁻¹) ^ 2) +
          t ^ 2 / 2 - 3 * ((lam i)⁻¹) ^ 2) +
        (t ^ 2 + 12 * ((lam i)⁻¹) ^ 2) * (1 - Real.exp (-(lam i * t))) -
        6 * t * (lam i)⁻¹ * (1 + Real.exp (-(lam i * t)))) l
        (𝓝 ((m : ℝ) * (0 * (t ^ 2 + 3 * t * 0 + 3 * 0) + t ^ 2 / 2 - 3 * 0) +
          (t ^ 2 + 12 * 0) * (1 - 0) - 6 * t * 0 * (1 + 0))) := by
      have hm_part : Tendsto (fun i ↦
          (m : ℝ) * (Real.exp (-(lam i * t)) *
            (t ^ 2 + 3 * t * (lam i)⁻¹ + 3 * ((lam i)⁻¹) ^ 2) +
            (t ^ 2 / 2 - 3 * ((lam i)⁻¹) ^ 2))) l
          (𝓝 ((m : ℝ) * (0 * (t ^ 2 + 3 * t * 0 + 3 * 0) + (t ^ 2 / 2 - 3 * 0)))) :=
        ((hexp.mul ht1).add ht2).const_mul (m : ℝ)
      simpa only [sub_eq_add_neg, add_assoc] using (hm_part.add ht3).sub ht4
    have hprod := (Tendsto.const_mul (8 / ((m : ℝ) ^ 2 * ((m : ℝ) + 2)))
      (hrho.pow 2)).mul hbracket
    have hval :
        (8 / ((m : ℝ) ^ 2 * ((m : ℝ) + 2))) * rho ^ 2 *
          ((m : ℝ) * (0 * (t ^ 2 + 3 * t * 0 + 3 * 0) + t ^ 2 / 2 - 3 * 0) +
            (t ^ 2 + 12 * 0) * (1 - 0) - 6 * t * 0 * (1 + 0)) =
        (2 * rho * t / (m : ℝ)) ^ 2 := by
      field_simp [hm0, hm2]
      ring
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [hlam_inf.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
    have hli0 : lam i ≠ 0 := ne_of_gt hi
    rw [twoMarginalSecondMoment_eq hm (c i) hi ht hj]
    field_simp [hm0, hm2, hli0]

/-- **Remark 1 (Brownian coordinate variance product):** for `0 ≤ rho`, `0 ≤ t`, and `1 ≤ m`,
the Kac limit `(2 * rho * t / m)^2` equals the product of the variances of two independent
one-dimensional centered Brownian motion coordinates `gaussianReal 0 (2 * rho / m * t)` with
diffusion coefficient `\sigma^2 = 2 * rho / m`. -/
theorem twoMarginalSecondMoment_kac_eq_mul_variance_gaussianReal {m : ℕ} (hm : 1 ≤ m)
    {rho t : ℝ} (hrho : 0 ≤ rho) (ht : 0 ≤ t) :
    (2 * rho * t / (m : ℝ)) ^ 2 =
      variance id (gaussianReal 0 (Real.toNNReal (2 * rho / (m : ℝ) * t))) *
        variance id (gaussianReal 0 (Real.toNNReal (2 * rho / (m : ℝ) * t))) := by
  rw [variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity)]
  ring

/-! ### Remark 2: three-dimensional specialization & monotonicity -/

/-- **Equation  (Remark 2):** in dimension `m = 3`, for any distinct
coordinates `j₁ ≠ j₂` (in particular `(2, 2, 0)`), the `2`-marginal second moment function equals
`(8 / 45) * (c^4 / lam^4) * (exp(-(lam * t)) * (2 * lam^2 * t^2 + 3 * lam * t - 3) +
(5 / 2) * lam^2 * t^2 - 6 * lam * t + 3)`. -/
theorem twoMarginalSecondMoment_three (c : ℝ) {lam : ℝ} (hlam : 0 < lam) {t : ℝ}
    (ht : 0 ≤ t) {j₁ j₂ : Fin 3} (hj : j₁ ≠ j₂) :
    twoMarginalSecondMoment 3 c lam t j₁ j₂ =
      (8 / 45) * (c ^ 4 / lam ^ 4) *
        (Real.exp (-(lam * t)) * (2 * lam ^ 2 * t ^ 2 + 3 * lam * t - 3) +
          (5 / 2) * lam ^ 2 * t ^ 2 - 6 * lam * t + 3) := by
  rw [twoMarginalSecondMoment_eq (by omega) c hlam ht hj]
  norm_num
  ring

/-- Nonnegativity of the `2`-marginal second moment function
`twoMarginalSecondMoment m c lam t j₁ j₂` for all `m ≥ 1`, `c : ℝ`, `lam ≥ 0`, and `t ≥ 0`. -/
theorem twoMarginalSecondMoment_nonneg {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) (j₁ j₂ : Fin m) :
    0 ≤ twoMarginalSecondMoment m c lam t j₁ j₂ := by
  have hd : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    simpa [finrank_euclideanSpace_fin] using hm
  have _ : IsProbabilityMeasure (randomFlightMeasure (EuclideanSpace ℝ (Fin m)) c lam t) :=
    isProbabilityMeasure_randomFlightMeasure (EuclideanSpace ℝ (Fin m)) hd hlam ht c
  rw [twoMarginalSecondMoment, mixedMoment_def]
  refine integral_nonneg fun x ↦ Finset.prod_nonneg fun j _ ↦ ?_
  by_cases h1 : j = j₂
  · subst h1; simp [sq_nonneg]
  · by_cases h2 : j = j₁
    · subst h2; simp [Function.update_of_ne h1, sq_nonneg]
    · simp [Function.update_of_ne h1, Function.update_of_ne h2]

private lemma g2_pos_of_pos {u : ℝ} (hu : 0 < u) :
    0 < (2 * u - 2) * Real.exp u + 2 := by
  let g2 : ℝ → ℝ := fun x ↦ (2 * x - 2) * Real.exp x + 2
  let g2' : ℝ → ℝ := fun x ↦ 2 * x * Real.exp x
  have hg2_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g2 (g2' x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y - 2) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (2 : ℝ)
    convert (h1.mul (Real.hasDerivAt_exp x)).add_const (2 : ℝ) using 1
    ring
  have hmono : StrictMonoOn g2 (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x hx ↦ (hg2_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [(hg2_deriv x (interior_subset hx)).deriv]
        rw [interior_Ici, mem_Ioi] at hx
        dsimp only [g2']
        positivity)
  have h0 : g2 0 = 0 := by simp [g2]
  simpa [g2, h0] using hmono (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr (le_of_lt hu)) hu

private lemma g1_pos_of_pos {u : ℝ} (hu : 0 < u) :
    0 < (2 * u - 4) * Real.exp u + 2 * u + 4 := by
  let g1 : ℝ → ℝ := fun x ↦ (2 * x - 4) * Real.exp x + 2 * x + 4
  let g1' : ℝ → ℝ := fun x ↦ (2 * x - 2) * Real.exp x + 2
  have hg1_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g1 (g1' x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y - 4) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (4 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    convert ((h1.mul (Real.hasDerivAt_exp x)).add h2).add_const (4 : ℝ) using 1
    dsimp only [g1']
    ring
  have hmono : StrictMonoOn g1 (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x hx ↦ (hg1_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [(hg1_deriv x (interior_subset hx)).deriv]
        rw [interior_Ici, mem_Ioi] at hx
        exact g2_pos_of_pos hx)
  have h0 : g1 0 = 0 := by simp [g1]
  simpa [g1, h0] using hmono (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr (le_of_lt hu)) hu

private lemma g0_pos_of_pos {u : ℝ} (hu : 0 < u) :
    0 < (2 * u - 6) * Real.exp u + u ^ 2 + 4 * u + 6 := by
  let g0 : ℝ → ℝ := fun x ↦ (2 * x - 6) * Real.exp x + x ^ 2 + 4 * x + 6
  let g0' : ℝ → ℝ := fun x ↦ (2 * x - 4) * Real.exp x + 2 * x + 4
  have hg0_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g0 (g0' x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y - 6) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (6 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h3 : HasDerivAt (fun y : ℝ ↦ 4 * y) 4 x := by
      simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
    convert (((h1.mul (Real.hasDerivAt_exp x)).add h2).add h3).add_const (6 : ℝ) using 1
    dsimp only [g0']
    ring
  have hmono : StrictMonoOn g0 (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x hx ↦ (hg0_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [(hg0_deriv x (interior_subset hx)).deriv]
        rw [interior_Ici, mem_Ioi] at hx
        exact g1_pos_of_pos hx)
  have h0 : g0 0 = 0 := by simp [g0]
  simpa [g0, h0] using hmono (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr (le_of_lt hu)) hu

/-- **Remark 2 (strict monotonicity in time):** for every dimension `m ≥ 1`, nonzero speed
`c ≠ 0`, switching intensity `lam > 0`, and distinct coordinates `j₁ ≠ j₂`, the `2`-marginal
second moment function `t ↦ twoMarginalSecondMoment m c lam t j₁ j₂` is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_twoMarginalSecondMoment {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : c ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) :
    StrictMonoOn (fun t : ℝ ↦ twoMarginalSecondMoment m c lam t j₁ j₂) (Ici 0) := by
  let B : ℝ → ℝ := fun u ↦
    (m : ℝ) * (Real.exp (-u) * (u ^ 2 + 3 * u + 3) + u ^ 2 / 2 - 3) +
      (u ^ 2 + 12) * (1 - Real.exp (-u)) - 6 * u * (1 + Real.exp (-u))
  let B' : ℝ → ℝ := fun u ↦
    (m : ℝ) * (u * Real.exp (-u) * (Real.exp u - 1 - u)) +
      Real.exp (-u) * ((2 * u - 6) * Real.exp u + u ^ 2 + 4 * u + 6)
  have hB_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt B (B' u) u := fun u _ ↦ by
    have hexp_neg : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
      convert (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u) using 1
      · rfl
      · ring
    have hq1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 3 * x + 3) (2 * u + 3) u := by
      have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      have hp1 : HasDerivAt (fun x : ℝ ↦ 3 * x) 3 u := by
        simpa using (hasDerivAt_id u).const_mul (3 : ℝ)
      simpa using (hp2.add hp1).add_const (3 : ℝ)
    have hq2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - 3) u u := by
      have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      convert (hp2.div_const (2 : ℝ)).sub_const (3 : ℝ) using 1
      ring
    have hq3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 12) (2 * u) u := by
      have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      simpa using hp2.add_const (12 : ℝ)
    have hq4 : HasDerivAt (fun x : ℝ ↦ 6 * x) 6 u := by
      simpa using (hasDerivAt_id u).const_mul (6 : ℝ)
    have h1 := ((hexp_neg.mul hq1).add hq2).const_mul (m : ℝ)
    have h2 := hq3.mul (hexp_neg.const_sub (1 : ℝ))
    have h3 := hq4.mul (hexp_neg.const_add (1 : ℝ))
    convert (h1.add h2).sub h3 using 1
    · ext x
      simp only [B, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
      ring
    · have hexp_cancel : Real.exp (-u) * Real.exp u = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      dsimp only [B']
      calc
        (m : ℝ) * (u * Real.exp (-u) * (Real.exp u - 1 - u)) +
            Real.exp (-u) * ((2 * u - 6) * Real.exp u + u ^ 2 + 4 * u + 6) =
          (m : ℝ) * (u * (Real.exp (-u) * Real.exp u) - u * Real.exp (-u) -
              u ^ 2 * Real.exp (-u)) +
            ((2 * u - 6) * (Real.exp (-u) * Real.exp u) +
              Real.exp (-u) * (u ^ 2 + 4 * u + 6)) := by
            ring
        _ = (m : ℝ) * (-Real.exp (-u) * (u ^ 2 + 3 * u + 3) + Real.exp (-u) * (2 * u + 3) + u) +
              (2 * u * (1 - Real.exp (-u)) + (u ^ 2 + 12) * -(-Real.exp (-u))) -
              (6 * (1 + Real.exp (-u)) + 6 * u * -Real.exp (-u)) := by
            rw [hexp_cancel]
            ring
  have hexp_sub_pos : ∀ {u : ℝ}, 0 < u → 0 < Real.exp u - 1 - u := by
    intro u hu
    let h : ℝ → ℝ := fun x ↦ Real.exp x - 1 - x
    have hh_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt h (Real.exp x - 1) x := fun x _ ↦ by
      convert ((Real.hasDerivAt_exp x).sub_const (1 : ℝ)).sub (hasDerivAt_id x) using 1
      ext y; rfl
    have hmono : StrictMonoOn h (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [(hh_deriv x (interior_subset hx)).deriv]
          rw [interior_Ici, mem_Ioi] at hx
          exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))
    have h0 : h 0 = 0 := by simp [h]
    simpa [h, h0] using hmono (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr (le_of_lt hu)) hu
  have hB_mono : StrictMonoOn B (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u hu ↦ (hB_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ by
        rw [(hB_deriv u (interior_subset hu)).deriv]
        rw [interior_Ici, mem_Ioi] at hu
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have ht1 : 0 < (m : ℝ) * (u * Real.exp (-u) * (Real.exp u - 1 - u)) :=
          mul_pos hm_pos (mul_pos (mul_pos hu (Real.exp_pos _)) (hexp_sub_pos hu))
        have ht2 : 0 < Real.exp (-u) * ((2 * u - 6) * Real.exp u + u ^ 2 + 4 * u + 6) :=
          mul_pos (Real.exp_pos _) (g0_pos_of_pos hu)
        exact add_pos ht1 ht2)
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [mem_Ici] at ht₁ ht₂
  dsimp only
  rw [twoMarginalSecondMoment_eq hm c hlam ht₁ hj,
    twoMarginalSecondMoment_eq hm c hlam ht₂ hj]
  have hpref : 0 < 8 * c ^ 4 / ((m : ℝ) ^ 2 * ((m : ℝ) + 2) * lam ^ 4) := by
    have hc4 : 0 < c ^ 4 := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  refine mul_lt_mul_of_pos_left ?_ hpref
  convert hB_mono (mem_Ici.mpr (mul_nonneg (le_of_lt hlam) ht₁))
    (mem_Ici.mpr (mul_nonneg (le_of_lt hlam) ht₂))
    (mul_lt_mul_of_pos_left hlt hlam) using 1
  · dsimp only [B]; ring
  · dsimp only [B]; ring

end Papers.arxiv_2604_26432
