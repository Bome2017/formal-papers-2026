module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihui Chen, "Weighted density bounds for
   covering systems over Dedekind domains", arXiv:2610.35139, https://arxiv.org/abs/2610.35139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35139.MeanValue
public import Papers.arxiv_2610_35139.MomentBounds

/-!
# Higher Moments, Prime-Sum Summability Dichotomy, and the Second-Moment Barrier

This module formalizes Section 6 of `arXiv:2610.35139` over a Dedekind
domain `D` with finite residue quotients (`Ring.HasFiniteQuotients D`):

1. **Sharp `k`-th power distortion inequality (`\eqref{eq:kDistortionIneq}`)**:
   proves `(u - d)_+ ≤ ((k - 1)^{k - 1} / k^k) * u^k / d^{k - 1}` for `k ≥ 2`, `u ≥ 0`, `d > 0`
   (`posPart_sub_le_rpow_mul`) and verifies exact equality at `u = k / (k - 1) * d`
   (`posPart_sub_eq_of_ratio`).
2. **`k`-th moment Euler-product growth (`\eqref{eq:kMomentGrowth}`)**:
   expands the local `k`-th moment series `∑_{r ≥ 1} ((r + 1)^k - r^k) / q^r` around
   `(2^k - 1) / q` up to `O_k(q^{-2})` (`pow_diff_tsum_sub_le`), deduces the `k`-th moment bound
   `E_{i-1}[α_i^k] ≪_{D,k,a} s^k (log q_i)^{2^k - 1} / q_i^k` under `IsAxiomA D 1`
   (`stageMoment_kth_le_log_pow`), and records the combined `k`-th moment distortion step on stage
   sets (`distortSetMeas_stageSet_eq_inv_one_sub_mul`, `distortSetMeas_stageSet_le_kth_log_pow`).
3. **Prime-sum summability dichotomy**:
   proves divergence of `∑_P N(P)⁻¹` under `IsAxiomA D 1`
   (`not_summable_inv_absNorm_of_isAxiomA_one`), the exponential-block summability criterion
   `∑_P (log N(P))^γ / N(P) < ∞ ↔ γ < 0` (`summable_log_rpow_div_absNorm_iff`), and the
   moment-scheme summability characterization for weights `a(q) ≍ (log q)^β / q`
   (`summable_moment_scheme_iff`).
4. **Second-moment barrier (Proposition 6.1)**:
   defines `momentExponent k = (2^k - 1) / (k - 1)` (`momentExponent_def`), evaluates it at
   `k = 2, 3, 4`, proves strict monotonicity on `{k : ℕ | 2 ≤ k}` (`strictMonoOn_momentExponent`),
   and deduces that replacing `k = 2` by any higher integer moment `k ≥ 3` yields a strictly larger
   critical exponent (`three_le_momentExponent`, `three_lt_momentExponent`) and divergence whenever
   `β ≤ 3` (`higher_moment_barrier`).

## Main declarations

- **Sharp `k`-th power distortion inequality**: `Papers.arxiv_2610_35139.posPart_sub_le_rpow_mul`,
  `Papers.arxiv_2610_35139.posPart_sub_eq_of_ratio`.
- **`k`-th moment Euler-product growth and distortion step**:
  `Papers.arxiv_2610_35139.pow_diff_tsum_sub_le`,
  `Papers.arxiv_2610_35139.stageMoment_kth_le_log_pow`,
  `Papers.arxiv_2610_35139.distortSetMeas_stageSet_eq_inv_one_sub_mul`,
  `Papers.arxiv_2610_35139.distortSetMeas_stageSet_le_kth_log_pow`.
- **Prime-sum summability dichotomy**:
  `Papers.arxiv_2610_35139.not_summable_inv_absNorm_of_isAxiomA_one`,
  `Papers.arxiv_2610_35139.summable_log_rpow_div_absNorm_iff`,
  `Papers.arxiv_2610_35139.summable_moment_scheme_iff`.
- **Proposition 6.1 (higher-moment barrier)**: `Papers.arxiv_2610_35139.momentExponent`,
  `Papers.arxiv_2610_35139.momentExponent_def`, `Papers.arxiv_2610_35139.momentExponent_two`,
  `Papers.arxiv_2610_35139.momentExponent_three`, `Papers.arxiv_2610_35139.momentExponent_four`,
  `Papers.arxiv_2610_35139.strictMonoOn_momentExponent`,
  `Papers.arxiv_2610_35139.three_le_momentExponent`,
  `Papers.arxiv_2610_35139.three_lt_momentExponent`,
  `Papers.arxiv_2610_35139.higher_moment_barrier`.

## Source correspondence

- `arXiv:2610.35139`: Section 6 (`\label{sec:higher}`, lines 1030--1088, including
  `\eqref{eq:kMomentGrowth}`, `\eqref{eq:kDistortionIneq}`, and `\label{prop:higherMomentBarrier}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35139

open IsDedekindDomain PaperLib.IsDedekindDomain

open Filter
open scoped nonZeroDivisors Topology

/-! ### Sharp `k`-th power distortion inequality -/

section DistortionInequality

/-- Sharp `k`-th power distortion inequality (`k ≥ 2`, `u ≥ 0`, `d > 0`):
`max 0 (u - d) ≤ ((k - 1)^{k - 1} / k^k) * u^k / d^{k - 1}`. -/
theorem posPart_sub_le_rpow_mul {k : ℕ} (hk : 2 ≤ k) {u d : ℝ} (hu : 0 ≤ u) (hd : 0 < d) :
    max 0 (u - d) ≤ ((k - 1 : ℝ) ^ (k - 1) / (k : ℝ) ^ k) * u ^ k / d ^ (k - 1) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rcases le_or_gt u d with hud | hdu
  · rw [max_eq_left (sub_nonpos.mpr hud)]
    exact div_nonneg (mul_nonneg (div_nonneg (pow_nonneg hk1_pos.le _) (pow_nonneg hk_pos.le _))
      (pow_nonneg hu k)) (pow_nonneg hd.le _)
  · rw [max_eq_right (sub_pos.mpr hdu).le]
    let w₁ : ℝ := (k - 1 : ℝ) / k
    let w₂ : ℝ := 1 / (k : ℝ)
    let p₁ : ℝ := d / (k - 1 : ℝ)
    let p₂ : ℝ := u - d
    have hw₁ : 0 ≤ w₁ := div_nonneg hk1_pos.le hk_pos.le
    have hw₂ : 0 ≤ w₂ := div_nonneg zero_le_one hk_pos.le
    have hp₁ : 0 ≤ p₁ := div_nonneg hd.le hk1_pos.le
    have hp₂ : 0 ≤ p₂ := sub_nonneg.mpr hdu.le
    have hw : w₁ + w₂ = 1 := by
      dsimp only [w₁, w₂]
      field_simp [hk_pos.ne']
      ring
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hp₁ hp₂ hw
    have harith : w₁ * p₁ + w₂ * p₂ = u / k := by
      dsimp only [w₁, w₂, p₁, p₂]
      field_simp [hk_pos.ne', hk1_pos.ne']
      ring
    rw [harith] at hgm
    have hpow := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hp₁ w₁) (Real.rpow_nonneg hp₂ w₂))
      hgm k
    have hwk1 : w₁ * (k : ℝ) = ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      dsimp only [w₁]
      field_simp [hk_pos.ne']
    have hwk2 : w₂ * (k : ℝ) = 1 := by
      dsimp only [w₂]
      field_simp [hk_pos.ne']
    have hlhs : (p₁ ^ w₁ * p₂ ^ w₂) ^ k = p₁ ^ (k - 1) * p₂ := by
      rw [mul_pow, ← Real.rpow_natCast (p₁ ^ w₁) k, ← Real.rpow_natCast (p₂ ^ w₂) k,
        ← Real.rpow_mul hp₁, ← Real.rpow_mul hp₂, hwk1, hwk2, Real.rpow_natCast, Real.rpow_one]
    rw [hlhs] at hpow
    have hp₁_pos : 0 < p₁ ^ (k - 1) := pow_pos (div_pos hd hk1_pos) _
    calc u - d
        = (p₁ ^ (k - 1))⁻¹ * (p₁ ^ (k - 1) * p₂) := by
          dsimp only [p₂]; field_simp [hp₁_pos.ne']
      _ ≤ (p₁ ^ (k - 1))⁻¹ * (u / k) ^ k :=
          mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hp₁_pos.le)
      _ = ((k - 1 : ℝ) ^ (k - 1) / (k : ℝ) ^ k) * u ^ k / d ^ (k - 1) := by
          dsimp only [p₁]
          rw [div_pow, div_pow, inv_div]
          ring

/-- Equality holds in `posPart_sub_le_rpow_mul` at `u = (k : ℝ) / (k - 1 : ℝ) * d`, witnessing
exact sharpness of the constant `(k - 1)^{k - 1} / k^k`. -/
theorem posPart_sub_eq_of_ratio {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 < d) :
    max 0 ((k : ℝ) / (k - 1 : ℝ) * d - d) =
      ((k - 1 : ℝ) ^ (k - 1) / (k : ℝ) ^ k) * ((k : ℝ) / (k - 1 : ℝ) * d) ^ k / d ^ (k - 1) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hsub : (k : ℝ) / (k - 1 : ℝ) * d - d = d / (k - 1 : ℝ) := by
    field_simp [hk1_pos.ne']
    ring
  have hpos : 0 ≤ (k : ℝ) / (k - 1 : ℝ) * d - d := by
    rw [hsub]
    exact div_nonneg hd.le hk1_pos.le
  rw [max_eq_right hpos, hsub]
  have hdpow : d ^ k = d ^ (k - 1) * d := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hk1pow : (k - 1 : ℝ) ^ k = (k - 1 : ℝ) ^ (k - 1) * (k - 1 : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [mul_pow, div_pow, hdpow, hk1pow]
  field_simp [hd.ne', hk_pos.ne', hk1_pos.ne']

end DistortionInequality

/-! ### Local `k`-th moment series expansion and Euler-product growth -/

section MomentGrowth

/-- Asymptotic expansion of the local `k`-th moment series (`k ≥ 1`, `q ≥ 2`):
`0 ≤ ∑_{r ≥ 0} ((r + 2)^k - (r + 1)^k) / q^{r + 1} - (2^k - 1) / q ≤ C_k / q^2`. -/
theorem pow_diff_tsum_sub_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C_k ≥ 0, ∀ q : ℝ, 2 ≤ q →
      0 ≤ (∑' r : ℕ, (((r + 2 : ℝ) ^ k - (r + 1 : ℝ) ^ k) / q ^ (r + 1))) -
          ((2 ^ k - 1 : ℝ) / q) ∧
        (∑' r : ℕ, (((r + 2 : ℝ) ^ k - (r + 1 : ℝ) ^ k) / q ^ (r + 1))) -
          ((2 ^ k - 1 : ℝ) / q) ≤ C_k / q ^ 2 := by
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ k' =>
    let g : ℕ → ℝ := fun m ↦ (m + 3 : ℝ) ^ (k' + 1) / (2 : ℝ) ^ m
    have hg_sum : Summable g := by
      have hnorm : ‖(2 : ℝ)⁻¹‖ < 1 := by norm_num
      have h1 := ((summable_pow_mul_geometric_of_norm_lt_one (k' + 1) hnorm).comp_injective
        (fun a b (h : a + 3 = b + 3) ↦ by omega : Function.Injective (· + 3))).mul_left (8 : ℝ)
      refine h1.congr fun m ↦ ?_
      dsimp only [Function.comp_def, g]
      rw [Nat.cast_add, Nat.cast_ofNat, inv_pow, pow_add (2 : ℝ) m 3, pow_three]
      field_simp
      norm_num
    refine ⟨∑' m : ℕ, g m, tsum_nonneg fun m ↦ by positivity, fun q hq ↦ ?_⟩
    have hq1 : 1 < q := by linarith
    have hq0 : 0 < q := by linarith
    have hsum := summable_pow_diff_div_pow (k' + 1) hq1
    have hsplit := hsum.tsum_eq_zero_add
    simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one, pow_one, one_pow] at hsplit
    have hsub : (∑' r : ℕ, (((r + 2 : ℝ) ^ (k' + 1) - (r + 1 : ℝ) ^ (k' + 1)) / q ^ (r + 1))) -
        ((2 ^ (k' + 1) - 1 : ℝ) / q) =
        ∑' m : ℕ, (((((m : ℝ) + 1) + 2) ^ (k' + 1) - (((m : ℝ) + 1) + 1) ^ (k' + 1)) /
          q ^ (m + 1 + 1)) := by
      linarith
    rw [hsub]
    have htail_sum : Summable fun m : ℕ ↦
        (((((m : ℝ) + 1) + 2) ^ (k' + 1) - (((m : ℝ) + 1) + 1) ^ (k' + 1)) / q ^ (m + 1 + 1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hsum
    have htail_nn : ∀ m : ℕ,
        0 ≤ (((((m : ℝ) + 1) + 2) ^ (k' + 1) - (((m : ℝ) + 1) + 1) ^ (k' + 1)) /
          q ^ (m + 1 + 1)) := fun m ↦ by
      refine div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) ?_ (k' + 1)))
        (by positivity)
      linarith
    have htail_le : ∀ m : ℕ,
        (((((m : ℝ) + 1) + 2) ^ (k' + 1) - (((m : ℝ) + 1) + 1) ^ (k' + 1)) / q ^ (m + 1 + 1)) ≤
          (q ^ 2)⁻¹ * g m := fun m ↦ by
      have hnum : ((((m : ℝ) + 1) + 2) ^ (k' + 1) - (((m : ℝ) + 1) + 1) ^ (k' + 1)) ≤
          (m + 3 : ℝ) ^ (k' + 1) := by
        have hpos : 0 ≤ (((m : ℝ) + 1) + 1) ^ (k' + 1) := by positivity
        rw [show ((m : ℝ) + 1) + 2 = (m + 3 : ℝ) by ring]
        linarith
      have hpow_q : (2 : ℝ) ^ m * q ^ 2 ≤ q ^ (m + 1 + 1) := by
        have h2m : (2 : ℝ) ^ m ≤ q ^ m := pow_le_pow_left₀ (by norm_num) hq m
        calc (2 : ℝ) ^ m * q ^ 2 ≤ q ^ m * q ^ 2 :=
              mul_le_mul_of_nonneg_right h2m (sq_nonneg q)
          _ = q ^ (m + 2) := (pow_add q m 2).symm
          _ = q ^ (m + 1 + 1) := rfl
      calc (((((m : ℝ) + 1) + 2) ^ (k' + 1) - (((m : ℝ) + 1) + 1) ^ (k' + 1)) /
              q ^ (m + 1 + 1))
          ≤ (m + 3 : ℝ) ^ (k' + 1) / q ^ (m + 1 + 1) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (m + 3 : ℝ) ^ (k' + 1) / ((2 : ℝ) ^ m * q ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_q
        _ = (q ^ 2)⁻¹ * g m := by
            dsimp only [g]; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    refine ⟨tsum_nonneg htail_nn, ?_⟩
    calc ∑' m : ℕ, (((((m : ℝ) + 1) + 2) ^ (k' + 1) - (((m : ℝ) + 1) + 1) ^ (k' + 1)) /
            q ^ (m + 1 + 1))
        ≤ ∑' m : ℕ, (q ^ 2)⁻¹ * g m :=
          htail_sum.tsum_le_tsum htail_le (hg_sum.mul_left (q ^ 2)⁻¹)
      _ = (q ^ 2)⁻¹ * ∑' m : ℕ, g m := tsum_mul_left
      _ = (∑' m : ℕ, g m) / q ^ 2 := by rw [div_eq_mul_inv, mul_comm]

section AnalyticMomentBounds

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

private lemma summable_inv_absNorm_sq (hA : IsAxiomA D 1) :
    Summable fun P : HeightOneSpectrum D ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹ := by
  have hsum := hA.summable_idealTerm_one_of_lt_re (w := (2 : ℂ)) (by norm_num)
  have hinj : Function.Injective (fun P : HeightOneSpectrum D ↦
      (⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩ : (Ideal D)⁰)) :=
    fun _ _ h ↦ HeightOneSpectrum.ext (congrArg Subtype.val h)
  have hP := hsum.comp_injective hinj
  refine (Complex.reCLM.summable hP).congr fun P ↦ ?_
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  have h2 : (-(2 : ℂ)) = -((2 : ℕ) : ℂ) := by norm_num
  rw [h2, Complex.cpow_neg, Complex.cpow_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_inv, Complex.ofReal_re]

private lemma stageMoment_kth_euler_factor_le_exp {Λ : Type*} [Fintype Λ]
    (I : Λ → (Ideal D)⁰) (θ : Fin (stageCount I) → ℝ)
    (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2)) {a : ℝ → ℝ} (ha_nn : ∀ q ≥ (2 : ℝ), 0 ≤ a q)
    {k : ℕ} {C_k : ℝ} (hCk0 : 0 ≤ C_k)
    (hCk : ∀ q : ℝ, 2 ≤ q →
      0 ≤ ∑' r : ℕ, (((r + 2 : ℝ) ^ k - (r + 1 : ℝ) ^ k) / q ^ (r + 1)) - (2 ^ k - 1 : ℝ) / q ∧
        ∑' r : ℕ, (((r + 2 : ℝ) ^ k - (r + 1 : ℝ) ^ k) / q ^ (r + 1)) - (2 ^ k - 1 : ℝ) / q ≤
          C_k / q ^ 2)
    (i : Fin (stageCount I))
    (hθ_cond : ∀ j : Fin (stageCount I), j.1 < i.1 →
      θ j = 0 ∨ ((1 - θ j)⁻¹ = 1 + a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ∧
        a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ≤ 1)) :
    ∏ j : Fin (stageCount I) with j.1 < i.1,
      (1 + (1 - θ j)⁻¹ * ∑' r : ℕ,
        (((r + 2 : ℝ) ^ k - (r + 1 : ℝ) ^ k) /
          ((stagePrime I j).asIdeal.absNorm : ℝ) ^ (r + 1))) ≤
      Real.exp (∑ j ∈ Finset.univ.filter (fun j : Fin (stageCount I) ↦ j.1 < i.1),
        ((2 ^ k - 1 : ℝ) / (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) +
          (2 ^ k - 1 : ℝ) * a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) /
            (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) +
          2 * C_k / (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ^ 2)) := by
  let S_i : Finset (Fin (stageCount I)) := Finset.univ.filter (fun j ↦ j.1 < i.1)
  let B : Fin (stageCount I) → ℝ := fun j ↦
    let q_j : ℝ := (Ideal.absNorm (stagePrime I j).asIdeal : ℝ)
    (2 ^ k - 1 : ℝ) / q_j + (2 ^ k - 1 : ℝ) * a q_j / q_j + 2 * C_k / q_j ^ 2
  have h2k_sub : (0 : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hterm_le : ∀ j ∈ S_i,
      1 + (1 - θ j)⁻¹ * ∑' r : ℕ,
        (((r + 2 : ℝ) ^ k - (r + 1 : ℝ) ^ k) /
          ((stagePrime I j).asIdeal.absNorm : ℝ) ^ (r + 1)) ≤ Real.exp (B j) := fun j hj ↦ by
    let q_j : ℝ := (Ideal.absNorm (stagePrime I j).asIdeal : ℝ)
    have hq_j : 2 ≤ q_j := two_le_absNorm_asIdeal_real (stagePrime I j)
    have haq_nn : 0 ≤ a q_j := ha_nn q_j hq_j
    let S_j : ℝ := ∑' r : ℕ, (((r + 2 : ℝ) ^ k - (r + 1 : ℝ) ^ k) / q_j ^ (r + 1))
    have hS_bd := hCk q_j hq_j
    have hS_nn : 0 ≤ S_j := by
      have hlead_nn : 0 ≤ (2 ^ k - 1 : ℝ) / q_j := div_nonneg h2k_sub (by linarith)
      linarith [hS_bd.1]
    have hS_ub : S_j ≤ (2 ^ k - 1 : ℝ) / q_j + C_k / q_j ^ 2 := by linarith [hS_bd.2]
    have hu_le : (1 - θ j)⁻¹ * S_j ≤ B j := by
      rcases hθ_cond j (Finset.mem_filter.mp hj).2 with h0 | ⟨hinv, ha1⟩
      · rw [h0, sub_zero, inv_one, one_mul]
        have hadd1 : 0 ≤ (2 ^ k - 1 : ℝ) * a q_j / q_j :=
          div_nonneg (mul_nonneg h2k_sub haq_nn) (by linarith)
        have hadd2 : C_k / q_j ^ 2 ≤ 2 * C_k / q_j ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg q_j)
        dsimp only [B, q_j]; linarith
      · rw [hinv]
        have hmul_le : (1 + a q_j) * S_j ≤
            (1 + a q_j) * ((2 ^ k - 1 : ℝ) / q_j + C_k / q_j ^ 2) :=
          mul_le_mul_of_nonneg_left hS_ub (by linarith)
        have hexp_eq : (1 + a q_j) * ((2 ^ k - 1 : ℝ) / q_j + C_k / q_j ^ 2) =
            (2 ^ k - 1 : ℝ) / q_j + (2 ^ k - 1 : ℝ) * a q_j / q_j +
              (1 + a q_j) * C_k / q_j ^ 2 := by ring
        have hlast : (1 + a q_j) * C_k / q_j ^ 2 ≤ 2 * C_k / q_j ^ 2 := by
          have hc1 : (1 + a q_j) * C_k ≤ 2 * C_k :=
            mul_le_mul_of_nonneg_right (by linarith) hCk0
          exact div_le_div_of_nonneg_right hc1 (sq_nonneg q_j)
        dsimp only [B, q_j]; linarith
    calc 1 + (1 - θ j)⁻¹ * S_j = (1 - θ j)⁻¹ * S_j + 1 := add_comm _ _
      _ ≤ Real.exp ((1 - θ j)⁻¹ * S_j) := Real.add_one_le_exp _
      _ ≤ Real.exp (B j) := Real.exp_le_exp.mpr hu_le
  calc ∏ j ∈ S_i,
        (1 + (1 - θ j)⁻¹ * ∑' r : ℕ,
          (((r + 2 : ℝ) ^ k - (r + 1 : ℝ) ^ k) /
            ((stagePrime I j).asIdeal.absNorm : ℝ) ^ (r + 1)))
      ≤ ∏ j ∈ S_i, Real.exp (B j) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) hterm_le
        have h1θ : 0 ≤ (1 - θ j)⁻¹ := inv_nonneg.mpr (by linarith [(hθ j).2])
        have hsum_nn : 0 ≤ ∑' r : ℕ, (((r + 2 : ℝ) ^ k - (r + 1 : ℝ) ^ k) /
            ((stagePrime I j).asIdeal.absNorm : ℝ) ^ (r + 1)) :=
          tsum_nonneg fun r ↦ div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity)
            (by linarith) k)) (by positivity)
        linarith [mul_nonneg h1θ hsum_nn]
    _ = Real.exp (∑ j ∈ S_i, B j) := (Real.exp_sum S_i B).symm

private lemma stageMoment_kth_sum_B_le {Λ : Type*} [Fintype Λ]
    (I : Λ → (Ideal D)⁰) {a : ℝ → ℝ} (ha_nn : ∀ q ≥ (2 : ℝ), 0 ≤ a q)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦
      a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ))
    (hsum_sq : Summable fun P : HeightOneSpectrum D ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹)
    {C_D C_k : ℝ}
    (hCD : ∀ x : ℝ, 2 ≤ x →
      ∑ P ∈ primesLE D x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ Real.log (Real.log x) + C_D)
    {k : ℕ} (hCk0 : 0 ≤ C_k) (i : Fin (stageCount I)) :
    Real.exp (∑ j ∈ Finset.univ.filter (fun j : Fin (stageCount I) ↦ j.1 < i.1),
        ((2 ^ k - 1 : ℝ) / (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) +
          (2 ^ k - 1 : ℝ) * a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) /
            (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) +
          2 * C_k / (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ^ 2)) ≤
      (Real.log (Ideal.absNorm (stagePrime I i).asIdeal : ℝ)) ^ (2 ^ k - 1) *
        Real.exp ((2 ^ k - 1 : ℝ) * C_D +
          (2 ^ k - 1 : ℝ) * ∑' P : HeightOneSpectrum D,
            a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) +
          2 * C_k * ∑' P : HeightOneSpectrum D, ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹) := by
  classical
  let q_i : ℝ := (Ideal.absNorm (stagePrime I i).asIdeal : ℝ)
  have hq_i : 2 ≤ q_i := two_le_absNorm_asIdeal_real (stagePrime I i)
  have hlog_qi_pos : 0 < Real.log q_i := Real.log_pos (by linarith)
  let S_i : Finset (Fin (stageCount I)) := Finset.univ.filter (fun j ↦ j.1 < i.1)
  have h2k_sub : (0 : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hsub_primes : S_i.image (stagePrime I) ⊆ primesLE D q_i := by
    intro P hP
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hP
    rw [mem_primesLE]
    exact Nat.cast_le.mpr (stagePrime_monotone I (Finset.mem_filter.mp hj).2.le)
  have hinj_on : Set.InjOn (stagePrime I) (S_i : Set (Fin (stageCount I))) :=
    fun _ _ _ _ h ↦ stagePrime_injective I h
  have hsum_inv : ∑ j ∈ S_i, ((Ideal.absNorm (stagePrime I j).asIdeal : ℝ))⁻¹ ≤
      Real.log (Real.log q_i) + C_D := by
    calc ∑ j ∈ S_i, ((Ideal.absNorm (stagePrime I j).asIdeal : ℝ))⁻¹
        = ∑ P ∈ S_i.image (stagePrime I), (Ideal.absNorm P.asIdeal : ℝ)⁻¹ :=
          (Finset.sum_image (f := fun P : HeightOneSpectrum D ↦
            (Ideal.absNorm P.asIdeal : ℝ)⁻¹) hinj_on).symm
      _ ≤ ∑ P ∈ primesLE D q_i, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_primes fun _ _ _ ↦ by positivity
      _ ≤ Real.log (Real.log q_i) + C_D := hCD q_i hq_i
  have hsum_a : ∑ j ∈ S_i, a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) /
        (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ≤
      ∑' P : HeightOneSpectrum D,
        a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) := by
    calc ∑ j ∈ S_i, a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) /
            (Ideal.absNorm (stagePrime I j).asIdeal : ℝ)
        = ∑ P ∈ S_i.image (stagePrime I),
            a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) :=
          (Finset.sum_image (f := fun P : HeightOneSpectrum D ↦
            a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ)) hinj_on).symm
      _ ≤ ∑ P ∈ primesLE D q_i, a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_primes fun P _ _ ↦
            div_nonneg (ha_nn _ (two_le_absNorm_asIdeal_real P)) (Nat.cast_nonneg _)
      _ = primeWeightedSum D a q_i := (primeWeightedSum_def D a q_i).symm
      _ ≤ _ := primeWeightedSum_le_tsum D ha_nn ha_sum q_i
  have hsum_sq2 : ∑ j ∈ S_i, ((Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ^ 2)⁻¹ ≤
      ∑' P : HeightOneSpectrum D, ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹ := by
    calc ∑ j ∈ S_i, ((Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ^ 2)⁻¹
        = ∑ P ∈ S_i.image (stagePrime I), ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹ :=
          (Finset.sum_image (f := fun P : HeightOneSpectrum D ↦
            ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹) hinj_on).symm
      _ ≤ _ := hsum_sq.sum_le_tsum _ fun _ _ ↦ by positivity
  have hsplit : ∑ j ∈ S_i,
        ((2 ^ k - 1 : ℝ) / (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) +
          (2 ^ k - 1 : ℝ) * a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) /
            (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) +
          2 * C_k / (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ^ 2) =
      (2 ^ k - 1 : ℝ) * (∑ j ∈ S_i, ((Ideal.absNorm (stagePrime I j).asIdeal : ℝ))⁻¹) +
        (2 ^ k - 1 : ℝ) * (∑ j ∈ S_i, a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) /
          (Ideal.absNorm (stagePrime I j).asIdeal : ℝ)) +
        2 * C_k * (∑ j ∈ S_i, ((Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ^ 2)⁻¹) := by
    simp only [div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  have hsum_B : ∑ j ∈ S_i,
        ((2 ^ k - 1 : ℝ) / (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) +
          (2 ^ k - 1 : ℝ) * a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) /
            (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) +
          2 * C_k / (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ^ 2) ≤
      (2 ^ k - 1 : ℝ) * Real.log (Real.log q_i) +
        ((2 ^ k - 1 : ℝ) * C_D +
          (2 ^ k - 1 : ℝ) * ∑' P : HeightOneSpectrum D,
            a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) +
          2 * C_k * ∑' P : HeightOneSpectrum D, ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹) := by
    rw [hsplit]; nlinarith [hsum_inv, hsum_a, hsum_sq2]
  have h2k_cast : (((2 ^ k - 1 : ℕ) : ℝ)) = (2 : ℝ) ^ k - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow k 2 (by norm_num)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  calc Real.exp (∑ j ∈ S_i,
        ((2 ^ k - 1 : ℝ) / (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) +
          (2 ^ k - 1 : ℝ) * a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) /
            (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) +
          2 * C_k / (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ^ 2))
      ≤ Real.exp ((2 ^ k - 1 : ℝ) * Real.log (Real.log q_i) +
          ((2 ^ k - 1 : ℝ) * C_D +
            (2 ^ k - 1 : ℝ) * ∑' P : HeightOneSpectrum D,
              a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) +
            2 * C_k * ∑' P : HeightOneSpectrum D, ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹)) :=
        Real.exp_le_exp.mpr hsum_B
    _ = Real.exp ((((2 ^ k - 1 : ℕ) : ℝ) * Real.log (Real.log q_i))) * _ := by
        rw [h2k_cast, Real.exp_add]
    _ = (Real.exp (Real.log (Real.log q_i))) ^ (2 ^ k - 1) * _ := by rw [Real.exp_nat_mul]
    _ = (Real.log q_i) ^ (2 ^ k - 1) * _ := by rw [Real.exp_log hlog_qi_pos]

/-- `k`-th moment Euler-product bound under `IsAxiomA D 1` (`1 ≤ k`):
for any finite covering family of multiplicity at most `s` and stage parameters satisfying
`θ_j = 0` or `(1 - θ_j)⁻¹ = 1 + a(q_j)` with `a(q_j) ≤ 1` for `j < i`,
`E_{i-1}[α_i^k] ≤ C * s^k * (log q_i)^{2^k - 1} / q_i^k`. -/
theorem stageMoment_kth_le_log_pow
    (hA : IsAxiomA D 1) {a : ℝ → ℝ} (ha_nn : ∀ q ≥ (2 : ℝ), 0 ≤ a q)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦
      a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ {Λ : Type*} [Fintype Λ] (a₀ : Λ → D) (I : Λ → (Ideal D)⁰)
      (θ : Fin (stageCount I) → ℝ) {s : ℕ},
      coveringMultiplicity I ≤ s → (∀ j, θ j ∈ Set.Icc 0 (1 / 2)) →
      ∀ (i : Fin (stageCount I)),
        (∀ j : Fin (stageCount I), j.1 < i.1 →
          θ j = 0 ∨ ((1 - θ j)⁻¹ = 1 + a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ∧
            a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ≤ 1)) →
        distortExp a₀ I θ i.castSucc (fun z ↦ stageAlpha a₀ I i (quotProj I i.1 z) ^ k) ≤
          C * (s : ℝ) ^ k * (Real.log (Ideal.absNorm (stagePrime I i).asIdeal : ℝ)) ^ (2 ^ k - 1) /
            (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ^ k := by
  classical
  obtain ⟨C_k, hCk0, hCk⟩ := pow_diff_tsum_sub_le hk
  obtain ⟨C_D, hCD⟩ := (hasMertensUpper_of_isAxiomA hA).exists_bound_ge_two
  have hsum_sq : Summable fun P : HeightOneSpectrum D ↦
      ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹ := summable_inv_absNorm_sq hA
  let C₂ : ℝ := ∑' P : HeightOneSpectrum D, ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹
  let A_tot : ℝ := ∑' P : HeightOneSpectrum D,
    a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ)
  let M : ℝ := (2 ^ k - 1 : ℝ) * C_D + (2 ^ k - 1 : ℝ) * A_tot + 2 * C_k * C₂
  refine ⟨(2 : ℝ) ^ k * Real.exp M, by positivity, ?_⟩
  intro Λ _ a₀ I θ s hmult hθ i hθ_cond
  let q_i : ℝ := (Ideal.absNorm (stagePrime I i).asIdeal : ℝ)
  have hq_i : 2 ≤ q_i := two_le_absNorm_asIdeal_real (stagePrime I i)
  have hq_i_pos : 0 < q_i := by linarith
  have hq_i_sub_pos : 0 < q_i - 1 := by linarith
  have hkm := stageMoment_kth_le a₀ I hk hmult hθ i
  have heuler := sum_lcm_distortNu_div_absNorm_le_tsum I hθ k i
  have hm_prod := hkm.trans (mul_le_mul_of_nonneg_left heuler (pow_nonneg (by positivity) k))
  have hlead_le : ((s : ℝ) / (q_i - 1)) ^ k ≤ (2 : ℝ) ^ k * (s : ℝ) ^ k / q_i ^ k := by
    have hbase : (s : ℝ) / (q_i - 1) ≤ 2 * (s : ℝ) / q_i := by
      have hdiv : (s : ℝ) / (q_i - 1) ≤ (s : ℝ) / (q_i / 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg s) (by positivity) (by linarith)
      calc (s : ℝ) / (q_i - 1) ≤ (s : ℝ) / (q_i / 2) := hdiv
        _ = 2 * (s : ℝ) / q_i := by ring
    calc ((s : ℝ) / (q_i - 1)) ^ k ≤ (2 * (s : ℝ) / q_i) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase k
      _ = (2 : ℝ) ^ k * (s : ℝ) ^ k / q_i ^ k := by rw [div_pow, mul_pow]
  have hprod_bound :
      ∏ j : Fin (stageCount I) with j.1 < i.1,
        (1 + (1 - θ j)⁻¹ * ∑' r : ℕ,
          (((r + 2 : ℝ) ^ k - (r + 1 : ℝ) ^ k) /
            ((stagePrime I j).asIdeal.absNorm : ℝ) ^ (r + 1))) ≤
        (Real.log q_i) ^ (2 ^ k - 1) * Real.exp M :=
    (stageMoment_kth_euler_factor_le_exp I θ hθ ha_nn hCk0 hCk i hθ_cond).trans
      (stageMoment_kth_sum_B_le I ha_nn ha_sum hsum_sq hCD hCk0 i)
  calc distortExp a₀ I θ i.castSucc (fun z ↦ stageAlpha a₀ I i (quotProj I i.1 z) ^ k)
      ≤ ((s : ℝ) / (q_i - 1)) ^ k *
          ∏ j : Fin (stageCount I) with j.1 < i.1,
            (1 + (1 - θ j)⁻¹ * ∑' r : ℕ,
              (((r + 2 : ℝ) ^ k - (r + 1 : ℝ) ^ k) /
                ((stagePrime I j).asIdeal.absNorm : ℝ) ^ (r + 1))) := hm_prod
    _ ≤ ((2 : ℝ) ^ k * (s : ℝ) ^ k / q_i ^ k) * ((Real.log q_i) ^ (2 ^ k - 1) * Real.exp M) :=
        mul_le_mul hlead_le hprod_bound (Finset.prod_nonneg fun j _ ↦ by
          have h1θ : 0 ≤ (1 - θ j)⁻¹ := inv_nonneg.mpr (by linarith [(hθ j).2])
          have hsum_nn : 0 ≤ ∑' r : ℕ, (((r + 2 : ℝ) ^ k - (r + 1 : ℝ) ^ k) /
              ((stagePrime I j).asIdeal.absNorm : ℝ) ^ (r + 1)) :=
            tsum_nonneg fun r ↦ div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity)
              (by linarith) k)) (by positivity)
          linarith [mul_nonneg h1θ hsum_nn]) (by positivity)
    _ = ((2 : ℝ) ^ k * Real.exp M) * (s : ℝ) ^ k * (Real.log q_i) ^ (2 ^ k - 1) / q_i ^ k := by
        ring

private lemma quot_finite_loc (Q : (Ideal D)⁰) : Finite (D ⧸ (Q : Ideal D)) :=
  Ring.HasFiniteQuotients.finiteQuotient
    (by simpa only [Submodule.zero_eq_bot] using nonZeroDivisors.ne_zero Q.2)

private lemma stageFiber_norm_pos_loc {Λ : Type*} [Fintype Λ]
    (I : Λ → (Ideal D)⁰) (i : Fin (stageCount I)) :
    (0 : ℝ) < ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ) := by
  have h1 := one_lt_absNorm_stagePrime I i
  positivity

private lemma sum_fiberwise_ite_loc {α β : Type*} [Fintype α] [Fintype β]
    (g : α → β) (f : α → ℝ) :
    ∑ a : α, f a =
      ∑ b : β, ∑ a : α, @ite ℝ (g a = b) (Classical.propDecidable _) (f a) 0 := by
  classical
  rw [← Fintype.sum_fiberwise g f]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_subtype (Finset.univ.filter fun a ↦ g a = b)
    (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f,
    Finset.sum_filter]

/-- Exact identity for the stage-`i` distorted measure of `stageSet a₀ I i` when `0 < θ i`:
`P_{i+1}(B_i) = (1 - θ_i)⁻¹ * E_{i-1}[max 0 (α_i - θ_i)]`. -/
theorem distortSetMeas_stageSet_eq_inv_one_sub_mul {Λ : Type*} [Fintype Λ]
    (a₀ : Λ → D) (I : Λ → (Ideal D)⁰) {θ : Fin (stageCount I) → ℝ}
    (hθ : ∀ j, θ j ∈ Set.Icc 0 (1 / 2)) {i : Fin (stageCount I)} (hθi : 0 < θ i) :
    distortSetMeas a₀ I θ i.succ (stageSet a₀ I i) =
      (1 - θ i)⁻¹ *
        distortExp a₀ I θ i.castSucc
          (fun z ↦ max 0 (stageAlpha a₀ I i (quotProj I i.1 z) - θ i)) := by
  classical
  have hftQ : Fintype (D ⧸ (coveringLcm I : Ideal D)) := @Fintype.ofFinite _ (quot_finite_loc _)
  have hft1 : Fintype (D ⧸ (stageModulus I (i.1 + 1) : Ideal D)) :=
    @Fintype.ofFinite _ (quot_finite_loc _)
  have hft0 : Fintype (D ⧸ (stageModulus I i.1 : Ideal D)) :=
    @Fintype.ofFinite _ (quot_finite_loc _)
  have h1θ : 0 < 1 - θ i := by linarith [(hθ i).2]
  let B := Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) '' stageSet a₀ I i
  have hper := mem_mk_image_iff_quotProj I (i.1 + 1) (isPeriodicMod_stageSet a₀ I i)
  have hsum_y : distortSetMeas a₀ I θ i.succ (stageSet a₀ I i) =
      ∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
        @ite ℝ (y ∈ B) (Classical.propDecidable _) (distortMeas a₀ I θ i.succ y) 0 := by
    rw [distortSetMeas_eq_sum, sum_fiberwise_ite_loc (quotProj I (i.1 + 1))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ B
    · simp only [hy, ↓reduceIte]
      have hcongr : (∑ z : D ⧸ (coveringLcm I : Ideal D),
          if quotProj I (i.1 + 1) z = y then
            if z ∈ Ideal.Quotient.mk (coveringLcm I : Ideal D) '' stageSet a₀ I i then
              distortExtMeas a₀ I θ i.succ z else 0 else 0) =
          ∑ z : D ⧸ (coveringLcm I : Ideal D),
            if quotProj I (i.1 + 1) z = y then distortExtMeas a₀ I θ i.succ z else 0 := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        split_ifs with hz1 hz2
        · rfl
        · exact absurd ((hper z).mpr (hz1.symm ▸ hy)) hz2
        · rfl
      rw [hcongr]
      simpa only [Fin.val_succ] using sum_distortExtMeas_quotFiber_eq a₀ I θ i.succ y
    · simp only [hy, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      split_ifs with hz1 hz2
      · exact absurd ((hper z).mp hz2) (hz1.symm ▸ hy)
      · rfl
      · rfl
  rw [hsum_y, sum_fiberwise_ite_loc (stageProj I i)]
  have hfib_x : ∀ x : D ⧸ (stageModulus I i.1 : Ideal D),
      (∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
        @ite ℝ (stageProj I i y = x) (Classical.propDecidable _)
          (@ite ℝ (y ∈ B) (Classical.propDecidable _) (distortMeas a₀ I θ i.succ y) 0) 0) =
        (1 - θ i)⁻¹ * (distortMeas a₀ I θ i.castSucc x * max 0 (stageAlpha a₀ I i x - θ i)) := by
    intro x
    by_cases hle : stageAlpha a₀ I i x ≤ θ i
    · have hzero : ∀ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
          (if stageProj I i y = x then if y ∈ B then distortMeas a₀ I θ i.succ y else 0 else 0) =
            0 := fun y ↦ by
        split_ifs with h1 h2
        · rw [distortMeas_succ, stageFactor_def]
          have h1' : stageAlpha a₀ I i (stageProj I i y) ≤ θ i := h1 ▸ hle
          have h2' : y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) ''
              stageSet a₀ I i := h2
          simp only [h1', h2', ↓reduceIte, zero_mul]
        · rfl
        · rfl
      rw [Finset.sum_eq_zero (fun y _ ↦ hzero y), max_eq_left (by linarith), mul_zero, mul_zero]
    · have hαpos : 0 < stageAlpha a₀ I i x := lt_of_le_of_lt (hθ i).1 (not_le.mp hle)
      let c := ((stageAlpha a₀ I i x - θ i) / (stageAlpha a₀ I i x * (1 - θ i))) *
        (distortMeas a₀ I θ i.castSucc x /
          ((stagePrime I i).asIdeal.absNorm ^ stageExp I i : ℝ))
      have hcongr : (∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
          if stageProj I i y = x then if y ∈ B then distortMeas a₀ I θ i.succ y else 0 else 0) =
          ∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
            if stageProj I i y = x ∧ y ∈ B then c else 0 := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases h1 : stageProj I i y = x <;> by_cases h2 : y ∈ B <;>
          simp only [h1, h2, and_self, and_true, and_false, ↓reduceIte]
        rw [distortMeas_succ, stageFactor_def, h1]
        have h2' : y ∈ Ideal.Quotient.mk (stageModulus I (i.1 + 1) : Ideal D) ''
            stageSet a₀ I i := h2
        simp only [hle, h2', ↓reduceIte, c]
      have hcnt : (∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
          if stageProj I i y = x ∧ y ∈ B then c else 0) =
          (Nat.card {y // stageProj I i y = x ∧ y ∈ B} : ℝ) * c := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul]
      rw [hcongr, hcnt, (card_stageFiber_inter_and_compl a₀ I i x).1, max_eq_right (by linarith)]
      dsimp only [c]
      field_simp [hαpos.ne', h1θ.ne', (stageFiber_norm_pos_loc I i).ne']
  have hsum_x : (∑ x : D ⧸ (stageModulus I i.1 : Ideal D),
      ∑ y : D ⧸ (stageModulus I (i.1 + 1) : Ideal D),
        @ite ℝ (stageProj I i y = x) (Classical.propDecidable _)
          (@ite ℝ (y ∈ B) (Classical.propDecidable _) (distortMeas a₀ I θ i.succ y) 0) 0) =
      (1 - θ i)⁻¹ * ∑ x : D ⧸ (stageModulus I i.1 : Ideal D),
        distortMeas a₀ I θ i.castSucc x * max 0 (stageAlpha a₀ I i x - θ i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ hfib_x x
  rw [hsum_x]
  congr 1
  symm
  exact @distortExp_comp_quotProj_eq_sum _ _ _ _ _ _ a₀ I θ i.castSucc
    (fun x ↦ max 0 (stageAlpha a₀ I i x - θ i)) hft0

/-- Combined `k`-th moment distortion bound (`k ≥ 2`) under `IsAxiomA D 1`:
combining `posPart_sub_le_rpow_mul` and `stageMoment_kth_le_log_pow` bounds the stage-`i`
distorted error `P_{i+1}(B_i)` by
`C * s^k * (log q_i)^{2^k - 1} / (q_i^k * a(q_i)^{k - 1})`. -/
theorem distortSetMeas_stageSet_le_kth_log_pow
    (hA : IsAxiomA D 1) {a : ℝ → ℝ} (ha_pos : ∀ q ≥ (2 : ℝ), 0 < a q)
    (ha_sum : Summable fun P : HeightOneSpectrum D ↦
      a (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ))
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ C > 0, ∀ {Λ : Type*} [Fintype Λ] (a₀ : Λ → D) (I : Λ → (Ideal D)⁰)
      (θ : Fin (stageCount I) → ℝ) {s : ℕ},
      coveringMultiplicity I ≤ s → (∀ j, θ j ∈ Set.Icc 0 (1 / 2)) →
      ∀ (i : Fin (stageCount I)),
        (∀ j : Fin (stageCount I), j.1 < i.1 →
          θ j = 0 ∨ ((1 - θ j)⁻¹ = 1 + a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ∧
            a (Ideal.absNorm (stagePrime I j).asIdeal : ℝ) ≤ 1)) →
        0 < θ i →
        (1 - θ i)⁻¹ = 1 + a (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) →
        a (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ≤ 1 →
        distortSetMeas a₀ I θ i.succ (stageSet a₀ I i) ≤
          C * (s : ℝ) ^ k * (Real.log (Ideal.absNorm (stagePrime I i).asIdeal : ℝ)) ^ (2 ^ k - 1) /
            ((Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ^ k *
              a (Ideal.absNorm (stagePrime I i).asIdeal : ℝ) ^ (k - 1)) := by
  obtain ⟨C₀, hC₀, hmom⟩ := stageMoment_kth_le_log_pow hA (fun q hq ↦ (ha_pos q hq).le) ha_sum
    (by omega : 1 ≤ k)
  let Ck : ℝ := (k - 1 : ℝ) ^ (k - 1) / (k : ℝ) ^ k
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hCk_pos : 0 < Ck := div_pos (pow_pos hk1_pos _) (pow_pos hk_pos _)
  refine ⟨(2 : ℝ) ^ k * Ck * C₀, by positivity, ?_⟩
  intro Λ _ a₀ I θ s hmult hθ i hθ_cond hθi hinv_i ha_i1
  let q_i : ℝ := (Ideal.absNorm (stagePrime I i).asIdeal : ℝ)
  have hq_i : 2 ≤ q_i := two_le_absNorm_asIdeal_real (stagePrime I i)
  have ha_i_pos : 0 < a q_i := ha_pos q_i hq_i
  have h1θi_pos : 0 < 1 - θ i := by linarith [(hθ i).2]
  have hθi_eq : θ i = a q_i / (1 + a q_i) := by
    have h1 : (1 - θ i) * (1 + a q_i) = 1 := by
      rw [← hinv_i, mul_inv_cancel₀ h1θi_pos.ne']
    have h2 : θ i * (1 + a q_i) = a q_i := by linarith
    exact eq_div_of_mul_eq (by linarith) h2
  have hcoef_le : (1 - θ i)⁻¹ * ((θ i) ^ (k - 1))⁻¹ ≤ (2 : ℝ) ^ k / (a q_i) ^ (k - 1) := by
    rw [hinv_i, hθi_eq, div_pow, inv_div]
    have hpow_le : (1 + a q_i) ^ k ≤ (2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    have hk_sub : (1 + a q_i) * ((1 + a q_i) ^ (k - 1) / (a q_i) ^ (k - 1)) =
        (1 + a q_i) ^ k / (a q_i) ^ (k - 1) := by
      have hpow_k : (1 + a q_i) * (1 + a q_i) ^ (k - 1) = (1 + a q_i) ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [mul_div_assoc', hpow_k]
    rw [hk_sub]
    exact div_le_div_of_nonneg_right hpow_le (pow_nonneg ha_i_pos.le _)
  have hpt : ∀ z, max 0 (stageAlpha a₀ I i (quotProj I i.1 z) - θ i) ≤
      (Ck / (θ i) ^ (k - 1)) * (stageAlpha a₀ I i (quotProj I i.1 z) ^ k) := fun z ↦ by
    calc max 0 (stageAlpha a₀ I i (quotProj I i.1 z) - θ i)
        ≤ Ck * stageAlpha a₀ I i (quotProj I i.1 z) ^ k / (θ i) ^ (k - 1) :=
          posPart_sub_le_rpow_mul hk (stageAlpha_nonneg a₀ I i _) hθi
      _ = (Ck / (θ i) ^ (k - 1)) * (stageAlpha a₀ I i (quotProj I i.1 z) ^ k) := by ring
  have hexp_le : distortExp a₀ I θ i.castSucc
      (fun z ↦ max 0 (stageAlpha a₀ I i (quotProj I i.1 z) - θ i)) ≤
      (Ck / (θ i) ^ (k - 1)) *
        distortExp a₀ I θ i.castSucc (fun z ↦ stageAlpha a₀ I i (quotProj I i.1 z) ^ k) := by
    rw [← distortExp_const_mul]
    exact distortExp_mono a₀ I hθ i.castSucc hpt
  have hmom_i := hmom a₀ I θ hmult hθ i hθ_cond
  have hmom_nn : 0 ≤ distortExp a₀ I θ i.castSucc
      (fun z ↦ stageAlpha a₀ I i (quotProj I i.1 z) ^ k) := by
    have h0 : distortExp a₀ I θ i.castSucc (fun _ ↦ (0 : ℝ)) = 0 := by
      simpa only [zero_mul] using distortExp_const_mul a₀ I θ i.castSucc 0 (fun _ ↦ (0 : ℝ))
    exact h0 ▸ distortExp_mono a₀ I hθ i.castSucc
      (fun z ↦ pow_nonneg (stageAlpha_nonneg a₀ I i _) k)
  rw [distortSetMeas_stageSet_eq_inv_one_sub_mul a₀ I hθ hθi]
  calc (1 - θ i)⁻¹ * distortExp a₀ I θ i.castSucc
          (fun z ↦ max 0 (stageAlpha a₀ I i (quotProj I i.1 z) - θ i))
      ≤ (1 - θ i)⁻¹ * ((Ck / (θ i) ^ (k - 1)) *
          distortExp a₀ I θ i.castSucc (fun z ↦ stageAlpha a₀ I i (quotProj I i.1 z) ^ k)) :=
        mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr h1θi_pos.le)
    _ = ((1 - θ i)⁻¹ * ((θ i) ^ (k - 1))⁻¹) * Ck *
          distortExp a₀ I θ i.castSucc (fun z ↦ stageAlpha a₀ I i (quotProj I i.1 z) ^ k) := by
        ring
    _ ≤ ((2 : ℝ) ^ k / (a q_i) ^ (k - 1)) * Ck *
          (C₀ * (s : ℝ) ^ k * (Real.log q_i) ^ (2 ^ k - 1) / q_i ^ k) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hcoef_le hCk_pos.le) hmom_i hmom_nn ?_
        exact mul_nonneg (div_nonneg (by positivity) (pow_nonneg ha_i_pos.le _)) hCk_pos.le
    _ = ((2 : ℝ) ^ k * Ck * C₀) * (s : ℝ) ^ k * (Real.log q_i) ^ (2 ^ k - 1) /
          (q_i ^ k * a q_i ^ (k - 1)) := by ring

end AnalyticMomentBounds

end MomentGrowth

/-! ### Prime-sum summability dichotomy under `IsAxiomA D 1` -/

section PrimeSumDichotomy

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Under Axiom A with critical exponent `1`, the prime-reciprocal series `∑_P N(P)⁻¹`
diverges. -/
theorem not_summable_inv_absNorm_of_isAxiomA_one (hA : IsAxiomA D 1) :
    ¬ Summable fun P : HeightOneSpectrum D ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := by
  intro hsum
  let S : ℝ := ∑' P : HeightOneSpectrum D, (Ideal.absNorm P.asIdeal : ℝ)⁻¹
  have hle : ∀ x : ℝ, primeSummatory D (fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹) x ≤ S := by
    intro x
    rw [primeSummatory_apply]
    exact hsum.sum_le_tsum (primesLE D x) fun _ _ ↦ by positivity
  have htend := hA.tendsto_primeSummatory_inv_rpow_sub_log_log
  have hdiff : Tendsto (fun x ↦ primeSummatory D (fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹) x -
      Real.log (Real.log x)) atTop (𝓝 (mertensConstantRho D 1)) := by
    simpa only [Real.rpow_one] using htend
  have h1 : ∀ᶠ x : ℝ in atTop, mertensConstantRho D 1 - 1 ≤
      primeSummatory D (fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹) x - Real.log (Real.log x) := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff 1 zero_lt_one
    refine eventually_atTop.mpr ⟨N, fun x hx ↦ ?_⟩
    have hdist := hN x hx
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hloglog : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have h2 : ∀ᶠ x : ℝ in atTop, S + 2 - mertensConstantRho D 1 < Real.log (Real.log x) :=
    hloglog.eventually_gt_atTop (S + 2 - mertensConstantRho D 1)
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  linarith [hle x]

private lemma primesLE_exp_subset_biUnion [DecidableEq (HeightOneSpectrum D)]
    {N : ℕ} (hN : 3 ≤ N) :
    primesLE D (Real.exp N) ⊆ primesLE D (Real.exp 3) ∪
      (Finset.Ico 3 N).biUnion (fun m ↦ primesLE D (Real.exp (m + 1)) \
        primesLE D (Real.exp m)) := by
  induction N, hN using Nat.le_induction with
  | base => exact Finset.subset_union_left
  | succ N hN ih =>
    intro P hP
    by_cases hPm : P ∈ primesLE D (Real.exp N)
    · rcases Finset.mem_union.mp (ih hPm) with h1 | h2
      · exact Finset.mem_union_left _ h1
      · obtain ⟨m, hm, hmP⟩ := Finset.mem_biUnion.mp h2
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, ?_, hmP⟩)
        rw [Finset.mem_Ico] at hm ⊢
        exact ⟨hm.1, Nat.lt_succ_of_lt hm.2⟩
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨N, ?_, ?_⟩)
      · exact Finset.mem_Ico.mpr ⟨hN, Nat.lt_succ_self N⟩
      · rw [Finset.mem_sdiff]
        exact ⟨by simpa only [Nat.cast_add, Nat.cast_one] using hP, hPm⟩

private lemma sum_primesLE_exp_shell_le [DecidableEq (HeightOneSpectrum D)]
    {C γ : ℝ} (hC0 : 0 < C)
    (hC : ∀ x : ℝ, 2 ≤ x → (primeCount D x : ℝ) ≤ C * (x / Real.log x))
    (hγ : γ < 0) {m : ℕ} (hm : 3 ≤ m) :
    ∑ P ∈ primesLE D (Real.exp (m + 1)) \ primesLE D (Real.exp m),
        (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ γ / (Ideal.absNorm P.asIdeal : ℝ) ≤
      C * Real.exp 1 * (m : ℝ) ^ (γ - 1) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hterm : ∀ P ∈ primesLE D (Real.exp (m + 1)) \ primesLE D (Real.exp m),
      (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ γ / (Ideal.absNorm P.asIdeal : ℝ) ≤
        (m : ℝ) ^ γ / Real.exp m := fun P hP ↦ by
    rw [Finset.mem_sdiff, mem_primesLE, mem_primesLE, not_le] at hP
    have hlogm : (m : ℝ) < Real.log (Ideal.absNorm P.asIdeal : ℝ) := by
      have hpos : (0 : ℝ) < Ideal.absNorm P.asIdeal := lt_trans (Real.exp_pos m) hP.2
      rw [Real.lt_log_iff_exp_lt hpos]; exact hP.2
    have hrpow_le := Real.rpow_le_rpow_of_nonpos hm_pos hlogm.le hγ.le
    have hinv_le : ((Ideal.absNorm P.asIdeal : ℝ))⁻¹ ≤ (Real.exp m)⁻¹ :=
      inv_anti₀ (Real.exp_pos m) hP.2.le
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul hrpow_le hinv_le (by positivity) (Real.rpow_nonneg hm_pos.le γ)
  have hcard_le : ((primesLE D (Real.exp (m + 1)) \ primesLE D (Real.exp m)).card : ℝ) ≤
      (primeCount D (Real.exp (m + 1)) : ℝ) := by
    rw [primeCount_def]; exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp (m + 1) := by
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith [Real.add_one_le_exp ((m : ℝ) + 1)]
  have hpi_le : (primeCount D (Real.exp (m + 1)) : ℝ) ≤ C * (Real.exp (m + 1) / (m + 1 : ℝ)) := by
    simpa only [Real.log_exp] using hC (Real.exp (m + 1)) hexp_ge2
  calc ∑ P ∈ primesLE D (Real.exp (m + 1)) \ primesLE D (Real.exp m),
        (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ γ / (Ideal.absNorm P.asIdeal : ℝ)
      ≤ ∑ _P ∈ primesLE D (Real.exp (m + 1)) \ primesLE D (Real.exp m),
          (m : ℝ) ^ γ / Real.exp m := Finset.sum_le_sum hterm
    _ = ((primesLE D (Real.exp (m + 1)) \ primesLE D (Real.exp m)).card : ℝ) *
          ((m : ℝ) ^ γ / Real.exp m) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C * (Real.exp (m + 1) / (m + 1 : ℝ))) * ((m : ℝ) ^ γ / Real.exp m) :=
        mul_le_mul_of_nonneg_right (hcard_le.trans hpi_le) (by positivity)
    _ = C * (Real.exp (m + 1) / Real.exp m) * ((m : ℝ) ^ γ / (m + 1 : ℝ)) := by ring
    _ ≤ C * Real.exp 1 * ((m : ℝ) ^ γ / (m : ℝ)) := by
        have hexp1 : Real.exp ((m : ℝ) + 1) / Real.exp m = Real.exp 1 := by
          rw [Real.exp_add, mul_div_cancel_left₀ _ (Real.exp_ne_zero m)]
        have hm1 : (m : ℝ) ^ γ / (m + 1 : ℝ) ≤ (m : ℝ) ^ γ / (m : ℝ) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hm_pos.le γ) hm_pos (by linarith)
        rw [hexp1]
        exact mul_le_mul_of_nonneg_left hm1 (mul_nonneg hC0.le (Real.exp_pos 1).le)
    _ = C * Real.exp 1 * (m : ℝ) ^ (γ - 1) := by rw [Real.rpow_sub_one hm_pos.ne']

/-- Prime-sum summability dichotomy under `IsAxiomA D 1`:
`∑_P (log N(P))^γ / N(P)` is summable if and only if `γ < 0`. -/
theorem summable_log_rpow_div_absNorm_iff (hA : IsAxiomA D 1) (γ : ℝ) :
    Summable (fun P : HeightOneSpectrum D ↦
      (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ γ / (Ideal.absNorm P.asIdeal : ℝ)) ↔
      γ < 0 := by
  classical
  let f : HeightOneSpectrum D → ℝ := fun P ↦
    (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ γ / (Ideal.absNorm P.asIdeal : ℝ)
  have hf_nn : ∀ P, 0 ≤ f P := fun P ↦ by
    have h2 := two_le_absNorm_asIdeal_real P
    have hlog : 0 ≤ Real.log (Ideal.absNorm P.asIdeal : ℝ) := Real.log_nonneg (by linarith)
    exact div_nonneg (Real.rpow_nonneg hlog γ) (Nat.cast_nonneg _)
  constructor
  · intro hf_sum
    change Summable f at hf_sum
    by_contra hnot
    push Not at hnot
    let T : Finset (HeightOneSpectrum D) := primesLE D (Real.exp 1)
    have hT_comp : Summable (f ∘ (↑) : ↑(T : Set (HeightOneSpectrum D))ᶜ → ℝ) :=
      (T.summable_compl_iff (f := f)).mpr hf_sum
    let g : HeightOneSpectrum D → ℝ := fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹
    have hg_comp : Summable (g ∘ (↑) : ↑(T : Set (HeightOneSpectrum D))ᶜ → ℝ) := by
      refine hT_comp.of_nonneg_of_le (fun P ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) (fun P ↦ ?_)
      have hP : (P : HeightOneSpectrum D) ∉ T := P.2
      rw [mem_primesLE, not_le] at hP
      have hlog1 : 1 ≤ Real.log (Ideal.absNorm (P : HeightOneSpectrum D).asIdeal : ℝ) := by
        have hpos : (0 : ℝ) < Ideal.absNorm (P : HeightOneSpectrum D).asIdeal :=
          lt_trans (Real.exp_pos 1) hP
        exact ((Real.lt_log_iff_exp_lt hpos).mpr hP).le
      have hrpow : 1 ≤ (Real.log (Ideal.absNorm (P : HeightOneSpectrum D).asIdeal : ℝ)) ^ γ :=
        Real.one_le_rpow hlog1 hnot
      dsimp only [Function.comp_apply, f, g]
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hrpow (Nat.cast_nonneg _)
    exact not_summable_inv_absNorm_of_isAxiomA_one hA ((T.summable_compl_iff (f := g)).mp hg_comp)
  · intro hγ
    obtain ⟨C, hC0, hC⟩ := (hasPrimeIdealUpper_of_isAxiomA hA).exists_bound_ge_two
    let a_seq : ℕ → ℝ := fun m ↦ C * Real.exp 1 * (m : ℝ) ^ (γ - 1)
    have ha_sum : Summable a_seq :=
      (Real.summable_nat_rpow.mpr (by linarith : γ - 1 < -1)).mul_left (C * Real.exp 1)
    let B : ℝ := (∑ P ∈ primesLE D (Real.exp 3), f P) + ∑' m : ℕ, a_seq m
    refine summable_of_sum_le (c := B) hf_nn fun s ↦ ?_
    let M : ℕ := max 3 (s.sup fun P ↦ Ideal.absNorm P.asIdeal)
    have hM3 : 3 ≤ M := le_max_left 3 _
    have hs_sub : s ⊆ primesLE D (Real.exp M) := fun P hP ↦ by
      rw [mem_primesLE]
      have hPM : Ideal.absNorm P.asIdeal ≤ M :=
        (Finset.le_sup (f := fun P : HeightOneSpectrum D ↦ Ideal.absNorm P.asIdeal) hP).trans
          (le_max_right 3 _)
      have hcast : (Ideal.absNorm P.asIdeal : ℝ) ≤ M := by exact_mod_cast hPM
      linarith [Real.add_one_le_exp (M : ℝ)]
    have ha_nn : ∀ m : ℕ, 0 ≤ a_seq m := fun m ↦ mul_nonneg
      (mul_nonneg hC0.le (Real.exp_pos 1).le) (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    have hsum_union_le : ∀ s₁ s₂ : Finset (HeightOneSpectrum D),
        ∑ P ∈ s₁ ∪ s₂, f P ≤ (∑ P ∈ s₁, f P) + (∑ P ∈ s₂, f P) := fun s₁ s₂ ↦ by
      have h0 : 0 ≤ ∑ P ∈ s₁ ∩ s₂, f P := Finset.sum_nonneg fun P _ ↦ hf_nn P
      linarith [Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)]
    have hsum_biUnion_le : ∀ (u : Finset ℕ) (g : ℕ → Finset (HeightOneSpectrum D)),
        ∑ P ∈ u.biUnion g, f P ≤ ∑ m ∈ u, ∑ P ∈ g m, f P := fun u g ↦ by
      induction u using Finset.induction_on with
      | empty => simp
      | insert a u ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        exact (hsum_union_le _ _).trans (add_le_add_right ih _)
    calc ∑ P ∈ s, f P
        ≤ ∑ P ∈ primesLE D (Real.exp M), f P :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun P _ _ ↦ hf_nn P
      _ ≤ ∑ P ∈ primesLE D (Real.exp 3) ∪
            (Finset.Ico 3 M).biUnion (fun m ↦ primesLE D (Real.exp (m + 1)) \
              primesLE D (Real.exp m)), f P :=
          Finset.sum_le_sum_of_subset_of_nonneg (primesLE_exp_subset_biUnion hM3)
            fun P _ _ ↦ hf_nn P
      _ ≤ (∑ P ∈ primesLE D (Real.exp 3), f P) +
            ∑ P ∈ (Finset.Ico 3 M).biUnion (fun m ↦ primesLE D (Real.exp (m + 1)) \
              primesLE D (Real.exp m)), f P := hsum_union_le _ _
      _ ≤ (∑ P ∈ primesLE D (Real.exp 3), f P) +
            ∑ m ∈ Finset.Ico 3 M,
              ∑ P ∈ primesLE D (Real.exp (m + 1)) \ primesLE D (Real.exp m), f P :=
          add_le_add_right (hsum_biUnion_le _ _) _
      _ ≤ (∑ P ∈ primesLE D (Real.exp 3), f P) + ∑ m ∈ Finset.Ico 3 M, a_seq m :=
          add_le_add_right (Finset.sum_le_sum fun m hm ↦
            sum_primesLE_exp_shell_le hC0 hC hγ (Finset.mem_Ico.mp hm).1) _
      _ ≤ B := add_le_add_right (ha_sum.sum_le_tsum (Finset.Ico 3 M) fun m _ ↦ ha_nn m) _

/-- Summability characterization for the `k`-th moment prime sum (`k ≥ 2`) under `IsAxiomA D 1`:
for `a(q) ≍ (log q)^β / q`,
`∑_P (log N(P))^{2^k - 1} / (N(P)^k * a(N(P))^{k - 1}) < ∞ ↔ (2^k - 1) / (k - 1) < β`. -/
theorem summable_moment_scheme_iff
    (hA : IsAxiomA D 1) {k : ℕ} (hk : 2 ≤ k) {β : ℝ} {a : ℝ → ℝ}
    (ha_pos : ∀ q ≥ (2 : ℝ), 0 < a q)
    (ha_asymp : ∃ c₁ c₂, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ᶠ q : ℝ in atTop,
        c₁ * ((Real.log q) ^ β / q) ≤ a q ∧ a q ≤ c₂ * ((Real.log q) ^ β / q)) :
    Summable (fun P : HeightOneSpectrum D ↦
      (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ (2 ^ k - 1) /
        ((Ideal.absNorm P.asIdeal : ℝ) ^ k * a (Ideal.absNorm P.asIdeal : ℝ) ^ (k - 1))) ↔
      ((2 : ℝ) ^ k - 1) / ((k : ℝ) - 1) < β := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hEv⟩ := ha_asymp
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hEv
  let X : ℝ := max X₀ 2
  let T : Finset (HeightOneSpectrum D) := primesLE D X
  let γ : ℝ := ((2 : ℝ) ^ k - 1) - β * ((k : ℝ) - 1)
  let f : HeightOneSpectrum D → ℝ := fun P ↦
    (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ (2 ^ k - 1) /
      ((Ideal.absNorm P.asIdeal : ℝ) ^ k * a (Ideal.absNorm P.asIdeal : ℝ) ^ (k - 1))
  let g : HeightOneSpectrum D → ℝ := fun P ↦
    (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ γ / (Ideal.absNorm P.asIdeal : ℝ)
  have hf_nn : ∀ P, 0 ≤ f P := fun P ↦ by
    have h2 := two_le_absNorm_asIdeal_real P
    have hlog := Real.log_nonneg (by linarith : (1 : ℝ) ≤ Ideal.absNorm P.asIdeal)
    have ha := (ha_pos _ h2).le
    dsimp only [f]
    positivity
  have hg_nn : ∀ P, 0 ≤ g P := fun P ↦ by
    have h2 := two_le_absNorm_asIdeal_real P
    have hlog := Real.log_nonneg (by linarith : (1 : ℝ) ≤ Ideal.absNorm P.asIdeal)
    dsimp only [g]
    exact div_nonneg (Real.rpow_nonneg hlog γ) (Nat.cast_nonneg _)
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hcomp : ∀ P : ↑(T : Set (HeightOneSpectrum D))ᶜ,
      (c₂ ^ (k - 1))⁻¹ * g P ≤ f P ∧ f P ≤ (c₁ ^ (k - 1))⁻¹ * g P := by
    intro ⟨P, hP⟩
    have hPX : X < (Ideal.absNorm P.asIdeal : ℝ) := by
      have hP' : P ∉ T := hP
      rwa [mem_primesLE, not_le] at hP'
    have hqX₀ : X₀ ≤ (Ideal.absNorm P.asIdeal : ℝ) := (le_max_left X₀ 2).trans hPX.le
    have hq2 : (2 : ℝ) ≤ Ideal.absNorm P.asIdeal := two_le_absNorm_asIdeal_real P
    let q : ℝ := (Ideal.absNorm P.asIdeal : ℝ)
    have hq_pos : 0 < q := by linarith
    have hlog_pos : 0 < Real.log q := Real.log_pos (by linarith)
    have ha_bd := hX₀ q hqX₀
    have ha_pos_q : 0 < a q := ha_pos q hq2
    have hpow_bd1 : c₁ ^ (k - 1) * ((Real.log q) ^ β / q) ^ (k - 1) ≤ (a q) ^ (k - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) ha_bd.1 (k - 1)
    have hpow_bd2 : (a q) ^ (k - 1) ≤ c₂ ^ (k - 1) * ((Real.log q) ^ β / q) ^ (k - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ ha_pos_q.le ha_bd.2 (k - 1)
    have hq_pow : q ^ k * ((Real.log q) ^ β / q) ^ (k - 1) =
        q * (Real.log q) ^ (β * ((k : ℝ) - 1)) := by
      have hqk : q ^ k = q ^ (k - 1) * q := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hlog_pow : ((Real.log q) ^ β) ^ (k - 1) = (Real.log q) ^ (β * ((k : ℝ) - 1)) := by
        rw [← Real.rpow_natCast ((Real.log q) ^ β) (k - 1), ← Real.rpow_mul hlog_pos.le, hk1_cast]
      rw [div_pow, hqk, hlog_pow]
      field_simp [hq_pos.ne']
    have hlog_γ : (Real.log q) ^ (2 ^ k - 1) / (Real.log q) ^ (β * ((k : ℝ) - 1)) =
        (Real.log q) ^ γ := by
      have h2k_cast : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow k 2 (by norm_num)), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one]
      rw [← Real.rpow_natCast (Real.log q) (2 ^ k - 1), h2k_cast, ← Real.rpow_sub hlog_pos]
    have hfg_eq : (Real.log q) ^ (2 ^ k - 1) / (q ^ k * ((Real.log q) ^ β / q) ^ (k - 1)) =
        g P := by
      rw [hq_pow]
      dsimp only [g, q]
      rw [← div_div, div_right_comm, hlog_γ]
    have hdenom1_pos : 0 < c₁ ^ (k - 1) * (q ^ k * ((Real.log q) ^ β / q) ^ (k - 1)) := by
      rw [hq_pow]
      exact mul_pos (pow_pos hc₁ _) (mul_pos hq_pos (Real.rpow_pos_of_pos hlog_pos _))
    have hdenom2_pos : 0 < c₂ ^ (k - 1) * (q ^ k * ((Real.log q) ^ β / q) ^ (k - 1)) := by
      rw [hq_pow]
      exact mul_pos (pow_pos hc₂ _) (mul_pos hq_pos (Real.rpow_pos_of_pos hlog_pos _))
    have ha_denom_pos : 0 < q ^ k * (a q) ^ (k - 1) :=
      mul_pos (pow_pos hq_pos k) (pow_pos ha_pos_q _)
    have hden_le1 : c₁ ^ (k - 1) * (q ^ k * ((Real.log q) ^ β / q) ^ (k - 1)) ≤
        q ^ k * (a q) ^ (k - 1) := by
      calc c₁ ^ (k - 1) * (q ^ k * ((Real.log q) ^ β / q) ^ (k - 1))
          = q ^ k * (c₁ ^ (k - 1) * ((Real.log q) ^ β / q) ^ (k - 1)) := by ring
        _ ≤ q ^ k * (a q) ^ (k - 1) := mul_le_mul_of_nonneg_left hpow_bd1 (pow_nonneg hq_pos.le k)
    have hden_le2 : q ^ k * (a q) ^ (k - 1) ≤
        c₂ ^ (k - 1) * (q ^ k * ((Real.log q) ^ β / q) ^ (k - 1)) := by
      calc q ^ k * (a q) ^ (k - 1)
          ≤ q ^ k * (c₂ ^ (k - 1) * ((Real.log q) ^ β / q) ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left hpow_bd2 (pow_nonneg hq_pos.le k)
        _ = c₂ ^ (k - 1) * (q ^ k * ((Real.log q) ^ β / q) ^ (k - 1)) := by ring
    constructor
    · calc (c₂ ^ (k - 1))⁻¹ * g P
          = (Real.log q) ^ (2 ^ k - 1) /
              (c₂ ^ (k - 1) * (q ^ k * ((Real.log q) ^ β / q) ^ (k - 1))) := by
            rw [← hfg_eq]
            ring
        _ ≤ (Real.log q) ^ (2 ^ k - 1) / (q ^ k * (a q) ^ (k - 1)) :=
            div_le_div_of_nonneg_left (pow_nonneg hlog_pos.le _) ha_denom_pos hden_le2
    · calc (Real.log q) ^ (2 ^ k - 1) / (q ^ k * (a q) ^ (k - 1))
          ≤ (Real.log q) ^ (2 ^ k - 1) /
              (c₁ ^ (k - 1) * (q ^ k * ((Real.log q) ^ β / q) ^ (k - 1))) :=
            div_le_div_of_nonneg_left (pow_nonneg hlog_pos.le _) hdenom1_pos hden_le1
        _ = (c₁ ^ (k - 1))⁻¹ * g P := by
            rw [← hfg_eq]
            ring
  have heqv : Summable f ↔ Summable g := by
    rw [← T.summable_compl_iff (f := f), ← T.summable_compl_iff (f := g)]
    constructor
    · intro hfT
      have hsc : Summable (fun P : ↑(T : Set (HeightOneSpectrum D))ᶜ ↦ c₂ ^ (k - 1) * f P) :=
        hfT.mul_left (c₂ ^ (k - 1))
      refine hsc.of_nonneg_of_le (fun P ↦ hg_nn P.1) (fun P ↦ ?_)
      have hle := mul_le_mul_of_nonneg_left (hcomp P).1 (pow_nonneg hc₂.le (k - 1))
      rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (k - 1) hc₂.ne'), one_mul] at hle
    · intro hgT
      have hsc : Summable (fun P : ↑(T : Set (HeightOneSpectrum D))ᶜ ↦
          (c₁ ^ (k - 1))⁻¹ * g P) :=
        hgT.mul_left (c₁ ^ (k - 1))⁻¹
      exact hsc.of_nonneg_of_le (fun P ↦ hf_nn P.1) (fun P ↦ (hcomp P).2)
  have hγ_iff : γ < 0 ↔ ((2 : ℝ) ^ k - 1) / ((k : ℝ) - 1) < β := by
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    dsimp only [γ]
    rw [sub_lt_zero, div_lt_iff₀ hk1_pos]
  exact heqv.trans ((summable_log_rpow_div_absNorm_iff hA γ).trans hγ_iff)

end PrimeSumDichotomy

/-! ### Proposition 6.1: Higher-moment barrier -/

section HigherMomentBarrier

/-- The critical logarithmic exponent `(2^k - 1) / (k - 1)` arising from the `k`-th integer
moment distortion scheme. -/
noncomputable def momentExponent (k : ℕ) : ℝ :=
  ((2 : ℝ) ^ k - 1) / ((k : ℝ) - 1)

/-- Definitional expansion of `Papers.arxiv_2610_35139.momentExponent`. -/
theorem momentExponent_def (k : ℕ) :
    momentExponent k = ((2 : ℝ) ^ k - 1) / ((k : ℝ) - 1) := rfl

/-- For the second moment (`k = 2`), `momentExponent 2 = 3`. -/
theorem momentExponent_two : momentExponent 2 = 3 := by
  rw [momentExponent_def]
  norm_num

/-- For the third moment (`k = 3`), `momentExponent 3 = 7 / 2`. -/
theorem momentExponent_three : momentExponent 3 = 7 / 2 := by
  rw [momentExponent_def]
  norm_num

/-- For the fourth moment (`k = 4`), `momentExponent 4 = 5`. -/
theorem momentExponent_four : momentExponent 4 = 5 := by
  rw [momentExponent_def]
  norm_num

/-- The critical moment exponent `momentExponent` is strictly increasing on `{k : ℕ | 2 ≤ k}`. -/
theorem strictMonoOn_momentExponent : StrictMonoOn momentExponent {k : ℕ | 2 ≤ k} := by
  have hstep : ∀ k : ℕ, 2 ≤ k → momentExponent k < momentExponent (k + 1) := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hk_pos : (0 : ℝ) < k := by linarith
    rw [momentExponent_def, momentExponent_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      div_lt_div_iff₀ hk1_pos hk_pos]
    have hdiff : ((2 : ℝ) ^ (k + 1) - 1) * ((k : ℝ) - 1) - ((2 : ℝ) ^ k - 1) * k =
        (2 : ℝ) ^ k * ((k : ℝ) - 2) + 1 := by
      rw [pow_succ']
      ring
    have hpos : 0 < (2 : ℝ) ^ k * ((k : ℝ) - 2) + 1 := by
      have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hk2' : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith
      nlinarith
    linarith
  intro a ha b _ hab
  induction b, Nat.succ_le_of_lt hab using Nat.le_induction with
  | base => exact hstep a ha
  | succ m hm ih =>
    have ha2 : 2 ≤ a := ha
    have hm2 : 2 ≤ m := le_trans ha2 (Nat.le_of_succ_le hm)
    exact (ih hm2 (Nat.lt_of_succ_le hm)).trans (hstep m hm2)

/-- For every integer `k ≥ 2`, `3 ≤ momentExponent k`. -/
theorem three_le_momentExponent {k : ℕ} (hk : 2 ≤ k) : 3 ≤ momentExponent k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [momentExponent_two]
  · rw [← momentExponent_two]
    exact (strictMonoOn_momentExponent (by simp) hk hlt).le

/-- For every integer `k ≥ 3`, `3 < momentExponent k`. -/
theorem three_lt_momentExponent {k : ℕ} (hk : 3 ≤ k) : 3 < momentExponent k := by
  rw [← momentExponent_two]
  exact strictMonoOn_momentExponent (by simp) (show 2 ≤ k by omega) (show 2 < k by omega)

/-- **Higher-moment barrier**: under `IsAxiomA D 1`, for every higher integer moment `k ≥ 3`,
every exponent `β ≤ 3`, and every weight `a(q) ≍ (log q)^β / q`, the resulting `k`-th moment
prime sum diverges. -/
theorem higher_moment_barrier {D : Type*} [CommRing D] [IsDedekindDomain D]
    [Ring.HasFiniteQuotients D]
    (hA : IsAxiomA D 1) {k : ℕ} (hk : 3 ≤ k) {β : ℝ} (hβ : β ≤ 3) {a : ℝ → ℝ}
    (ha_pos : ∀ q ≥ (2 : ℝ), 0 < a q)
    (ha_asymp : ∃ c₁ c₂, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ᶠ q : ℝ in atTop,
        c₁ * ((Real.log q) ^ β / q) ≤ a q ∧ a q ≤ c₂ * ((Real.log q) ^ β / q)) :
    ¬ Summable fun P : HeightOneSpectrum D ↦
      (Real.log (Ideal.absNorm P.asIdeal : ℝ)) ^ (2 ^ k - 1) /
        ((Ideal.absNorm P.asIdeal : ℝ) ^ k * a (Ideal.absNorm P.asIdeal : ℝ) ^ (k - 1)) := by
  rw [summable_moment_scheme_iff hA (by omega : 2 ≤ k) ha_pos ha_asymp]
  have hlt := three_lt_momentExponent hk
  rw [momentExponent_def] at hlt
  linarith

end HigherMomentBarrier

end Papers.arxiv_2610_35139
