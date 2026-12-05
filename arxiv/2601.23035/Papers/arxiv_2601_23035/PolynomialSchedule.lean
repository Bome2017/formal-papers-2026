module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Vinh Thanh Ho, Huu Nhan Nguyen,
   "Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization",
   arXiv:2601.23035, https://arxiv.org/abs/2601.23035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_23035.Lyapunov

import Papers.arxiv_2601_23035.ParameterTable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Polynomial Tikhonov Schedules `1 / k ^ p` (`0 < p < 2`): Admissibility and `trigaGamma` Bounds

Formalization of schedule admissibility, `TrigaK0` verification from `TrigaK1` and `L * s < 1`,
and the stretched-exponential lower bound (`\eqref{upper-bound-gamma}`) on `trigaGamma` for
`ε_k = 1 / k ^ p` (`0 < p < 2`), from Samir Adly, Vinh Thanh Ho, and Huu Nhan Nguyen,
*Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization*
(`AHN_12-01-2026.tex`, `arXiv:2601.23035`),
Subsection 3.1 (lines 874–935).

## Main declarations

* `Papers.arxiv_2601_23035.isTikhonovSchedule_one_div_rpow`: admissibility of
  `k ↦ 1 / (k : ℝ) ^ p` for `0 < p`.
* `Papers.arxiv_2601_23035.trigaK0_one_div_rpow_of_trigaK1`,
  `Papers.arxiv_2601_23035.exists_trigaK0_one_div_rpow`: eventual satisfaction of `TrigaK0` from
  `TrigaK1` and from `L * s < 1` when `0 < p < 2`.
* `Papers.arxiv_2601_23035.trigaGamma_one_div_rpow_lower_bound`: stretched-exponential lower
  bound `\eqref{upper-bound-gamma}` on `trigaGamma` for `1 / k ^ p` with `0 < p < 2`.
* `Papers.arxiv_2601_23035.tendsto_trigaGamma_one_div_rpow_div_atTop`,
  `Papers.arxiv_2601_23035.tendsto_rpow_div_trigaGamma_one_div_rpow_zero`: superpolynomial
  growth of `γ_{k+1} / (k + 1) ^ ((2 + p) / 2)`.

## Source correspondence

Anchored to `AHN_12-01-2026.tex` (`arXiv:2601.23035`),
Subsection 3.1 (lines 874–935):
* Schedule verification and `(\mathcal{K}_0)` admissibility: `isTikhonovSchedule_one_div_rpow`,
  `trigaK0_one_div_rpow_of_trigaK1`, `exists_trigaK0_one_div_rpow`.
* `\eqref{upper-bound-gamma}` (lines 898–931): `trigaGamma_one_div_rpow_lower_bound`,
  `tendsto_trigaGamma_one_div_rpow_div_atTop`, `tendsto_rpow_div_trigaGamma_one_div_rpow_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_23035

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators

/-! ### Algebraic and asymptotic helpers for `1 / k ^ p` -/

section Helpers

/-- Positivity of `1 / k ^ p` for `k ≥ 1`. -/
theorem one_div_rpow_pos {p : ℝ} {k : ℕ} (hk : 1 ≤ k) : 0 < 1 / (k : ℝ) ^ p :=
  one_div_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) p)

/-- Nonnegativity of `1 / k ^ p`. -/
theorem one_div_rpow_nonneg (p : ℝ) (k : ℕ) : 0 ≤ 1 / (k : ℝ) ^ p :=
  one_div_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) p)

/-- Factorization `√(s * (1 / k ^ p)) = √s / k ^ (p / 2)` for `s ≥ 0`. -/
theorem sqrt_mul_one_div_rpow {s : ℝ} (hs : 0 ≤ s) (k : ℕ) (p : ℝ) :
    Real.sqrt (s * (1 / (k : ℝ) ^ p)) = Real.sqrt s / (k : ℝ) ^ (p / 2) := by
  rw [mul_one_div, Real.sqrt_div hs, Real.sqrt_eq_rpow ((k : ℝ) ^ p),
    ← Real.rpow_mul (Nat.cast_nonneg k), show p * (1 / 2 : ℝ) = p / 2 by ring]

private lemma one_div_sqrt_mul_one_div_rpow {s : ℝ} (hs : 0 ≤ s) (k : ℕ) (p : ℝ) :
    1 / Real.sqrt (s * (1 / (k : ℝ) ^ p)) = (k : ℝ) ^ (p / 2) / Real.sqrt s := by
  rw [sqrt_mul_one_div_rpow hs k p, one_div_div]

private lemma sqrt_one_div_rpow_div {k : ℕ} (hk : 1 ≤ k) (p : ℝ) :
    Real.sqrt ((1 / ((k + 1 : ℕ) : ℝ) ^ p) / (1 / (k : ℝ) ^ p)) =
      ((k : ℝ) / ((k : ℝ) + 1)) ^ (p / 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiv : (1 / ((k + 1 : ℕ) : ℝ) ^ p) / (1 / (k : ℝ) ^ p) =
      ((k : ℝ) / ((k : ℝ) + 1)) ^ p := by
    rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
      Real.div_rpow hk_pos.le hk1_pos.le]
    field_simp
  rw [hdiv, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (div_nonneg hk_pos.le hk1_pos.le), show p * (1 / 2 : ℝ) = p / 2 by ring]

/-- Ratio identity `√((1 / k ^ p) / (1 / (k + 1) ^ p)) = (k + 1) ^ (p / 2) / k ^ (p / 2)`.
-/
theorem sqrt_one_div_rpow_div_rev {k : ℕ} (hk : 1 ≤ k) (p : ℝ) :
    Real.sqrt ((1 / (k : ℝ) ^ p) / (1 / ((k + 1 : ℕ) : ℝ) ^ p)) =
      ((k : ℝ) + 1) ^ (p / 2) / (k : ℝ) ^ (p / 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiv : (1 / (k : ℝ) ^ p) / (1 / ((k + 1 : ℕ) : ℝ) ^ p) =
      ((k : ℝ) + 1) ^ p / (k : ℝ) ^ p := by
    rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]; field_simp
  rw [hdiv, Real.sqrt_div (Real.rpow_nonneg hk1_pos.le p), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hk1_pos.le, ← Real.rpow_mul hk_pos.le, show p * (1 / 2 : ℝ) = p / 2 by ring]

/-- Convergence of `1 / k ^ p` to `0` for `p > 0`. -/
theorem tendsto_nat_one_div_rpow_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) ^ p) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)

/-- Convergence of `√(s * (1 / k ^ p))` to `0` for `p > 0`. -/
theorem tendsto_sqrt_mul_one_div_rpow_zero (s : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k : ℕ ↦ Real.sqrt (s * (1 / (k : ℝ) ^ p))) atTop (𝓝 0) := by
  have hmul : Tendsto (fun k : ℕ ↦ s * (1 / (k : ℝ) ^ p)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_nat_one_div_rpow_zero hp).const_mul s
  simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hmul

/-- Convergence of `1 - δ * √(s * (1 / k ^ p))` to `1` for `p > 0`. -/
theorem tendsto_one_sub_mul_sqrt_one_div_rpow (δ s : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k : ℕ ↦ 1 - δ * Real.sqrt (s * (1 / (k : ℝ) ^ p))) atTop (𝓝 1) := by
  simpa only [mul_zero, sub_zero] using
    tendsto_const_nhds.sub ((tendsto_sqrt_mul_one_div_rpow_zero s hp).const_mul δ)

/-- Convergence of `(1 + 1 / m) ^ r` to `1` as `m → +∞`. -/
theorem tendsto_one_add_inv_rpow (r : ℝ) :
    Tendsto (fun m : ℕ ↦ (1 + 1 / (m : ℝ)) ^ r) atTop (𝓝 1) := by
  have h1 : Tendsto (fun m : ℕ ↦ 1 + 1 / (m : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa only [Real.one_rpow] using h1.rpow_const (Or.inl one_ne_zero)

private lemma tendsto_succ_rpow_sub_rpow_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ q - (k : ℝ) ^ q) atTop (𝓝 0) := by
  have hbd : ∀ᶠ k : ℕ in atTop,
      0 ≤ ((k : ℝ) + 1) ^ q - (k : ℝ) ^ q ∧
        ((k : ℝ) + 1) ^ q - (k : ℝ) ^ q ≤ q * (k : ℝ) ^ (q - 1) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
      (fun t : ℝ ↦ q * t ^ (q - 1)) (by linarith : (k : ℝ) < (k : ℝ) + 1)
      (Real.continuous_rpow_const hq0.le).continuousOn
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hk_pos.trans ht.1).ne')
    have hdiff : ((k : ℝ) + 1) ^ q - (k : ℝ) ^ q = q * c ^ (q - 1) := by
      rw [show ((k : ℝ) + 1) - (k : ℝ) = 1 by ring, div_one] at hslope; exact hslope.symm
    rw [hdiff]
    exact ⟨mul_nonneg hq0.le (Real.rpow_nonneg (hk_pos.le.trans hc.1.le) _),
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hk_pos hc.1.le (by linarith)) hq0.le⟩
  have hrhs : Tendsto (fun k : ℕ ↦ q * (k : ℝ) ^ (q - 1)) atTop (𝓝 0) := by
    have hmul := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - q)).comp
      tendsto_natCast_atTop_atTop).const_mul q
    rw [mul_zero] at hmul
    exact hmul.congr fun k ↦ by simp only [Function.comp_apply, neg_sub]
  exact squeeze_zero' (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2) hrhs


/-- Convergence of `(m + 1) ^ (p / 2) / m` to `0` for `p < 2`. -/
theorem tendsto_succ_rpow_half_div_nat_zero {p : ℝ} (hp2 : p < 2) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (p / 2) / (m : ℝ)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(1 - p / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - p / 2)).comp tendsto_natCast_atTop_atTop
  have hprod := (tendsto_one_add_inv_rpow (p / 2)).mul hpow
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [show 1 + 1 / (m : ℝ) = ((m : ℝ) + 1) / (m : ℝ) by field_simp [hm_pos.ne'],
    Real.div_rpow (by positivity) hm_pos.le, Real.rpow_neg hm_pos.le, div_eq_mul_inv, mul_assoc,
    ← mul_inv, ← Real.rpow_add hm_pos, show p / 2 + (1 - p / 2) = 1 by ring, Real.rpow_one,
    ← div_eq_mul_inv]

/-- Convergence of `(k / (k + 1)) ^ r` to `1` as `k → +∞`. -/
theorem tendsto_nat_div_add_one (r : ℝ) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k : ℝ) + 1)) ^ r) atTop (𝓝 1) := by
  simpa only [Real.one_rpow] using
    (tendsto_natCast_div_add_atTop (1 : ℝ)).rpow_const (Or.inl one_ne_zero)

private lemma prod_Icc_rpow_div_telescope {p : ℝ} {k₀ k : ℕ} (hk₀ : 2 ≤ k₀) (hk : k₀ ≤ k) :
    (∏ j ∈ Finset.Icc k₀ k, (j : ℝ) ^ (p / 2) / ((j - 1 : ℕ) : ℝ) ^ (p / 2)) =
      (k : ℝ) ^ (p / 2) / ((k₀ : ℝ) - 1) ^ (p / 2) := by
  induction k, hk using Nat.le_induction with
  | base => simp [Finset.Icc_self, Nat.cast_sub (by omega : 1 ≤ k₀)]
  | succ m hm ih =>
    rw [Finset.prod_Icc_succ_top (by omega : k₀ ≤ m + 1), ih, Nat.add_sub_cancel]
    have hm_ne : (m : ℝ) ^ (p / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne'
    rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
    field_simp [hm_ne]

end Helpers

/-! ### Tikhonov schedule and $(\mathcal{K}_0)$ admissibility for `1 / k ^ p` (`0 < p < 2`) -/

section Admissibility

/-- The polynomial decay schedule `k ↦ 1 / (k : ℝ) ^ p` is an admissible Tikhonov
regularization schedule whenever `0 < p`. -/
theorem isTikhonovSchedule_one_div_rpow {p : ℝ} (hp0 : 0 < p) :
    IsTikhonovSchedule (fun k : ℕ ↦ 1 / (k : ℝ) ^ p) := by
  rw [isTikhonovSchedule_iff]
  refine ⟨fun k hk ↦ one_div_rpow_pos hk, fun i hi j hj hij ↦ ?_,
    tendsto_nat_one_div_rpow_zero hp0⟩
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (Set.mem_Ici.mp hi)
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hi_pos p)
    (Real.rpow_le_rpow hi_pos.le (Nat.cast_le.mpr hij) hp0.le)

/-- For `0 < p < 2`, `0 < s`, and `0 ≤ L`, any parameters `(δ, a, b, q, lam)` satisfying the
constant-parameter system `TrigaK1 δ s L a b q lam` also satisfy `TrigaK0` for the polynomial
schedule `k ↦ 1 / (k : ℝ) ^ p` from some threshold `k₀ ≥ 2` onward. -/
theorem trigaK0_one_div_rpow_of_trigaK1 {p s L δ a b q lam : ℝ}
    (hp0 : 0 < p) (hp2 : p < 2) (hs : 0 < s) (hL : 0 ≤ L)
    (hK1 : TrigaK1 δ s L a b q lam) :
    ∃ k₀ ≥ 2, TrigaK0 δ s L (fun k : ℕ ↦ 1 / (k : ℝ) ^ p) k₀ a b q lam := by
  let ε : ℕ → ℝ := fun k ↦ 1 / (k : ℝ) ^ p
  have hsqrt_succ_lim : Tendsto (fun k : ℕ ↦ Real.sqrt (s * ε (k + 1))) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_sqrt_mul_one_div_rpow_zero s hp0)
  have hinv_diff_lim :
      Tendsto (fun k : ℕ ↦ 1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k))
        atTop (𝓝 0) := by
    have hdiv := (tendsto_succ_rpow_sub_rpow_zero (by positivity : 0 < p / 2)
      (by linarith : p / 2 < 1)).div_const (Real.sqrt s)
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    rw [one_div_sqrt_mul_one_div_rpow hs.le (k + 1) p, one_div_sqrt_mul_one_div_rpow hs.le k p,
      show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring, sub_div]
  have hden_lim := tendsto_one_sub_mul_sqrt_one_div_rpow δ s hp0
  have hratio_lim : Tendsto (fun k : ℕ ↦ Real.sqrt (ε (k + 1) / ε k)) atTop (𝓝 1) :=
    (tendsto_nat_div_add_one (p / 2)).congr'
      (eventually_ge_atTop 1 |>.mono fun k hk ↦ (sqrt_one_div_rpow_div hk p).symm)
  have hci_lim :
      Tendsto (fun k : ℕ ↦
        (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k) +
          δ / (1 - δ * Real.sqrt (s * ε k)) - lam) -
          lam * Real.sqrt (ε (k + 1) / ε k))
        atTop (𝓝 ((1 + q) * (0 + δ / 1 - lam) - lam * 1)) :=
    ((hinv_diff_lim.add (tendsto_const_nhds.div hden_lim one_ne_zero)).sub
      tendsto_const_nhds |>.const_mul (1 + q)).sub (hratio_lim.const_mul lam)
  have hci_neg : (1 + q) * (0 + δ / 1 - lam) - lam * 1 < 0 := by
    have hmul := (div_lt_iff₀ (by linarith [hK1.q_pos] : 0 < 2 + q)).mp
      (by simpa [div_mul_eq_mul_div] using hK1.lower_lt_lam)
    linarith
  have hev_i := (hci_lim.eventually (gt_mem_nhds hci_neg)).mono fun _ h ↦ h.le
  have hcii_lim :
      Tendsto (fun k : ℕ ↦
        (1 - b) / b * lam ^ 2 + δ * lam / (1 - δ * Real.sqrt (s * ε k)) - 1)
        atTop (𝓝 ((1 - b) / b * lam ^ 2 + δ * lam / 1 - 1)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div hden_lim one_ne_zero)).sub tendsto_const_nhds
  have hev_ii :=
    (hcii_lim.eventually (gt_mem_nhds (by simpa only [div_one] using hK1.cond_iii))).mono
      fun _ h ↦ h.le
  have hciii_lim :
      Tendsto (fun k : ℕ ↦
        (1 + a * (1 - q)) * lam / a - δ +
          (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k)) +
          q * δ ^ 2 * Real.sqrt (s * ε (k + 1)) / (1 - δ * Real.sqrt (s * ε k)))
        atTop (𝓝 ((1 + a * (1 - q)) * lam / a - δ + (1 + q) * 0 + (q * δ ^ 2 * 0) / 1)) :=
    ((tendsto_const_nhds.add (hinv_diff_lim.const_mul (1 + q))).add
      ((hsqrt_succ_lim.const_mul (q * δ ^ 2)).div hden_lim one_ne_zero))
  have hciii_neg : (1 + a * (1 - q)) * lam / a - δ + (1 + q) * 0 + (q * δ ^ 2 * 0) / 1 < 0 := by
    have hdiv := div_neg_of_neg_of_pos hK1.cond_ii hK1.a_pos
    have hid : (1 + a * (1 - q)) * lam / a - δ = ((1 + a * (1 - q)) * lam - a * δ) / a := by
      field_simp [hK1.a_pos.ne']
    linarith
  have hev_iii := (hciii_lim.eventually (gt_mem_nhds hciii_neg)).mono fun _ h ↦ h.le
  have hΔ : 0 < q - L * s * (q + 1) := by
    have hmul := (lt_div_iff₀ (by linarith [hK1.q_pos] : 0 < q + 1)).mp hK1.cond_iv; linarith
  have hev_iv1 :
      ∀ᶠ k : ℕ in atTop,
        lam * Real.sqrt (s * ε (k + 1)) ≤ (q - L * s * (q + 1)) / (2 * (L * s + 1)) :=
    ((by simpa only [mul_zero] using hsqrt_succ_lim.const_mul lam :
      Tendsto (fun k : ℕ ↦ lam * Real.sqrt (s * ε (k + 1))) atTop (𝓝 0)).eventually
      (gt_mem_nhds (by positivity : 0 < (q - L * s * (q + 1)) / (2 * (L * s + 1))))).mono
      fun _ h ↦ h.le
  have hev_iv2 : ∀ᶠ k : ℕ in atTop, q * (s * ε k) ≤ (q - L * s * (q + 1)) / 2 :=
    ((by simpa only [mul_zero] using ((tendsto_nat_one_div_rpow_zero hp0).const_mul s).const_mul q :
      Tendsto (fun k : ℕ ↦ q * (s * ε k)) atTop (𝓝 0)).eventually
      (gt_mem_nhds (half_pos hΔ))).mono fun _ h ↦ h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 2).and (hev_i.and (hev_ii.and (hev_iii.and (hev_iv1.and hev_iv2)))))
  refine ⟨max N 2, le_max_right N 2, ?_⟩
  rw [trigaK0_iff]
  refine ⟨hK1.delta_pos, hK1.a_pos, hK1.b_pos, hK1.q_pos, hK1.lam_pos, hK1.lam_lt_delta,
    fun k hk ↦ ?_⟩
  have hNk := hN k ((le_max_left N 2).trans hk)
  refine ⟨hNk.2.1, hNk.2.2.1, hNk.2.2.2.1, ?_⟩
  have hLs_nn : 0 ≤ L * s := mul_nonneg hL hs.le
  have h1 := mul_le_mul_of_nonneg_left hNk.2.2.2.2.1 hLs_nn
  have h2 : L * s * ((q - L * s * (q + 1)) / (2 * (L * s + 1))) ≤ (q - L * s * (q + 1)) / 2 := by
    have hfrac : L * s / (L * s + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc L * s * ((q - L * s * (q + 1)) / (2 * (L * s + 1)))
        = (L * s / (L * s + 1)) * ((q - L * s * (q + 1)) / 2) := by
            field_simp [(by linarith : 0 < L * s + 1).ne']
      _ ≤ 1 * ((q - L * s * (q + 1)) / 2) :=
          mul_le_mul_of_nonneg_right hfrac (div_nonneg hΔ.le two_pos.le)
      _ = (q - L * s * (q + 1)) / 2 := one_mul _
  have h3 := hNk.2.2.2.2.2
  linarith [show L * s * (1 + lam * Real.sqrt (s * ε (k + 1))) + q * ((L + ε k) * s - 1) =
    -(q - L * s * (q + 1)) + L * s * (lam * Real.sqrt (s * ε (k + 1))) + q * (s * ε k) by ring]

/-- Under `0 < p < 2`, `0 < s`, `0 < δ`, `0 ≤ L`, and `L * s < 1`, there exist parameters
`a, b, q, lam` with `1 < q` and a threshold `k₀ ≥ 2` satisfying both `TrigaK1` and `TrigaK0`
for the polynomial schedule `k ↦ 1 / (k : ℝ) ^ p`. -/
theorem exists_trigaK0_one_div_rpow {p s δ L : ℝ}
    (hp0 : 0 < p) (hp2 : p < 2) (hs : 0 < s) (hδ : 0 < δ) (hL : 0 ≤ L) (hLs : L * s < 1) :
    ∃ a b q lam : ℝ, ∃ k₀ : ℕ, 1 < q ∧ 2 ≤ k₀ ∧
      TrigaK1 δ s L a b q lam ∧
      TrigaK0 δ s L (fun k : ℕ ↦ 1 / (k : ℝ) ^ p) k₀ a b q lam := by
  obtain ⟨a, b, q, lam, hq1, hK1⟩ := exists_trigaK1_of_mul_lt_one hδ hLs
  obtain ⟨k₀, hk₀, hK0⟩ := trigaK0_one_div_rpow_of_trigaK1 hp0 hp2 hs hL hK1
  exact ⟨a, b, q, lam, k₀, hq1, hk₀, hK1, hK0⟩

end Admissibility

/-! ### Stretched-exponential lower bound on `trigaGamma` (`\eqref{upper-bound-gamma}`) -/

section GammaLowerBound

/-- **Stretched-exponential lower bound on `trigaGamma`**:
for `ε j = 1 / j ^ p` (`0 < p < 2`), if `0 < s`, `0 < lam < δ`, `2 ≤ k₀`, and
`δ * √(s * ε j) < 1` for all `j ≥ k₀ - 1`, then for all `k ≥ k₀`,
`C * k ^ (p / 2) * exp ((δ - lam) * √s / (2 - p) * (k + 1) ^ ((2 - p) / 2)) ≤ γ_k`. -/
theorem trigaGamma_one_div_rpow_lower_bound {p s δ lam : ℝ} {k₀ : ℕ}
    (hp0 : 0 < p) (hp2 : p < 2) (hs : 0 < s) (hδ : 0 < δ) (hlam0 : 0 < lam)
    (hlam : lam < δ) (hk₀ : 2 ≤ k₀)
    (hδsε : ∀ j ≥ k₀ - 1, δ * Real.sqrt (s * (1 / (j : ℝ) ^ p)) < 1) :
    let C : ℝ := (((k₀ : ℝ) - 1) ^ (p / 2) *
      Real.exp ((δ - lam) * Real.sqrt s / (2 - p) * (k₀ : ℝ) ^ ((2 - p) / 2)))⁻¹
    0 < C ∧ ∀ k ≥ k₀,
      C * (k : ℝ) ^ (p / 2) *
        Real.exp ((δ - lam) * Real.sqrt s / (2 - p) * ((k : ℝ) + 1) ^ ((2 - p) / 2)) ≤
        trigaGamma s δ lam (fun j : ℕ ↦ 1 / (j : ℝ) ^ p) k₀ k := by
  intro C
  have hk₀1_pos : (0 : ℝ) < (k₀ : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))
  have hC_pos : 0 < C := inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos hk₀1_pos _) (Real.exp_pos _))
  refine ⟨hC_pos, fun k hk ↦ ?_⟩
  let ε : ℕ → ℝ := fun j ↦ 1 / (j : ℝ) ^ p
  let x : ℕ → ℝ := fun j ↦ (δ - lam) * Real.sqrt s / (j : ℝ) ^ (p / 2)
  have hfac : ∀ j ∈ Finset.Icc k₀ k,
      (j : ℝ) ^ (p / 2) / ((j - 1 : ℕ) : ℝ) ^ (p / 2) * Real.exp (x j / 2) ≤
        1 + trigaMu s δ lam ε j := by
    intro j hj
    have hj_ge : k₀ ≤ j := (Finset.mem_Icc.mp hj).1
    have hj1 : 1 ≤ j := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hm1 : 1 ≤ m := by omega
    have hδm := hδsε m (by omega)
    have hdiv_gt : δ < δ / (1 - δ * Real.sqrt (s * ε m)) :=
      (lt_div_iff₀ (sub_pos.mpr hδm)).mpr (mul_lt_of_lt_one_right hδ
        (sub_lt_self 1 (mul_pos hδ (Real.sqrt_pos.mpr (mul_pos hs (one_div_rpow_pos hm1))))))
    have h1mu :
        ((m + 1 : ℕ) : ℝ) ^ (p / 2) / (m : ℝ) ^ (p / 2) * (1 + x (m + 1)) ≤
          1 + trigaMu s δ lam ε (m + 1) := by
      rw [one_add_trigaMu_succ s δ lam (one_div_rpow_nonneg p m) (one_div_rpow_pos hj1),
        sqrt_one_div_rpow_div_rev hm1 p, sqrt_mul_one_div_rpow hs.le m p]
      have hsub_lt : δ - lam < δ / (1 - δ * (Real.sqrt s / (m : ℝ) ^ (p / 2))) - lam := by
        rw [sqrt_mul_one_div_rpow hs.le m p] at hdiv_gt; linarith
      have hmul_le := mul_le_mul_of_nonneg_right hsub_lt.le
        (by positivity : 0 ≤ Real.sqrt s / (m : ℝ) ^ (p / 2))
      have hm_ne : (m : ℝ) ^ (p / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm1) _).ne'
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ^ (p / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj1) _).ne'
      have heq :
          ((m + 1 : ℕ) : ℝ) ^ (p / 2) / (m : ℝ) ^ (p / 2) * (1 + x (m + 1)) =
            ((m : ℝ) + 1) ^ (p / 2) / (m : ℝ) ^ (p / 2) +
              (δ - lam) * (Real.sqrt s / (m : ℝ) ^ (p / 2)) := by
        dsimp only [x]
        rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring] at hm1_ne ⊢
        field_simp [hm_ne, hm1_ne]
      linarith
    have hxj_pos : 0 < x (m + 1) := div_pos (mul_pos (sub_pos.mpr hlam) (Real.sqrt_pos.mpr hs))
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj1) _)
    have hxj_lt : x (m + 1) < 1 := by
      have hsq : x (m + 1) < δ * Real.sqrt (s * ε (m + 1)) := by
        rw [sqrt_mul_one_div_rpow hs.le (m + 1) p]; dsimp only [x]; rw [mul_div_assoc]
        exact mul_lt_mul_of_pos_right (by linarith [hlam0])
          (div_pos (Real.sqrt_pos.mpr hs) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj1) _))
      exact hsq.trans (hδsε (m + 1) (by omega))
    have hlog_ge : x (m + 1) / 2 ≤ Real.log (1 + x (m + 1)) := by
      have h1x_pos : 0 < 1 + x (m + 1) := by linarith
      have hlog1 : x (m + 1) / (1 + x (m + 1)) ≤ Real.log (1 + x (m + 1)) := by
        have h := Real.one_sub_inv_le_log_of_pos h1x_pos
        have hid : 1 - (1 + x (m + 1))⁻¹ = x (m + 1) / (1 + x (m + 1)) := by
          field_simp [h1x_pos.ne']; ring
        linarith
      exact (div_le_div_of_nonneg_left hxj_pos.le h1x_pos (by linarith)).trans hlog1
    have hexp_le : Real.exp (x (m + 1) / 2) ≤ 1 + x (m + 1) :=
      (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log (by linarith))
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
      (mul_le_mul_of_nonneg_left hexp_le
        (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (p / 2) / (m : ℝ) ^ (p / 2))).trans h1mu
  have hprod_le :
      (∏ j ∈ Finset.Icc k₀ k, (j : ℝ) ^ (p / 2) / ((j - 1 : ℕ) : ℝ) ^ (p / 2)) *
          (∏ j ∈ Finset.Icc k₀ k, Real.exp (x j / 2)) ≤
        trigaGamma s δ lam ε k₀ k := by
    rw [← Finset.prod_mul_distrib, trigaGamma_def]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac
  have hsum_int :
      ((k : ℝ) + 1) ^ ((2 - p) / 2) - (k₀ : ℝ) ^ ((2 - p) / 2) ≤
        ((2 - p) / 2) * ∑ j ∈ Finset.Icc k₀ k, (j : ℝ) ^ (-(p / 2)) := by
    have hIco : Finset.Ico k₀ (k + 1) = Finset.Icc k₀ k := by
      ext j; simp [Finset.mem_Ico, Finset.mem_Icc]
    have hanti :
        AntitoneOn (fun t : ℝ ↦ t ^ (-(p / 2))) (Set.Icc (k₀ : ℝ) ((k + 1 : ℕ) : ℝ)) :=
      fun _ hu _ _ huv ↦ Real.rpow_le_rpow_of_nonpos
        (lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) hu.1) huv (by linarith [hp0])
    have hint_le := hanti.integral_le_sum_Ico (by omega : k₀ ≤ k + 1)
    rw [integral_rpow (Or.inl (by linarith [hp2] : -1 < -(p / 2))), hIco,
      show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
      show -(p / 2) + 1 = (2 - p) / 2 by ring] at hint_le
    have h2p : 0 < (2 - p) / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hint_le h2p.le
    rwa [mul_div_cancel₀ _ h2p.ne'] at hmul
  have hexp_sum :
      Real.exp ((δ - lam) * Real.sqrt s / (2 - p) *
          (((k : ℝ) + 1) ^ ((2 - p) / 2) - (k₀ : ℝ) ^ ((2 - p) / 2))) ≤
        ∏ j ∈ Finset.Icc k₀ k, Real.exp (x j / 2) := by
    rw [← Real.exp_sum, Real.exp_le_exp]
    have hsum_eq :
        ∑ j ∈ Finset.Icc k₀ k, x j / 2 =
          ((δ - lam) * Real.sqrt s / 2) * ∑ j ∈ Finset.Icc k₀ k, (j : ℝ) ^ (-(p / 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [x]; rw [Real.rpow_neg (Nat.cast_nonneg j), div_eq_mul_inv]; ring
    rw [hsum_eq]
    have hcoef_nn : 0 ≤ (δ - lam) * Real.sqrt s / (2 - p) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hlam.le) (Real.sqrt_nonneg s)) (by linarith)
    refine (mul_le_mul_of_nonneg_left hsum_int hcoef_nn).trans_eq ?_
    field_simp [(by linarith : 2 - p ≠ 0)]
  have hrhs_eq :
      C * (k : ℝ) ^ (p / 2) *
          Real.exp ((δ - lam) * Real.sqrt s / (2 - p) * ((k : ℝ) + 1) ^ ((2 - p) / 2)) =
        ((k : ℝ) ^ (p / 2) / ((k₀ : ℝ) - 1) ^ (p / 2)) *
          Real.exp ((δ - lam) * Real.sqrt s / (2 - p) *
            (((k : ℝ) + 1) ^ ((2 - p) / 2) - (k₀ : ℝ) ^ ((2 - p) / 2))) := by
    dsimp only [C]; rw [mul_sub, Real.exp_sub, mul_inv]; ring
  rw [hrhs_eq]
  rw [prod_Icc_rpow_div_telescope hk₀ hk] at hprod_le
  exact (mul_le_mul_of_nonneg_left hexp_sum (by positivity)).trans hprod_le

/-- The scaled sequence `γ_{k+1} / (k + 1) ^ ((2 + p) / 2)` diverges to `+∞` for the
polynomial schedule `1 / k ^ p` (`0 < p < 2`). -/
theorem tendsto_trigaGamma_one_div_rpow_div_atTop {p s δ lam : ℝ} {k₀ : ℕ}
    (hp0 : 0 < p) (hp2 : p < 2) (hs : 0 < s) (hδ : 0 < δ) (hlam0 : 0 < lam)
    (hlam : lam < δ) (hk₀ : 2 ≤ k₀)
    (hδsε : ∀ j ≥ k₀ - 1, δ * Real.sqrt (s * (1 / (j : ℝ) ^ p)) < 1) :
    Tendsto (fun k : ℕ ↦ trigaGamma s δ lam (fun j : ℕ ↦ 1 / (j : ℝ) ^ p) k₀ (k + 1) /
      ((k : ℝ) + 1) ^ ((2 + p) / 2)) atTop atTop := by
  obtain ⟨hC_pos, hlb⟩ := trigaGamma_one_div_rpow_lower_bound hp0 hp2 hs hδ hlam0 hlam hk₀ hδsε
  set A : ℝ := (δ - lam) * Real.sqrt s / (2 - p)
  have hA_pos : 0 < A := div_pos (mul_pos (sub_pos.mpr hlam) (Real.sqrt_pos.mpr hs)) (by linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ((2 - p) / 2))
  have hm_exp : 2 ≤ (2 - p) / 2 * (m : ℝ) := by
    have hmul := (div_lt_iff₀ (by linarith : 0 < (2 - p) / 2)).mp hm; linarith
  let C : ℝ := (((k₀ : ℝ) - 1) ^ (p / 2) *
    Real.exp ((δ - lam) * Real.sqrt s / (2 - p) * (k₀ : ℝ) ^ ((2 - p) / 2)))⁻¹
  have hpoly : ∀ k ≥ k₀,
      C * (A ^ m / (m.factorial : ℝ)) * ((k : ℝ) + 2) ≤
        trigaGamma s δ lam (fun j : ℕ ↦ 1 / (j : ℝ) ^ p) k₀ (k + 1) /
          ((k : ℝ) + 1) ^ ((2 + p) / 2) := by
    intro k hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpow_exp : A ^ m / (m.factorial : ℝ) * ((k : ℝ) + 2) ^ 2 ≤
        Real.exp (A * ((k : ℝ) + 2) ^ ((2 - p) / 2)) := by
      have h1 := Real.pow_div_factorial_le_exp (A * ((k : ℝ) + 2) ^ ((2 - p) / 2))
        (by positivity) m
      have h2 : (A * ((k : ℝ) + 2) ^ ((2 - p) / 2)) ^ m / (m.factorial : ℝ) =
          A ^ m / (m.factorial : ℝ) * (((k : ℝ) + 2) ^ ((2 - p) / 2 * (m : ℝ))) := by
        rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) + 2) ^ ((2 - p) / 2)) m,
          ← Real.rpow_mul (by positivity)]; ring
      have h3 : ((k : ℝ) + 2) ^ 2 ≤ ((k : ℝ) + 2) ^ ((2 - p) / 2 * (m : ℝ)) := by
        rw [← Real.rpow_natCast ((k : ℝ) + 2) 2]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hm_exp
      linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ A ^ m / (m.factorial : ℝ))]
    have hdiv_sq : ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 2 / ((k : ℝ) + 1) := by
      rw [le_div_iff₀ hk1_pos]; nlinarith
    have hlb_k1 := hlb (k + 1) (by omega)
    rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
      show ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 by ring] at hlb_k1
    have hrpow_ratio :
        ((k : ℝ) + 1) ^ (p / 2) / ((k : ℝ) + 1) ^ ((2 + p) / 2) = ((k : ℝ) + 1)⁻¹ := by
      rw [← Real.rpow_sub hk1_pos, show p / 2 - (2 + p) / 2 = -1 by ring, Real.rpow_neg_one]
    have hmid :
        C * (A ^ m / (m.factorial : ℝ)) * (((k : ℝ) + 2) ^ 2 / ((k : ℝ) + 1)) ≤
          C * ((k : ℝ) + 1) ^ (p / 2) * Real.exp (A * ((k : ℝ) + 2) ^ ((2 - p) / 2)) /
            ((k : ℝ) + 1) ^ ((2 + p) / 2) := by
      calc C * (A ^ m / (m.factorial : ℝ)) * (((k : ℝ) + 2) ^ 2 / ((k : ℝ) + 1))
          = C * ((k : ℝ) + 1)⁻¹ * (A ^ m / (m.factorial : ℝ) * ((k : ℝ) + 2) ^ 2) := by ring
        _ ≤ C * ((k : ℝ) + 1)⁻¹ * Real.exp (A * ((k : ℝ) + 2) ^ ((2 - p) / 2)) :=
            mul_le_mul_of_nonneg_left hpow_exp (mul_nonneg hC_pos.le (inv_nonneg.mpr hk1_pos.le))
        _ = _ := by rw [← hrpow_ratio]; ring
    exact (mul_le_mul_of_nonneg_left hdiv_sq (mul_nonneg hC_pos.le (by positivity))).trans
      (hmid.trans (div_le_div_of_nonneg_right hlb_k1 (by positivity)))
  have hcoef_pos : 0 < C * (A ^ m / (m.factorial : ℝ)) :=
    mul_pos hC_pos (div_pos (pow_pos hA_pos m) (Nat.cast_pos.mpr (Nat.factorial_pos m)))
  exact tendsto_atTop_mono' atTop (eventually_ge_atTop k₀ |>.mono hpoly)
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hcoef_pos)

/-- Superpolynomial decay of `(k + 1) ^ ((2 + p) / 2) / γ_{k+1}` to `0` for `0 < p < 2`. -/
theorem tendsto_rpow_div_trigaGamma_one_div_rpow_zero {p s δ lam : ℝ} {k₀ : ℕ}
    (hp0 : 0 < p) (hp2 : p < 2) (hs : 0 < s) (hδ : 0 < δ) (hlam0 : 0 < lam)
    (hlam : lam < δ) (hk₀ : 2 ≤ k₀)
    (hδsε : ∀ j ≥ k₀ - 1, δ * Real.sqrt (s * (1 / (j : ℝ) ^ p)) < 1) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ ((2 + p) / 2) /
      trigaGamma s δ lam (fun j : ℕ ↦ 1 / (j : ℝ) ^ p) k₀ (k + 1)) atTop (𝓝 0) :=
  (tendsto_trigaGamma_one_div_rpow_div_atTop hp0 hp2 hs hδ hlam0 hlam hk₀
    hδsε).inv_tendsto_atTop.congr fun _ ↦ inv_div _ _

end GammaLowerBound


end

end Papers.arxiv_2601_23035
