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

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Critical Tikhonov Schedule `c / k ^ 2`: Admissibility and Integrating Factor Bounds

Formalization of the schedule admissibility, `TrigaK0` verification from `TrigaK1` and the critical
constant threshold on `√(s * c)`, and the polynomial lower bound on the integrating factor
`trigaGamma` for `ε_k = c / k ^ 2`, from Samir Adly, Vinh Thanh Ho, and Huu Nhan Nguyen,
*Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization*
(`AHN_12-01-2026.tex`, `arXiv:2601.23035`),
Subsection 3.2 (lines 1046–1105).

## Main declarations

* `Papers.arxiv_2601_23035.isTikhonovSchedule_div_sq`: `k ↦ c / k ^ 2` satisfies
  `IsTikhonovSchedule` for `c > 0`.
* `Papers.arxiv_2601_23035.exists_trigaK0_div_sq`: existence of `k₀ ≥ 2` verifying `TrigaK0` for
  `c / k ^ 2` under `TrigaK1` and the critical lower threshold on `√(s * c)`.
* `Papers.arxiv_2601_23035.trigaGamma_div_sq_lower_bound`: polynomial lower bound
  `C₁ * (k + 1 + α) ^ (1 + α)` and super-quadratic divergence `γ_{k+1} / (k + 1) ^ 2 → +∞`.

## Source correspondence

Anchored to `AHN_12-01-2026.tex` (`arXiv:2601.23035`),
Subsection `\texorpdfstring{$\varepsilon_k$}{TEXT}` of order
`\texorpdfstring{$\dfrac{1}{k^2}$}{TEXT}`:
* `\eqref{ineq:bound_sc}` and `\eqref{condition:tikhonov-sequence}` (lines 1048–1070):
  `isTikhonovSchedule_div_sq`, `exists_trigaK0_div_sq`.
*  integrating factor lower bound (lines 1082–1101):
  `trigaGamma_div_sq_lower_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_23035

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators

/-! ### Helper identities and limits for `k ↦ c / k ^ 2` -/

section Helpers

/-- Convergence of `1 / k` to `0` as `k → +∞`. -/
theorem tendsto_one_div_natCast :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.inv_tendsto_atTop).congr fun k ↦ inv_eq_one_div (k : ℝ)

/-- Convergence of `c / k ^ 2` to `0` as `k → +∞`. -/
theorem tendsto_div_sq {c : ℝ} :
    Tendsto (fun k : ℕ ↦ c / (k : ℝ) ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ ↦ c * ((1 : ℝ) / (k : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero] using (tendsto_one_div_natCast.pow 2).const_mul c
  exact hlim.congr fun k ↦ by ring

/-- Factorization `√(s * (c / k ^ 2)) = √(s * c) / k` for `s, c ≥ 0` and `k ≥ 1`. -/
theorem sqrt_mul_div_sq {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt (s * (c / (k : ℝ) ^ 2)) = Real.sqrt (s * c) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsq : s * (c / (k : ℝ) ^ 2) = (Real.sqrt (s * c) / (k : ℝ)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (mul_nonneg hs hc)]
    ring
  rw [hsq, Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hk_pos.le)]

private lemma inv_sqrt_mul_div_sq {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    1 / Real.sqrt (s * (c / (k : ℝ) ^ 2)) = (k : ℝ) / Real.sqrt (s * c) := by
  rw [sqrt_mul_div_sq hs hc hk, one_div_div]

private lemma inv_sqrt_diff_div_sq {s c : ℝ} {k : ℕ} (hs : 0 ≤ s) (hc : 0 ≤ c) (hk : 1 ≤ k) :
    1 / Real.sqrt (s * (c / ((k + 1 : ℕ) : ℝ) ^ 2)) -
      1 / Real.sqrt (s * (c / (k : ℝ) ^ 2)) = 1 / Real.sqrt (s * c) := by
  rw [inv_sqrt_mul_div_sq hs hc (by omega), inv_sqrt_mul_div_sq hs hc hk, Nat.cast_succ]
  ring

private lemma sqrt_div_sq_ratio {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt ((c / ((k + 1 : ℕ) : ℝ) ^ 2) / (c / (k : ℝ) ^ 2)) =
      (k : ℝ) / ((k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsq :
      (c / ((k + 1 : ℕ) : ℝ) ^ 2) / (c / (k : ℝ) ^ 2) = ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 := by
    push_cast
    field_simp [hc.ne', hk_pos.ne']
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Ratio identity `√((c / k ^ 2) / (c / (k + 1) ^ 2)) = (k + 1) / k` for `c > 0` and `k ≥ 1`. -/
theorem sqrt_div_sq_ratio_rev {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt ((c / (k : ℝ) ^ 2) / (c / ((k + 1 : ℕ) : ℝ) ^ 2)) =
      ((k : ℝ) + 1) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsq :
      (c / (k : ℝ) ^ 2) / (c / ((k + 1 : ℕ) : ℝ) ^ 2) = (((k : ℝ) + 1) / (k : ℝ)) ^ 2 := by
    push_cast
    field_simp [hc.ne', hk_pos.ne']
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Convergence of `√(s * (c / k ^ 2))` to `0` as `k → +∞`. -/
theorem tendsto_sqrt_mul_div_sq {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) :
    Tendsto (fun k : ℕ ↦ Real.sqrt (s * (c / (k : ℝ) ^ 2))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ ↦ Real.sqrt (s * c) * ((1 : ℝ) / (k : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_natCast.const_mul (Real.sqrt (s * c))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [sqrt_mul_div_sq hs hc hk]
  ring

private lemma tendsto_natCast_div_succ :
    Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (1 + (1 : ℝ) / (k : ℝ))) atTop (𝓝 1) := by
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_natCast
    have h : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (1 + (1 : ℝ) / (k : ℝ))) atTop
        (𝓝 ((1 : ℝ) / ((1 : ℝ) + 0))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num : (1 : ℝ) + 0 ≠ 0)).congr
        fun _ ↦ rfl
    simpa only [add_zero, div_one] using h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  field_simp [hk_ne]

/-- Convergence of `(k + 1) / (k + 2)` to `1` as `k → +∞`. -/
theorem tendsto_succ_div_add_two :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
  have hlim :
      Tendsto (fun k : ℕ ↦ (1 + (1 : ℝ) / (k : ℝ)) / (1 + 2 * ((1 : ℝ) / (k : ℝ))))
        atTop (𝓝 1) := by
    have hnum := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_natCast
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_natCast.const_mul 2)
    have h : Tendsto (fun k : ℕ ↦ (1 + (1 : ℝ) / (k : ℝ)) / (1 + 2 * ((1 : ℝ) / (k : ℝ))))
        atTop (𝓝 (((1 : ℝ) + 0) / ((1 : ℝ) + 2 * 0))) :=
      (hnum.div hden (by norm_num : (1 : ℝ) + 2 * 0 ≠ 0)).congr fun _ ↦ rfl
    simpa only [mul_zero, add_zero, div_one] using h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  field_simp [hk_ne]

/-- Limit `1 + trigaMu s δ lam (fun j ↦ c / j ^ 2) (k + 2) → 1` as `k → +∞`. -/
theorem tendsto_one_add_trigaMu_succ_div_sq {s c δ lam : ℝ} (hs : 0 ≤ s) (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ 1 + trigaMu s δ lam (fun j : ℕ ↦ c / (j : ℝ) ^ 2) (k + 2))
      atTop (𝓝 1) := by
  let ε : ℕ → ℝ := fun j ↦ c / (j : ℝ) ^ 2
  have hsqrt_succ :
      Tendsto (fun k : ℕ ↦ Real.sqrt (s * ε (k + 1))) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_sqrt_mul_div_sq hs hc.le)
  have hden : Tendsto (fun k : ℕ ↦ 1 - δ * Real.sqrt (s * ε (k + 1))) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hsqrt_succ.const_mul δ)
  have hcorr :
      Tendsto (fun k : ℕ ↦
        (δ / (1 - δ * Real.sqrt (s * ε (k + 1))) - lam) * Real.sqrt (s * ε (k + 1)))
        atTop (𝓝 0) := by
    have hdiv := (tendsto_const_nhds (x := δ)).div hden one_ne_zero
    have h := (hdiv.sub (tendsto_const_nhds (x := lam))).mul hsqrt_succ
    simpa only [Pi.div_apply, mul_zero] using h
  have hratio : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div tendsto_succ_div_add_two one_ne_zero
    rw [div_one] at hinv
    exact hinv.congr fun k ↦ by rw [Pi.div_apply, one_div_div]
  have hlim := hratio.add hcorr
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hε1 : 0 ≤ ε (k + 1) := by positivity
  have hε2 : 0 < ε (k + 2) := div_pos hc (by positivity)
  rw [show k + 2 = (k + 1) + 1 from rfl, one_add_trigaMu_succ s δ lam hε1 hε2,
    sqrt_div_sq_ratio_rev hc (by omega)]
  push_cast
  ring

end Helpers

/-! ### Tikhonov schedule and `TrigaK0` verification for `c / k ^ 2` -/

section ScheduleAndK0

/-- For any `c > 0`, the critical inverse-square schedule `k ↦ c / k ^ 2` satisfies
`IsTikhonovSchedule`. -/
theorem isTikhonovSchedule_div_sq {c : ℝ} (hc : 0 < c) :
    IsTikhonovSchedule (fun k : ℕ ↦ c / (k : ℝ) ^ 2) := by
  rw [isTikhonovSchedule_iff]
  refine ⟨fun k hk ↦ div_pos hc (sq_pos_of_pos (Nat.cast_pos.mpr hk)), ?_, tendsto_div_sq⟩
  intro i hi j hj hij
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (Set.mem_Ici.mp hi)
  exact div_le_div_of_nonneg_left hc.le (sq_pos_of_pos hi_pos)
    (pow_le_pow_left₀ hi_pos.le (Nat.cast_le.mpr hij) 2)

/-- Under `TrigaK1` and the critical lower bound on `√(s * c)`, the schedule
`k ↦ c / k ^ 2` satisfies `TrigaK0` for some threshold `k₀ ≥ 2`. -/
theorem exists_trigaK0_div_sq {δ s L a b q lam c : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hL : 0 ≤ L) (hK1 : TrigaK1 δ s L a b q lam)
    (hc_bound : 1 / Real.sqrt (s * c) < min ((2 + q) / (1 + q) * lam - δ)
      (min (1 / (1 + q) * (δ - (1 + a * (1 - q)) * lam / a)) (δ - lam))) :
    ∃ k₀ ≥ 2, TrigaK0 δ s L (fun k : ℕ ↦ c / (k : ℝ) ^ 2) k₀ a b q lam := by
  let ε : ℕ → ℝ := fun k ↦ c / (k : ℝ) ^ 2
  have hδ : 0 < δ := hK1.delta_pos
  have ha : 0 < a := hK1.a_pos
  have hb : 0 < b := hK1.b_pos
  have hq : 0 < q := hK1.q_pos
  have hlam : 0 < lam := hK1.lam_pos
  have h1q : 0 < 1 + q := by linarith
  have hsqrt_lim : Tendsto (fun k : ℕ ↦ Real.sqrt (s * ε k)) atTop (𝓝 0) :=
    tendsto_sqrt_mul_div_sq hs.le hc.le
  have hsqrt_succ_lim : Tendsto (fun k : ℕ ↦ Real.sqrt (s * ε (k + 1))) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsqrt_lim
  have hden_lim : Tendsto (fun k : ℕ ↦ 1 - δ * Real.sqrt (s * ε k)) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hsqrt_lim.const_mul δ)
  have hc1 : 1 / Real.sqrt (s * c) < (2 + q) / (1 + q) * lam - δ :=
    lt_of_lt_of_le hc_bound (min_le_left _ _)
  have hc2 : 1 / Real.sqrt (s * c) < 1 / (1 + q) * (δ - (1 + a * (1 - q)) * lam / a) :=
    lt_of_lt_of_le hc_bound ((min_le_right _ _).trans (min_le_left _ _))
  have hl₁_neg : (1 + q) * (1 / Real.sqrt (s * c) + δ / 1 - lam) - lam * 1 < 0 := by
    have hmul := mul_lt_mul_of_pos_left hc1 h1q
    have hid : (1 + q) * ((2 + q) / (1 + q) * lam - δ) = (2 + q) * lam - (1 + q) * δ := by
      field_simp [h1q.ne']
    linarith
  have hlim₁ :
      Tendsto (fun k : ℕ ↦
        (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k) +
          δ / (1 - δ * Real.sqrt (s * ε k)) - lam) - lam * Real.sqrt (ε (k + 1) / ε k))
        atTop (𝓝 ((1 + q) * (1 / Real.sqrt (s * c) + δ / 1 - lam) - lam * 1)) := by
    have hbase :
        Tendsto (fun k : ℕ ↦
          (1 + q) * (1 / Real.sqrt (s * c) + δ / (1 - δ * Real.sqrt (s * ε k)) - lam) -
            lam * ((k : ℝ) / ((k : ℝ) + 1)))
          atTop (𝓝 ((1 + q) * (1 / Real.sqrt (s * c) + δ / 1 - lam) - lam * 1)) := by
      have hdiv := (tendsto_const_nhds (x := δ)).div hden_lim one_ne_zero
      have hsub := ((tendsto_const_nhds (x := 1 / Real.sqrt (s * c))).add hdiv).sub
        (tendsto_const_nhds (x := lam))
      have h := (hsub.const_mul (1 + q)).sub (tendsto_natCast_div_succ.const_mul lam)
      exact h.congr fun _ ↦ rfl
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [inv_sqrt_diff_div_sq hs.le hc.le hk, sqrt_div_sq_ratio hc hk]
  have hev₁ : ∀ᶠ k in atTop,
      (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k) +
        δ / (1 - δ * Real.sqrt (s * ε k)) - lam) - lam * Real.sqrt (ε (k + 1) / ε k) ≤ 0 :=
    (hlim₁.eventually (gt_mem_nhds hl₁_neg)).mono fun _ h ↦ h.le
  have hl₂_neg : (1 - b) / b * lam ^ 2 + δ * lam / 1 - 1 < 0 := by
    simpa only [div_one] using hK1.cond_iii
  have hlim₂ :
      Tendsto (fun k : ℕ ↦
        (1 - b) / b * lam ^ 2 + δ * lam / (1 - δ * Real.sqrt (s * ε k)) - 1)
        atTop (𝓝 ((1 - b) / b * lam ^ 2 + δ * lam / 1 - 1)) := by
    have hdiv := (tendsto_const_nhds (x := δ * lam)).div hden_lim one_ne_zero
    have h := ((tendsto_const_nhds (x := (1 - b) / b * lam ^ 2)).add hdiv).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    exact h.congr fun _ ↦ rfl
  have hev₂ : ∀ᶠ k in atTop,
      (1 - b) / b * lam ^ 2 + δ * lam / (1 - δ * Real.sqrt (s * ε k)) - 1 ≤ 0 :=
    (hlim₂.eventually (gt_mem_nhds hl₂_neg)).mono fun _ h ↦ h.le
  have hl₃_neg :
      (1 + a * (1 - q)) * lam / a - δ + (1 + q) * (1 / Real.sqrt (s * c)) + 0 < 0 := by
    have hmul := mul_lt_mul_of_pos_left hc2 h1q
    have hid :
        (1 + q) * (1 / (1 + q) * (δ - (1 + a * (1 - q)) * lam / a)) =
          δ - (1 + a * (1 - q)) * lam / a := by
      field_simp [h1q.ne']
    linarith
  have hlim₃ :
      Tendsto (fun k : ℕ ↦
        (1 + a * (1 - q)) * lam / a - δ +
          (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k)) +
          q * δ ^ 2 * Real.sqrt (s * ε (k + 1)) / (1 - δ * Real.sqrt (s * ε k)))
        atTop (𝓝 ((1 + a * (1 - q)) * lam / a - δ + (1 + q) * (1 / Real.sqrt (s * c)) + 0)) := by
    have htail :
        Tendsto (fun k : ℕ ↦ q * δ ^ 2 * Real.sqrt (s * ε (k + 1)) /
          (1 - δ * Real.sqrt (s * ε k))) atTop (𝓝 0) := by
      have h :
          Tendsto (fun k : ℕ ↦ q * δ ^ 2 * Real.sqrt (s * ε (k + 1)) /
            (1 - δ * Real.sqrt (s * ε k))) atTop (𝓝 (q * δ ^ 2 * 0 / 1)) :=
        ((hsqrt_succ_lim.const_mul (q * δ ^ 2)).div hden_lim one_ne_zero).congr fun _ ↦ rfl
      simpa only [mul_zero, zero_div] using h
    have hbase := (tendsto_const_nhds (x :=
      (1 + a * (1 - q)) * lam / a - δ + (1 + q) * (1 / Real.sqrt (s * c)))).add htail
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [inv_sqrt_diff_div_sq hs.le hc.le hk]
  have hev₃ : ∀ᶠ k in atTop,
      (1 + a * (1 - q)) * lam / a - δ +
        (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k)) +
        q * δ ^ 2 * Real.sqrt (s * ε (k + 1)) / (1 - δ * Real.sqrt (s * ε k)) ≤ 0 :=
    (hlim₃.eventually (gt_mem_nhds hl₃_neg)).mono fun _ h ↦ h.le
  have hgap : 0 < q - L * s * (q + 1) := by
    have hmul : L * s * (q + 1) < q := (lt_div_iff₀ (by linarith)).mp hK1.cond_iv
    linarith
  let gap : ℝ := q - L * s * (q + 1)
  have hev₄ : ∀ᶠ k in atTop,
      L * s * (1 + lam * Real.sqrt (s * ε (k + 1))) + q * ((L + ε k) * s - 1) ≤ 0 := by
    have hLsl : 0 ≤ L * s * lam := mul_nonneg (mul_nonneg hL hs.le) hlam.le
    have hqs : 0 < q * s := mul_pos hq hs
    have h1 : ∀ᶠ k in atTop, Real.sqrt (s * ε (k + 1)) ≤ gap / (2 * (L * s * lam + 1)) :=
      (hsqrt_succ_lim.eventually (gt_mem_nhds (div_pos hgap (by linarith)))).mono fun _ h ↦ h.le
    have h2 : ∀ᶠ k in atTop, ε k ≤ gap / (2 * (q * s)) :=
      ((tendsto_div_sq (c := c)).eventually (gt_mem_nhds (div_pos hgap (by positivity)))).mono
        fun _ h ↦ h.le
    filter_upwards [h1, h2] with k hk1 hk2
    have hterm1 : L * s * lam * Real.sqrt (s * ε (k + 1)) ≤ gap / 2 := by
      calc L * s * lam * Real.sqrt (s * ε (k + 1))
          ≤ (L * s * lam) * (gap / (2 * (L * s * lam + 1))) :=
            mul_le_mul_of_nonneg_left hk1 hLsl
        _ ≤ (L * s * lam + 1) * (gap / (2 * (L * s * lam + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hgap.le (by linarith))
        _ = gap / 2 := by field_simp [(by linarith : L * s * lam + 1 ≠ 0)]
    have hterm2 : q * s * ε k ≤ gap / 2 := by
      calc q * s * ε k ≤ q * s * (gap / (2 * (q * s))) := mul_le_mul_of_nonneg_left hk2 hqs.le
        _ = gap / 2 := by field_simp [hqs.ne']
    have hid :
        L * s * (1 + lam * Real.sqrt (s * ε (k + 1))) + q * ((L + ε k) * s - 1) =
          -gap + L * s * lam * Real.sqrt (s * ε (k + 1)) + q * s * ε k := by
      dsimp only [gap]
      ring
    linarith
  obtain ⟨k₀, hk₀_all⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 2).and (hev₁.and (hev₂.and (hev₃.and hev₄))))
  have hk₀2 : 2 ≤ k₀ := (hk₀_all k₀ le_rfl).1
  refine ⟨k₀, hk₀2, trigaK0_iff.mpr ⟨hδ, ha, hb, hq, hlam, hK1.lam_lt_delta, fun k hk ↦ ?_⟩⟩
  exact (hk₀_all k hk).2

end ScheduleAndK0

/-! ### Polynomial lower bound on `trigaGamma` -/

section GammaLowerBound

/-- Polynomial lower bound and super-quadratic divergence for `trigaGamma` under `ε_k = c / k ^ 2`
when `α := (δ - lam) * √(s * c) > 1`, `k₀ ≥ 2`, and `δ * √(s * ε_j) < 1` for `j ≥ k₀ - 1`. -/
theorem trigaGamma_div_sq_lower_bound {s c δ lam : ℝ} {k₀ : ℕ}
    (hs : 0 < s) (hc : 0 < c) (hδ : 0 < δ) (hlam : lam < δ)
    (hα : 1 < (δ - lam) * Real.sqrt (s * c)) (hk₀ : 2 ≤ k₀)
    (hδsε : ∀ j ≥ k₀ - 1, δ * Real.sqrt (s * (c / (j : ℝ) ^ 2)) < 1) :
    let α := (δ - lam) * Real.sqrt (s * c)
    let C₁ := ((k₀ : ℝ) + α) ^ (-(1 + α))
    0 < C₁ ∧
      (∀ k ≥ k₀, C₁ * ((k : ℝ) + 1 + α) ^ (1 + α) ≤
        trigaGamma s δ lam (fun j : ℕ ↦ c / (j : ℝ) ^ 2) k₀ k) ∧
      (∀ k ≥ k₀, C₁ * (k : ℝ) ^ 2 <
        trigaGamma s δ lam (fun j : ℕ ↦ c / (j : ℝ) ^ 2) k₀ k) ∧
      Tendsto (fun k : ℕ ↦
        trigaGamma s δ lam (fun j : ℕ ↦ c / (j : ℝ) ^ 2) k₀ (k + 1) / ((k : ℝ) + 1) ^ 2)
        atTop atTop := by
  intro α C₁
  let ε : ℕ → ℝ := fun j ↦ c / (j : ℝ) ^ 2
  have hε : IsTikhonovSchedule ε := isTikhonovSchedule_div_sq hc
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hk₀_α_pos : 0 < (k₀ : ℝ) + α := by positivity
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos hk₀_α_pos _
  have hγ_pos : ∀ k : ℕ, 0 < trigaGamma s δ lam ε k₀ k :=
    trigaGamma_pos hε hk₀ hs hδ hlam hδsε
  have hμ_pos : ∀ j ≥ k₀, 0 < 1 + trigaMu s δ lam ε j := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    linarith [trigaMu_succ_pos hε (by omega : 1 ≤ m) hs hδ hlam (hδsε m (by omega))]
  have hfactor_log : ∀ j ≥ k₀,
      (1 + α) / ((j : ℝ) + α) ≤ Real.log (1 + trigaMu s δ lam ε j) := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hεm : 0 < ε m := hε.pos hm1
    have hεm1 : 0 < ε (m + 1) := hε.pos (by omega)
    have hsqrt_pos : 0 < Real.sqrt (s * ε m) := Real.sqrt_pos.mpr (mul_pos hs hεm)
    have hden_pos : 0 < 1 - δ * Real.sqrt (s * ε m) := sub_pos.mpr (hδsε m (by omega))
    have hden_lt : 1 - δ * Real.sqrt (s * ε m) < 1 :=
      sub_lt_self 1 (mul_pos hδ hsqrt_pos)
    have hfrac_gt : δ < δ / (1 - δ * Real.sqrt (s * ε m)) :=
      (lt_div_iff₀ hden_pos).mpr (mul_lt_of_lt_one_right hδ hden_lt)
    have hterm_lt :
        α / (m : ℝ) < (δ / (1 - δ * Real.sqrt (s * ε m)) - lam) * Real.sqrt (s * ε m) := by
      have hsub := sub_lt_sub_right hfrac_gt lam
      have hmul := mul_lt_mul_of_pos_right hsub hsqrt_pos
      have hsqrt_eq := sqrt_mul_div_sq hs.le hc.le hm1
      calc α / (m : ℝ) = (δ - lam) * (Real.sqrt (s * c) / (m : ℝ)) := by dsimp only [α]; ring
        _ = (δ - lam) * Real.sqrt (s * ε m) := by rw [← hsqrt_eq]
        _ < (δ / (1 - δ * Real.sqrt (s * ε m)) - lam) * Real.sqrt (s * ε m) := hmul
    have hfactor_gt : 1 + (1 + α) / (m : ℝ) < 1 + trigaMu s δ lam ε (m + 1) := by
      rw [one_add_trigaMu_succ s δ lam hεm.le hεm1, sqrt_div_sq_ratio_rev hc hm1]
      have hsplit : 1 + (1 + α) / (m : ℝ) = ((m : ℝ) + 1) / (m : ℝ) + α / (m : ℝ) := by
        field_simp [hm_pos.ne']
        ring
      linarith
    have h1x_pos : 0 < 1 + (1 + α) / (m : ℝ) := by positivity
    have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
    rw [Real.log_inv] at hlog_inv
    have hid_frac : 1 - (1 + (1 + α) / (m : ℝ))⁻¹ = (1 + α) / (((m + 1 : ℕ) : ℝ) + α) := by
      push_cast
      have hm_α_ne : (m : ℝ) + 1 + α ≠ 0 := by positivity
      field_simp [hm_pos.ne', hm_α_ne]
      ring
    have hlog_le : Real.log (1 + (1 + α) / (m : ℝ)) ≤ Real.log (1 + trigaMu s δ lam ε (m + 1)) :=
      Real.log_le_log h1x_pos hfactor_gt.le
    linarith
  have hpow_le : ∀ k ≥ k₀,
      C₁ * ((k : ℝ) + 1 + α) ^ (1 + α) ≤ trigaGamma s δ lam ε k₀ k := fun k hk ↦ by
    have hsum_log :
        ∑ j ∈ Finset.Icc k₀ k, (1 + α) / ((j : ℝ) + α) ≤
          Real.log (trigaGamma s δ lam ε k₀ k) := by
      rw [trigaGamma_def, Real.log_prod (fun j hj ↦ (hμ_pos j (Finset.mem_Icc.mp hj).1).ne')]
      exact Finset.sum_le_sum fun j hj ↦ hfactor_log j (Finset.mem_Icc.mp hj).1
    have hanti : AntitoneOn (fun t : ℝ ↦ 1 / (t + α)) (Set.Icc (k₀ : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      intro t₁ ht₁ t₂ ht₂ h12
      have ht1_pos : 0 < t₁ + α := by linarith [ht₁.1, (Nat.cast_nonneg k₀ : (0 : ℝ) ≤ k₀)]
      exact div_le_div_of_nonneg_left zero_le_one ht1_pos (by linarith)
    have hint_sum := hanti.integral_le_sum_Ico (by omega : k₀ ≤ k + 1)
    have hint_eq :
        (∫ t in (k₀ : ℝ)..((k + 1 : ℕ) : ℝ), 1 / (t + α)) =
          Real.log ((k : ℝ) + 1 + α) - Real.log ((k₀ : ℝ) + α) := by
      rw [intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ 1 / u) α,
        integral_one_div_of_pos hk₀_α_pos (by positivity),
        Real.log_div (by positivity) hk₀_α_pos.ne']
      push_cast
      ring_nf
    have hsum_mul :
        (1 + α) * (Real.log ((k : ℝ) + 1 + α) - Real.log ((k₀ : ℝ) + α)) ≤
          ∑ j ∈ Finset.Icc k₀ k, (1 + α) / ((j : ℝ) + α) := by
      rw [← hint_eq]
      refine (mul_le_mul_of_nonneg_left hint_sum (by linarith : 0 ≤ 1 + α)).trans_eq ?_
      rw [show Finset.Ico k₀ (k + 1) = Finset.Icc k₀ k from Finset.Ico_succ_right_eq_Icc k₀ k,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hexp := Real.exp_le_exp.mpr (hsum_mul.trans hsum_log)
    rw [Real.exp_log (hγ_pos k)] at hexp
    have hexp_lhs :
        Real.exp ((1 + α) * (Real.log ((k : ℝ) + 1 + α) - Real.log ((k₀ : ℝ) + α))) =
          C₁ * ((k : ℝ) + 1 + α) ^ (1 + α) := by
      have hid :
          (1 + α) * (Real.log ((k : ℝ) + 1 + α) - Real.log ((k₀ : ℝ) + α)) =
            Real.log ((k₀ : ℝ) + α) * (-(1 + α)) + Real.log ((k : ℝ) + 1 + α) * (1 + α) := by
        ring
      rw [hid, Real.exp_add, ← Real.rpow_def_of_pos hk₀_α_pos,
        ← Real.rpow_def_of_pos (by positivity : 0 < (k : ℝ) + 1 + α)]
    linarith
  have hsq_lt : ∀ k ≥ k₀, C₁ * (k : ℝ) ^ 2 < trigaGamma s δ lam ε k₀ k := fun k hk ↦ by
    have hk_gt_one : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    have h1 : (k : ℝ) ^ 2 < (k : ℝ) ^ (1 + α) := by
      simpa only [Real.rpow_two] using
        Real.rpow_lt_rpow_of_exponent_lt hk_gt_one (by linarith : (2 : ℝ) < 1 + α)
    have h2 : (k : ℝ) ^ (1 + α) < ((k : ℝ) + 1 + α) ^ (1 + α) :=
      Real.rpow_lt_rpow (Nat.cast_nonneg k) (by linarith) (by linarith)
    exact (mul_lt_mul_of_pos_left (h1.trans h2) hC₁_pos).trans_le (hpow_le k hk)
  refine ⟨hC₁_pos, hpow_le, hsq_lt, ?_⟩
  have hbase_top :
      Tendsto (fun k : ℕ ↦ C₁ * ((k : ℝ) + 1) ^ (α - 1)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hα)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop hC₁_pos
  refine tendsto_atTop_mono' atTop ?_ hbase_top
  filter_upwards [eventually_ge_atTop k₀] with k hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlow : C₁ * ((k : ℝ) + 1) ^ (1 + α) ≤ trigaGamma s δ lam ε k₀ (k + 1) := by
    have h1 : ((k : ℝ) + 1) ^ (1 + α) ≤ (((k + 1 : ℕ) : ℝ) + 1 + α) ^ (1 + α) :=
      Real.rpow_le_rpow hk1_pos.le (by push_cast; linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left h1 hC₁_pos.le).trans (hpow_le (k + 1) (by omega))
  have hdiv := div_le_div_of_nonneg_right hlow (sq_nonneg ((k : ℝ) + 1))
  refine hdiv.trans_eq' ?_
  have hrpow : ((k : ℝ) + 1) ^ (1 + α) / ((k : ℝ) + 1) ^ 2 = ((k : ℝ) + 1) ^ (α - 1) := by
    rw [← Real.rpow_two ((k : ℝ) + 1), ← Real.rpow_sub hk1_pos]
    congr 1; ring
  rw [mul_div_assoc, hrpow]

end GammaLowerBound


end

end Papers.arxiv_2601_23035
