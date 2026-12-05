module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Yashunsky, Dmitrii Tabalin, "Value
   distributions for read-once polynomials on finite fields", arXiv:2608.00081v1
   (arXiv:2608.00081), https://arxiv.org/abs/2608.00081. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00081.Defs
public import Papers.arxiv_2608_00081.MixedSharpCap
import Papers.arxiv_2608_00081.DCoreReserve
import Papers.arxiv_2608_00081.KCoreRank
import Papers.arxiv_2608_00081.SharpFamily

/-!
# Sharp Mixed Inequality and K-Core Bounds (`arXiv:2608.00081v1`)

This module re-exports `Papers.«arxiv-2608.00081».MixedSharpCap` and completes the direct-cap
endpoint verification, the sharp mixed scalar inequality, and the scalar K×D, D×K, and combined
K-core block inequalities for Alexey Yashunsky and Dmitrii Tabalin, *Value distributions for
read-once polynomials on finite fields* (`arXiv:2608.00081v1`), under standard Lean axioms.

## Main Declarations

* `mixed_sharp_ineq`: the sharp mixed scalar inequality
  `(1 - t) ^ k * delta k p ≤ delta k ((1 - t) * p - (k - 2) * psi k t * delta k p)` for `4 ≤ k`,
  `0 ≤ p ≤ capRoot k`, and `t ∈ [0, 1]`.
* `kdCore_blocks`, `dkCore_blocks`, and `kCore_blocks`: scalar K×D, D×K, and combined K-core
  alignment and cap inequalities on sorted nonnegative `(k - 1)`-blocks.

## Source Correspondence

* `lem:mixed-sharp`, `eq:mixed-sharp`, `app:mixed-sharp`
  (`all_q_standalone.tex:1269-1292, 1873-2030`): `mixed_sharp_ineq`.
* `thm:K-core`, `eq:KD-floor`..`eq:KD-cancellation` (`all_q_standalone.tex:1296-1366`):
  `kdCore_blocks`, `dkCore_blocks`, `kCore_blocks`.
-/

public section

namespace Papers.arxiv_2608_00081

open scoped BigOperators

/-! ## Endpoint inequality `1 ≤ mixedPhi k (1 - capRoot k) (capRoot k)` for `5 ≤ k` -/

private noncomputable def mixedEndL (n : ℕ) (s : ℝ) : ℝ :=
  s * (1 - s) * ((n : ℝ) + (1 + ((n : ℝ) - 1) * s) + (1 + ((n : ℝ) - 1) * s) ^ 2) /
    (1 + ((n : ℝ) - 1) * s)

private noncomputable def mixedEndR (n : ℕ) (s : ℝ) : ℝ :=
  let E := 1 + ((n : ℝ) - 1) * s
  let q₀ := (n : ℝ) + E
  (3 * q₀ ^ 2 + ((n : ℝ) - 1) * E ^ 2) / (q₀ * (3 * q₀ + ((n : ℝ) - 1) * E))

private lemma mixedEndL_mono {n : ℕ} (hn : 4 ≤ n) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1 / (2 * Real.sqrt (n : ℝ))) :
    mixedEndL n s₁ ≤ mixedEndL n s₂ := by
  have hn4 : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs₂_q : s₂ ≤ 1 / 4 :=
    hs₂.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hs_prod : s₁ * s₂ ≤ 1 / (4 * (n : ℝ)) := by
    calc
      s₁ * s₂ ≤ (1 / (2 * Real.sqrt (n : ℝ))) * (1 / (2 * Real.sqrt (n : ℝ))) :=
        mul_le_mul (hs₁₂.trans hs₂) hs₂ (hs₁.trans hs₁₂) (by positivity)
      _ = 1 / (4 * (Real.sqrt (n : ℝ)) ^ 2) := by ring
      _ = 1 / (4 * (n : ℝ)) := by rw [Real.sq_sqrt (by positivity)]
  have hs_sq_sum : s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2 ≤ 3 / (4 * (n : ℝ)) := by
    have h1 : s₁ ^ 2 ≤ s₁ * s₂ := by nlinarith
    have h2 : s₂ ^ 2 ≤ 1 / (4 * (n : ℝ)) := by
      calc
        s₂ ^ 2 ≤ (1 / (2 * Real.sqrt (n : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (hs₁.trans hs₁₂) hs₂ 2
        _ = 1 / (4 * (Real.sqrt (n : ℝ)) ^ 2) := by ring
        _ = 1 / (4 * (n : ℝ)) := by rw [Real.sq_sqrt (by positivity)]
    have h3 : 1 / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ)) = 3 / (4 * (n : ℝ)) := by
      ring
    linarith
  set E₁ := 1 + ((n : ℝ) - 1) * s₁
  set E₂ := 1 + ((n : ℝ) - 1) * s₂
  have hE₁ : 0 < E₁ := by dsimp [E₁]; nlinarith
  have hE₂ : 0 < E₂ := by dsimp [E₂]; nlinarith
  have hsplit : ∀ s : ℝ, 1 + ((n : ℝ) - 1) * s ≠ 0 →
      mixedEndL n s =
        (n : ℝ) * s * (1 - s) / (1 + ((n : ℝ) - 1) * s) +
          s * (1 - s) * (2 + ((n : ℝ) - 1) * s) := by
    intro s hs_ne
    dsimp [mixedEndL]
    have hnum :
        s * (1 - s) * ((n : ℝ) + (1 + ((n : ℝ) - 1) * s) + (1 + ((n : ℝ) - 1) * s) ^ 2) =
          (n : ℝ) * s * (1 - s) +
            s * (1 - s) * (2 + ((n : ℝ) - 1) * s) * (1 + ((n : ℝ) - 1) * s) := by
      ring
    rw [hnum, add_div, mul_div_cancel_right₀ _ hs_ne]
  rw [hsplit s₁ hE₁.ne', hsplit s₂ hE₂.ne']
  have hd1 : (n : ℝ) * s₁ * (1 - s₁) / E₁ ≤ (n : ℝ) * s₂ * (1 - s₂) / E₂ := by
    rw [div_le_div_iff₀ hE₁ hE₂]
    have hid : (n : ℝ) * s₂ * (1 - s₂) * E₁ - (n : ℝ) * s₁ * (1 - s₁) * E₂ =
        (n : ℝ) * (s₂ - s₁) * (1 - s₁ - s₂ - ((n : ℝ) - 1) * (s₁ * s₂)) := by
      dsimp [E₁, E₂]; ring
    have hpos : 0 ≤ 1 - s₁ - s₂ - ((n : ℝ) - 1) * (s₁ * s₂) := by
      have hmul : ((n : ℝ) - 1) * (s₁ * s₂) ≤ (n : ℝ) * (1 / (4 * (n : ℝ))) := by
        calc
          ((n : ℝ) - 1) * (s₁ * s₂) ≤ (n : ℝ) * (s₁ * s₂) := by nlinarith
          _ ≤ (n : ℝ) * (1 / (4 * (n : ℝ))) := mul_le_mul_of_nonneg_left hs_prod (by positivity)
      have hq : (n : ℝ) * (1 / (4 * (n : ℝ))) = 1 / 4 := by
        field_simp [show (n : ℝ) ≠ 0 by positivity]
      linarith
    have hprod_nn : 0 ≤ (n : ℝ) * (s₂ - s₁) * (1 - s₁ - s₂ - ((n : ℝ) - 1) * (s₁ * s₂)) :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hs₁₂)) hpos
    linarith
  have hd2 : s₁ * (1 - s₁) * (2 + ((n : ℝ) - 1) * s₁) ≤
      s₂ * (1 - s₂) * (2 + ((n : ℝ) - 1) * s₂) := by
    have hid : s₂ * (1 - s₂) * (2 + ((n : ℝ) - 1) * s₂) -
        s₁ * (1 - s₁) * (2 + ((n : ℝ) - 1) * s₁) =
        (s₂ - s₁) * (2 + ((n : ℝ) - 3) * (s₁ + s₂) -
          ((n : ℝ) - 1) * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) := by ring
    have hmul : ((n : ℝ) - 1) * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) ≤ 3 / 4 := by
      have h1 : ((n : ℝ) - 1) * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) ≤
          (n : ℝ) * (3 / (4 * (n : ℝ))) := by
        calc
          ((n : ℝ) - 1) * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) ≤
              (n : ℝ) * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) := by
                nlinarith [sq_nonneg s₁, sq_nonneg s₂]
          _ ≤ (n : ℝ) * (3 / (4 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hs_sq_sum (by positivity)
      have h2 : (n : ℝ) * (3 / (4 * (n : ℝ))) = 3 / 4 := by
        field_simp [show (n : ℝ) ≠ 0 by positivity]
      linarith
    have hbr : 0 ≤ 2 + ((n : ℝ) - 3) * (s₁ + s₂) -
        ((n : ℝ) - 1) * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) := by nlinarith
    have hprod_nn : 0 ≤ (s₂ - s₁) * (2 + ((n : ℝ) - 3) * (s₁ + s₂) -
        ((n : ℝ) - 1) * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) :=
      mul_nonneg (sub_nonneg.mpr hs₁₂) hbr
    linarith
  linarith

private lemma mixedEndR_anti {n : ℕ} (hn : 4 ≤ n) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1 / (2 * Real.sqrt (n : ℝ))) :
    mixedEndR n s₂ ≤ mixedEndR n s₁ := by
  set r := Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hn_pos
  have hr_sq : r ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hn4 : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hr_ge2 : (2 : ℝ) ≤ r := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  set N := (n : ℝ) - 1
  have hN_pos : 0 < N := by dsimp [N]; linarith
  set E₁ := 1 + N * s₁
  set E₂ := 1 + N * s₂
  set q₁ := (n : ℝ) + E₁
  set q₂ := (n : ℝ) + E₂
  have hE₁_pos : 0 < E₁ := by dsimp [E₁]; positivity
  have hE₂_pos : 0 < E₂ := by dsimp [E₂]; nlinarith
  have hq₁_pos : 0 < q₁ := by dsimp [q₁]; positivity
  have hq₂_pos : 0 < q₂ := by dsimp [q₂]; positivity
  set x₁ := E₁ / q₁
  set x₂ := E₂ / q₂
  have hx₁_nn : 0 ≤ x₁ := div_nonneg hE₁_pos.le hq₁_pos.le
  have hx₁₂ : x₁ ≤ x₂ := by
    dsimp [x₁, x₂, q₁, q₂]
    rw [div_le_div_iff₀ hq₁_pos hq₂_pos]
    have hE₁₂ : E₁ ≤ E₂ := by dsimp [E₁, E₂]; nlinarith
    nlinarith
  have hE₂_le_r : E₂ ≤ r := by
    have h1 : N * s₂ ≤ (r ^ 2) * (1 / (2 * r)) := by
      rw [hr_sq]
      have : N ≤ (n : ℝ) := by dsimp [N]; linarith
      exact mul_le_mul this hs₂ (hs₁.trans hs₁₂) hn_pos.le
    have h2 : r ^ 2 * (1 / (2 * r)) = r / 2 := by field_simp [hr_pos.ne']
    dsimp [E₂]; linarith
  have hx₂_mul : (r + 1) * x₂ ≤ 1 := by
    dsimp [x₂]
    rw [mul_div_assoc', div_le_one hq₂_pos]
    dsimp [q₂]
    rw [← hr_sq]
    nlinarith
  have hx₁_mul : (r + 1) * x₁ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hx₁₂ (by linarith)).trans hx₂_mul
  have hR_eq : ∀ s : ℝ, 0 ≤ s →
      let E := 1 + N * s
      let q := (n : ℝ) + E
      let x := E / q
      mixedEndR n s = (3 + N * x ^ 2) / (3 + N * x) := by
    intro s hs
    dsimp [mixedEndR, N]
    set E := 1 + ((n : ℝ) - 1) * s
    set q := (n : ℝ) + E
    have hE : 0 < E := by dsimp [E]; nlinarith
    have hq : 0 < q := by dsimp [q]; linarith
    have hd1 : 0 < 3 * q + ((n : ℝ) - 1) * E := by nlinarith
    have hnum : 3 + ((n : ℝ) - 1) * (E / q) ^ 2 = (3 * q ^ 2 + ((n : ℝ) - 1) * E ^ 2) / q ^ 2 := by
      field_simp [hq.ne']
    have hden : 3 + ((n : ℝ) - 1) * (E / q) = (3 * q + ((n : ℝ) - 1) * E) / q := by
      field_simp [hq.ne']
    rw [hnum, hden]
    field_simp [hq.ne', hd1.ne']
  rw [hR_eq s₂ (hs₁.trans hs₁₂), hR_eq s₁ hs₁]
  have hd1 : 0 < 3 + N * x₁ := by positivity
  have hd2 : 0 < 3 + N * x₂ := by nlinarith
  rw [div_le_div_iff₀ hd2 hd1]
  have hid : (3 + N * x₂ ^ 2) * (3 + N * x₁) - (3 + N * x₁ ^ 2) * (3 + N * x₂) =
      N * (x₂ - x₁) * (3 * (x₁ + x₂) - 3 + N * x₁ * x₂) := by ring
  have hsum_le : 3 * (x₁ + x₂) ≤ 2 := by
    have h1 : 3 * x₁ ≤ (r + 1) * x₁ := mul_le_mul_of_nonneg_right (by linarith) hx₁_nn
    have h2 : 3 * x₂ ≤ (r + 1) * x₂ := mul_le_mul_of_nonneg_right (by linarith) (hx₁_nn.trans hx₁₂)
    linarith
  have hprod_le : N * x₁ * x₂ ≤ 1 := by
    have hN_eq : N = (r + 1) * (r - 1) := by dsimp [N]; rw [← hr_sq]; ring
    have hr1_le : (r - 1) * x₂ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith) (hx₁_nn.trans hx₁₂)).trans hx₂_mul
    calc
      N * x₁ * x₂ = ((r + 1) * x₁) * ((r - 1) * x₂) := by rw [hN_eq]; ring
      _ ≤ 1 * 1 := mul_le_mul hx₁_mul hr1_le (mul_nonneg (by linarith) (hx₁_nn.trans hx₁₂))
        zero_le_one
      _ = 1 := one_mul 1
  have hbr : 3 * (x₁ + x₂) - 3 + N * x₁ * x₂ ≤ 0 := by linarith
  have hprod_np : N * (x₂ - x₁) * (3 * (x₁ + x₂) - 3 + N * x₁ * x₂) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hN_pos.le (sub_nonneg.mpr hx₁₂)) hbr
  linarith

private lemma one_le_mixedPhi_cap_of_five_le {k : ℕ} (hk : 5 ≤ k) :
    1 ≤ mixedPhi k (1 - capRoot k) (capRoot k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : 4 ≤ n := by omega
  set T := capRoot (n + 1)
  set a := 1 - T
  set s := a ^ n
  have hT_ioo := capRoot_mem_Ioo (k := n + 1) (by omega)
  have hT_pos : 0 < T := hT_ioo.1
  have ha_pos : 0 < a := sub_pos.mpr hT_ioo.2
  have hn_pos : (0 : ℝ) < n := by positivity
  set E := 1 + ((n : ℝ) - 1) * s
  set q₀ := (n : ℝ) + E
  have hE_pos : 0 < E := by
    dsimp [E]
    have : 0 ≤ (n : ℝ) - 1 := by linarith [show (4 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
    have : 0 ≤ s := pow_nonneg ha_pos.le n
    positivity
  have hq₀_pos : 0 < q₀ := by dsimp [q₀]; positivity
  have hcap := cap_complement_eq (k := n + 1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hcap
  have ha_q₀ : a * q₀ = (n : ℝ) := by
    have hap : a ^ (n + 1) = a * s := by dsimp [s]; rw [pow_succ, mul_comm]
    rw [show 1 - capRoot (n + 1) = a from rfl, hap] at hcap
    dsimp [q₀, E]; linarith
  have ha_eq : a = (n : ℝ) / q₀ := eq_div_of_mul_eq hq₀_pos.ne' ha_q₀
  have hT_eq : T = E / q₀ := by
    have : T = 1 - a := by dsimp [a]; ring
    rw [this, ha_eq]; dsimp [q₀]; field_simp [hq₀_pos.ne']; ring
  have hPhi_ge : mixedEndL n s / mixedEndR n s ≤ mixedPhi (n + 1) a T := by
    have h1a : 1 - a = T := by dsimp [a]; ring
    have hSn : mixedGeomSum n a = q₀ * (1 - s) / E := by
      have hg := one_sub_mul_mixedGeomSum n a
      rw [h1a, hT_eq] at hg
      field_simp [hq₀_pos.ne', hE_pos.ne'] at hg ⊢
      linarith
    have h1aT : 1 - a * T = a * (1 + T ^ 2 / a) := by
      field_simp [ha_pos.ne']; dsimp [a]; ring
    have hbern : s * ((q₀ + E ^ 2) / q₀) ≤ (1 - a * T) ^ n := by
      rw [h1aT, mul_pow]
      have hT2a_nn : 0 ≤ T ^ 2 / a := by positivity
      have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ T ^ 2 / a) n
      have hval : 1 + (n : ℝ) * (T ^ 2 / a) = (q₀ + E ^ 2) / q₀ := by
        rw [ha_eq, hT_eq]; field_simp [hn_pos.ne', hq₀_pos.ne']
      rw [← hval]
      exact mul_le_mul_of_nonneg_left hb (pow_nonneg ha_pos.le n)
    have hSn_nn : 0 ≤ mixedGeomSum n a := (mixedGeomSum_pos (by omega) ha_pos.le).le
    have hL_le : mixedEndL n s ≤ mixedGeomSum n a * (1 - a * T) ^ n := by
      have hmul := mul_le_mul_of_nonneg_left hbern hSn_nn
      have heq : mixedGeomSum n a * (s * ((q₀ + E ^ 2) / q₀)) = mixedEndL n s := by
        rw [hSn]
        have hstep : q₀ * (1 - s) / E * (s * ((q₀ + E ^ 2) / q₀)) =
            s * (1 - s) * (q₀ + E ^ 2) / E := by
          field_simp [hq₀_pos.ne', hE_pos.ne']
        rw [hstep]
        dsimp [mixedEndL, q₀, E]
      rwa [heq] at hmul
    have hR_eq : (3 + (((n + 1 : ℕ) : ℝ) - 2) * (1 - a) * T) /
        (3 + (((n + 1 : ℕ) : ℝ) - 2) * T) = mixedEndR n s := by
      rw [h1a, hT_eq]
      simp only [Nat.cast_add, Nat.cast_one]
      have hN : (n : ℝ) + 1 - 2 = (n : ℝ) - 1 := by ring
      rw [hN]
      have hnum : 3 + ((n : ℝ) - 1) * (E / q₀) * (E / q₀) =
          (3 * q₀ ^ 2 + ((n : ℝ) - 1) * E ^ 2) / q₀ ^ 2 := by
        field_simp [hq₀_pos.ne']
      have hden : 3 + ((n : ℝ) - 1) * (E / q₀) = (3 * q₀ + ((n : ℝ) - 1) * E) / q₀ := by
        field_simp [hq₀_pos.ne']
      have hd2 : 0 < 3 * q₀ + ((n : ℝ) - 1) * E := by
        have : 0 ≤ ((n : ℝ) - 1) * E := by
          have : 0 ≤ (n : ℝ) - 1 := by linarith [show (4 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
          positivity
        linarith
      rw [hnum, hden]
      change _ = (3 * q₀ ^ 2 + ((n : ℝ) - 1) * E ^ 2) / (q₀ * (3 * q₀ + ((n : ℝ) - 1) * E))
      field_simp [hq₀_pos.ne', hd2.ne']
    have hR_pos : 0 < mixedEndR n s := by
      rw [← hR_eq]
      have hN : 0 ≤ ((n + 1 : ℕ) : ℝ) - 2 := by
        simp only [Nat.cast_add, Nat.cast_one]
        linarith [show (4 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
      rw [h1a]
      have : 0 ≤ (((n + 1 : ℕ) : ℝ) - 2) * T * T := by positivity
      have : 0 ≤ (((n + 1 : ℕ) : ℝ) - 2) * T := by positivity
      positivity
    have hPhi_eq : mixedPhi (n + 1) a T =
        (mixedGeomSum n a * (1 - a * T) ^ n) / mixedEndR n s := by
      rw [← hR_eq, mixedPhi_eq, Nat.add_sub_cancel, div_div_eq_mul_div, mul_div_assoc]
    rw [hPhi_eq]
    exact div_le_div_of_nonneg_right hL_le hR_pos.le
  have hs_up : s ≤ 1 / (2 * Real.sqrt (n : ℝ)) := by
    by_cases hn4_eq : n = 4
    · subst hn4_eq
      have hT4 := capRoot_bounds_five.1
      have hs4 : s ≤ (700 / 1000 : ℝ) ^ 4 :=
        pow_le_pow_left₀ ha_pos.le (by dsimp [a, T]; linarith) 4
      have hsq4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
        rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq4]
      linarith [show (700 / 1000 : ℝ) ^ 4 ≤ 1 / (2 * 2) by norm_num]
    · have h := one_sub_capRoot_pow_le_inv_two_sqrt (k := n + 1) (by omega)
      simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, a, T, s] using h
  suffices hLR : mixedEndR n s ≤ mixedEndL n s by
    have hR_pos : 0 < mixedEndR n s := by
      dsimp [mixedEndR]
      have : 0 ≤ ((n : ℝ) - 1) * E ^ 2 := by
        have : 0 ≤ (n : ℝ) - 1 := by linarith [show (4 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
        positivity
      have : 0 ≤ ((n : ℝ) - 1) * E := by
        have : 0 ≤ (n : ℝ) - 1 := by linarith [show (4 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
        positivity
      positivity
    exact ((one_le_div hR_pos).mpr hLR).trans hPhi_ge
  have hs_def : s = (1 - capRoot (n + 1)) ^ n := rfl
  clear hPhi_ge hT_eq ha_eq ha_q₀ hcap hq₀_pos hE_pos q₀ E hn_pos ha_pos hT_pos hT_ioo
  by_cases hn9 : n ≤ 9
  · interval_cases n
    · have hT := capRoot_bounds_five.2
      have hs_lo : (235 / 1000 : ℝ) ≤ s := by
        rw [hs_def]
        exact (by norm_num : (235 / 1000 : ℝ) ≤ (699 / 1000) ^ 4).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith) 4)
      exact (mixedEndR_anti hn (by norm_num) hs_lo hs_up).trans
        ((by norm_num [mixedEndR, mixedEndL] : mixedEndR 4 (235 / 1000) ≤
          mixedEndL 4 (235 / 1000)).trans (mixedEndL_mono hn (by norm_num) hs_lo hs_up))
    · have hT := capRoot_bounds_six.2
      have hs_lo : (205 / 1000 : ℝ) ≤ s := by
        rw [hs_def]
        exact (by norm_num : (205 / 1000 : ℝ) ≤ (731 / 1000) ^ 5).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith) 5)
      exact (mixedEndR_anti hn (by norm_num) hs_lo hs_up).trans
        ((by norm_num [mixedEndR, mixedEndL] : mixedEndR 5 (205 / 1000) ≤
          mixedEndL 5 (205 / 1000)).trans (mixedEndL_mono hn (by norm_num) hs_lo hs_up))
    · have hT := capRoot_bounds_seven.2
      have hs_lo : (184 / 1000 : ℝ) ≤ s := by
        rw [hs_def]
        exact (by norm_num : (184 / 1000 : ℝ) ≤ (756 / 1000) ^ 6).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith) 6)
      exact (mixedEndR_anti hn (by norm_num) hs_lo hs_up).trans
        ((by norm_num [mixedEndR, mixedEndL] : mixedEndR 6 (184 / 1000) ≤
          mixedEndL 6 (184 / 1000)).trans (mixedEndL_mono hn (by norm_num) hs_lo hs_up))
    · have hT := capRoot_bounds_eight.2
      have hs_lo : (167 / 1000 : ℝ) ≤ s := by
        rw [hs_def]
        exact (by norm_num : (167 / 1000 : ℝ) ≤ (776 / 1000) ^ 7).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith) 7)
      exact (mixedEndR_anti hn (by norm_num) hs_lo hs_up).trans
        ((by norm_num [mixedEndR, mixedEndL] : mixedEndR 7 (167 / 1000) ≤
          mixedEndL 7 (167 / 1000)).trans (mixedEndL_mono hn (by norm_num) hs_lo hs_up))
    · have hT := capRoot_bounds_nine.2
      have hs_lo : (152 / 1000 : ℝ) ≤ s := by
        rw [hs_def]
        exact (by norm_num : (152 / 1000 : ℝ) ≤ (792 / 1000) ^ 8).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith) 8)
      exact (mixedEndR_anti hn (by norm_num) hs_lo hs_up).trans
        ((by norm_num [mixedEndR, mixedEndL] : mixedEndR 8 (152 / 1000) ≤
          mixedEndL 8 (152 / 1000)).trans (mixedEndL_mono hn (by norm_num) hs_lo hs_up))
    · have hT := capRoot_bounds_ten.2
      have hs_lo : (141 / 1000 : ℝ) ≤ s := by
        rw [hs_def]
        exact (by norm_num : (141 / 1000 : ℝ) ≤ (806 / 1000) ^ 9).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith) 9)
      exact (mixedEndR_anti hn (by norm_num) hs_lo hs_up).trans
        ((by norm_num [mixedEndR, mixedEndL] : mixedEndR 9 (141 / 1000) ≤
          mixedEndL 9 (141 / 1000)).trans (mixedEndL_mono hn (by norm_num) hs_lo hs_up))
  · push Not at hn9
    have hs_lo : 4 / (3 * (n : ℝ)) ≤ s := by
      have h := four_div_three_mul_le_one_sub_capRoot_pow (k := n + 1) (by omega)
      simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, hs_def] using h
    have hmid : mixedEndR n (4 / (3 * (n : ℝ))) ≤ mixedEndL n (4 / (3 * (n : ℝ))) := by
      set x := (n : ℝ)
      have hx10 : 10 ≤ x := Nat.ofNat_le_cast.mpr hn9
      set m := x - 10
      have hm_nn : 0 ≤ m := sub_nonneg.mpr hx10
      have hx_pos : 0 < x := by linarith
      have hd1 : 0 < 7 * x - 4 := by linarith
      have hd2 : 0 < 3 * x ^ 2 + 7 * x - 4 := by nlinarith
      have hd3 : 0 < 3 * (3 * x ^ 2 + 7 * x - 4) + (x - 1) * (7 * x - 4) := by nlinarith
      have hE_val : 1 + (x - 1) * (4 / (3 * x)) = (7 * x - 4) / (3 * x) := by
        field_simp [hx_pos.ne']; ring
      have hq_val : x + (7 * x - 4) / (3 * x) = (3 * x ^ 2 + 7 * x - 4) / (3 * x) := by
        field_simp [hx_pos.ne']; ring
      have hL_val : mixedEndL n (4 / (3 * x)) =
          4 * (3 * x - 4) * (9 * x ^ 3 + 70 * x ^ 2 - 68 * x + 16) /
            (27 * x ^ 3 * (7 * x - 4)) := by
        dsimp [mixedEndL]; change _ * _ * (x + (1 + (x - 1) * _) + _) / _ = _
        rw [hE_val, hq_val]
        field_simp [hx_pos.ne', hd1.ne']; ring
      have hR_val : mixedEndR n (4 / (3 * x)) =
          (3 * (3 * x ^ 2 + 7 * x - 4) ^ 2 + (x - 1) * (7 * x - 4) ^ 2) /
            ((3 * x ^ 2 + 7 * x - 4) * (3 * (3 * x ^ 2 + 7 * x - 4) + (x - 1) * (7 * x - 4))) := by
        dsimp [mixedEndR]
        change (3 * (x + (1 + (x - 1) * (4 / (3 * x)))) ^ 2 +
            (x - 1) * (1 + (x - 1) * (4 / (3 * x))) ^ 2) /
          ((x + (1 + (x - 1) * (4 / (3 * x)))) *
            (3 * (x + (1 + (x - 1) * (4 / (3 * x)))) +
              (x - 1) * (1 + (x - 1) * (4 / (3 * x))))) = _
        rw [hE_val, hq_val]
        have hd3' : 3 * ((3 * x ^ 2 + 7 * x - 4) / (3 * x)) + (x - 1) * ((7 * x - 4) / (3 * x)) =
            (3 * (3 * x ^ 2 + 7 * x - 4) + (x - 1) * (7 * x - 4)) / (3 * x) := by ring
        rw [hd3']
        field_simp [hx_pos.ne', hd2.ne', hd3.ne']
      rw [hR_val, hL_val, div_le_div_iff₀ (mul_pos hd2 hd3) (by positivity)]
      have hid : 4 * (3 * x - 4) * (9 * x ^ 3 + 70 * x ^ 2 - 68 * x + 16) *
            ((3 * x ^ 2 + 7 * x - 4) * (3 * (3 * x ^ 2 + 7 * x - 4) + (x - 1) * (7 * x - 4))) -
          (3 * (3 * x ^ 2 + 7 * x - 4) ^ 2 + (x - 1) * (7 * x - 4) ^ 2) *
            (27 * x ^ 3 * (7 * x - 4)) =
          81 * x ^ 8 + 18585 * x ^ 7 + 28530 * x ^ 6 - 221464 * x ^ 5 + 124544 * x ^ 4 +
            152192 * x ^ 3 - 180224 * x ^ 2 + 65536 * x - 8192 := by ring
      have hP_pos : 0 ≤ 81 * x ^ 8 + 18585 * x ^ 7 + 28530 * x ^ 6 - 221464 * x ^ 5 +
          124544 * x ^ 4 + 152192 * x ^ 3 - 180224 * x ^ 2 + 65536 * x - 8192 := by
        have hx_m : x = m + 10 := by dsimp [m]; ring
        rw [hx_m]
        have hid2 : 81 * (m + 10) ^ 8 + 18585 * (m + 10) ^ 7 + 28530 * (m + 10) ^ 6 -
            221464 * (m + 10) ^ 5 + 124544 * (m + 10) ^ 4 + 152192 * (m + 10) ^ 3 -
            180224 * (m + 10) ^ 2 + 65536 * (m + 10) - 8192 =
            201713856768 + 143160094656 * m + 43440471936 * m ^ 2 + 7312619952 * m ^ 3 +
            739021344 * m ^ 4 + 45054836 * m ^ 5 + 1556280 * m ^ 6 + 25065 * m ^ 7 +
            81 * m ^ 8 := by ring
        rw [hid2]
        positivity
      linarith
    exact (mixedEndR_anti hn (by positivity) hs_lo hs_up).trans
      (hmid.trans (mixedEndL_mono hn (by positivity) hs_lo hs_up))

/-! ## Sharp mixed inequality and K-core block theorems -/

/-- Sharp mixed scalar inequality: for `4 ≤ k`, `0 ≤ p ≤ capRoot k`, and `t ∈ [0, 1]`,
`(1 - t) ^ k * delta k p ≤ delta k ((1 - t) * p - (k - 2) * psi k t * delta k p)`. -/
theorem mixed_sharp_ineq {k : ℕ} (hk : 4 ≤ k) {p t : ℝ}
    (hp0 : 0 ≤ p) (hpT : p ≤ capRoot k) (ht : t ∈ Set.Icc 0 1) :
    (1 - t) ^ k * delta k p ≤
      delta k ((1 - t) * p - ((k : ℝ) - 2) * psi k t * delta k p) := by
  have hk2 : 2 ≤ k := by omega
  have hp1 : p ≤ 1 := hpT.trans (capRoot_le_one k)
  rcases le_total t (capRoot k) with htT | hTt
  · have hb_mem : 1 - t ∈ Set.Icc (1 - capRoot k) 1 :=
      ⟨sub_le_sub_left htT 1, by linarith [ht.1]⟩
    have hPhi_T : 1 ≤ mixedPhi k (1 - t) (capRoot k) := by
      by_cases hk4 : k = 4
      · subst hk4; exact one_le_mixedPhi_four hb_mem
      · exact (one_le_mixedPhi_cap_of_five_le (by omega)).trans
          (mixedPhi_b_mono_of_five_le (by omega) hb_mem)
    have hPhi := hPhi_T.trans (mixedPhi_capRoot_le_mixedPhi hk hb_mem hp0 hpT)
    exact direct_cap_of_one_le_mixedPhi hk ⟨hp0, hp1⟩ ht.1 htT hPhi
  · let x : Fin (k - 1) → ℝ := fun i ↦ if i.1 = 0 then p else psi k p
    let y : Fin (k - 1) → ℝ := fun i ↦ if i.1 = 0 then sharpComp k t else psi k t
    have hpsi_p_le : psi k p ≤ p := psi_le_self hk2 ⟨hp0, hp1⟩
    have hpsi_p_nn : 0 ≤ psi k p := psi_nonneg hk2 ⟨hp0, hp1⟩
    have hpsi_t_nn : 0 ≤ psi k t := psi_nonneg hk2 ht
    have hcomp_eq := sharpComp_eq_psi_add_pow hk2 t
    have hcomp_ge : psi k t ≤ sharpComp k t := by
      rw [hcomp_eq]; linarith [pow_nonneg (sub_nonneg.mpr ht.2) k]
    have hx_anti : Antitone x := by
      intro i j hij
      dsimp [x]
      split_ifs with hj hi hi
      · exact le_rfl
      · exfalso; exact hi (Nat.eq_zero_of_le_zero (hj ▸ hij))
      · exact hpsi_p_le
      · exact le_rfl
    have hy_anti : Antitone y := by
      intro i j hij
      dsimp [y]
      split_ifs with hj hi hi
      · exact le_rfl
      · exfalso; exact hi (Nat.eq_zero_of_le_zero (hj ▸ hij))
      · exact hcomp_ge
      · exact le_rfl
    have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ by dsimp [x]; split_ifs <;> linarith
    have hy_nn : ∀ i, 0 ≤ y i := fun i ↦ by dsimp [y]; split_ifs <;> linarith
    have hx_floor : psi k (x ⟨0, by omega⟩) ≤ x ⟨k - 2, by omega⟩ := by
      dsimp [x]
      rw [ite_eq_right_iff.mpr (by omega)]
    have hHt : sharpComp k t ≤ t := (sharpComp_le_iff_capRoot_le hk2 ht).mpr hTt
    have hy_floor : psi k (y ⟨0, by omega⟩) ≤ y ⟨k - 2, by omega⟩ := by
      dsimp [y]
      rw [ite_eq_right_iff.mpr (by omega)]
      exact psi_sharpComp_le_psi hk2 ht hHt
    let i₀ : Fin (k - 1) := ⟨0, by omega⟩
    have hcard_er : (Finset.univ.erase i₀).card = k - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      omega
    have hcast2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk2, Nat.cast_ofNat]
    have hsum_x : ∑ i, x i = p + ((k : ℝ) - 2) * psi k p := by
      rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)]
      have her : ∀ i ∈ Finset.univ.erase i₀, x i = psi k p := fun i hi ↦ by
        have hne : i.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
        simp [x, hne]
      rw [Finset.sum_congr rfl her, Finset.sum_const, nsmul_eq_mul, hcard_er, hcast2]
      simp [x, i₀]
    have hsum_y : ∑ i, y i = 1 - t := by
      rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ i₀)]
      have her : ∀ i ∈ Finset.univ.erase i₀, y i = psi k t := fun i hi ↦ by
        have hne : i.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
        simp [y, hne]
      rw [Finset.sum_congr rfl her, Finset.sum_const, nsmul_eq_mul, hcard_er, hcast2]
      dsimp [y, i₀]; rw [sharpComp_eq]; ring
    have hx_top : x ⟨0, by omega⟩ ≤ 1 - ∑ i, x i := by
      have hp_comp : p ≤ sharpComp k p := (le_sharpComp_iff_le_capRoot hk2 ⟨hp0, hp1⟩).mpr hpT
      rw [hsum_x]; dsimp [x]; rw [sharpComp_eq] at hp_comp; linarith
    have hy_top : y ⟨0, by omega⟩ ≤ 1 - ∑ i, y i := by
      rw [hsum_y]; dsimp [y]; linarith
    have hkk := (kkCore_blocks hk hx_anti hy_anti hx_nn hy_nn hx_floor hy_floor hx_top hy_top).1
    have hC_eq : ∑ i, x i * y i = (1 - t) * p - ((k : ℝ) - 2) * psi k t * delta k p := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ x i * y i) (Finset.mem_univ i₀)]
      have her : ∀ i ∈ Finset.univ.erase i₀, x i * y i = psi k p * psi k t := fun i hi ↦ by
        have hne : i.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
        simp [x, y, hne]
      rw [Finset.sum_congr rfl her, Finset.sum_const, nsmul_eq_mul, hcard_er, hcast2]
      dsimp [x, y, i₀]; rw [sharpComp_eq, delta_eq]; ring
    have hA_eq : ∑ i, x i * y i.rev =
        p * psi k t + psi k p * ((1 - t) - psi k t) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ x i * y i.rev) (Finset.mem_univ i₀)]
      have her : ∀ i ∈ Finset.univ.erase i₀, x i * y i.rev = psi k p * y i.rev := fun i hi ↦ by
        have hne : i.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
        simp [x, hne]
      rw [Finset.sum_congr rfl her, ← Finset.mul_sum]
      have hy0_rev : y i₀.rev = psi k t := by
        dsimp [y]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp [i₀]; omega)
      have hrev_y : ∑ i : Fin (k - 1), y i.rev = 1 - t :=
        (Equiv.Perm.sum_comp Fin.revPerm Finset.univ y (by simp)).trans hsum_y
      have her_y : ∑ i ∈ Finset.univ.erase i₀, y i.rev = (1 - t) - psi k t := by
        have htot := Finset.add_sum_erase Finset.univ (fun i : Fin (k - 1) ↦ y i.rev)
          (Finset.mem_univ i₀)
        linarith
      rw [her_y, show x i₀ = p by simp [x, i₀], hy0_rev]
    have hCA_diff : ∑ i, x i * y i - ∑ i, x i * y i.rev = (1 - t) ^ k * delta k p := by
      rw [hC_eq, hA_eq, delta_eq]
      linear_combination (p - psi k p) * one_sub_sub_mul_psi hk2 t
    rw [← hC_eq, delta_eq k (∑ i, x i * y i)]
    linarith

private lemma kdCore_excess_step {k : ℕ} (hk : 4 ≤ k)
    {p m ℓ U V R S s c E Θ : ℝ}
    (hp0 : 0 ≤ p) (hp_cap : p ≤ capRoot k) (hm_nn : 0 ≤ m) (hℓ_nn : 0 ≤ ℓ)
    (hU : U = p - m) (hU_nn : 0 ≤ U) (hx_floor : psi k p ≤ m)
    (hU_le_R : U ≤ R) (hV_le_S : V ≤ S) (hR_nn : 0 ≤ R) (hS_nn : 0 ≤ S) (hV_nn : 0 ≤ V)
    (hs_nn : 0 ≤ s) (hy_sum : s ≤ 1) (hy_disp : S ≤ s ^ k)
    (hsum_y : s = ((k : ℝ) - 1) * ℓ + S)
    (hc : c = ((k : ℝ) - 1) * m * ℓ + m * S + ℓ * R)
    (hE : E = min (R * V) (S * U)) (hΘ : Θ = c + E) (hΘ_cap : Θ ≤ capRoot k) :
    E ≤ delta k Θ := by
  have hk2 : 2 ≤ k := by omega
  have hk_ge4 : (4 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ, n = (k : ℝ) - 1 := ⟨_, rfl⟩
  have hn_pos : 0 < n := by linarith
  have hc_nn : 0 ≤ c := by rw [hc, ← hn_def]; positivity
  have hE_nn : 0 ≤ E := by rw [hE]; exact le_min (mul_nonneg hR_nn hV_nn) (mul_nonneg hS_nn hU_nn)
  have hΘ_nn : 0 ≤ Θ := by rw [hΘ]; positivity
  have hΘ1 : Θ ≤ 1 := hΘ_cap.trans (capRoot_le_one k)
  by_cases hE0 : E = 0
  · rw [hE0]; exact delta_nonneg hk2 ⟨hΘ_nn, hΘ1⟩
  have hE_pos : 0 < E := lt_of_le_of_ne hE_nn (Ne.symm hE0)
  have hRV_pos : 0 < R * V := hE_pos.trans_le (hE ▸ min_le_left _ _)
  have hSU_pos : 0 < S * U := hE_pos.trans_le (hE ▸ min_le_right _ _)
  have hU_pos : 0 < U := pos_of_mul_pos_right hSU_pos hS_nn
  have hV_pos : 0 < V := pos_of_mul_pos_right hRV_pos hR_nn
  have hS_pos : 0 < S := pos_of_mul_pos_left hSU_pos hU_nn
  have hUV_pos : 0 < U * V := mul_pos hU_pos hV_pos
  obtain ⟨lam, hlam_def⟩ : ∃ lam, lam = E / (U * V) := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ_def⟩ : ∃ Γ, Γ = R - lam * U := ⟨_, rfl⟩
  obtain ⟨Γ', hΓ'_def⟩ : ∃ Γ', Γ' = S - lam * V := ⟨_, rfl⟩
  have hE_lam : lam * U * V = E := by rw [hlam_def]; field_simp [hUV_pos.ne']
  have hlam1 : 1 ≤ lam := by
    rw [hlam_def, one_le_div hUV_pos, hE]
    exact le_min (mul_le_mul_of_nonneg_right hU_le_R hV_nn)
      ((mul_comm U V).trans_le (mul_le_mul_of_nonneg_right hV_le_S hU_nn))
  have hΓ_nn : 0 ≤ Γ := by
    have : lam * U * V ≤ R * V := hE_lam.trans_le (hE ▸ min_le_left _ _)
    rw [hΓ_def]; exact sub_nonneg.mpr (le_of_mul_le_mul_right this hV_pos)
  have hΓ'_nn : 0 ≤ Γ' := by
    have : lam * V * U ≤ S * U := by
      rw [mul_right_comm]; exact hE_lam.trans_le (hE ▸ min_le_right _ _)
    rw [hΓ'_def]; exact sub_nonneg.mpr (le_of_mul_le_mul_right this hU_pos)
  obtain ⟨Θ₀, hΘ₀_def⟩ : ∃ Θ₀, Θ₀ = n * m * ℓ + m * S + ℓ * lam * U + E := ⟨_, rfl⟩
  have hΘ₀_nn : 0 ≤ Θ₀ := by
    have : 0 ≤ lam := by linarith
    rw [hΘ₀_def]; positivity
  have hΘ₀_le_Θ : Θ₀ ≤ Θ := by
    have heq : Θ = Θ₀ + ℓ * Γ := by rw [hΘ, hc, hΘ₀_def, hΓ_def, hn_def]; ring
    rw [heq]; linarith [mul_nonneg hℓ_nn hΓ_nn]
  obtain ⟨s₀, hs₀_def⟩ : ∃ s₀, s₀ = S ^ (1 / (k : ℝ)) := ⟨_, rfl⟩
  have hs₀_pos : 0 < s₀ := hs₀_def ▸ Real.rpow_pos_of_pos hS_pos _
  have hs₀_pow : s₀ ^ k = S := by
    rw [hs₀_def, ← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le,
      one_div_mul_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one]
  have hs₀_le_s : s₀ ≤ s :=
    le_of_pow_le_pow_left₀ (by omega : k ≠ 0) hs_nn (hs₀_pow.trans_le hy_disp)
  have hs₀_le1 : s₀ ≤ 1 := hs₀_le_s.trans hy_sum
  obtain ⟨η, hη_def⟩ : ∃ η, η = psi k (1 - s₀) := ⟨_, rfl⟩
  have h1s₀_mem : 1 - s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs₀_le1, by linarith⟩
  have hη_nn : 0 ≤ η := hη_def ▸ psi_nonneg hk2 h1s₀_mem
  have hη_eq : η = (s₀ - S) / n := by rw [hη_def, psi_one_sub, hs₀_pow, hn_def]
  have hs₀_eq : s₀ = S + n * η := by rw [hη_eq]; field_simp [hn_pos.ne']; ring
  have hη_le_ℓ : η ≤ ℓ := by
    rw [hη_eq, div_le_iff₀ hn_pos, hn_def]; linarith [hsum_y, hs₀_le_s]
  have hU_le_delta : U ≤ delta k p := by rw [delta_eq, hU]; linarith [hx_floor]
  have hp1 : p ≤ 1 := hp_cap.trans (capRoot_le_one k)
  have hdelta_p_nn : 0 ≤ delta k p := delta_nonneg hk2 ⟨hp0, hp1⟩
  have hdelta_p_le : delta k p ≤ p := by rw [delta_eq]; linarith [psi_nonneg hk2 ⟨hp0, hp1⟩]
  obtain ⟨xU, hxU_def⟩ : ∃ xU, xU = p * s₀ - ((k : ℝ) - 2) * η * U := ⟨_, rfl⟩
  obtain ⟨xδ, hxδ_def⟩ : ∃ xδ, xδ = p * s₀ - ((k : ℝ) - 2) * η * delta k p := ⟨_, rfl⟩
  have hxδ_le_xU : xδ ≤ xU := by
    rw [hxδ_def, hxU_def]
    have hcoeff : 0 ≤ ((k : ℝ) - 2) * η := mul_nonneg (by linarith) hη_nn
    linarith [mul_le_mul_of_nonneg_left hU_le_delta hcoeff]
  have hxU_le_p : xU ≤ p := by
    have h1 : p * s₀ ≤ p * 1 := mul_le_mul_of_nonneg_left hs₀_le1 hp0
    have h2 : 0 ≤ ((k : ℝ) - 2) * η * U :=
      mul_nonneg (mul_nonneg (by linarith) hη_nn) hU_nn
    rw [hxU_def]; linarith
  have hxδ_nn : 0 ≤ xδ := by
    have hs₀S_nn : 0 ≤ s₀ - S := by linarith [mul_nonneg hn_pos.le hη_nn, hs₀_eq]
    have h1 : ((k : ℝ) - 2) * (s₀ - S) ≤ n * s₀ := by
      have ha : ((k : ℝ) - 2) * (s₀ - S) ≤ n * (s₀ - S) :=
        mul_le_mul_of_nonneg_right (by linarith) hs₀S_nn
      have hb : n * (s₀ - S) ≤ n * s₀ :=
        mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
      exact ha.trans hb
    have hmul_le : ((k : ℝ) - 2) * (s₀ - S) * delta k p ≤ n * p * s₀ := by
      calc
        ((k : ℝ) - 2) * (s₀ - S) * delta k p ≤ (n * s₀) * p :=
          mul_le_mul h1 hdelta_p_le hdelta_p_nn (mul_nonneg hn_pos.le hs₀_pos.le)
        _ = n * p * s₀ := by ring
    have hnxδ : n * xδ = n * p * s₀ - ((k : ℝ) - 2) * (s₀ - S) * delta k p := by
      rw [hxδ_def, hη_eq]; field_simp [hn_pos.ne']
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ n * xδ) hn_pos
  have hdiff_ge : -U * Γ' ≤ Θ₀ - xU := by
    have hp_m : p = m + U := by rw [hU]; ring
    have hlamV : lam * V = S - Γ' := by rw [hΓ'_def]; ring
    have hcancel : Θ₀ - xU = m * n * (ℓ - η) + U * (lam * ℓ - η - Γ') := by
      rw [hΘ₀_def, hxU_def, ← hE_lam, hp_m, hs₀_eq, hn_def]
      linear_combination U * hlamV
    rw [hcancel]
    have h1 : 0 ≤ m * n * (ℓ - η) :=
      mul_nonneg (mul_nonneg hm_nn hn_pos.le) (sub_nonneg.mpr hη_le_ℓ)
    have h2 : η ≤ lam * ℓ :=
      hη_le_ℓ.trans ((one_mul ℓ).symm.trans_le (mul_le_mul_of_nonneg_right hlam1 hℓ_nn))
    have h3 : 0 ≤ U * (lam * ℓ - η) := mul_nonneg hU_nn (sub_nonneg.mpr h2)
    have hsplit : U * (lam * ℓ - η - Γ') = U * (lam * ℓ - η) - U * Γ' := by ring
    linarith
  have hstep_xU : delta k xU - U * Γ' ≤ delta k Θ₀ := by
    rcases le_total xU Θ₀ with hle | hge
    · have hmono := monotoneOn_delta hk2 ⟨hxδ_nn.trans hxδ_le_xU, hxU_le_p.trans hp1⟩
        ⟨hΘ₀_nn, (hΘ₀_le_Θ.trans hΘ_cap).trans (capRoot_le_one k)⟩ hle
      linarith [mul_nonneg hU_nn hΓ'_nn]
    · have hlip := delta_sub_le_of_le_capRoot hk hΘ₀_nn hge (hxU_le_p.trans hp_cap)
      linarith
  have hstep_Θ : delta k Θ₀ ≤ delta k Θ :=
    monotoneOn_delta hk2 ⟨hΘ₀_nn, (hΘ₀_le_Θ.trans hΘ_cap).trans (capRoot_le_one k)⟩
      ⟨hΘ_nn, hΘ1⟩ hΘ₀_le_Θ
  have hstep_xδ : delta k xδ ≤ delta k xU :=
    monotoneOn_delta hk2 ⟨hxδ_nn, (hxδ_le_xU.trans hxU_le_p).trans hp1⟩
      ⟨hxδ_nn.trans hxδ_le_xU, hxU_le_p.trans hp1⟩ hxδ_le_xU
  have hmixed := mixed_sharp_ineq hk hp0 hp_cap h1s₀_mem
  rw [show 1 - (1 - s₀) = s₀ by ring, hs₀_pow, ← hη_def,
    show s₀ * p - ((k : ℝ) - 2) * η * delta k p = xδ by rw [hxδ_def]; ring] at hmixed
  have hS_mul : S * U ≤ S * delta k p := mul_le_mul_of_nonneg_left hU_le_delta hS_pos.le
  have hSU_sub : S * U - U * Γ' = E := by rw [hΓ'_def]; linarith [hE_lam]
  linarith

/-- Scalar K×D core theorem: for a sorted nonnegative K-type `(k - 1)`-block `x` and a sorted
nonnegative D-type `(k - 1)`-block `y` with floor `0 ≤ ℓ`, `psi k (∑ i, x i * y i) ≤
∑ i, x i * y i.rev` and `∑ i, x i * y i ≤ capRoot k`. -/
theorem kdCore_blocks {k : ℕ} (hk : 4 ≤ k) {x y : Fin (k - 1) → ℝ} {ℓ : ℝ}
    (hx_anti : Antitone x) (hy_anti : Antitone y)
    (hx_nn : ∀ i, 0 ≤ x i) (hℓ_nn : 0 ≤ ℓ)
    (hx_floor : psi k (x ⟨0, by omega⟩) ≤ x ⟨k - 2, by omega⟩)
    (hx_top : x ⟨0, by omega⟩ ≤ 1 - ∑ i, x i)
    (hy_floor : ∀ i, ℓ ≤ y i)
    (hy_sum : ∑ i, y i ≤ 1)
    (hy_disp : ∑ i, (y i - ℓ) ≤ (∑ i, y i) ^ k) :
    psi k (∑ i, x i * y i) ≤ ∑ i, x i * y i.rev ∧ ∑ i, x i * y i ≤ capRoot k := by
  have hk2 : 2 ≤ k := by omega
  have hk_ge4 : (4 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  let n := (k : ℝ) - 1
  have hn0 : 0 ≤ n := by dsimp [n]; linarith
  have hcast_n : ((k - 1 : ℕ) : ℝ) = n := by dsimp [n]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  let i₀ : Fin (k - 1) := ⟨0, by omega⟩
  let iₙ : Fin (k - 1) := ⟨k - 2, by omega⟩
  obtain ⟨p, hp_def⟩ : ∃ p, p = x i₀ := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m, m = x iₙ := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v, v = y i₀ := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ R, R = ∑ i, (x i - m) := ⟨_, rfl⟩
  obtain ⟨S, hS_def⟩ : ∃ S, S = ∑ i, (y i - ℓ) := ⟨_, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ s, s = ∑ i, y i := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := hp_def ▸ hx_nn i₀
  have hm_nn : 0 ≤ m := hm_def ▸ hx_nn iₙ
  have hy_nn : ∀ i, 0 ≤ y i := fun i ↦ hℓ_nn.trans (hy_floor i)
  have hx_bounds : ∀ i, m ≤ x i ∧ x i ≤ p := fun i ↦
    ⟨hm_def ▸ hx_anti (show i.1 ≤ k - 2 by omega), hp_def ▸ hx_anti (Nat.zero_le i.1)⟩
  have hy_bounds : ∀ i, ℓ ≤ y i ∧ y i ≤ v := fun i ↦
    ⟨hy_floor i, hv_def ▸ hy_anti (Nat.zero_le i.1)⟩
  have hx_hat_nn : ∀ i, 0 ≤ x i - m := fun i ↦ sub_nonneg.mpr (hx_bounds i).1
  have hy_hat_nn : ∀ i, 0 ≤ y i - ℓ := fun i ↦ sub_nonneg.mpr (hy_bounds i).1
  have hx_hat_le : ∀ i, x i - m ≤ p - m := fun i ↦ sub_le_sub_right (hx_bounds i).2 m
  have hy_hat_le : ∀ i, y i - ℓ ≤ v - ℓ := fun i ↦ sub_le_sub_right (hy_bounds i).2 ℓ
  have hU_nn : 0 ≤ p - m := by linarith [(hx_bounds i₀).1, hp_def]
  have hV_nn : 0 ≤ v - ℓ := by linarith [(hy_bounds i₀).1, hv_def]
  have hR_nn : 0 ≤ R := hR_def ▸ Finset.sum_nonneg fun i _ ↦ hx_hat_nn i
  have hS_nn : 0 ≤ S := hS_def ▸ Finset.sum_nonneg fun i _ ↦ hy_hat_nn i
  have hs_nn : 0 ≤ s := hs_def ▸ Finset.sum_nonneg fun i _ ↦ hy_nn i
  have hsum_x : ∑ i, x i = n * m + R := by
    rw [hR_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hcast_n]; ring
  have hsum_y : s = n * ℓ + S := by
    rw [hs_def, hS_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hcast_n]; ring
  have hp_cap : p ≤ capRoot k := by
    have hp_le_sum : x i₀ ≤ ∑ i, x i :=
      Finset.single_le_sum (fun i _ ↦ hx_nn i) (Finset.mem_univ i₀)
    rw [le_capRoot_iff hk2 ⟨hp0, by linarith [hp_def, hx_top]⟩, capFunc_eq]
    have hsplit : ∑ i, x i = p + ∑ i ∈ Finset.univ.erase i₀, x i := by
      rw [hp_def]; exact (Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)).symm
    have hlow : ∀ i ∈ Finset.univ.erase i₀, psi k p ≤ x i := fun i _ ↦ by
      rw [hp_def]; exact hx_floor.trans (hm_def ▸ (hx_bounds i).1)
    have hcard : (Finset.univ.erase i₀).card = k - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]; omega
    have hcast2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk2, Nat.cast_ofNat]
    have htail : ((k : ℝ) - 2) * psi k p ≤ ∑ i ∈ Finset.univ.erase i₀, x i := by
      calc
        ((k : ℝ) - 2) * psi k p = ((Finset.univ.erase i₀).card : ℝ) * psi k p := by
          rw [hcard, hcast2]
        _ = ∑ _ ∈ Finset.univ.erase i₀, psi k p := by simp
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, x i := Finset.sum_le_sum hlow
    have htop := hx_top; rw [← hp_def] at htop; linarith
  obtain ⟨c, hc_def⟩ : ∃ c, c = n * m * ℓ + m * S + ℓ * R := ⟨_, rfl⟩
  obtain ⟨E, hE_def⟩ : ∃ E, E = min (R * (v - ℓ)) (S * (p - m)) := ⟨_, rfl⟩
  have hc_nn : 0 ≤ c := by rw [hc_def]; positivity
  have hE_nn : 0 ≤ E := by
    rw [hE_def]; exact le_min (mul_nonneg hR_nn hV_nn) (mul_nonneg hS_nn hU_nn)
  have hc_le_A : c ≤ ∑ i, x i * y i.rev := by
    have hrev_S : ∑ i : Fin (k - 1), (y i.rev - ℓ) = S := by
      rw [hS_def]; exact Equiv.Perm.sum_comp Fin.revPerm Finset.univ (fun i ↦ y i - ℓ) (by simp)
    have hexp : ∑ i, x i * y i.rev = c + ∑ i, (x i - m) * (y i.rev - ℓ) := by
      have h1 : ∀ i, x i * y i.rev =
          m * ℓ + m * (y i.rev - ℓ) + ℓ * (x i - m) + (x i - m) * (y i.rev - ℓ) := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast_n, hrev_S, ← hR_def, hc_def]; ring
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      mul_nonneg (hx_hat_nn i) (hy_hat_nn i.rev)]
  have hC_nn : 0 ≤ ∑ i, x i * y i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx_nn i) (hy_nn i)
  have hC_le_Θ : ∑ i, x i * y i ≤ c + E := by
    have hexp : ∑ i, x i * y i = c + ∑ i, (x i - m) * (y i - ℓ) := by
      have h1 : ∀ i, x i * y i =
          m * ℓ + m * (y i - ℓ) + ℓ * (x i - m) + (x i - m) * (y i - ℓ) := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast_n, ← hR_def, ← hS_def, hc_def]; ring
    have hb1 : ∑ i, (x i - m) * (y i - ℓ) ≤ R * (v - ℓ) := by
      simpa [← Finset.sum_mul, ← hR_def] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
          mul_le_mul_of_nonneg_left (hy_hat_le i) (hx_hat_nn i)
    have hb2 : ∑ i, (x i - m) * (y i - ℓ) ≤ S * (p - m) := by
      simpa [← Finset.mul_sum, ← hS_def, mul_comm] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
          mul_le_mul_of_nonneg_right (hx_hat_le i) (hy_hat_nn i)
    linarith [le_min hb1 hb2, hE_def]
  have hΘ_le_p : c + E ≤ p := by
    have hE_le : E ≤ S * (p - m) := hE_def ▸ min_le_right _ _
    have hx_le_np : n * m + R ≤ n * p := by
      rw [← hsum_x]
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast_n] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hx_bounds i).2
    have hy_le_1 : s ≤ 1 := hs_def ▸ hy_sum
    calc
      c + E ≤ n * m * ℓ + m * S + ℓ * R + S * (p - m) := by rw [hc_def]; linarith
      _ = ℓ * (n * m + R) + p * S := by ring
      _ ≤ ℓ * (n * p) + p * S := by nlinarith
      _ = p * (n * ℓ + S) := by ring
      _ = p * s := by rw [hsum_y]
      _ ≤ p * 1 := mul_le_mul_of_nonneg_left hy_le_1 hp0
      _ = p := mul_one p
  have hΘ_cap : c + E ≤ capRoot k := hΘ_le_p.trans hp_cap
  have hC_cap : ∑ i, x i * y i ≤ capRoot k := hC_le_Θ.trans hΘ_cap
  refine ⟨?_, hC_cap⟩
  have hU_le_R : p - m ≤ R := by
    rw [hR_def, hp_def]; exact Finset.single_le_sum (fun i _ ↦ hx_hat_nn i) (Finset.mem_univ i₀)
  have hV_le_S : v - ℓ ≤ S := by
    rw [hS_def, hv_def]; exact Finset.single_le_sum (fun i _ ↦ hy_hat_nn i) (Finset.mem_univ i₀)
  have hfl : psi k p ≤ m := by rw [hp_def, hm_def]; exact hx_floor
  have hstep := kdCore_excess_step hk hp0 hp_cap hm_nn hℓ_nn rfl hU_nn hfl hU_le_R hV_le_S hR_nn
    hS_nn hV_nn hs_nn (hs_def ▸ hy_sum) (by rw [hs_def, hS_def]; exact hy_disp) hsum_y hc_def hE_def
    rfl hΘ_cap
  have hpsi_Θ : psi k (c + E) ≤ c := by rw [delta_eq] at hstep; linarith
  exact (monotoneOn_psi_capRoot hk ⟨hC_nn, hC_cap⟩ ⟨add_nonneg hc_nn hE_nn, hΘ_cap⟩
    hC_le_Θ).trans (hpsi_Θ.trans hc_le_A)

/-- Symmetric scalar D×K core theorem: for a sorted nonnegative D-type `(k - 1)`-block `x` with
floor `0 ≤ m` and a sorted nonnegative K-type `(k - 1)`-block `y`,
`psi k (∑ i, x i * y i) ≤ ∑ i, x i * y i.rev` and `∑ i, x i * y i ≤ capRoot k`. -/
theorem dkCore_blocks {k : ℕ} (hk : 4 ≤ k) {x y : Fin (k - 1) → ℝ} {m : ℝ}
    (hx_anti : Antitone x) (hy_anti : Antitone y)
    (hm_nn : 0 ≤ m) (hy_nn : ∀ i, 0 ≤ y i)
    (hx_floor : ∀ i, m ≤ x i)
    (hx_sum : ∑ i, x i ≤ 1)
    (hx_disp : ∑ i, (x i - m) ≤ (∑ i, x i) ^ k)
    (hy_floor : psi k (y ⟨0, by omega⟩) ≤ y ⟨k - 2, by omega⟩)
    (hy_top : y ⟨0, by omega⟩ ≤ 1 - ∑ i, y i) :
    psi k (∑ i, x i * y i) ≤ ∑ i, x i * y i.rev ∧ ∑ i, x i * y i ≤ capRoot k := by
  have hkd := kdCore_blocks hk hy_anti hx_anti hy_nn hm_nn hy_floor hy_top hx_floor hx_sum hx_disp
  have hC : ∑ i, y i * x i = ∑ i, x i * y i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) (x i)
  have hA : ∑ i : Fin (k - 1), y i * x i.rev = ∑ i, x i * y i.rev := by
    calc
      ∑ i : Fin (k - 1), y i * x i.rev = ∑ i : Fin (k - 1), y i.rev * x (i.rev).rev :=
        (Equiv.Perm.sum_comp Fin.revPerm Finset.univ
          (fun i : Fin (k - 1) ↦ y i * x i.rev) (by simp)).symm
      _ = ∑ i, x i * y i.rev := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.rev_rev, mul_comm]
  rwa [hC, hA] at hkd

/-- Combined scalar K-core theorem covering K×K, K×D, and D×K block pairs. -/
theorem kCore_blocks {k : ℕ} (hk : 4 ≤ k) {x y : Fin (k - 1) → ℝ}
    (hx_anti : Antitone x) (hy_anti : Antitone y)
    (hx_nn : ∀ i, 0 ≤ x i) (hy_nn : ∀ i, 0 ≤ y i)
    (hcases :
      (psi k (x ⟨0, by omega⟩) ≤ x ⟨k - 2, by omega⟩ ∧ x ⟨0, by omega⟩ ≤ 1 - ∑ i, x i ∧
        psi k (y ⟨0, by omega⟩) ≤ y ⟨k - 2, by omega⟩ ∧ y ⟨0, by omega⟩ ≤ 1 - ∑ i, y i) ∨
      (psi k (x ⟨0, by omega⟩) ≤ x ⟨k - 2, by omega⟩ ∧ x ⟨0, by omega⟩ ≤ 1 - ∑ i, x i ∧
        ∃ ℓ, 0 ≤ ℓ ∧ (∀ i, ℓ ≤ y i) ∧ ∑ i, y i ≤ 1 ∧ ∑ i, (y i - ℓ) ≤ (∑ i, y i) ^ k) ∨
      (psi k (y ⟨0, by omega⟩) ≤ y ⟨k - 2, by omega⟩ ∧ y ⟨0, by omega⟩ ≤ 1 - ∑ i, y i ∧
        ∃ m, 0 ≤ m ∧ (∀ i, m ≤ x i) ∧ ∑ i, x i ≤ 1 ∧ ∑ i, (x i - m) ≤ (∑ i, x i) ^ k)) :
    psi k (∑ i, x i * y i) ≤ ∑ i, x i * y i.rev ∧ ∑ i, x i * y i ≤ capRoot k := by
  rcases hcases with ⟨hxf, hxt, hyf, hyt⟩ | ⟨hxf, hxt, ℓ, hℓ0, hyf, hys, hyd⟩ |
      ⟨hyf, hyt, m, hm0, hxf, hxs, hxd⟩
  · exact kkCore_blocks hk hx_anti hy_anti hx_nn hy_nn hxf hyf hxt hyt
  · exact kdCore_blocks hk hx_anti hy_anti hx_nn hℓ0 hxf hxt hyf hys hyd
  · exact dkCore_blocks hk hx_anti hy_anti hm0 hy_nn hxf hxs hxd hyf hyt

end Papers.arxiv_2608_00081

end
