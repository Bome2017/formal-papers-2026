module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Benner, Martin Köhler, Xiaobo Liu,
   Eda Oktay, "Reduced and Mixed-Precision Block Householder QR Factorization",
   arXiv:2610.38537, https://arxiv.org/abs/2610.38537. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38537.QRAlgorithm
public import Papers.arxiv_2610_38537.ReflectorError

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.UnitaryProductPerturbation
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Backward Error of Sequential Reflector Application and Mixed-Precision Householder QR

All-orders, explicit first-order quadratic-remainder, and raywise `O(t ^ 2)` backward error bounds
for applying a sequence of mixed-precision Householder reflectors and for the full `n`-step
mixed-precision Householder QR factorization in Lean with standard axioms, matching Lemma 4.3 and
Theorem 4.4 of Benner, Köhler, Liu, and Oktay (*Reduced and Mixed-Precision Block Householder QR
Factorization*, `arXiv:2610.38537`):

1. **Binomial excess and first-order expansion of `(1 + epsilonMp u_h u_l m) ^ r - 1`**:
   Bernoulli-type upper and lower bounds `0 ≤ (1 + x) ^ r - 1 - r * x ≤ (r * x) ^ 2 / (1 - r * x)`,
   explicit quadratic remainder `9 * (r * μ) ^ 2` when `r * μ ≤ 1 / 4`, and raywise `O(t ^ 2)`
   asymptotics as `t → 0⁺`.
2. **Sequential reflector application backward error**: `mpSeqApplyBackwardError` satisfying
   `Qᵀ (A + ΔA) = mpSeqApplyMat A x ρ σ` with all-orders columnwise (`‖Δa_j‖₂ ≤ ((1 + ε_m)^r - 1)
   ‖a_j‖₂`) and Frobenius (`‖ΔA‖_F ≤ ((1 + ε_m)^r - 1) ‖A‖_F`) bounds, explicit first-order bounds,
   and raywise `O(t ^ 2)` asymptotics.
3. **Householder QR backward error**: unconditional `mpHouseholderBackwardError` for all
   `A : Matrix (Fin m) (Fin n) ℝ` (`n ≤ m`) satisfying `A + ΔA = Q * R_hat` with
   `Q = mpHouseholderExactQ hnm A ρ ∈ Matrix.unitaryGroup (Fin m) ℝ`,
   `R_hat = mpHouseholderR hnm A ρ` upper trapezoidal, columnwise and Frobenius backward error
   bounds `((1 + ε_m)^n - 1)`, factor norm bound `‖R_hat‖_F ≤ (1 + ε_m)^n ‖A‖_F`, explicit
   first-order bounds, and raywise `O(t ^ 2)` asymptotics.

## Main declarations

In `namespace Papers.arxiv_2610_38537`:
- Binomial excess: `one_add_pow_sub_one_sub_mul_le`,
  `pow_one_add_epsilonMp_sub_one_first_order_le`, `isBigO_pow_one_add_epsilonMp_sub_one`.
- Sequential application backward error: `mpSeqApplyBackwardError`,
  `mpSeqApplyBackwardError_def`, `mpSeqApplyMat_backwardError_all_orders`,
  `mpSeqApplyMat_backwardError_first_order`, `isBigO_mpSeqApplyMat_backwardError_first_order`.
- Householder QR backward error: `mpHouseholderBackwardError`, `mpHouseholderBackwardError_def`,
  `mpHouseholderQR_backwardError_all_orders`, `frobenius_norm_mpHouseholderR_le`,
  `mpHouseholderQR_backwardError_first_order`,
  `isBigO_mpHouseholderQR_backwardError_first_order`.

## Source correspondence

- `error.tex`:
  - `\label{thm:mp-householder-columnwise}`, `\label{eq:columnwise-all-orders}`:
    `mpSeqApplyBackwardError`, `mpSeqApplyMat_backwardError_all_orders`,
    `mpSeqApplyMat_backwardError_first_order`, `isBigO_mpSeqApplyMat_backwardError_first_order`.
  - `\label{thm:mp-householder-stad}`, `\label{eq:qr-backward-all-orders}`:
    `mpHouseholderBackwardError`, `mpHouseholderQR_backwardError_all_orders`,
    `frobenius_norm_mpHouseholderR_le`, `mpHouseholderQR_backwardError_first_order`,
    `isBigO_mpHouseholderQR_backwardError_first_order`.

## Formalization Notes

None.
-/

public section

open Filter Topology Matrix

namespace Papers.arxiv_2610_38537

/-! ### 1. Binomial excess and first-order expansion of `(1 + epsilonMp u_h u_l m) ^ r - 1` -/

section BinomialExcess

private lemma one_add_pow_mul_one_sub_le {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ, (k : ℝ) * x ≤ 1 → (1 + x) ^ k * (1 - (k : ℝ) * x) ≤ 1
  | 0, _ => by simp
  | k + 1, hk => by
      have hk_le : (k : ℝ) * x ≤ 1 := by
        have hx0 : 0 ≤ x := hx
        have h1 : (k : ℝ) * x ≤ ((k + 1 : ℕ) : ℝ) * x := by push_cast; linarith
        exact h1.trans hk
      have ih := one_add_pow_mul_one_sub_le hx k hk_le
      have hstep : (1 + x) * (1 - ((k + 1 : ℕ) : ℝ) * x) ≤ 1 - (k : ℝ) * x := by
        push_cast; nlinarith [sq_nonneg x]
      have hpow_nn : 0 ≤ (1 + x) ^ k := pow_nonneg (by linarith) k
      calc (1 + x) ^ (k + 1) * (1 - ((k + 1 : ℕ) : ℝ) * x)
          = (1 + x) ^ k * ((1 + x) * (1 - ((k + 1 : ℕ) : ℝ) * x)) := by
            rw [pow_succ]; ring
        _ ≤ (1 + x) ^ k * (1 - (k : ℝ) * x) := mul_le_mul_of_nonneg_left hstep hpow_nn
        _ ≤ 1 := ih

/-- Explicit Bernoulli/binomial excess bound: for `0 ≤ x` and `(r : ℝ) * x < 1`,
`0 ≤ (1 + x) ^ r - 1 - r * x ≤ (r * x) ^ 2 / (1 - r * x)`. -/
theorem one_add_pow_sub_one_sub_mul_le {x : ℝ} (hx : 0 ≤ x) {r : ℕ} (hrx : (r : ℝ) * x < 1) :
    0 ≤ (1 + x) ^ r - 1 - (r : ℝ) * x ∧
      (1 + x) ^ r - 1 - (r : ℝ) * x ≤ ((r : ℝ) * x) ^ 2 / (1 - (r : ℝ) * x) := by
  have hlow : 1 + (r : ℝ) * x ≤ (1 + x) ^ r := one_add_mul_le_pow (by linarith) r
  have hden_pos : 0 < 1 - (r : ℝ) * x := sub_pos.mpr hrx
  have hprod := one_add_pow_mul_one_sub_le hx r hrx.le
  have hdiv : (1 + x) ^ r ≤ (1 - (r : ℝ) * x)⁻¹ := by
    rw [← one_div, le_div_iff₀ hden_pos]; exact hprod
  have hident : (1 - (r : ℝ) * x)⁻¹ - 1 - (r : ℝ) * x =
      ((r : ℝ) * x) ^ 2 / (1 - (r : ℝ) * x) := by
    have hne : 1 - (r : ℝ) * x ≠ 0 := hden_pos.ne'
    field_simp; ring
  exact ⟨by linarith, by linarith⟩

/-- Explicit non-asymptotic first-order expansion of `(1 + epsilonMp u_h u_l m) ^ r - 1` when
`r * muMixed u_h u_l (4 * m + 4) (4 * m + 25) ≤ 1 / 4`. -/
theorem pow_one_add_epsilonMp_sub_one_first_order_le {u_h u_l : ℝ} {m r : ℕ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    (hrmu : (r : ℝ) * FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25) ≤ 1 / 4) :
    0 ≤ (1 + epsilonMp u_h u_l m) ^ r - 1 -
        (r : ℝ) * FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25) ∧
      (1 + epsilonMp u_h u_l m) ^ r - 1 -
          (r : ℝ) * FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25) ≤
        9 * ((r : ℝ) * FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25)) ^ 2 ∧
      (1 + epsilonMp u_h u_l m) ^ r - 1 ≤
        (13 / 4) * ((r : ℝ) * FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25)) := by
  set ε := epsilonMp u_h u_l m
  set μ := FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25)
  have hμ_nn : 0 ≤ μ := FloatingPoint.muMixed_nonneg huh0 hul0 _ _
  have hε_nn : 0 ≤ ε := epsilonMp_nonneg huh0 huh1 hul0 hul1 m
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  · have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
    have hμ_le_quarter : μ ≤ 1 / 4 := le_trans (le_mul_of_one_le_left hμ_nn hr_ge1) hrmu
    have hμ_lt1 : μ < 1 := by linarith
    have hμ_le_ε : μ ≤ ε := muMixed_le_epsilonMp huh0 huh1 hul0 hul1 m
    have hlow_pow : 1 + (r : ℝ) * μ ≤ (1 + μ) ^ r := one_add_mul_le_pow (by linarith) r
    have hpow_mono : (1 + μ) ^ r ≤ (1 + ε) ^ r :=
      pow_le_pow_left₀ (by linarith) (by linarith) r
    have hrem_ε : ε - μ ≤ (3 / 2) * μ ^ 2 / (1 - μ) ^ 2 := by
      have h := epsilonMp_sub_muMixed_le huh0 huh1 hul0 hul1 hμ_lt1
      have hμ_lin : μ = (4 * (m : ℝ) + 4) * u_h + (4 * (m : ℝ) + 25) * u_l := by
        dsimp only [μ]; rw [FloatingPoint.muMixed_def]; push_cast; ring
      rwa [← hμ_lin] at h
    have h1mμ_sq : (9 / 16 : ℝ) ≤ (1 - μ) ^ 2 := by nlinarith
    have hε_rem_sq : ε - μ ≤ (8 / 3) * μ ^ 2 := by
      refine hrem_ε.trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg μ]
    have hε_le_53μ : ε ≤ (5 / 3) * μ := by
      have hμ2 : μ ^ 2 ≤ (1 / 4) * μ := by nlinarith
      linarith
    have hrε_le_half : (r : ℝ) * ε ≤ 5 / 12 := by
      have h1 : (r : ℝ) * ε ≤ (r : ℝ) * ((5 / 3) * μ) :=
        mul_le_mul_of_nonneg_left hε_le_53μ (Nat.cast_nonneg r)
      linarith
    have hrε_lt1 : (r : ℝ) * ε < 1 := by linarith
    obtain ⟨_, hbin_upper⟩ := one_add_pow_sub_one_sub_mul_le hε_nn hrε_lt1
    have hfrac_le : ((r : ℝ) * ε) ^ 2 / (1 - (r : ℝ) * ε) ≤
        (50 / 9) * ((r : ℝ) * μ) ^ 2 := by
      have h1m_rε : (1 / 2 : ℝ) ≤ 1 - (r : ℝ) * ε := by linarith
      have hrε_sq : ((r : ℝ) * ε) ^ 2 ≤ ((5 / 3) * ((r : ℝ) * μ)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg r) hε_nn)
          (by have := mul_le_mul_of_nonneg_left hε_le_53μ (Nat.cast_nonneg r); linarith) 2
      have hnum : ((r : ℝ) * ε) ^ 2 / (1 - (r : ℝ) * ε) ≤
          ((5 / 3) * ((r : ℝ) * μ)) ^ 2 / (1 / 2) :=
        div_le_div₀ (by positivity) hrε_sq (by norm_num) h1m_rε
      linarith
    have hr_diff : (r : ℝ) * (ε - μ) ≤ (8 / 3) * ((r : ℝ) * μ) ^ 2 := by
      have hr_le_sq : (r : ℝ) ≤ (r : ℝ) ^ 2 := le_self_pow₀ hr_ge1 (by norm_num)
      calc (r : ℝ) * (ε - μ)
          ≤ (r : ℝ) * ((8 / 3) * μ ^ 2) :=
            mul_le_mul_of_nonneg_left hε_rem_sq (Nat.cast_nonneg r)
        _ ≤ (r : ℝ) ^ 2 * ((8 / 3) * μ ^ 2) :=
            mul_le_mul_of_nonneg_right hr_le_sq (by positivity)
        _ = (8 / 3) * ((r : ℝ) * μ) ^ 2 := by ring
    have hupper : (1 + ε) ^ r - 1 - (r : ℝ) * μ ≤ 9 * ((r : ℝ) * μ) ^ 2 := by
      have hsum : (1 + ε) ^ r - 1 - (r : ℝ) * μ =
          ((1 + ε) ^ r - 1 - (r : ℝ) * ε) + (r : ℝ) * (ε - μ) := by ring
      have hrμ_sq_nn : 0 ≤ ((r : ℝ) * μ) ^ 2 := sq_nonneg _
      linarith
    have hrμ_nn : 0 ≤ (r : ℝ) * μ := mul_nonneg (Nat.cast_nonneg r) hμ_nn
    have hlin_bound : (1 + ε) ^ r - 1 ≤ (13 / 4) * ((r : ℝ) * μ) := by
      have hsq : ((r : ℝ) * μ) ^ 2 ≤ (1 / 4) * ((r : ℝ) * μ) := by nlinarith
      linarith
    exact ⟨by linarith, hupper, hlin_bound⟩

private lemma eventually_ray_nonneg_lt_one_scaled {c_h c_l : ℝ} (hc_h : 0 ≤ c_h) (hc_l : 0 ≤ c_l)
    (m r : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ),
      0 ≤ c_h * t ∧ c_h * t < 1 ∧ 0 ≤ c_l * t ∧ c_l * t < 1 ∧
        (r : ℝ) * FloatingPoint.muMixed (c_h * t) (c_l * t) (4 * m + 4) (4 * m + 25) ≤ 1 / 4 := by
  set c : ℝ := (4 * (m : ℝ) + 4) * c_h + (4 * (m : ℝ) + 25) * c_l
  have hc_nn : 0 ≤ c := by positivity
  have hrc_nn : 0 ≤ (r : ℝ) * c := mul_nonneg (Nat.cast_nonneg r) hc_nn
  let δ : ℝ := 1 / (4 * ((r : ℝ) * c + c_h + c_l + 1))
  have hδ_pos : 0 < δ := by positivity
  have hmem : Set.Ico (0 : ℝ) δ ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio δ, isOpen_Iio, hδ_pos, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hmem] with t ⟨ht0, htδ⟩
  have hmul : t * (4 * ((r : ℝ) * c + c_h + c_l + 1)) < 1 :=
    (lt_div_iff₀ (by positivity)).mp htδ
  have hht : c_h * t < 1 := by nlinarith
  have hlt : c_l * t < 1 := by nlinarith
  have hmu_eq : FloatingPoint.muMixed (c_h * t) (c_l * t) (4 * m + 4) (4 * m + 25) = c * t := by
    rw [FloatingPoint.muMixed_def]; push_cast; simp only [c]; ring
  refine ⟨mul_nonneg hc_h ht0, hht, mul_nonneg hc_l ht0, hlt, ?_⟩
  rw [hmu_eq]; nlinarith

/-- Raywise `O(t ^ 2)` remainder estimate for `(1 + epsilonMp (c_h * t) (c_l * t) m) ^ r - 1`
along `(u_h, u_l) = (c_h t, c_l t)` as `t → 0⁺` (`0 ≤ c_h`, `0 ≤ c_l`). -/
theorem isBigO_pow_one_add_epsilonMp_sub_one {c_h c_l : ℝ} (hc_h : 0 ≤ c_h) (hc_l : 0 ≤ c_l)
    (m r : ℕ) :
    (fun t : ℝ ↦
        (1 + epsilonMp (c_h * t) (c_l * t) m) ^ r - 1 -
          (r : ℝ) * ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t)))
      =O[𝓝[≥] (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
  set c : ℝ := (4 * (m : ℝ) + 4) * c_h + (4 * (m : ℝ) + 25) * c_l
  rw [Asymptotics.isBigO_iff]
  refine ⟨9 * ((r : ℝ) * c) ^ 2, ?_⟩
  filter_upwards [eventually_ray_nonneg_lt_one_scaled hc_h hc_l m r] with
    t ⟨ht0, ht1, hl0, hl1, hrmu⟩
  have hmu_eq : FloatingPoint.muMixed (c_h * t) (c_l * t) (4 * m + 4) (4 * m + 25) = c * t := by
    rw [FloatingPoint.muMixed_def]; push_cast; simp only [c]; ring
  have hmu_lin : FloatingPoint.muMixed (c_h * t) (c_l * t) (4 * m + 4) (4 * m + 25) =
      (4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t) := by
    rw [FloatingPoint.muMixed_def]; push_cast; ring
  obtain ⟨hnn, hup, _⟩ := pow_one_add_epsilonMp_sub_one_first_order_le ht0 ht1 hl0 hl1 hrmu
  rw [← hmu_lin, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (sq_nonneg t)]
  refine hup.trans_eq ?_
  rw [hmu_eq]; ring

private lemma isBigO_pow_scale {c_h c_l : ℝ} (hc_h : 0 ≤ c_h) (hc_l : 0 ≤ c_l)
    (m r : ℕ) (C : ℝ) (hC : 0 ≤ C) (f : ℝ → ℝ)
    (hf : ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      f t ≤ ((1 + epsilonMp (c_h * t) (c_l * t) m) ^ r - 1) * C) :
    (fun t : ℝ ↦
        max 0 (f t - (r : ℝ) *
          ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t)) * C)) =O[𝓝[≥] (0 : ℝ)]
      fun t : ℝ ↦ t ^ 2 := by
  have hbase := isBigO_pow_one_add_epsilonMp_sub_one hc_h hc_l m r
  have hC_bigO : (fun t : ℝ ↦
      ((1 + epsilonMp (c_h * t) (c_l * t) m) ^ r - 1 -
        (r : ℝ) * ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t))) * C)
      =O[𝓝[≥] (0 : ℝ)] fun t ↦ t ^ 2 := by
    rw [Asymptotics.isBigO_iff] at hbase ⊢
    rcases hbase with ⟨K, hK⟩
    refine ⟨K * |C|, ?_⟩
    filter_upwards [hK] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ (K * ‖t ^ 2‖) * |C| :=
          mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using ht) (abs_nonneg C)
      _ = K * |C| * ‖t ^ 2‖ := by ring
  rw [Asymptotics.isBigO_iff] at hC_bigO ⊢
  rcases hC_bigO with ⟨K, hK⟩
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ray_nonneg_lt_one_scaled hc_h hc_l m r, hf, hK] with
    t ⟨ht0, ht1, hl0, hl1, hrmu⟩ hft htK
  obtain ⟨hrem_nn, _, _⟩ := pow_one_add_epsilonMp_sub_one_first_order_le ht0 ht1 hl0 hl1 hrmu
  have hlin : FloatingPoint.muMixed (c_h * t) (c_l * t) (4 * m + 4) (4 * m + 25) =
      (4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t) := by
    rw [FloatingPoint.muMixed_def]; push_cast; ring
  rw [hlin] at hrem_nn
  have hmax_le : max 0 (f t - (r : ℝ) *
      ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t)) * C) ≤
      ((1 + epsilonMp (c_h * t) (c_l * t) m) ^ r - 1 -
        (r : ℝ) * ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t))) * C :=
    max_le (mul_nonneg hrem_nn hC) (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact hmax_le.trans ((le_abs_self _).trans (by simpa only [← Real.norm_eq_abs] using htK))

end BinomialExcess

/-! ### 2. Reversed-product perturbation helpers (scoped `L2Operator` and `Frobenius`) -/

section NormBridgeHelpers

section L2OpHelpers
open scoped Matrix.Norms.L2Operator

private lemma norm_toLp_orthog_mul_sub_le {m : ℕ}
    (Q Phat Qt : Matrix (Fin m) (Fin m) ℝ) {bound : ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ) (hdiff : ‖Phat - Qt‖ ≤ bound)
    (a : Fin m → ℝ) :
    ‖WithLp.toLp 2 (Q *ᵥ ((Phat - Qt) *ᵥ a))‖ ≤ bound * ‖WithLp.toLp 2 a‖ := by
  have hQ_norm : ‖Q‖ ≤ 1 := Matrix.l2_opNorm_unitary_le_one ⟨Q, hQ⟩
  have h1 : ‖WithLp.toLp 2 (Q *ᵥ ((Phat - Qt) *ᵥ a))‖ ≤
      ‖Q‖ * ‖WithLp.toLp 2 ((Phat - Qt) *ᵥ a)‖ :=
    Q.l2_opNorm_mulVec (WithLp.toLp 2 ((Phat - Qt) *ᵥ a))
  have h2 : ‖WithLp.toLp 2 ((Phat - Qt) *ᵥ a)‖ ≤ ‖Phat - Qt‖ * ‖WithLp.toLp 2 a‖ :=
    (Phat - Qt).l2_opNorm_mulVec (WithLp.toLp 2 a)
  have h3 : ‖Q‖ * ‖WithLp.toLp 2 ((Phat - Qt) *ᵥ a)‖ ≤ 1 * (bound * ‖WithLp.toLp 2 a‖) :=
    mul_le_mul hQ_norm (h2.trans (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)))
      (norm_nonneg _) zero_le_one
  linarith

private lemma norm_toLp_orthog_mul_reverse_prod_sub_le {m r : ℕ}
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ)
    (P ΔP : Fin r → Matrix (Fin m) (Fin m) ℝ) {ε : ℝ}
    (hP : ∀ k, P k ∈ Matrix.unitaryGroup (Fin m) ℝ) (hε : 0 ≤ ε)
    (hΔP : ∀ k, ‖ΔP k‖ ≤ ε) (a : Fin m → ℝ) :
    ‖WithLp.toLp 2 (Q *ᵥ (((List.ofFn fun k ↦ P k + ΔP k).reverse.prod -
        (List.ofFn P).reverse.prod) *ᵥ a))‖ ≤
      ((1 + ε) ^ r - 1) * ‖WithLp.toLp 2 a‖ :=
  norm_toLp_orthog_mul_sub_le Q _ _ hQ
    (Matrix.l2_opNorm_reverse_prod_add_sub_prod_le P ΔP hP hε hΔP) a

end L2OpHelpers

end NormBridgeHelpers

/-! ### 3. Sequential reflector application backward error (Lemma 4.3) -/

section SequentialBackwardError

/-- Backward perturbation matrix `ΔA = Q * A_hat - A` for sequential mixed-precision application
of `r` Householder reflectors to `A`. -/
noncomputable def mpSeqApplyBackwardError {m n r : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin r → Fin m → ℝ) (ρ : Fin r → ReflectorRound m)
    (σ : Fin r → Fin n → ApplyRound m) : Matrix (Fin m) (Fin n) ℝ :=
  seqExactQ x * mpSeqApplyMat A x ρ σ - A

/-- Definitional expansion of `mpSeqApplyBackwardError`. -/
theorem mpSeqApplyBackwardError_def {m n r : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin r → Fin m → ℝ) (ρ : Fin r → ReflectorRound m)
    (σ : Fin r → Fin n → ApplyRound m) :
    mpSeqApplyBackwardError A x ρ σ = seqExactQ x * mpSeqApplyMat A x ρ σ - A := by rfl

/-- Exact backward-error relation `Qᵀ * (A + ΔA) = mpSeqApplyMat A x ρ σ`. -/
theorem seqExactQTranspose_mul_add_backwardError {m n r : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin r → Fin m → ℝ) (ρ : Fin r → ReflectorRound m)
    (σ : Fin r → Fin n → ApplyRound m) :
    seqExactQTranspose x * (A + mpSeqApplyBackwardError A x ρ σ) = mpSeqApplyMat A x ρ σ := by
  rw [mpSeqApplyBackwardError_def, add_sub_cancel, ← Matrix.mul_assoc,
    seqExactQTranspose_mul_seqExactQ, Matrix.one_mul]

section SequentialAllOrders
open scoped Matrix.Norms.Frobenius

/-- **Sequential Householder application backward error (all orders)**: for `0 ≤ u_h < 1`,
`0 ≤ u_l < 1`, nonzero reflector seeds `x k ≠ 0`, and bounded schedules `ρ, σ`, the perturbation
`ΔA = mpSeqApplyBackwardError A x ρ σ` satisfies `Qᵀ * (A + ΔA) = mpSeqApplyMat A x ρ σ`,
columnwise Euclidean bounds `‖Δa_j‖₂ ≤ ((1 + ε_m)^r - 1) ‖a_j‖₂`, and Frobenius bound
`‖ΔA‖_F ≤ ((1 + ε_m)^r - 1) ‖A‖_F`. -/
theorem mpSeqApplyMat_backwardError_all_orders {m n r : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin r → Fin m → ℝ} (hx : ∀ k, x k ≠ 0)
    {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : Fin r → ReflectorRound m} (hρ : ∀ k, (ρ k).BoundedBy u_h u_l)
    {σ : Fin r → Fin n → ApplyRound m} (hσ : ∀ k j, (σ k j).BoundedBy u_l) :
    let ΔA := mpSeqApplyBackwardError A x ρ σ
    seqExactQTranspose x * (A + ΔA) = mpSeqApplyMat A x ρ σ ∧
      (∀ j : Fin n,
        ‖WithLp.toLp 2 (fun i ↦ ΔA i j)‖ ≤
          ((1 + epsilonMp u_h u_l m) ^ r - 1) * ‖WithLp.toLp 2 (fun i ↦ A i j)‖) ∧
      ‖ΔA‖ ≤ ((1 + epsilonMp u_h u_l m) ^ r - 1) * ‖A‖ := by
  dsimp only
  set ΔA := mpSeqApplyBackwardError A x ρ σ
  have hε_nn : 0 ≤ epsilonMp u_h u_l m := epsilonMp_nonneg huh0 huh1 hul0 hul1 m
  have hfac_nn : 0 ≤ (1 + epsilonMp u_h u_l m) ^ r - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have hcol : ∀ j : Fin n,
      ‖WithLp.toLp 2 (fun i ↦ ΔA i j)‖ ≤
        ((1 + epsilonMp u_h u_l m) ^ r - 1) * ‖WithLp.toLp 2 (fun i ↦ A i j)‖ := fun j ↦ by
    let Good : Fin r → Matrix (Fin m) (Fin m) ℝ → Prop := fun _ ΔP ↦
      @Norm.norm (Matrix (Fin m) (Fin m) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm ΔP ≤
        epsilonMp u_h u_l m
    have hstep : ∀ (k : Fin r) (v : Fin m → ℝ),
        ∃ ΔP : Matrix (Fin m) (Fin m) ℝ, Good k ΔP ∧
          mpApplyReflector (mpHouseholderBeta (x k) (ρ k)) (mpHouseholderVec (x k) (ρ k)) v
            (σ k j) = (seqExactReflector x k + ΔP) *ᵥ v := fun k v ↦ by
      obtain ⟨ΔP, hEq, hnorm⟩ := exists_mpApplyReflector_backward_error_l2Op (hx k) v
        huh0 huh1 hul0 hul1 (hρ k) (hσ k j)
      refine ⟨ΔP, hnorm, ?_⟩
      rw [hEq, seqExactReflector_def, householderBeta_householderUnitVec (hx k)]
    obtain ⟨ΔP, hGood, hvec⟩ :=
      mpSeqApplyVec_exists_perturbation_prod x ρ (fun k ↦ σ k j) (fun l ↦ A l j) Good hstep
    let Phat : Matrix (Fin m) (Fin m) ℝ :=
      (List.ofFn fun k ↦ seqExactReflector x k + ΔP k).reverse.prod
    have hΔA_col : (fun i ↦ ΔA i j) =
        seqExactQ x *ᵥ ((Phat - seqExactQTranspose x) *ᵥ (fun l ↦ A l j)) := by
      have hcol_hat : (fun l ↦ mpSeqApplyMat A x ρ σ l j) = Phat *ᵥ (fun l ↦ A l j) := by
        rw [mpSeqApplyMat_col]; exact hvec
      have hQQt : seqExactQ x *ᵥ (seqExactQTranspose x *ᵥ (fun l ↦ A l j)) = fun l ↦ A l j := by
        rw [mulVec_mulVec, seqExactQ_mul_seqExactQTranspose, one_mulVec]
      ext i
      have hmul : (seqExactQ x * mpSeqApplyMat A x ρ σ) i j =
          (seqExactQ x *ᵥ (fun l ↦ mpSeqApplyMat A x ρ σ l j)) i := by
        rw [Matrix.mul_apply, mulVec, dotProduct]
      dsimp only [ΔA]
      rw [mpSeqApplyBackwardError_def, Matrix.sub_apply, hmul, hcol_hat, sub_mulVec, mulVec_sub,
        hQQt]
      rfl
    rw [hΔA_col]
    simpa only [seqExactQTranspose_def] using
      norm_toLp_orthog_mul_reverse_prod_sub_le (seqExactQ x) (seqExactQ_mem_unitaryGroup x)
        (seqExactReflector x) ΔP (seqExactReflector_mem_unitaryGroup x) hε_nn hGood
        (fun l ↦ A l j)
  exact ⟨seqExactQTranspose_mul_add_backwardError A x ρ σ, hcol,
    Matrix.frobenius_norm_le_of_col_norm_le hcol hfac_nn⟩

/-- Explicit first-order quadratic-remainder backward error bounds for sequential Householder
application when `r * muMixed u_h u_l (4 * m + 4) (4 * m + 25) ≤ 1 / 4`. -/
theorem mpSeqApplyMat_backwardError_first_order {m n r : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin r → Fin m → ℝ} (hx : ∀ k, x k ≠ 0)
    {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    (hrmu : (r : ℝ) * FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25) ≤ 1 / 4)
    {ρ : Fin r → ReflectorRound m} (hρ : ∀ k, (ρ k).BoundedBy u_h u_l)
    {σ : Fin r → Fin n → ApplyRound m} (hσ : ∀ k j, (σ k j).BoundedBy u_l) :
    let ΔA := mpSeqApplyBackwardError A x ρ σ
    let μ := FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25)
    (∀ j : Fin n,
      ‖WithLp.toLp 2 (fun i ↦ ΔA i j)‖ ≤
        ((r : ℝ) * ((4 * (m : ℝ) + 4) * u_h + (4 * (m : ℝ) + 25) * u_l) +
          9 * ((r : ℝ) * μ) ^ 2) * ‖WithLp.toLp 2 (fun i ↦ A i j)‖) ∧
      ‖ΔA‖ ≤
        ((r : ℝ) * ((4 * (m : ℝ) + 4) * u_h + (4 * (m : ℝ) + 25) * u_l) +
          9 * ((r : ℝ) * μ) ^ 2) * ‖A‖ := by
  dsimp only
  obtain ⟨_, hcol, hfrob⟩ :=
    mpSeqApplyMat_backwardError_all_orders A hx huh0 huh1 hul0 hul1 hρ hσ
  obtain ⟨_, hpow_up, _⟩ :=
    pow_one_add_epsilonMp_sub_one_first_order_le huh0 huh1 hul0 hul1 hrmu
  have hμ_lin : FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25) =
      (4 * (m : ℝ) + 4) * u_h + (4 * (m : ℝ) + 25) * u_l := by
    rw [FloatingPoint.muMixed_def]; push_cast; ring
  have hfac : (1 + epsilonMp u_h u_l m) ^ r - 1 ≤
      (r : ℝ) * ((4 * (m : ℝ) + 4) * u_h + (4 * (m : ℝ) + 25) * u_l) +
        9 * ((r : ℝ) * FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25)) ^ 2 := by
    rw [← hμ_lin]; linarith
  exact ⟨fun j ↦ (hcol j).trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _)),
    hfrob.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))⟩

/-- Raywise `O(t ^ 2)` first-order backward error bounds for sequential Householder application
along `(u_h, u_l) = (c_h t, c_l t)` as `t → 0⁺`. -/
theorem isBigO_mpSeqApplyMat_backwardError_first_order {m n r : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin r → Fin m → ℝ} (hx : ∀ k, x k ≠ 0)
    {c_h c_l : ℝ} (hc_h : 0 ≤ c_h) (hc_l : 0 ≤ c_l)
    {ρ : ℝ → Fin r → ReflectorRound m} {σ : ℝ → Fin r → Fin n → ApplyRound m}
    (hρ : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), ∀ k, (ρ t k).BoundedBy (c_h * t) (c_l * t))
    (hσ : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), ∀ k j, (σ t k j).BoundedBy (c_l * t)) :
    (∀ j : Fin n,
      (fun t : ℝ ↦
          max 0
            (‖WithLp.toLp 2 (fun i ↦ mpSeqApplyBackwardError A x (ρ t) (σ t) i j)‖ -
              (r : ℝ) * ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t)) *
                ‖WithLp.toLp 2 (fun i ↦ A i j)‖)) =O[𝓝[≥] (0 : ℝ)] fun t : ℝ ↦ t ^ 2) ∧
    (fun t : ℝ ↦
        max 0
          (‖mpSeqApplyBackwardError A x (ρ t) (σ t)‖ -
            (r : ℝ) * ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t)) *
              ‖A‖)) =O[𝓝[≥] (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
  constructor
  · intro j
    refine isBigO_pow_scale hc_h hc_l m r ‖WithLp.toLp 2 (fun i ↦ A i j)‖ (norm_nonneg _) _ ?_
    filter_upwards [eventually_ray_nonneg_lt_one_scaled hc_h hc_l m r, hρ, hσ] with
      t ⟨ht0, ht1, hl0, hl1, _⟩ hρt hσt
    exact (mpSeqApplyMat_backwardError_all_orders A hx ht0 ht1 hl0 hl1 hρt hσt).2.1 j
  · refine isBigO_pow_scale hc_h hc_l m r ‖A‖ (norm_nonneg _) _ ?_
    filter_upwards [eventually_ray_nonneg_lt_one_scaled hc_h hc_l m r, hρ, hσ] with
      t ⟨ht0, ht1, hl0, hl1, _⟩ hρt hσt
    exact (mpSeqApplyMat_backwardError_all_orders A hx ht0 ht1 hl0 hl1 hρt hσt).2.2

end SequentialAllOrders

end SequentialBackwardError

/-! ### 4. Full Householder QR backward error (Theorem 4.4) -/

section QRBackwardError

/-- Backward perturbation matrix `ΔA = Q * R_hat - A` for `n`-step mixed-precision Householder QR
factorization of `A : Matrix (Fin m) (Fin n) ℝ` (`n ≤ m`). -/
noncomputable def mpHouseholderBackwardError {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) : Matrix (Fin m) (Fin n) ℝ :=
  mpHouseholderExactQ hnm A ρ * mpHouseholderR hnm A ρ - A

/-- Definitional expansion of `mpHouseholderBackwardError`. -/
theorem mpHouseholderBackwardError_def {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) :
    mpHouseholderBackwardError hnm A ρ =
      mpHouseholderExactQ hnm A ρ * mpHouseholderR hnm A ρ - A := by rfl

/-- Exact factorization identity `A + ΔA = Q * R_hat`. -/
theorem add_mpHouseholderBackwardError_eq {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) :
    A + mpHouseholderBackwardError hnm A ρ =
      mpHouseholderExactQ hnm A ρ * mpHouseholderR hnm A ρ := by
  rw [mpHouseholderBackwardError_def, add_sub_cancel]

private lemma mpHouseholderQR_step_col_perturbation {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {u_h u_l : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : QRRound m n} (hρ : ρ.BoundedBy u_h u_l) (j k : Fin n) :
    ∃ ΔP : Matrix (Fin m) (Fin m) ℝ,
      @Norm.norm (Matrix (Fin m) (Fin m) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm ΔP ≤
        epsilonMp u_h u_l m ∧
      (fun i ↦ mpHouseholderQRState hnm A ρ (k.1 + 1) k.isLt i j) =
        (mpHouseholderExactP hnm A ρ k + ΔP) *ᵥ
          (fun i ↦ mpHouseholderQRState hnm A ρ k.1 k.isLt.le i j) := by
  have hε_nn : 0 ≤ epsilonMp u_h u_l m := epsilonMp_nonneg huh0 huh1 hul0 hul1 m
  rcases lt_trichotomy j.1 k.1 with hjk | hjk | hjk
  · obtain ⟨hcol, hfix⟩ := mpHouseholderQRState_step_col_lt hnm A ρ hjk
    exact ⟨0, by open scoped Matrix.Norms.L2Operator in simpa using hε_nn,
      by rw [add_zero, hcol, hfix]⟩
  · have hjeq : j = k := Fin.ext hjk
    subst hjeq
    by_cases hxk : mpHouseholderActiveCol hnm A ρ j = 0
    · refine ⟨0, by open scoped Matrix.Norms.L2Operator in simpa using hε_nn, ?_⟩
      have : NeZero (m - j.1) := ⟨by omega⟩
      obtain ⟨hvec, _⟩ := mpHouseholderQRState_step_col_eq hnm A ρ j
      rw [hxk, mpHouseholderAlpha_zero_vec, householderAlpha_zero_vec, sub_self, zero_smul]
        at hvec
      rw [add_zero]; exact sub_eq_zero.mp hvec
    · have : NeZero (m - j.1) := ⟨by omega⟩
      obtain ⟨hvec, hnorm⟩ := mpHouseholderQRState_step_col_eq hnm A ρ j
      set u : Fin m → ℝ :=
        (mpHouseholderAlpha (mpHouseholderActiveCol hnm A ρ j) (ρ.refl j) -
          householderAlpha (mpHouseholderActiveCol hnm A ρ j)) •
          Pi.single (⟨j.1, lt_of_lt_of_le j.isLt hnm⟩ : Fin m) 1
      set v : Fin m → ℝ := fun i ↦ mpHouseholderQRState hnm A ρ j.1 j.isLt.le i j
      have hα := abs_mpHouseholderAlpha_sub_le_epsilonMp (mpHouseholderActiveCol hnm A ρ j)
        huh0 huh1 hul0 hul1 (hρ.refl_bounded j)
      have hε_mono : epsilonMp u_h u_l (m - j.1) ≤ epsilonMp u_h u_l m :=
        epsilonMp_mono huh0 le_rfl huh1 hul0 le_rfl hul1 (Nat.sub_le m j.1)
      have htail_le : ‖WithLp.toLp 2 (mpHouseholderActiveCol hnm A ρ j)‖ ≤ ‖WithLp.toLp 2 v‖ := by
        rw [mpHouseholderActiveCol_def, activeCol_def]
        exact norm_toLp_lowerTail_le j.1 v
      have hu_norm_eq : ‖WithLp.toLp 2 u‖ =
          |mpHouseholderAlpha (mpHouseholderActiveCol hnm A ρ j) (ρ.refl j) -
            householderAlpha (mpHouseholderActiveCol hnm A ρ j)| := by
        rw [← hvec]; exact hnorm
      have hu_norm : ‖WithLp.toLp 2 u‖ ≤ epsilonMp u_h u_l m * ‖WithLp.toLp 2 v‖ := by
        calc ‖WithLp.toLp 2 u‖
            = |mpHouseholderAlpha (mpHouseholderActiveCol hnm A ρ j) (ρ.refl j) -
                householderAlpha (mpHouseholderActiveCol hnm A ρ j)| := hu_norm_eq
          _ ≤ epsilonMp u_h u_l (m - j.1) *
                ‖WithLp.toLp 2 (mpHouseholderActiveCol hnm A ρ j)‖ := hα
          _ ≤ epsilonMp u_h u_l m * ‖WithLp.toLp 2 v‖ :=
              mul_le_mul hε_mono htail_le (norm_nonneg _) hε_nn
      obtain ⟨ΔP, hΔPv, hΔP_frob⟩ := exists_rankOne_perturbation_of_norm_le u v hε_nn hu_norm
      have hΔP_l2 :
          @Norm.norm (Matrix (Fin m) (Fin m) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm ΔP ≤
            epsilonMp u_h u_l m :=
        (Matrix.l2_opNorm_le_frobeniusNorm ΔP).trans hΔP_frob
      refine ⟨ΔP, hΔP_l2, ?_⟩
      rw [add_mulVec, hΔPv]
      exact sub_eq_iff_eq_add'.mp hvec
  · have hcol := mpHouseholderQRState_step_col_gt hnm A ρ hjk
    by_cases hxk : mpHouseholderActiveCol hnm A ρ k = 0
    · refine ⟨0, by open scoped Matrix.Norms.L2Operator in simpa using hε_nn, ?_⟩
      have : NeZero (m - k.1) := ⟨by omega⟩
      have hP_one : mpHouseholderExactP hnm A ρ k = 1 := by
        rw [mpHouseholderExactP_def, activeExactReflector_def, ← mpHouseholderActiveCol_def,
          hxk]
        dsimp only
        rw [householderReflector_unitVec_zero_vec, embedLowerBlock_one]
      rw [hcol, hxk, mpApplyEmbeddedReflector_of_eq_zero, add_zero, hP_one, one_mulVec]
    · have : NeZero (m - k.1) := ⟨by omega⟩
      let v : Fin m → ℝ := fun i ↦ mpHouseholderQRState hnm A ρ k.1 k.isLt.le i j
      obtain ⟨ΔM, hM_eq, hM_norm⟩ := exists_mpApplyReflector_backward_error_l2Op hxk
        (lowerTail k.1 v) huh0 huh1 hul0 hul1 (hρ.refl_bounded k) (hρ.app_bounded k j)
      rw [householderBeta_householderUnitVec hxk] at hM_eq
      have hEmb_eq := mpApplyEmbeddedReflector_eq_add_mulVec_of_sub k.1
        (lt_of_lt_of_le k.isLt hnm) hxk (ρ.refl k) (ρ.app k j) v ΔM hM_eq
      have hM_le :
          @Norm.norm (Matrix (Fin (m - k.1)) (Fin (m - k.1)) ℝ)
              Matrix.instL2OpNormedAddCommGroup.toNorm ΔM ≤ epsilonMp u_h u_l m :=
        le_trans hM_norm (epsilonMp_mono huh0 le_rfl huh1 hul0 le_rfl hul1 (Nat.sub_le m k.1))
      refine ⟨embedLowerZeroBlock k.1 ΔM, ?_, ?_⟩
      · open scoped Matrix.Norms.L2Operator in
        rw [l2_opNorm_embedLowerZeroBlock]; exact hM_le
      · rw [hcol, mpHouseholderExactP_def, activeExactReflector_def, ← mpHouseholderActiveCol_def]
        exact hEmb_eq

section QRAllOrders
open scoped Matrix.Norms.Frobenius

/-- **Backward error of mixed-precision Householder QR (all orders)**: unconditionally for every
`A : Matrix (Fin m) (Fin n) ℝ` with `n ≤ m` and every schedule `ρ : QRRound m n` bounded by
`(u_h, u_l)` (`0 ≤ u_h, u_l < 1`), letting `Q := mpHouseholderExactQ hnm A ρ`,
`R_hat := mpHouseholderR hnm A ρ`, and `ΔA := mpHouseholderBackwardError hnm A ρ`, we have
`A + ΔA = Q * R_hat`, `Q ∈ unitaryGroup (Fin m) ℝ`, `R_hat.IsUpperTrapezoidal`,
`‖Δa_j‖₂ ≤ ((1 + ε_m)^n - 1) ‖a_j‖₂` for all `j : Fin n`, and
`‖ΔA‖_F ≤ ((1 + ε_m)^n - 1) ‖A‖_F`. -/
theorem mpHouseholderQR_backwardError_all_orders {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {u_h u_l : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : QRRound m n} (hρ : ρ.BoundedBy u_h u_l) :
    let Q := mpHouseholderExactQ hnm A ρ
    let R_hat := mpHouseholderR hnm A ρ
    let ΔA := mpHouseholderBackwardError hnm A ρ
    A + ΔA = Q * R_hat ∧
      Q ∈ Matrix.unitaryGroup (Fin m) ℝ ∧
      R_hat.IsUpperTrapezoidal ∧
      (∀ j : Fin n,
        ‖WithLp.toLp 2 (fun i ↦ ΔA i j)‖ ≤
          ((1 + epsilonMp u_h u_l m) ^ n - 1) * ‖WithLp.toLp 2 (fun i ↦ A i j)‖) ∧
      ‖ΔA‖ ≤ ((1 + epsilonMp u_h u_l m) ^ n - 1) * ‖A‖ := by
  dsimp only
  set Q := mpHouseholderExactQ hnm A ρ
  set R_hat := mpHouseholderR hnm A ρ
  set ΔA := mpHouseholderBackwardError hnm A ρ
  have hε_nn : 0 ≤ epsilonMp u_h u_l m := epsilonMp_nonneg huh0 huh1 hul0 hul1 m
  have hfac_nn : 0 ≤ (1 + epsilonMp u_h u_l m) ^ n - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have hcol : ∀ j : Fin n,
      ‖WithLp.toLp 2 (fun i ↦ ΔA i j)‖ ≤
        ((1 + epsilonMp u_h u_l m) ^ n - 1) * ‖WithLp.toLp 2 (fun i ↦ A i j)‖ := fun j ↦ by
    let Good : Fin n → Matrix (Fin m) (Fin m) ℝ → Prop := fun _ ΔP ↦
      @Norm.norm (Matrix (Fin m) (Fin m) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm ΔP ≤
        epsilonMp u_h u_l m
    obtain ⟨ΔP, hGood, hvec⟩ := mpHouseholderR_col_exists_perturbation_prod hnm A ρ j Good
      (fun k ↦ mpHouseholderQR_step_col_perturbation hnm A huh0 huh1 hul0 hul1 hρ j k)
    let Phat : Matrix (Fin m) (Fin m) ℝ :=
      (List.ofFn fun k : Fin n ↦ mpHouseholderExactP hnm A ρ k + ΔP k).reverse.prod
    have hΔA_col : (fun i ↦ ΔA i j) =
        Q *ᵥ ((Phat - mpHouseholderExactQTranspose hnm A ρ) *ᵥ (fun l ↦ A l j)) := by
      have hcol_hat : (fun l ↦ R_hat l j) = Phat *ᵥ (fun l ↦ A l j) := hvec
      have hQQt : Q *ᵥ (mpHouseholderExactQTranspose hnm A ρ *ᵥ (fun l ↦ A l j)) =
          fun l ↦ A l j := by
        rw [mulVec_mulVec, mpHouseholderExactQ_mul_exactQTranspose, one_mulVec]
      ext i
      have hmul : (Q * R_hat) i j = (Q *ᵥ (fun l ↦ R_hat l j)) i := by
        rw [Matrix.mul_apply, mulVec, dotProduct]
      dsimp only [ΔA, Q, R_hat] at hmul hcol_hat ⊢
      rw [mpHouseholderBackwardError_def, Matrix.sub_apply, hmul, hcol_hat, sub_mulVec, mulVec_sub,
        hQQt]
      rfl
    rw [hΔA_col]
    simpa only [mpHouseholderExactQTranspose_def] using
      norm_toLp_orthog_mul_reverse_prod_sub_le Q (mpHouseholderExactQ_mem_unitaryGroup hnm A ρ)
        (mpHouseholderExactP hnm A ρ) ΔP (mpHouseholderExactP_mem_unitaryGroup hnm A ρ)
        hε_nn hGood (fun l ↦ A l j)
  exact ⟨add_mpHouseholderBackwardError_eq hnm A ρ,
    mpHouseholderExactQ_mem_unitaryGroup hnm A ρ,
    mpHouseholderR_isUpperTrapezoidal hnm A ρ,
    hcol,
    Matrix.frobenius_norm_le_of_col_norm_le hcol hfac_nn⟩

/-- Frobenius-norm bound on the computed upper-trapezoidal factor `R_hat`:
`‖mpHouseholderR hnm A ρ‖_F ≤ (1 + epsilonMp u_h u_l m) ^ n * ‖A‖_F`. -/
theorem frobenius_norm_mpHouseholderR_le {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {u_h u_l : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : QRRound m n} (hρ : ρ.BoundedBy u_h u_l) :
    ‖mpHouseholderR hnm A ρ‖ ≤ (1 + epsilonMp u_h u_l m) ^ n * ‖A‖ := by
  obtain ⟨hEq, hQ, _, _, hfrob⟩ :=
    mpHouseholderQR_backwardError_all_orders hnm A huh0 huh1 hul0 hul1 hρ
  calc ‖mpHouseholderR hnm A ρ‖
      = ‖mpHouseholderExactQ hnm A ρ * mpHouseholderR hnm A ρ‖ :=
        (Matrix.frobenius_norm_unitary_mul ⟨_, hQ⟩ (mpHouseholderR hnm A ρ)).symm
    _ = ‖A + mpHouseholderBackwardError hnm A ρ‖ := by rw [← hEq]
    _ ≤ ‖A‖ + ‖mpHouseholderBackwardError hnm A ρ‖ := norm_add_le _ _
    _ ≤ ‖A‖ + ((1 + epsilonMp u_h u_l m) ^ n - 1) * ‖A‖ := add_le_add_right hfrob _
    _ = (1 + epsilonMp u_h u_l m) ^ n * ‖A‖ := by ring

/-- Explicit first-order quadratic-remainder backward error bounds for mixed-precision Householder
QR when `n * muMixed u_h u_l (4 * m + 4) (4 * m + 25) ≤ 1 / 4`. -/
theorem mpHouseholderQR_backwardError_first_order {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {u_h u_l : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    (hnmu : (n : ℝ) * FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25) ≤ 1 / 4)
    {ρ : QRRound m n} (hρ : ρ.BoundedBy u_h u_l) :
    let ΔA := mpHouseholderBackwardError hnm A ρ
    let μ := FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25)
    (∀ j : Fin n,
      ‖WithLp.toLp 2 (fun i ↦ ΔA i j)‖ ≤
        ((n : ℝ) * ((4 * (m : ℝ) + 4) * u_h + (4 * (m : ℝ) + 25) * u_l) +
          9 * ((n : ℝ) * μ) ^ 2) * ‖WithLp.toLp 2 (fun i ↦ A i j)‖) ∧
      ‖ΔA‖ ≤
        ((n : ℝ) * ((4 * (m : ℝ) + 4) * u_h + (4 * (m : ℝ) + 25) * u_l) +
          9 * ((n : ℝ) * μ) ^ 2) * ‖A‖ := by
  dsimp only
  obtain ⟨_, _, _, hcol, hfrob⟩ :=
    mpHouseholderQR_backwardError_all_orders hnm A huh0 huh1 hul0 hul1 hρ
  obtain ⟨_, hpow_up, _⟩ :=
    pow_one_add_epsilonMp_sub_one_first_order_le huh0 huh1 hul0 hul1 hnmu
  have hμ_lin : FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25) =
      (4 * (m : ℝ) + 4) * u_h + (4 * (m : ℝ) + 25) * u_l := by
    rw [FloatingPoint.muMixed_def]; push_cast; ring
  have hfac : (1 + epsilonMp u_h u_l m) ^ n - 1 ≤
      (n : ℝ) * ((4 * (m : ℝ) + 4) * u_h + (4 * (m : ℝ) + 25) * u_l) +
        9 * ((n : ℝ) * FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25)) ^ 2 := by
    rw [← hμ_lin]; linarith
  exact ⟨fun j ↦ (hcol j).trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _)),
    hfrob.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))⟩

/-- Raywise `O(t ^ 2)` first-order backward error bounds for mixed-precision Householder QR along
`(u_h, u_l) = (c_h t, c_l t)` as `t → 0⁺`. -/
theorem isBigO_mpHouseholderQR_backwardError_first_order {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {c_h c_l : ℝ} (hc_h : 0 ≤ c_h) (hc_l : 0 ≤ c_l)
    {ρ : ℝ → QRRound m n}
    (hρ : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), (ρ t).BoundedBy (c_h * t) (c_l * t)) :
    (∀ j : Fin n,
      (fun t : ℝ ↦
          max 0
            (‖WithLp.toLp 2 (fun i ↦ mpHouseholderBackwardError hnm A (ρ t) i j)‖ -
              (n : ℝ) * ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t)) *
                ‖WithLp.toLp 2 (fun i ↦ A i j)‖)) =O[𝓝[≥] (0 : ℝ)] fun t : ℝ ↦ t ^ 2) ∧
    (fun t : ℝ ↦
        max 0
          (‖mpHouseholderBackwardError hnm A (ρ t)‖ -
            (n : ℝ) * ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t)) *
              ‖A‖)) =O[𝓝[≥] (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
  constructor
  · intro j
    refine isBigO_pow_scale hc_h hc_l m n ‖WithLp.toLp 2 (fun i ↦ A i j)‖ (norm_nonneg _) _ ?_
    filter_upwards [eventually_ray_nonneg_lt_one_scaled hc_h hc_l m n, hρ] with
      t ⟨ht0, ht1, hl0, hl1, _⟩ hρt
    exact (mpHouseholderQR_backwardError_all_orders hnm A ht0 ht1 hl0 hl1 hρt).2.2.2.1 j
  · refine isBigO_pow_scale hc_h hc_l m n ‖A‖ (norm_nonneg _) _ ?_
    filter_upwards [eventually_ray_nonneg_lt_one_scaled hc_h hc_l m n, hρ] with
      t ⟨ht0, ht1, hl0, hl1, _⟩ hρt
    exact (mpHouseholderQR_backwardError_all_orders hnm A ht0 ht1 hl0 hl1 hρt).2.2.2.2

end QRAllOrders

end QRBackwardError

end Papers.arxiv_2610_38537
