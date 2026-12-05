module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ji, Guanghui Lan, "Stochastic
   Auto-conditioned Fast Gradient Methods with Optimal Rates", arXiv:2604.06525,
   https://arxiv.org/abs/2604.06525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06525.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Elementary Algebraic, Stepsize, and Series Bounds

This module proves the deterministic algebraic, stepsize, and finite-sum inequalities shared across
the convergence analysis of `arXiv:2604.06525`:

1. **Anchor decay product `Γ_k` and auxiliary sequence `ζ_k`**: positivity, antitonicity, exact
   telescoping identity `∑_{k=2}^{N+1} β_k γ_k / (Γ_k (1 + γ_k)) = Γ_{N+1}⁻¹ - 1`, exact
   two-sided bounds `(2 / (k + 1)) ^ β ≤ Γ_k ≤ (3 / (k + 2)) ^ β` for `γ_k = 1 / k`, and the
   identities of eq. `(eqn:main-exp-2)`.
2. **Stepsize admissibility and lower/upper bounds**: admissibility of `stepsizeFixedN` and
   `stepsizeAnytime` for Proposition 1 (`\label{thm:main-expectation}`), the fixed-horizon lower
   bound (`\label{lem:remark-stepsize-lowerbound}`), the repaired anytime telescoping lower bound
   (`\label{lem:remark-stepsize-lowerbound-beta}`), and an anytime upper bound showing
   `η_k = O(k^{1 - β})`.
3. **Finite series inequalities**: elementary telescoping proofs of `∑_{k=1}^N k⁻² ≤ 2`,
   `N³ / 3 ≤ ∑_{k=3}^{N+1} k²`, `∑_{k=1}^n k^{β - 1} ≤ n^β / β`, and
   `∑_{k=2}^{N+1} (k + 1)^β / k² ≤ (3 / 2)^β / (1 - β)`.

## Main declarations

* `Papers.«arxiv-2604.06525».one_sub_rpow_le_one_sub_mul`
* `Papers.«arxiv-2604.06525».gammaProd_pos`
* `Papers.«arxiv-2604.06525».sum_gammaProd_telescoping`
* `Papers.«arxiv-2604.06525».gammaProd_inv_nat_lower`
* `Papers.«arxiv-2604.06525».gammaProd_inv_nat_upper`
* `Papers.«arxiv-2604.06525».stepsizeFixedN_lower_bound`
* `Papers.«arxiv-2604.06525».stepsizeAnytime_lower_bound_sharp`
* `Papers.«arxiv-2604.06525».stepsizeAnytime_lower_bound_paper_hatL`
* `Papers.«arxiv-2604.06525».stepsizeAnytime_upper_bound_rpow`
* `Papers.«arxiv-2604.06525».sum_Icc_sq_ge_cube_div_three`
* `Papers.«arxiv-2604.06525».sum_Icc_inv_sq_le_two`
* `Papers.«arxiv-2604.06525».sum_Icc_rpow_sub_one_le`
* `Papers.«arxiv-2604.06525».sum_Icc_succ_rpow_div_sq_le`

## Source correspondence

* `main.tex` (`arXiv:2604.06525`),
  `\label{eqn:main-exp-2}`, `\label{lem:remark-stepsize-lowerbound}`,
  `\label{lem:remark-stepsize-lowerbound-beta}`, `\label{eqn:Gamma-lower}`,
  `\label{eqn:Gamma-lower-2}`, `\label{eqn:verifiable-3}`, `\label{eqn:verifiable-2}`.

## Formalization notes

See `README.md#formalization-notes` regarding `\label{lem:remark-stepsize-lowerbound-beta}`:
under `\eqref{eqn:stepsize-5}`, `η_N` scales as `Θ(Γ_N N / L̂_{N-1}) = Θ(N^{1 - β} / L̂_{N-1})`
rather than `Ω(N / L̂_{N-1})`; `stepsizeAnytime_lower_bound_sharp` proves the sharp telescoping
lower bound.
-/

public section

open Finset Real

namespace Papers.arxiv_2604_06525

/-! ### 1. Elementary Bernoulli and concavity inequalities -/

section Bernoulli

/-- Bernoulli-type concave power inequality `(1 - x) ^ p ≤ 1 - p * x` for `x ≤ 1` and
`p ∈ (0, 1]`. -/
theorem one_sub_rpow_le_one_sub_mul {x p : ℝ} (hx1 : x ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (1 - x) ^ p ≤ 1 - p * x := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted hp0.le (sub_nonneg.mpr hp1)
    (sub_nonneg.mpr hx1) zero_le_one (by ring)
  simp only [Real.one_rpow, mul_one] at hgm
  linarith

/-- Exponential-logarithm upper bound `1 - β / s ≤ (s / (s + 1)) ^ β` for `0 < s` and
`0 ≤ β ≤ s`. -/
theorem one_sub_div_le_div_succ_rpow {s β : ℝ} (hs : 0 < s) (hβ0 : 0 ≤ β) :
    1 - β / s ≤ (s / (s + 1)) ^ β := by
  have hs1 : 0 < s + 1 := by linarith
  have hlog : Real.log ((s + 1) / s) ≤ 1 / s := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hs1 hs)
    have heq : (s + 1) / s - 1 = 1 / s := by field_simp [hs.ne']; ring
    linarith
  have hexp : Real.exp (-(β / s)) ≤ Real.exp (β * Real.log (s / (s + 1))) := by
    refine Real.exp_le_exp.mpr ?_
    have hinv : Real.log (s / (s + 1)) = -Real.log ((s + 1) / s) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    have hmul : β * Real.log ((s + 1) / s) ≤ β * (1 / s) :=
      mul_le_mul_of_nonneg_left hlog hβ0
    linarith [show β * (1 / s) = β / s by ring]
  calc
    1 - β / s ≤ Real.exp (-(β / s)) := by
      linarith [Real.add_one_le_exp (-(β / s))]
    _ ≤ Real.exp (β * Real.log (s / (s + 1))) := hexp
    _ = (s / (s + 1)) ^ β := by
      rw [Real.rpow_def_of_pos (div_pos hs hs1), mul_comm]

end Bernoulli

/-! ### 2. Properties of `Γ_k` and `ζ_k` -/

section GammaZeta

/-- Positivity of `gammaProd β γ k` when `β j ∈ [0, 1)` and `0 ≤ γ j`. -/
theorem gammaProd_pos {β γ : ℕ → ℝ} (hβ1 : ∀ j, β j < 1) (hγ : ∀ j, 0 ≤ γ j) :
    ∀ k, 0 < gammaProd β γ k
  | 0 => zero_lt_one
  | 1 => zero_lt_one
  | k + 2 => by
    rw [gammaProd_succ_succ]
    have hprev := gammaProd_pos hβ1 hγ (k + 1)
    have hden : 0 < 1 + γ (k + 2) := by linarith [hγ (k + 2)]
    have hfac : 0 < 1 - β (k + 2) * γ (k + 2) / (1 + γ (k + 2)) := by
      rw [sub_pos, div_lt_one hden]
      nlinarith [hβ1 (k + 2), hγ (k + 2)]
    exact mul_pos hprev hfac

/-- Antitonicity of `gammaProd β γ` when `0 ≤ β j < 1` and `0 ≤ γ j`. -/
theorem gammaProd_antitone {β γ : ℕ → ℝ} (hβ0 : ∀ j, 0 ≤ β j) (hβ1 : ∀ j, β j < 1)
    (hγ : ∀ j, 0 ≤ γ j) : Antitone (gammaProd β γ) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  cases k with
  | zero => simp
  | succ m =>
    rw [gammaProd_succ_succ]
    have hprev : 0 < gammaProd β γ (m + 1) := gammaProd_pos hβ1 hγ (m + 1)
    have hden : 0 < 1 + γ (m + 2) := by linarith [hγ (m + 2)]
    have hfac : 1 - β (m + 2) * γ (m + 2) / (1 + γ (m + 2)) ≤ 1 := by
      have hnn : 0 ≤ β (m + 2) * γ (m + 2) / (1 + γ (m + 2)) :=
        div_nonneg (mul_nonneg (hβ0 _) (hγ _)) hden.le
      linarith
    calc
      gammaProd β γ (m + 1) * (1 - β (m + 2) * γ (m + 2) / (1 + γ (m + 2)))
        ≤ gammaProd β γ (m + 1) * 1 := mul_le_mul_of_nonneg_left hfac hprev.le
      _ = gammaProd β γ (m + 1) := mul_one _

/-- Upper bound `gammaProd β γ k ≤ 1` when `0 ≤ β j < 1` and `0 ≤ γ j`. -/
theorem gammaProd_le_one {β γ : ℕ → ℝ} (hβ0 : ∀ j, 0 ≤ β j) (hβ1 : ∀ j, β j < 1)
    (hγ : ∀ j, 0 ≤ γ j) (k : ℕ) : gammaProd β γ k ≤ 1 :=
  (gammaProd_antitone hβ0 hβ1 hγ (Nat.zero_le k)).trans_eq (gammaProd_zero β γ)

/-- When `γ ≡ 0`, `gammaProd β γ k = 1` for every `k`. -/
@[simp] theorem gammaProd_zero_gamma (β : ℕ → ℝ) :
    ∀ k, gammaProd β (fun _ ↦ 0) k = 1
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    rw [gammaProd_succ_succ, gammaProd_zero_gamma β (k + 1)]
    norm_num

/-- Exact one-step inverse difference identity for `gammaProd`:
`Γ_k⁻¹ - Γ_{k-1}⁻¹ = β_k γ_k / (Γ_k (1 + γ_k))` for `k ≥ 2`. -/
theorem inv_gammaProd_sub {β γ : ℕ → ℝ} (hβ1 : ∀ j, β j < 1) (hγ : ∀ j, 0 ≤ γ j) (k : ℕ) :
    (gammaProd β γ (k + 2))⁻¹ - (gammaProd β γ (k + 1))⁻¹ =
      β (k + 2) * γ (k + 2) / (gammaProd β γ (k + 2) * (1 + γ (k + 2))) := by
  have h1 : gammaProd β γ (k + 1) ≠ 0 := (gammaProd_pos hβ1 hγ (k + 1)).ne'
  have h2 : gammaProd β γ (k + 2) ≠ 0 := (gammaProd_pos hβ1 hγ (k + 2)).ne'
  have hden : 1 + γ (k + 2) ≠ 0 := by linarith [hγ (k + 2)]
  have hrec := gammaProd_succ_succ β γ k
  field_simp [h1, h2, hden]
  rw [hrec]
  field_simp [hden]
  ring

/-- **Exact telescoping sum for anchor weights**:
`∑_{k=2}^{N+1} β_k γ_k / (Γ_k (1 + γ_k)) = Γ_{N+1}⁻¹ - 1`. -/
theorem sum_gammaProd_telescoping {β γ : ℕ → ℝ} (hβ1 : ∀ j, β j < 1) (hγ : ∀ j, 0 ≤ γ j)
    (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 (N + 1), β k * γ k / (gammaProd β γ k * (1 + γ k)) =
      (gammaProd β γ (N + 1))⁻¹ - 1 := by
  induction N with
  | zero =>
    simp
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 2),
      ih, ← inv_gammaProd_sub hβ1 hγ m]
    ring

/-- Positivity of `zetaSeq β γ k` for `β < 1` and `γ ≥ 0`. -/
theorem zetaSeq_pos {β : ℝ} {γ : ℕ → ℝ} (hβ1 : β < 1) (hγ : ∀ j, 0 ≤ γ j) (k : ℕ) :
    0 < zetaSeq β γ k := by
  rw [zetaSeq_def]
  have hnum : 0 < 1 + γ k * (1 - β) := by nlinarith [hγ k]
  have hden : 0 < 1 + γ (k - 1) := by linarith [hγ (k - 1)]
  exact div_pos hnum hden

/-- Exact cancellation identity `ζ_{k+1} / (Γ_{k+1} (1 + γ_{k+1})) = 1 / (Γ_k (1 + γ_k))`
for `k ≥ 1` (eq. `(eqn:main-exp-2)` left). -/
theorem zetaSeq_div_gammaProd_mul {β : ℝ} {γ : ℕ → ℝ} (hβ1 : β < 1) (hγ : ∀ j, 0 ≤ γ j)
    {k : ℕ} (hk : 1 ≤ k) :
    zetaSeq β γ (k + 1) / (gammaProd (fun _ ↦ β) γ (k + 1) * (1 + γ (k + 1))) =
      1 / (gammaProd (fun _ ↦ β) γ k * (1 + γ k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hG1 : gammaProd (fun _ ↦ β) γ (m + 1) ≠ 0 :=
    (gammaProd_pos (fun _ ↦ hβ1) hγ (m + 1)).ne'
  have hG2 : gammaProd (fun _ ↦ β) γ (m + 2) ≠ 0 :=
    (gammaProd_pos (fun _ ↦ hβ1) hγ (m + 2)).ne'
  have hd1 : 1 + γ (m + 1) ≠ 0 := by linarith [hγ (m + 1)]
  have hd2 : 1 + γ (m + 2) ≠ 0 := by linarith [hγ (m + 2)]
  rw [zetaSeq_def, Nat.add_sub_cancel]
  have hrec := gammaProd_succ_succ (fun _ ↦ β) γ m
  field_simp [hG1, hG2, hd1, hd2]
  rw [hrec]
  field_simp [hd2]
  ring

/-- Algebraic positivity identity from eq. `(eqn:main-exp-2)` (and its strengthened form
incorporating `+ β` on the LHS for the `‖z_k - y_{k-1}‖²` coefficient). -/
theorem beta_mul_zetaSeq_le {β : ℝ} {γ : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hγ : ∀ j, 0 ≤ γ j) (k : ℕ) :
    β * zetaSeq β γ k ≤ 1 - zetaSeq β γ k + 2 * γ k * (1 - β) + β := by
  rw [zetaSeq_def]
  have hd : 0 < 1 + γ (k - 1) := by linarith [hγ (k - 1)]
  rw [← sub_nonneg]
  have heq : 1 - (1 + γ k * (1 - β)) / (1 + γ (k - 1)) + 2 * γ k * (1 - β) + β -
      β * ((1 + γ k * (1 - β)) / (1 + γ (k - 1))) =
      ((1 + β) * γ (k - 1) + γ k * (1 - β) * ((1 - β) + 2 * γ (k - 1))) / (1 + γ (k - 1)) := by
    field_simp [hd.ne']
    ring
  rw [heq]
  have h1 : 0 ≤ (1 + β) * γ (k - 1) := mul_nonneg (by linarith) (hγ (k - 1))
  have h2 : 0 ≤ γ k * (1 - β) * ((1 - β) + 2 * γ (k - 1)) :=
    mul_nonneg (mul_nonneg (hγ k) (by linarith)) (by linarith [hγ (k - 1)])
  exact div_nonneg (add_nonneg h1 h2) hd.le

/-- Lower bound `(2 / (k + 1)) ^ β ≤ Γ_k` for `γ_k = 1 / k` and `β ∈ (0, 1)`
(eq. `(eqn:Gamma-lower)`). -/
theorem gammaProd_inv_nat_lower {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ {k : ℕ}, 1 ≤ k →
      (2 / ((k : ℝ) + 1)) ^ β ≤ gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    simp only [Nat.cast_one, gammaProd_one]
    norm_num
  | k + 2, _ => by
    rw [gammaProd_succ_succ]
    have ih := gammaProd_inv_nat_lower hβ0 hβ1 (k := k + 1) (by omega)
    have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    have hk3 : (0 : ℝ) < (k + 3 : ℕ) := by positivity
    have hfac_eq : 1 - β * ((k + 2 : ℕ) : ℝ)⁻¹ / (1 + ((k + 2 : ℕ) : ℝ)⁻¹) =
        1 - β / ((k + 3 : ℕ) : ℝ) := by
      push_cast
      field_simp [hk2.ne']
      ring
    rw [hfac_eq]
    have hbern : (((k + 2 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ)) ^ β ≤ 1 - β / ((k + 3 : ℕ) : ℝ) := by
      have hrewrite : ((k + 2 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ) = 1 - 1 / ((k + 3 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [hrewrite]
      have hle := one_sub_rpow_le_one_sub_mul (x := 1 / ((k + 3 : ℕ) : ℝ))
        (by rw [div_le_one hk3]; push_cast; linarith) hβ0 hβ1.le
      simpa only [mul_one_div] using hle
    have hprod_eq : (2 / (((k + 2 : ℕ) : ℝ) + 1)) ^ β =
        (2 / (((k + 1 : ℕ) : ℝ) + 1)) ^ β * (((k + 2 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ)) ^ β := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    rw [hprod_eq]
    exact mul_le_mul ih hbern (by positivity)
      (gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) _).le

/-- Upper bound `Γ_k ≤ (3 / (k + 2)) ^ β` for `γ_k = 1 / k` and `β ∈ (0, 1)`. -/
theorem gammaProd_inv_nat_upper {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ {k : ℕ}, 1 ≤ k →
      gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k ≤ (3 / ((k : ℝ) + 2)) ^ β
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    simp only [Nat.cast_one, gammaProd_one]
    norm_num
  | k + 2, _ => by
    rw [gammaProd_succ_succ]
    have ih := gammaProd_inv_nat_upper hβ0 hβ1 (k := k + 1) (by omega)
    have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    have hk3 : (0 : ℝ) < (k + 3 : ℕ) := by positivity
    have hfac_eq : 1 - β * ((k + 2 : ℕ) : ℝ)⁻¹ / (1 + ((k + 2 : ℕ) : ℝ)⁻¹) =
        1 - β / ((k + 3 : ℕ) : ℝ) := by
      push_cast
      field_simp [hk2.ne']
      ring
    rw [hfac_eq]
    have hstep := one_sub_div_le_div_succ_rpow (s := ((k + 3 : ℕ) : ℝ)) hk3 hβ0.le
    have hfac_nn : 0 ≤ 1 - β / ((k + 3 : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one hk3]
      push_cast
      linarith
    have hprod_eq : (3 / (((k + 2 : ℕ) : ℝ) + 2)) ^ β =
        (3 / (((k + 1 : ℕ) : ℝ) + 2)) ^ β *
          (((k + 3 : ℕ) : ℝ) / (((k + 3 : ℕ) : ℝ) + 1)) ^ β := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    rw [hprod_eq]
    exact mul_le_mul ih hstep hfac_nn (by positivity)

/-- Comparison `((k + 1) / 2) ^ β * Γ_k ≤ (3 / 2) ^ β` for `γ_k = 1 / k` and `k ≥ 1`. -/
theorem rpow_mul_gammaProd_inv_nat_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℕ} (hk : 1 ≤ k) :
    (((k : ℝ) + 1) / 2) ^ β * gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k ≤ (3 / 2) ^ β := by
  have hub := gammaProd_inv_nat_upper hβ0 hβ1 hk
  calc
    (((k : ℝ) + 1) / 2) ^ β * gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k
      ≤ (((k : ℝ) + 1) / 2) ^ β * (3 / ((k : ℝ) + 2)) ^ β := by gcongr
    _ = (3 * ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2))) ^ β := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hk2]
    _ ≤ (3 / 2) ^ β := by
      refine Real.rpow_le_rpow (by positivity) ?_ hβ0.le
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith

end GammaZeta

/-! ### 3. Stepsize admissibility and lower/upper bounds -/

section Stepsizes

/-- Positivity of `stepsizeFixedN β η₁ barL k` for all `k` when `0 < β < 1` and `0 < η₁`. -/
theorem stepsizeFixedN_pos {β η₁ : ℝ} {barL : ℕ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη₁ : 0 < η₁) : ∀ k, 0 < stepsizeFixedN β η₁ barL k
  | 0 => hη₁
  | 1 => hη₁
  | 2 => by
    rw [stepsizeFixedN_two]
    exact guardedMin_pos (by norm_num) (lt_min (by nlinarith) (div_pos (by linarith) hβ0))
  | k + 3 => by
    rw [stepsizeFixedN_succ_succ_succ]
    exact guardedMin_pos (by positivity)
      (mul_pos (by positivity) (stepsizeFixedN_pos hβ0 hβ1 hη₁ (k + 2)))

/-- For `0 < β` and `0 < η₁`, `min (2 * (1 - β) * η₁) (2 * η₁ / β) = 2 * (1 - β) * η₁`. -/
theorem min_stepsizeFixedN_two_eq {β η₁ : ℝ} (hβ0 : 0 < β) (hη₁ : 0 < η₁) :
    min (2 * (1 - β) * η₁) (2 * η₁ / β) = 2 * (1 - β) * η₁ := by
  refine min_eq_left ?_
  rw [le_div_iff₀ hβ0]
  nlinarith [sq_nonneg (β - 1 / 2)]

/-- Admissibility of `stepsizeFixedN` for Proposition 1 (`\label{thm:main-expectation}`) with
`γ_k ≡ 0` and `τ_k = k / 2`. -/
theorem stepsizeFixedN_admissible {β η₁ : ℝ} {barL : ℕ → ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (hη₁ : 0 < η₁) (hbarL : ∀ j, 0 ≤ barL j) :
    (∀ k ≥ 2, stepsizeFixedN β η₁ barL k * barL (k - 1) ≤ (((k - 1 : ℕ) : ℝ) / 2) / 8) ∧
    (∀ k ≥ 2, stepsizeFixedN β η₁ barL (k + 1) * ((k : ℝ) / 2) ≤
      stepsizeFixedN β η₁ barL k * (((k - 1 : ℕ) : ℝ) / 2 + 1)) ∧
    stepsizeFixedN β η₁ barL 2 ≤ 2 * (1 - β) * η₁ ∧
    stepsizeFixedN β η₁ barL 2 ≤ 2 * η₁ / β ∧
    (∀ k ≥ 3, stepsizeFixedN β η₁ barL k ≤ 2 * (1 - β) ^ 2 * stepsizeFixedN β η₁ barL (k - 1)) ∧
    (∀ k ≥ 3, stepsizeFixedN β η₁ barL k ≤ (3 / 2 : ℝ) * stepsizeFixedN β η₁ barL (k - 1)) := by
  have hβ1 : β < 1 := by linarith
  have h2_le : stepsizeFixedN β η₁ barL 2 ≤ 2 * (1 - β) * η₁ := by
    rw [stepsizeFixedN_two]
    exact (guardedMin_le_growth _ _ _).trans (min_le_left _ _)
  have h2_le' : stepsizeFixedN β η₁ barL 2 ≤ 2 * η₁ / β := by
    rw [stepsizeFixedN_two]
    exact (guardedMin_le_growth _ _ _).trans (min_le_right _ _)
  refine ⟨?_, ?_, h2_le, h2_le', ?_, ?_⟩
  · intro k hk
    match k with
    | 2 =>
      rw [stepsizeFixedN_two]
      have hmul := guardedMin_mul_le (cap := 1 / 16)
        (growth := min (2 * (1 - β) * η₁) (2 * η₁ / β)) (by norm_num) (hbarL 1)
      exact hmul.trans_eq (by norm_num)
    | m + 3 =>
      rw [stepsizeFixedN_succ_succ_succ]
      have hmul := guardedMin_mul_le (cap := ((m + 2 : ℕ) : ℝ) / 16)
        (growth := (((m + 3 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) * stepsizeFixedN β η₁ barL (m + 2))
        (by positivity) (hbarL (m + 2))
      exact hmul.trans_eq (by rw [show m + 3 - 1 = m + 2 from rfl]; ring)
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hle := guardedMin_le_growth (((m + 2 : ℕ) : ℝ) / 16) (barL (m + 2))
      ((((m + 3 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) * stepsizeFixedN β η₁ barL (m + 2))
    have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    calc
      stepsizeFixedN β η₁ barL (m + 3) * (((m + 2 : ℕ) : ℝ) / 2)
        ≤ ((((m + 3 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) * stepsizeFixedN β η₁ barL (m + 2)) *
            (((m + 2 : ℕ) : ℝ) / 2) := by
          rw [stepsizeFixedN_succ_succ_succ]
          exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ = stepsizeFixedN β η₁ barL (m + 2) * (((m + 1 : ℕ) : ℝ) / 2 + 1) := by
          push_cast; field_simp [hm2.ne']; ring
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    rw [stepsizeFixedN_succ_succ_succ]
    have hle := guardedMin_le_growth (((m + 2 : ℕ) : ℝ) / 16) (barL (m + 2))
      ((((m + 3 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) * stepsizeFixedN β η₁ barL (m + 2))
    have hpos := stepsizeFixedN_pos (barL := barL) hβ0 hβ1 hη₁ (m + 2)
    have hratio : ((m + 3 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 2 * (1 - β) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (3 / 2 : ℝ) ≤ 2 * (1 - β) ^ 2 := by nlinarith
      push_cast
      nlinarith
    exact hle.trans (mul_le_mul_of_nonneg_right hratio hpos.le)
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    rw [stepsizeFixedN_succ_succ_succ]
    have hle := guardedMin_le_growth (((m + 2 : ℕ) : ℝ) / 16) (barL (m + 2))
      ((((m + 3 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) * stepsizeFixedN β η₁ barL (m + 2))
    have hpos := stepsizeFixedN_pos (barL := barL) hβ0 hβ1 hη₁ (m + 2)
    have hratio : ((m + 3 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast; linarith
    exact hle.trans (mul_le_mul_of_nonneg_right hratio hpos.le)

/-- **Fixed-horizon stepsize lower bound** (`\label{lem:remark-stepsize-lowerbound}`,
eq. `(eqn:conclusion-stepsize)`): for all `N ≥ 2`,
`N / (32 * L̂_{N-1}) ≤ η_N`. -/
theorem stepsizeFixedN_lower_bound {β η₁ : ℝ} {barL : ℕ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη₁ : 0 < η₁) :
    ∀ {N : ℕ}, 2 ≤ N →
      (N : ℝ) / (32 * hatLFixedN β η₁ barL (N - 1)) ≤ stepsizeFixedN β η₁ barL N
  | 0, hN => absurd hN (by omega)
  | 1, hN => absurd hN (by omega)
  | 2, _ => by
    rw [stepsizeFixedN_two, min_stepsizeFixedN_two_eq hβ0 hη₁]
    have hbase_pos : 0 < 1 / (32 * (1 - β) * η₁) := by
      have : 0 < 1 - β := by linarith
      positivity
    have hL_pos : 0 < hatLFixedN β η₁ barL 1 :=
      lt_of_lt_of_le hbase_pos (base_le_hatLSeq _ _ 1)
    refine le_guardedMin ?_ ?_
    · have hbase_le : 1 / (32 * (1 - β) * η₁) ≤ hatLFixedN β η₁ barL 1 :=
        base_le_hatLSeq _ _ 1
      rw [div_le_iff₀ (by positivity)]
      have h1 : (2 : ℝ) ≤ 32 * (1 / (32 * (1 - β) * η₁)) * (2 * (1 - β) * η₁) := by
        have h1β : (1 - β) ≠ 0 := by linarith
        field_simp [h1β, hη₁.ne']; norm_num
      have h2 : 32 * (1 / (32 * (1 - β) * η₁)) * (2 * (1 - β) * η₁) ≤
          32 * hatLFixedN β η₁ barL 1 * (2 * (1 - β) * η₁) := by
        have : 0 ≤ 2 * (1 - β) * η₁ := by nlinarith
        nlinarith
      norm_num at h1 h2 ⊢
      linarith
    · intro hbar1
      have hbar_le : barL 1 ≤ hatLFixedN β η₁ barL 1 := le_hatLSeq le_rfl le_rfl
      rw [div_le_div_iff₀ (by positivity) hbar1]
      norm_num
      linarith
  | k + 3, _ => by
    have ih := stepsizeFixedN_lower_bound (barL := barL) hβ0 hβ1 hη₁ (N := k + 2) (by omega)
    rw [stepsizeFixedN_succ_succ_succ]
    have hbase_pos : 0 < 1 / (32 * (1 - β) * η₁) := by
      have : 0 < 1 - β := by linarith
      positivity
    have hL_prev_pos : 0 < hatLFixedN β η₁ barL (k + 1) :=
      lt_of_lt_of_le hbase_pos (base_le_hatLSeq _ _ _)
    have hL_curr_pos : 0 < hatLFixedN β η₁ barL (k + 2) :=
      lt_of_lt_of_le hbase_pos (base_le_hatLSeq _ _ _)
    have hL_mono : hatLFixedN β η₁ barL (k + 1) ≤ hatLFixedN β η₁ barL (k + 2) :=
      monotone_hatLSeq _ _ (Nat.le_succ _)
    refine le_guardedMin ?_ ?_
    · rw [show k + 3 - 1 = k + 2 from rfl]
      calc
        ((k + 3 : ℕ) : ℝ) / (32 * hatLFixedN β η₁ barL (k + 2))
          ≤ ((k + 3 : ℕ) : ℝ) / (32 * hatLFixedN β η₁ barL (k + 1)) := by
            gcongr
        _ = (((k + 3 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) *
              (((k + 2 : ℕ) : ℝ) / (32 * hatLFixedN β η₁ barL (k + 1))) := by
            field_simp
        _ ≤ (((k + 3 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) * stepsizeFixedN β η₁ barL (k + 2) := by
            gcongr
            simpa using ih
    · intro hbar
      have hbar_le : barL (k + 2) ≤ hatLFixedN β η₁ barL (k + 2) := le_hatLSeq (by omega) le_rfl
      rw [show k + 3 - 1 = k + 2 from rfl, div_le_div_iff₀ (by positivity) hbar]
      have h2k : ((k + 3 : ℕ) : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith

/-- Positivity of `stepsizeAnytime β η₁ barL k` for all `k` when `0 < β < 1` and `0 < η₁`. -/
theorem stepsizeAnytime_pos {β η₁ : ℝ} {barL : ℕ → ℝ} (hβ1 : β < 1) (hη₁ : 0 < η₁) :
    ∀ k, 0 < stepsizeAnytime β η₁ barL k
  | 0 => hη₁
  | 1 => hη₁
  | 2 => by
    rw [stepsizeAnytime_two]
    exact guardedMin_pos (by norm_num) (mul_pos (div_pos (by linarith) (by linarith)) hη₁)
  | k + 3 => by
    rw [stepsizeAnytime_succ_succ_succ]
    have hfac : 0 < ((k + 2 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) + 2 - β) / (((k + 3 : ℕ) : ℝ) ^ 2) :=
      div_pos (mul_pos (by positivity) (by push_cast; linarith)) (by positivity)
    exact guardedMin_pos (by positivity) (mul_pos hfac (stepsizeAnytime_pos hβ1 hη₁ (k + 2)))

/-- Exact telescoping ratio for the anytime stepsize growth factor (eq. `(eqn:verifiable-2)`):
for `γ_k = 1 / k`, `τ_k = (k + 2 - β) / 2`, and `k ≥ 3`,
`(Γ_k (1 + γ_k) τ_k) / (Γ_{k-1} (1 + γ_{k-1}) τ_{k-1}) = (k - 1)(k + 2 - β) / k²`. -/
theorem anytime_stepsize_ratio_eq {β : ℝ} (hβ1 : β < 1) (m : ℕ) :
    let γ : ℕ → ℝ := fun j ↦ (j : ℝ)⁻¹
    let τ : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2 - β) / 2
    (gammaProd (fun _ ↦ β) γ (m + 3) * (1 + γ (m + 3)) * τ (m + 3)) /
      (gammaProd (fun _ ↦ β) γ (m + 2) * (1 + γ (m + 2)) * τ (m + 2)) =
      ((m + 2 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 2 - β) / (((m + 3 : ℕ) : ℝ) ^ 2) := by
  intro γ τ
  have hG2 : gammaProd (fun _ ↦ β) γ (m + 2) ≠ 0 :=
    (gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) (m + 2)).ne'
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hτ2 : τ (m + 2) ≠ 0 := by dsimp only [τ]; push_cast; linarith
  have h1γ2 : 1 + γ (m + 2) ≠ 0 := by dsimp only [γ]; positivity
  rw [gammaProd_succ_succ]
  set G2 := gammaProd (fun _ ↦ β) γ (m + 2)
  dsimp only [γ, τ]
  have hden : ((m + 2 : ℕ) : ℝ) + 2 - β ≠ 0 := by push_cast; linarith
  field_simp [hG2, hm2, hm3, hτ2, h1γ2, hden]
  push_cast
  ring

/-- Admissibility of `stepsizeAnytime` for Proposition 1 (`\label{thm:main-expectation}`) with
`γ_k = 1 / k` and `τ_k = (k + 2 - β) / 2`, together with `η_k ≤ (9 / 8) η_{k-1}` for `k ≥ 3`. -/
theorem stepsizeAnytime_admissible {β η₁ : ℝ} {barL : ℕ → ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (hη₁ : 0 < η₁) (hbarL : ∀ j, 0 ≤ barL j) :
    let γ : ℕ → ℝ := fun j ↦ (j : ℝ)⁻¹
    let τ : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2 - β) / 2
    (∀ k ≥ 2, stepsizeAnytime β η₁ barL k * barL (k - 1) ≤ zetaSeq β γ k * τ (k - 1) / 8) ∧
    (∀ k ≥ 2, stepsizeAnytime β η₁ barL (k + 1) * τ k /
        (gammaProd (fun _ ↦ β) γ (k + 1) * (1 + γ (k + 1))) ≤
      stepsizeAnytime β η₁ barL k * (τ (k - 1) + 1) /
        (gammaProd (fun _ ↦ β) γ k * (1 + γ k))) ∧
    (∀ k ≥ 2, stepsizeAnytime β η₁ barL k ≤
      2 * (1 - β) ^ 2 * stepsizeAnytime β η₁ barL (k - 1)) ∧
    (∀ k ≥ 2, stepsizeAnytime β η₁ barL k * γ (k - 1) ≤
      2 * γ k * stepsizeAnytime β η₁ barL (k - 1)) ∧
    stepsizeAnytime β η₁ barL 2 ≤ 2 * (1 - β) / (3 - β) * η₁ ∧
    (∀ k ≥ 3, stepsizeAnytime β η₁ barL k ≤ (9 / 8 : ℝ) * stepsizeAnytime β η₁ barL (k - 1)) := by
  intro γ τ
  have hβ1 : β < 1 := by linarith
  have h2_le : stepsizeAnytime β η₁ barL 2 ≤ 2 * (1 - β) / (3 - β) * η₁ := by
    rw [stepsizeAnytime_two]
    exact guardedMin_le_growth _ _ _
  have hstep_le : ∀ m : ℕ, stepsizeAnytime β η₁ barL (m + 3) ≤
      (((m + 2 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 2 - β) / (((m + 3 : ℕ) : ℝ) ^ 2)) *
        stepsizeAnytime β η₁ barL (m + 2) := fun m ↦ by
    rw [stepsizeAnytime_succ_succ_succ]
    exact guardedMin_le_growth _ _ _
  refine ⟨?_, ?_, ?_, ?_, h2_le, ?_⟩
  · intro k hk
    match k with
    | 2 =>
      rw [stepsizeAnytime_two]
      have hmul := guardedMin_mul_le (cap := 1 / 16) (growth := 2 * (1 - β) / (3 - β) * η₁)
        (by norm_num) (hbarL 1)
      refine hmul.trans ?_
      rw [zetaSeq_def]
      dsimp only [γ, τ]
      norm_num
      have hquad : (1 : ℝ) ≤ (3 - β) ^ 2 / 4 := by nlinarith
      linarith
    | m + 3 =>
      rw [stepsizeAnytime_succ_succ_succ]
      have hmul := guardedMin_mul_le (cap := ((m + 2 : ℕ) : ℝ) / 16)
        (growth := (((m + 2 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 2 - β) / (((m + 3 : ℕ) : ℝ) ^ 2)) *
          stepsizeAnytime β η₁ barL (m + 2))
        (by positivity) (hbarL (m + 2))
      refine hmul.trans ?_
      rw [zetaSeq_def]
      dsimp only [γ, τ]
      have hm2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      have hm3 : (0 : ℝ) < (m + 3 : ℕ) := by positivity
      have hident : (1 + ((m + 3 : ℕ) : ℝ)⁻¹ * (1 - β)) / (1 + ((m + 2 : ℕ) : ℝ)⁻¹) *
          ((((m + 2 : ℕ) : ℝ) + 2 - β) / 2) / 8 =
          ((m + 2 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 1 - β) ^ 2 /
            (16 * ((m + 3 : ℕ) : ℝ) ^ 2) := by
        push_cast
        field_simp [hm2.ne', hm3.ne']
        ring
      rw [show m + 3 - 1 = m + 2 from rfl, hident]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hsq : ((m + 3 : ℕ) : ℝ) ^ 2 ≤ (((m + 3 : ℕ) : ℝ) + 1 - β) ^ 2 := by
        nlinarith
      nlinarith
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hτ_eq : τ (m + 1) + 1 = τ (m + 3) := by
      dsimp only [τ]; push_cast; ring
    have hG2 : 0 < gammaProd (fun _ ↦ β) γ (m + 2) :=
      gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) (m + 2)
    have hG3 : 0 < gammaProd (fun _ ↦ β) γ (m + 3) :=
      gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) (m + 3)
    have hd2 : 0 < 1 + γ (m + 2) := by dsimp only [γ]; positivity
    have hd3 : 0 < 1 + γ (m + 3) := by dsimp only [γ]; positivity
    have hτ2 : 0 < τ (m + 2) := by dsimp only [τ]; push_cast; linarith
    have hrat := anytime_stepsize_ratio_eq hβ1 m
    dsimp only at hrat
    have hle := hstep_le m
    rw [show m + 2 - 1 = m + 1 from rfl, hτ_eq]
    calc
      stepsizeAnytime β η₁ barL (m + 3) * τ (m + 2) /
          (gammaProd (fun _ ↦ β) γ (m + 3) * (1 + γ (m + 3)))
        ≤ (((m + 2 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 2 - β) / (((m + 3 : ℕ) : ℝ) ^ 2) *
            stepsizeAnytime β η₁ barL (m + 2)) * τ (m + 2) /
            (gammaProd (fun _ ↦ β) γ (m + 3) * (1 + γ (m + 3))) := by
          gcongr
      _ = stepsizeAnytime β η₁ barL (m + 2) * τ (m + 3) /
            (gammaProd (fun _ ↦ β) γ (m + 2) * (1 + γ (m + 2))) := by
          rw [← hrat]
          set G2 := gammaProd (fun _ ↦ β) γ (m + 2)
          set G3 := gammaProd (fun _ ↦ β) γ (m + 3)
          dsimp only [γ, τ]
          have hden : ((m + 2 : ℕ) : ℝ) + 2 - β ≠ 0 := by push_cast; linarith
          field_simp [hG2.ne', hG3.ne', hd2.ne', hd3.ne', hτ2.ne', hden]
  · intro k hk
    match k with
    | 2 =>
      refine h2_le.trans ?_
      rw [stepsizeAnytime_one]
      have hfac : 2 * (1 - β) / (3 - β) ≤ 2 * (1 - β) ^ 2 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      exact mul_le_mul_of_nonneg_right hfac hη₁.le
    | m + 3 =>
      refine (hstep_le m).trans ?_
      have hpos := stepsizeAnytime_pos (barL := barL) hβ1 hη₁ (m + 2)
      have hfac : ((m + 2 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 2 - β) / (((m + 3 : ℕ) : ℝ) ^ 2) ≤
          2 * (1 - β) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h98 : ((m + 2 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 2 - β) ≤
            (9 / 8 : ℝ) * ((m + 3 : ℕ) : ℝ) ^ 2 := by
          push_cast
          nlinarith [sq_nonneg ((m : ℝ) - 1)]
        have h2b : (9 / 8 : ℝ) ≤ 2 * (1 - β) ^ 2 := by nlinarith
        nlinarith [sq_nonneg ((m + 3 : ℕ) : ℝ)]
      exact mul_le_mul_of_nonneg_right hfac hpos.le
  · intro k hk
    match k with
    | 2 =>
      dsimp only [γ]
      rw [stepsizeAnytime_one]
      norm_num
      have hfac : 2 * (1 - β) / (3 - β) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      calc
        stepsizeAnytime β η₁ barL 2 ≤ 2 * (1 - β) / (3 - β) * η₁ := h2_le
        _ ≤ 1 * η₁ := mul_le_mul_of_nonneg_right hfac hη₁.le
        _ = η₁ := one_mul η₁
    | m + 3 =>
      dsimp only [γ]
      rw [show m + 3 - 1 = m + 2 from rfl]
      have hpos := stepsizeAnytime_pos (barL := barL) hβ1 hη₁ (m + 2)
      have hm2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      have hm3 : (0 : ℝ) < (m + 3 : ℕ) := by positivity
      have hfac : ((m + 2 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 2 - β) / (((m + 3 : ℕ) : ℝ) ^ 2) *
          ((m + 2 : ℕ) : ℝ)⁻¹ ≤ 2 * ((m + 3 : ℕ) : ℝ)⁻¹ := by
        have hsimp : ((m + 2 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 2 - β) / (((m + 3 : ℕ) : ℝ) ^ 2) *
            ((m + 2 : ℕ) : ℝ)⁻¹ = (((m + 3 : ℕ) : ℝ) + 2 - β) / (((m + 3 : ℕ) : ℝ) ^ 2) := by
          field_simp [hm2.ne', hm3.ne']
        rw [hsimp, div_le_iff₀ (by positivity)]
        have hmul : 2 * ((m + 3 : ℕ) : ℝ)⁻¹ * ((m + 3 : ℕ) : ℝ) ^ 2 = 2 * ((m + 3 : ℕ) : ℝ) := by
          field_simp [hm3.ne']
        rw [hmul]
        push_cast; linarith
      calc
        stepsizeAnytime β η₁ barL (m + 3) * ((m + 2 : ℕ) : ℝ)⁻¹
          ≤ (((m + 2 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 2 - β) / (((m + 3 : ℕ) : ℝ) ^ 2) *
              stepsizeAnytime β η₁ barL (m + 2)) * ((m + 2 : ℕ) : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (hstep_le m) (by positivity)
        _ = (((m + 2 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 2 - β) / (((m + 3 : ℕ) : ℝ) ^ 2) *
              ((m + 2 : ℕ) : ℝ)⁻¹) * stepsizeAnytime β η₁ barL (m + 2) := by ring
        _ ≤ 2 * ((m + 3 : ℕ) : ℝ)⁻¹ * stepsizeAnytime β η₁ barL (m + 2) :=
            mul_le_mul_of_nonneg_right hfac hpos.le
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have hpos := stepsizeAnytime_pos (barL := barL) hβ1 hη₁ (m + 2)
    have hfac : ((m + 2 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 2 - β) / (((m + 3 : ℕ) : ℝ) ^ 2) ≤
        9 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith [sq_nonneg ((m : ℝ) - 1)]
    exact (hstep_le m).trans (mul_le_mul_of_nonneg_right hfac hpos.le)

/-- **Repaired anytime stepsize lower bound (sharp telescoping form)**
(`\label{lem:remark-stepsize-lowerbound-beta}`): for `0 < β ≤ 1/8`, `0 < η₁`, and `N ≥ 2`,
`Γ_N (1 + 1/N) ((N + 2 - β) / 2) / (48 * L̂*_{N-1}) ≤ η_N`, where
`L̂*_{N-1} = max { (3 - β)/(32(1 - β)η₁), L̄₁, ..., L̄_{N-1} }`. -/
theorem stepsizeAnytime_lower_bound_sharp {β η₁ : ℝ} {barL : ℕ → ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (hη₁ : 0 < η₁) :
    ∀ {N : ℕ}, 2 ≤ N →
      gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) N * (1 + (N : ℝ)⁻¹) *
          (((N : ℝ) + 2 - β) / 2) / (48 * hatLAnytimeSharp β η₁ barL (N - 1)) ≤
        stepsizeAnytime β η₁ barL N
  | 0, hN => absurd hN (by omega)
  | 1, hN => absurd hN (by omega)
  | 2, _ => by
    have hβ1 : β < 1 := by linarith
    have hbase_pos : 0 < (3 - β) / (32 * (1 - β) * η₁) :=
      div_pos (by linarith) (by nlinarith)
    have hL_pos : 0 < hatLAnytimeSharp β η₁ barL 1 :=
      lt_of_lt_of_le hbase_pos (base_le_hatLSeq _ _ 1)
    have hG2 : gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) 2 * (1 + (2 : ℝ)⁻¹) *
        (((2 : ℝ) + 2 - β) / 2) = (3 - β) * (4 - β) / 4 := by
      rw [gammaProd_succ_succ, gammaProd_one]
      norm_num
      ring
    rw [stepsizeAnytime_two]
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl]
    rw [hG2]
    refine le_guardedMin ?_ ?_
    · have hbase_le : (3 - β) / (32 * (1 - β) * η₁) ≤ hatLAnytimeSharp β η₁ barL 1 :=
        base_le_hatLSeq _ _ 1
      have h48_eq : 48 * ((3 - β) / (32 * (1 - β) * η₁)) *
          (2 * (1 - β) / (3 - β) * η₁) = 3 := by
        have h1β : 1 - β ≠ 0 := by linarith
        have h3β : 3 - β ≠ 0 := by linarith
        field_simp [h1β, h3β, hη₁.ne']
        ring
      have h48 : (3 - β) * (4 - β) / 4 ≤ 48 * ((3 - β) / (32 * (1 - β) * η₁)) *
          (2 * (1 - β) / (3 - β) * η₁) := by
        rw [h48_eq]
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      have hg_nn : 0 ≤ 2 * (1 - β) / (3 - β) * η₁ := by
        exact mul_nonneg (div_nonneg (by linarith) (by linarith)) hη₁.le
      nlinarith
    · intro hbar1
      have hbar_le : barL 1 ≤ hatLAnytimeSharp β η₁ barL 1 := le_hatLSeq le_rfl le_rfl
      rw [div_le_div_iff₀ (by positivity) hbar1]
      have h12 : (3 - β) * (4 - β) / 4 ≤ 3 := by nlinarith
      nlinarith
  | m + 3, _ => by
    have hβ1 : β < 1 := by linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have ih := stepsizeAnytime_lower_bound_sharp (barL := barL) hβ0 hβ hη₁ (N := m + 2) (by omega)
    rw [stepsizeAnytime_succ_succ_succ]
    have hbase_pos : 0 < (3 - β) / (32 * (1 - β) * η₁) :=
      div_pos (by linarith) (by nlinarith)
    have hL_prev_pos : 0 < hatLAnytimeSharp β η₁ barL (m + 1) :=
      lt_of_lt_of_le hbase_pos (base_le_hatLSeq _ _ _)
    have hL_curr_pos : 0 < hatLAnytimeSharp β η₁ barL (m + 2) :=
      lt_of_lt_of_le hbase_pos (base_le_hatLSeq _ _ _)
    have hL_mono : hatLAnytimeSharp β η₁ barL (m + 1) ≤ hatLAnytimeSharp β η₁ barL (m + 2) :=
      monotone_hatLSeq _ _ (Nat.le_succ _)
    have hrat := anytime_stepsize_ratio_eq hβ1 m
    dsimp only at hrat
    have hG2 : 0 < gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (m + 2) :=
      gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) (m + 2)
    have hd2 : 0 < 1 + ((m + 2 : ℕ) : ℝ)⁻¹ := by positivity
    have hτ2 : 0 < (((m + 2 : ℕ) : ℝ) + 2 - β) / 2 := by push_cast; linarith
    refine le_guardedMin ?_ ?_
    · have hscale : gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (m + 3) *
          (1 + ((m + 3 : ℕ) : ℝ)⁻¹) * ((((m + 3 : ℕ) : ℝ) + 2 - β) / 2) =
          (((m + 2 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 2 - β) / (((m + 3 : ℕ) : ℝ) ^ 2)) *
            (gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (m + 2) *
              (1 + ((m + 2 : ℕ) : ℝ)⁻¹) * ((((m + 2 : ℕ) : ℝ) + 2 - β) / 2)) := by
        rw [← hrat]
        set G2 := gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (m + 2)
        set G3 := gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (m + 3)
        have hden : ((m + 2 : ℕ) : ℝ) + 2 - β ≠ 0 := by push_cast; linarith
        field_simp [hG2.ne', hd2.ne', hτ2.ne', hden]
      rw [show m + 3 - 1 = m + 2 from rfl, hscale, mul_div_assoc]
      have hfac_nn : 0 ≤ ((m + 2 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 2 - β) /
          (((m + 3 : ℕ) : ℝ) ^ 2) :=
        div_nonneg (mul_nonneg (by positivity) (by push_cast; linarith)) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ hfac_nn
      calc
        gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (m + 2) * (1 + ((m + 2 : ℕ) : ℝ)⁻¹) *
            ((((m + 2 : ℕ) : ℝ) + 2 - β) / 2) / (48 * hatLAnytimeSharp β η₁ barL (m + 2))
          ≤ gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (m + 2) * (1 + ((m + 2 : ℕ) : ℝ)⁻¹) *
              ((((m + 2 : ℕ) : ℝ) + 2 - β) / 2) / (48 * hatLAnytimeSharp β η₁ barL (m + 1)) := by
            gcongr
        _ ≤ stepsizeAnytime β η₁ barL (m + 2) := ih
    · intro hbar
      have hbar_le : barL (m + 2) ≤ hatLAnytimeSharp β η₁ barL (m + 2) :=
        le_hatLSeq (by omega) le_rfl
      have hG3_le : gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (m + 3) ≤ 1 :=
        gammaProd_le_one (fun _ ↦ hβ0.le) (fun _ ↦ hβ1) (fun _ ↦ by positivity) (m + 3)
      rw [show m + 3 - 1 = m + 2 from rfl, div_le_div_iff₀ (by positivity) hbar]
      have hnum_le : gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (m + 3) *
          (1 + ((m + 3 : ℕ) : ℝ)⁻¹) * ((((m + 3 : ℕ) : ℝ) + 2 - β) / 2) ≤
          3 * ((m + 2 : ℕ) : ℝ) := by
        have h1 : (1 + ((m + 3 : ℕ) : ℝ)⁻¹) * ((((m + 3 : ℕ) : ℝ) + 2 - β) / 2) ≤
            3 * ((m + 2 : ℕ) : ℝ) := by
          have hm3 : (0 : ℝ) < (m + 3 : ℕ) := by positivity
          rw [show 1 + ((m + 3 : ℕ) : ℝ)⁻¹ = (((m + 3 : ℕ) : ℝ) + 1) / ((m + 3 : ℕ) : ℝ) by
            field_simp [hm3.ne']]
          rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
          push_cast
          nlinarith
        have hfac_nn : 0 ≤ (1 + ((m + 3 : ℕ) : ℝ)⁻¹) * ((((m + 3 : ℕ) : ℝ) + 2 - β) / 2) :=
          mul_nonneg (by positivity) (by push_cast; linarith)
        calc
          gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (m + 3) * (1 + ((m + 3 : ℕ) : ℝ)⁻¹) *
              ((((m + 3 : ℕ) : ℝ) + 2 - β) / 2)
            = gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (m + 3) *
                ((1 + ((m + 3 : ℕ) : ℝ)⁻¹) * ((((m + 3 : ℕ) : ℝ) + 2 - β) / 2)) := by ring
          _ ≤ 1 * (3 * ((m + 2 : ℕ) : ℝ)) :=
              mul_le_mul hG3_le h1 hfac_nn zero_le_one
          _ = 3 * ((m + 2 : ℕ) : ℝ) := one_mul _
      calc
        gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (m + 3) * (1 + ((m + 3 : ℕ) : ℝ)⁻¹) *
            ((((m + 3 : ℕ) : ℝ) + 2 - β) / 2) * barL (m + 2)
          ≤ (3 * ((m + 2 : ℕ) : ℝ)) * hatLAnytimeSharp β η₁ barL (m + 2) :=
            mul_le_mul hnum_le hbar_le hbar.le (by positivity)
        _ = ((m + 2 : ℕ) : ℝ) / 16 * (48 * hatLAnytimeSharp β η₁ barL (m + 2)) := by ring

/-- Corollary of `stepsizeAnytime_lower_bound_sharp` in terms of the paper's `hatLAnytime`:
`Γ_N (N + 1) / (576 * L̂_{N-1}) ≤ η_N` for `N ≥ 2`. -/
theorem stepsizeAnytime_lower_bound_paper_hatL {β η₁ : ℝ} {barL : ℕ → ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (hη₁ : 0 < η₁) {N : ℕ} (hN : 2 ≤ N) :
    gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) N * ((N : ℝ) + 1) /
        (576 * hatLAnytime β η₁ barL (N - 1)) ≤
      stepsizeAnytime β η₁ barL N := by
  have hβ1 : β < 1 := by linarith
  have hsharp := stepsizeAnytime_lower_bound_sharp (barL := barL) hβ0 hβ hη₁ hN
  have hbase_pos : 0 < 1 / (64 * (1 - β) * η₁) := div_pos one_pos (by nlinarith)
  have hL_pos : 0 < hatLAnytime β η₁ barL (N - 1) :=
    lt_of_lt_of_le hbase_pos (base_le_hatLSeq _ _ _)
  have hL_cmp : hatLAnytimeSharp β η₁ barL (N - 1) ≤ 6 * hatLAnytime β η₁ barL (N - 1) := by
    refine hatLSeq_le ?_ ?_
    · calc
        (3 - β) / (32 * (1 - β) * η₁) ≤ 6 * (1 / (64 * (1 - β) * η₁)) := by
          have hden : 0 < 64 * (1 - β) * η₁ := by nlinarith
          rw [show (3 - β) / (32 * (1 - β) * η₁) = (2 * (3 - β)) / (64 * (1 - β) * η₁) by
            field_simp [show (1 - β) ≠ 0 by linarith, hη₁.ne']; ring]
          rw [mul_one_div, div_le_div_iff_of_pos_right hden]
          linarith
        _ ≤ 6 * hatLAnytime β η₁ barL (N - 1) :=
          mul_le_mul_of_nonneg_left (base_le_hatLSeq _ _ _) (by norm_num)
    · intro j hj
      calc
        barL j ≤ hatLAnytime β η₁ barL (N - 1) :=
          le_hatLSeq (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
        _ ≤ 6 * hatLAnytime β η₁ barL (N - 1) := by linarith
  have hG_pos : 0 < gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) N :=
    gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hfac : ((N : ℝ) + 1) / 2 ≤ (1 + (N : ℝ)⁻¹) * (((N : ℝ) + 2 - β) / 2) := by
    have heq : 1 + (N : ℝ)⁻¹ = ((N : ℝ) + 1) / (N : ℝ) := by field_simp [hN_pos.ne']
    rw [heq]
    have hge1 : (N : ℝ) ≤ (N : ℝ) + 2 - β := by linarith
    have hdiv : 1 ≤ ((N : ℝ) + 2 - β) / (N : ℝ) := (one_le_div hN_pos).mpr hge1
    calc
      ((N : ℝ) + 1) / 2 = (((N : ℝ) + 1) / 2) * 1 := (mul_one _).symm
      _ ≤ (((N : ℝ) + 1) / 2) * (((N : ℝ) + 2 - β) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = ((N : ℝ) + 1) / (N : ℝ) * (((N : ℝ) + 2 - β) / 2) := by ring
  refine le_trans ?_ hsharp
  have hnum_nn : 0 ≤ gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) N *
      ((1 + (N : ℝ)⁻¹) * (((N : ℝ) + 2 - β) / 2)) :=
    mul_nonneg hG_pos.le (mul_nonneg (by positivity) (by linarith))
  calc
    gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) N * ((N : ℝ) + 1) /
        (576 * hatLAnytime β η₁ barL (N - 1))
      = gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) N * (((N : ℝ) + 1) / 2) /
          (48 * (6 * hatLAnytime β η₁ barL (N - 1))) := by ring
    _ ≤ gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) N *
          ((1 + (N : ℝ)⁻¹) * (((N : ℝ) + 2 - β) / 2)) /
          (48 * hatLAnytimeSharp β η₁ barL (N - 1)) := by
        refine div_le_div₀ hnum_nn
          (mul_le_mul_of_nonneg_left hfac hG_pos.le)
          (by have : 0 < hatLAnytimeSharp β η₁ barL (N - 1) :=
                lt_of_lt_of_le (div_pos (by linarith) (by nlinarith)) (base_le_hatLSeq _ _ _);
              positivity)
          (mul_le_mul_of_nonneg_left hL_cmp (by norm_num))
    _ = gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) N * (1 + (N : ℝ)⁻¹) *
          (((N : ℝ) + 2 - β) / 2) / (48 * hatLAnytimeSharp β η₁ barL (N - 1)) := by ring

/-- Upper bound on `stepsizeAnytime` when `η₂ ≤ 1 / 16`: for all `k ≥ 2`,
`η_k ≤ (1 / 16) * (4 / ((3 - β) * (4 - β))) * Γ_k * (1 + 1/k) * ((k + 2 - β) / 2) ≤
(((k : ℝ) + 2) / 16) * (3 / ((k : ℝ) + 2)) ^ β` — showing `η_k = O(k^{1 - β})`. -/
theorem stepsizeAnytime_upper_bound_rpow {β η₁ : ℝ} {barL : ℕ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη₂ : stepsizeAnytime β η₁ barL 2 ≤ 1 / 16) :
    ∀ {k : ℕ}, 2 ≤ k →
      stepsizeAnytime β η₁ barL k ≤
        (1 / 16) * (4 / ((3 - β) * (4 - β))) *
          (gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹) *
            (((k : ℝ) + 2 - β) / 2))
  | 0, hk => absurd hk (by omega)
  | 1, hk => absurd hk (by omega)
  | 2, _ => by
    have hG2 : gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) 2 * (1 + (2 : ℝ)⁻¹) *
        (((2 : ℝ) + 2 - β) / 2) = (3 - β) * (4 - β) / 4 := by
      rw [gammaProd_succ_succ, gammaProd_one]
      norm_num; ring
    simp only [Nat.cast_ofNat]
    rw [hG2]
    have h3β : 3 - β ≠ 0 := by linarith
    have h4β : 4 - β ≠ 0 := by linarith
    have hrhs : (1 / 16 : ℝ) * (4 / ((3 - β) * (4 - β))) * ((3 - β) * (4 - β) / 4) = 1 / 16 := by
      field_simp [h3β, h4β]
    rw [hrhs]
    exact hη₂
  | m + 3, _ => by
    have ih := stepsizeAnytime_upper_bound_rpow hβ0 hβ1 hη₂ (k := m + 2) (by omega)
    rw [stepsizeAnytime_succ_succ_succ]
    have hle := guardedMin_le_growth (((m + 2 : ℕ) : ℝ) / 16) (barL (m + 2))
      ((((m + 2 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 2 - β) / (((m + 3 : ℕ) : ℝ) ^ 2)) *
        stepsizeAnytime β η₁ barL (m + 2))
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hfac_nn : 0 ≤ ((m + 2 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 2 - β) /
        (((m + 3 : ℕ) : ℝ) ^ 2) :=
      div_nonneg (mul_nonneg (by positivity) (by push_cast; linarith)) (by positivity)
    have hrat := anytime_stepsize_ratio_eq hβ1 m
    dsimp only at hrat
    have hG2 : 0 < gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (m + 2) :=
      gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) (m + 2)
    have hd2 : 0 < 1 + ((m + 2 : ℕ) : ℝ)⁻¹ := by positivity
    have hτ2 : 0 < (((m + 2 : ℕ) : ℝ) + 2 - β) / 2 := by push_cast; linarith
    refine hle.trans ((mul_le_mul_of_nonneg_left ih hfac_nn).trans_eq ?_)
    rw [← hrat]
    set G2 := gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (m + 2)
    set G3 := gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (m + 3)
    have hden : ((m + 2 : ℕ) : ℝ) + 2 - β ≠ 0 := by push_cast; linarith
    field_simp [hG2.ne', hd2.ne', hτ2.ne', hden]

end Stepsizes

/-! ### 4. Elementary finite series bounds -/

section SeriesBounds

/-- Lower bound `N³ / 3 ≤ ∑_{k=3}^{N+1} k²` for all `N ≥ 2`. -/
theorem sum_Icc_sq_ge_cube_div_three {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ 3 / 3 ≤ ∑ k ∈ Finset.Icc 3 (N + 1), (k : ℝ) ^ 2 := by
  have hexact : ∀ m : ℕ, 6 * ∑ k ∈ Finset.Icc 3 (m + 3), (k : ℝ) ^ 2 =
      ((m + 2 : ℕ) : ℝ) * (2 * ((m + 2 : ℕ) : ℝ) ^ 2 + 9 * ((m + 2 : ℕ) : ℝ) + 13) - 24 := by
    intro m
    induction m with
    | zero =>
      have h3 : Finset.Icc 3 3 = {3} := by decide
      rw [h3]
      norm_num
    | succ r ih =>
      rw [show r + 1 + 3 = (r + 3) + 1 from rfl,
        Finset.sum_Icc_succ_top (by omega : 3 ≤ r + 4), mul_add, ih]
      push_cast
      ring
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have h6 := hexact m
  have hpoly : 2 * ((m + 2 : ℕ) : ℝ) ^ 3 ≤
      ((m + 2 : ℕ) : ℝ) * (2 * ((m + 2 : ℕ) : ℝ) ^ 2 + 9 * ((m + 2 : ℕ) : ℝ) + 13) - 24 := by
    push_cast
    nlinarith
  linarith

/-- Upper bound `∑_{k=1}^N k⁻² ≤ 2` for every `N : ℕ`. -/
theorem sum_Icc_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have hstrong : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 (m + 1), ((k : ℝ) ^ 2)⁻¹ ≤
      2 - ((m + 1 : ℕ) : ℝ)⁻¹ := by
    intro m
    induction m with
    | zero =>
      have h1 : Finset.Icc 1 1 = {1} := by decide
      rw [h1]; norm_num
    | succ r ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 2)]
      have hstep : (((r + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
          ((r + 1 : ℕ) : ℝ)⁻¹ - ((r + 2 : ℕ) : ℝ)⁻¹ := by
        have h1 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
        have h2 : (0 : ℝ) < (r + 2 : ℕ) := by positivity
        rw [inv_sub_inv h1.ne' h2.ne', inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      linarith
  cases N with
  | zero =>
    simp
  | succ m =>
    have h1 := hstrong m
    have hpos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith

/-- Upper bound `∑_{k=1}^n k^{β - 1} ≤ n^β / β` for `0 < β ≤ 1` and every `n : ℕ`. -/
theorem sum_Icc_rpow_sub_one_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (β - 1) ≤ (n : ℝ) ^ β / β := by
  induction n with
  | zero =>
    simp [Real.zero_rpow hβ0.ne']
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    refine (add_le_add ih le_rfl).trans ?_
    rw [le_div_iff₀ hβ0, add_mul, div_mul_cancel₀ _ hβ0.ne']
    have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hbern : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ β ≤ 1 - β / ((m + 1 : ℕ) : ℝ) := by
      have hrew : (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 - 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [hrew]
      have hle := one_sub_rpow_le_one_sub_mul (x := 1 / ((m + 1 : ℕ) : ℝ))
        (by rw [div_le_one hm1]; push_cast; linarith) hβ0 hβ1
      simpa only [mul_one_div] using hle
    have hmul := mul_le_mul_of_nonneg_right hbern (Real.rpow_pos_of_pos hm1 β).le
    have hlhs : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ β * ((m + 1 : ℕ) : ℝ) ^ β = (m : ℝ) ^ β := by
      rw [Real.div_rpow (Nat.cast_nonneg m) hm1.le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm1 β).ne']
    have hrhs : (1 - β / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ β =
        ((m + 1 : ℕ) : ℝ) ^ β - ((m + 1 : ℕ) : ℝ) ^ (β - 1) * β := by
      rw [sub_mul, one_mul, Real.rpow_sub hm1, Real.rpow_one]
      ring
    rw [hlhs, hrhs] at hmul
    linarith

/-- Upper bound `∑_{k=2}^{N+1} (k + 1)^β / k² ≤ (3 / 2)^β / (1 - β)` for `0 < β < 1`
(eq. `(eqn:exp-p-intermedia-4-exp)` and `(eqn:high-p-intermedia-4)`). -/
theorem sum_Icc_succ_rpow_div_sq_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 (N + 1), ((k : ℝ) + 1) ^ β / (k : ℝ) ^ 2 ≤
      (3 / 2 : ℝ) ^ β / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have htel : ∀ M : ℕ, ∑ k ∈ Finset.Icc 2 (M + 1), (k : ℝ) ^ (β - 2) ≤
      (1 - ((M + 1 : ℕ) : ℝ) ^ (β - 1)) / (1 - β) := by
    intro M
    induction M with
    | zero =>
      simp
    | succ r ih =>
      rw [show r + 1 + 1 = (r + 1) + 1 from rfl,
        Finset.sum_Icc_succ_top (by omega : 2 ≤ r + 2)]
      refine (add_le_add ih le_rfl).trans ?_
      rw [← sub_nonneg]
      have hr1 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
      have hr2 : (0 : ℝ) < (r + 2 : ℕ) := by positivity
      suffices hstep : (1 - β) * ((r + 2 : ℕ) : ℝ) ^ (β - 2) ≤
          ((r + 1 : ℕ) : ℝ) ^ (β - 1) - ((r + 2 : ℕ) : ℝ) ^ (β - 1) by
        have hrew : (1 - ((r + 2 : ℕ) : ℝ) ^ (β - 1)) / (1 - β) -
            ((1 - ((r + 1 : ℕ) : ℝ) ^ (β - 1)) / (1 - β) + ((r + 2 : ℕ) : ℝ) ^ (β - 2)) =
            (((r + 1 : ℕ) : ℝ) ^ (β - 1) - ((r + 2 : ℕ) : ℝ) ^ (β - 1) -
              (1 - β) * ((r + 2 : ℕ) : ℝ) ^ (β - 2)) / (1 - β) := by
          field_simp [h1β.ne']; ring
        rw [hrew]
        exact div_nonneg (sub_nonneg.mpr hstep) h1β.le
      -- Prove `(1 - β) / (r + 2) ≤ ((r + 1) / (r + 2))^(β - 1) - 1` via Bernoulli for `p = 1 - β`
      have hbern : (((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ)) ^ (1 - β) ≤
          1 - (1 - β) / ((r + 2 : ℕ) : ℝ) := by
        have hrew : ((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ) = 1 - 1 / ((r + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        rw [hrew]
        have hle := one_sub_rpow_le_one_sub_mul (x := 1 / ((r + 2 : ℕ) : ℝ))
          (by rw [div_le_one hr2]; push_cast; linarith) h1β (by linarith)
        simpa only [mul_one_div] using hle
      have hprod : (1 + (1 - β) / ((r + 2 : ℕ) : ℝ)) *
          (((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ)) ^ (1 - β) ≤ 1 := by
        have hpos_left : 0 ≤ 1 + (1 - β) / ((r + 2 : ℕ) : ℝ) := by positivity
        calc
          (1 + (1 - β) / ((r + 2 : ℕ) : ℝ)) * (((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ)) ^ (1 - β)
            ≤ (1 + (1 - β) / ((r + 2 : ℕ) : ℝ)) * (1 - (1 - β) / ((r + 2 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hbern hpos_left
          _ = 1 - ((1 - β) / ((r + 2 : ℕ) : ℝ)) ^ 2 := by ring
          _ ≤ 1 := by linarith [sq_nonneg ((1 - β) / ((r + 2 : ℕ) : ℝ))]
      have hquot : 1 + (1 - β) / ((r + 2 : ℕ) : ℝ) ≤
          (((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ)) ^ (β - 1) := by
        have hpow_pos : 0 < (((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ)) ^ (1 - β) :=
          Real.rpow_pos_of_pos (div_pos hr1 hr2) _
        rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg (div_pos hr1 hr2).le, inv_eq_one_div,
          le_div_iff₀ hpow_pos]
        exact hprod
      have hmul := mul_le_mul_of_nonneg_right hquot (Real.rpow_pos_of_pos hr2 (β - 1)).le
      have hrhs_eq : (((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ)) ^ (β - 1) *
          ((r + 2 : ℕ) : ℝ) ^ (β - 1) = ((r + 1 : ℕ) : ℝ) ^ (β - 1) := by
        rw [Real.div_rpow hr1.le hr2.le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr2 (β - 1)).ne']
      have hlhs_eq : (1 + (1 - β) / ((r + 2 : ℕ) : ℝ)) * ((r + 2 : ℕ) : ℝ) ^ (β - 1) =
          ((r + 2 : ℕ) : ℝ) ^ (β - 1) + (1 - β) * ((r + 2 : ℕ) : ℝ) ^ (β - 2) := by
        have hrpow_step : ((r + 2 : ℕ) : ℝ) ^ (β - 2) =
            ((r + 2 : ℕ) : ℝ) ^ (β - 1) / ((r + 2 : ℕ) : ℝ) := by
          rw [show β - 2 = (β - 1) - 1 by ring, Real.rpow_sub hr2, Real.rpow_one]
        rw [hrpow_step]
        ring
      rw [hlhs_eq, hrhs_eq] at hmul
      linarith
  have hterm : ∀ k ∈ Finset.Icc 2 (N + 1),
      ((k : ℝ) + 1) ^ β / (k : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ β * (k : ℝ) ^ (β - 2) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hratio : ((k : ℝ) + 1) / (k : ℝ) ≤ 3 / 2 := by
      rw [div_le_iff₀ hk_pos]
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hrpow : (((k : ℝ) + 1) / (k : ℝ)) ^ β ≤ (3 / 2 : ℝ) ^ β :=
      Real.rpow_le_rpow (by positivity) hratio hβ0.le
    have hmul := mul_le_mul_of_nonneg_right hrpow (Real.rpow_pos_of_pos hk_pos (β - 2)).le
    have hlhs : (((k : ℝ) + 1) / (k : ℝ)) ^ β * (k : ℝ) ^ (β - 2) =
        ((k : ℝ) + 1) ^ β / (k : ℝ) ^ 2 := by
      rw [Real.div_rpow (by positivity) hk_pos.le, Real.rpow_sub hk_pos, Real.rpow_two]
      field_simp [(Real.rpow_pos_of_pos hk_pos β).ne', hk_pos.ne']
    rw [hlhs] at hmul
    exact hmul
  calc
    ∑ k ∈ Finset.Icc 2 (N + 1), ((k : ℝ) + 1) ^ β / (k : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.Icc 2 (N + 1), (3 / 2 : ℝ) ^ β * (k : ℝ) ^ (β - 2) :=
        Finset.sum_le_sum hterm
    _ = (3 / 2 : ℝ) ^ β * ∑ k ∈ Finset.Icc 2 (N + 1), (k : ℝ) ^ (β - 2) := by
        rw [← Finset.mul_sum]
    _ ≤ (3 / 2 : ℝ) ^ β * ((1 - ((N + 1 : ℕ) : ℝ) ^ (β - 1)) / (1 - β)) := by
        gcongr
        exact htel N
    _ ≤ (3 / 2 : ℝ) ^ β * (1 / (1 - β)) := by
        gcongr
        have : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (β - 1) := by positivity
        linarith
    _ = (3 / 2 : ℝ) ^ β / (1 - β) := by ring

end SeriesBounds

end Papers.arxiv_2604_06525
