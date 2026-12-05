module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kübra Benli, Cécile Dartyge, Charlotte
   Dombrowsky, Paul Pollack, Lola Thompson, "On the digits of the sum of proper divisors",
   arXiv:2607.18981, https://arxiv.org/abs/2607.18981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18981.Defs
public import Papers.arxiv_2607_18981.EllipsephicLemmas
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import PaperLib.NumberTheory.SmoothNumbers.Rankin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors

/-!
# Ellipsephic Values of $s(n)$ on Composite Inputs

Formalization of Section 4.2 (Theorem 1.5 and the accompanying exponent erratum witness) of
Benli–Dartyge–Dombrowsky–Pollack–Thompson, *On the digits of the sum of proper divisors*
(`arXiv:2607.18981`), proved under standard Lean axioms:

* `erratum_thm_general_exponent_neg`: explicit witness showing that
  $1/2 - \log(g - 1) / \log g < 0$ for every base $g \ge 3$.
* `thm_ellipsephic_composite`: for every base $g \ge 2$ and nonzero digit
  $a_0 \in \{1, \dots, g - 1\}$, the count of composite $n \le x$ whose base-$g$ expansion of
  $s(n)$ omits $a_0$ is $O(x \exp(-c \sqrt{\log x}))$ for some $c = c(g) > 0$.
-/

public section

namespace Papers.arxiv_2607_18981

open Finset

/-! ### 1. Analytic and arithmetic helper lemmas -/

private lemma pow_le_exp_mul_of_ge {a t : ℝ} (ha : 0 < a) (m : ℕ)
    (ht : ((m + 1).factorial : ℝ) / a ^ (m + 1) ≤ t) :
    t ^ m ≤ Real.exp (a * t) := by
  have ha_pow : 0 < a ^ (m + 1) := pow_pos ha (m + 1)
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hfac : ((m + 1).factorial : ℝ) ≤ t * a ^ (m + 1) := (div_le_iff₀ ha_pow).mp ht
  have hsum : (∑ i ∈ Finset.range (m + 2), (a * t) ^ i / (i.factorial : ℝ)) ≤ Real.exp (a * t) :=
    Real.sum_le_exp_of_nonneg (mul_nonneg ha.le ht0) (m + 2)
  have hterm : (a * t) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
      ∑ i ∈ Finset.range (m + 2), (a * t) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ (a * t) ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (m + 1)))
  calc t ^ m = t ^ m * ((m + 1).factorial : ℝ) / ((m + 1).factorial : ℝ) := by
        have : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [this]
    _ ≤ t ^ m * (t * a ^ (m + 1)) / ((m + 1).factorial : ℝ) := by gcongr
    _ = (a * t) ^ (m + 1) / ((m + 1).factorial : ℝ) := by ring
    _ ≤ Real.exp (a * t) := hterm.trans hsum

private lemma sum_Icc_inv_le_log_add_one_of_le {N : ℕ} {x : ℝ} (hx : 1 ≤ x)
    (hNx : (N : ℝ) ≤ x) :
    ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ ≤ Real.log x + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp; linarith [Real.log_nonneg hx]
  · have hlog : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log (Nat.cast_pos.mpr hpos) hNx
    linarith [Nat.sum_Icc_inv_le_log_add_one hpos]

private lemma tau_div_totient_prime_pow_le {p ℓ : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ) :
    ((p ^ ℓ).divisors.card : ℝ) / ((p ^ ℓ).totient : ℝ) ≤
      2 * ((ℓ : ℝ) + 1) / ((p ^ ℓ : ℕ) : ℝ) := by
  have htau : (p ^ ℓ).divisors.card = ℓ + 1 := by
    rw [Nat.divisors_prime_pow hp ℓ, Finset.card_map, Finset.card_range]
  have hphi : (p ^ ℓ).totient = p ^ (ℓ - 1) * (p - 1) := Nat.totient_prime_pow hp hℓ
  have hq_pos : (0 : ℝ) < ((p ^ ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos ℓ)
  have hphi_ge : ((p ^ ℓ : ℕ) : ℝ) / 2 ≤ ((p ^ ℓ).totient : ℝ) := by
    rw [hphi]
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hq_eq : p ^ ℓ = p ^ (ℓ - 1) * p := by
      conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ]
    have hsub : (p : ℝ) / 2 ≤ ((p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hp.pos, Nat.cast_one]; linarith
    rw [hq_eq, Nat.cast_mul, Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
  have hphi_pos : (0 : ℝ) < ((p ^ ℓ).totient : ℝ) := by linarith
  rw [htau, Nat.cast_add, Nat.cast_one, div_le_div_iff₀ hphi_pos hq_pos]
  nlinarith [show 0 ≤ (ℓ : ℝ) + 1 by positivity]

/-! ### 2. Erratum #2 witness and exponent bounds -/

/-- Erratum witness for the second exponential bound in Section 4 (`arXiv:2607.18981`):
for every base $g \ge 3$, the exponent $1/2 - \log(g - 1) / \log g$ is strictly negative, so
$x / y^{1/2 - \log(g - 1) / \log g}$ is larger than $x$ rather than $O(x \exp(-c \sqrt{\log x}))$.
In the proof of `thm_ellipsephic_composite`, this step is repaired by keeping the full
saving $\delta_g = 1 - \log(g - 1) / \log g > 0$ from $g^k$ in the denominator. -/
theorem erratum_thm_general_exponent_neg {g : ℕ} (hg : 3 ≤ g) :
    (1 / 2 : ℝ) - Real.log ((g - 1 : ℕ) : ℝ) / Real.log (g : ℝ) < 0 := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  have hlog_pos : 0 < Real.log (g : ℝ) := Real.log_pos hg_gt1
  rw [sub_lt_zero, lt_div_iff₀ hlog_pos]
  have hnat : g < (g - 1) ^ 2 := by
    have hge3 : 3 ≤ g := hg
    zify [show 1 ≤ g by omega]
    nlinarith
  have hreal : (g : ℝ) < (((g - 1 : ℕ) : ℝ) ^ 2) := by exact_mod_cast hnat
  have hlog_lt : Real.log (g : ℝ) < Real.log (((g - 1 : ℕ) : ℝ) ^ 2) :=
    Real.log_lt_log hg_pos hreal
  rw [Real.log_pow] at hlog_lt
  push_cast at hlog_lt
  linarith

/-- Helper: key exponent bound for Subcase `m ≤ x ^ α_g` in Theorem 1.5. -/
private lemma exp_small_m_exponent_le {g : ℕ} (hg : 3 ≤ g) :
    (1 + 1 / ((g : ℝ) * Real.log (g : ℝ))) *
      (Real.log ((g - 1 : ℕ) : ℝ) / Real.log (g : ℝ)) ≤
      1 - 1 / ((g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg1_pos : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  have hlog_pos : 0 < Real.log (g : ℝ) := Real.log_pos hg_gt1
  have hsub : ((g - 1 : ℕ) : ℝ) / (g : ℝ) = 1 - 1 / (g : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
    field_simp [hg_pos.ne']
  have hlog_sub : Real.log (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ≤ -(1 / (g : ℝ)) := by
    rw [hsub]
    have hpos : 0 < 1 - 1 / (g : ℝ) := by rw [← hsub]; positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hratio_le : Real.log ((g - 1 : ℕ) : ℝ) / Real.log (g : ℝ) ≤
      1 - 1 / ((g : ℝ) * Real.log (g : ℝ)) := by
    rw [div_le_iff₀ hlog_pos]
    have hdiv : Real.log (((g - 1 : ℕ) : ℝ) / (g : ℝ)) =
        Real.log ((g - 1 : ℕ) : ℝ) - Real.log (g : ℝ) :=
      Real.log_div hg1_pos.ne' hg_pos.ne'
    have hmul : (1 - 1 / ((g : ℝ) * Real.log (g : ℝ))) * Real.log (g : ℝ) =
        Real.log (g : ℝ) - 1 / (g : ℝ) := by
      field_simp [hg_pos.ne', hlog_pos.ne']
    linarith
  set u : ℝ := 1 / ((g : ℝ) * Real.log (g : ℝ))
  have hu_pos : 0 < u := by positivity
  calc (1 + u) * (Real.log ((g - 1 : ℕ) : ℝ) / Real.log (g : ℝ))
      ≤ (1 + u) * (1 - u) := mul_le_mul_of_nonneg_left hratio_le (by linarith)
    _ = 1 - u ^ 2 := by ring
    _ = 1 - 1 / ((g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2) := by
        dsimp only [u]; ring

/-- Helper: if a product of `k` nonnegative factors exceeds `Y`, some factor exceeds
`Y ^ (1 / k)`. -/
private lemma exists_factor_gt_rpow_of_prod_gt {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {Y : ℝ} (hY : 0 < Y) (hs : s.Nonempty)
    (hprod : Y < ∏ i ∈ s, f i) :
    ∃ i ∈ s, Y ^ (1 / (s.card : ℝ)) < f i := by
  by_contra h
  push Not at h
  have hle : ∏ i ∈ s, f i ≤ ∏ _i ∈ s, Y ^ (1 / (s.card : ℝ)) :=
    Finset.prod_le_prod₀ (fun i hi ↦ hf i hi) (fun i hi ↦ h i hi)
  have hconst : ∏ _i ∈ s, Y ^ (1 / (s.card : ℝ)) = Y := by
    rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hY.le]
    have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
    rw [one_div_mul_cancel hcard, Real.rpow_one]
  linarith

/-- Helper: `((g - 1) / g) ^ k ≤ g * y ^ (-δ_g)` when `y < g ^ (k + 1)`. -/
private lemma ratio_pow_le_base_mul_rpow_neg_delta {g k : ℕ} {y : ℝ} (hg : 3 ≤ g)
    (hy_pos : 0 < y) (hy_lt_gk1 : y < ((g ^ (k + 1) : ℕ) : ℝ)) :
    (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ k ≤
      (g : ℝ) * y ^ (-(1 - Real.log ((g - 1 : ℕ) : ℝ) / Real.log (g : ℝ))) := by
  set δ_g : ℝ := 1 - Real.log ((g - 1 : ℕ) : ℝ) / Real.log (g : ℝ)
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg1_pos : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos hg_gt1
  have hlogg1_lt : Real.log ((g - 1 : ℕ) : ℝ) < Real.log (g : ℝ) :=
    Real.log_lt_log hg1_pos (by exact_mod_cast Nat.sub_lt (by omega) zero_lt_one)
  have hδ_pos : 0 < δ_g := by
    dsimp only [δ_g]
    rw [sub_pos, div_lt_one hlogg_pos]
    exact hlogg1_lt
  have hδ_le1 : δ_g ≤ 1 := by
    dsimp only [δ_g]
    have hg1_ge1 : (1 : ℝ) ≤ ((g - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ g - 1)
    have : 0 ≤ Real.log ((g - 1 : ℕ) : ℝ) / Real.log (g : ℝ) :=
      div_nonneg (Real.log_nonneg hg1_ge1) hlogg_pos.le
    linarith
  have hratio_pos : 0 < ((g - 1 : ℕ) : ℝ) / (g : ℝ) := div_pos hg1_pos hg_pos
  have hgk_ge : y / (g : ℝ) ≤ ((g ^ k : ℕ) : ℝ) := by
    have : g ^ (k + 1) = g ^ k * g := pow_succ g k
    rw [this, Nat.cast_mul] at hy_lt_gk1
    exact (div_le_iff₀ hg_pos).mpr hy_lt_gk1.le
  have hr_eq : ((g - 1 : ℕ) : ℝ) / (g : ℝ) = (g : ℝ) ^ (-δ_g) := by
    rw [Real.rpow_def_of_pos hg_pos]
    have hexp : Real.log (g : ℝ) * (-δ_g) = Real.log (((g - 1 : ℕ) : ℝ) / (g : ℝ)) := by
      dsimp only [δ_g]
      rw [Real.log_div hg1_pos.ne' hg_pos.ne']
      field_simp [hlogg_pos.ne']; ring
    rw [hexp, Real.exp_log hratio_pos]
  rw [hr_eq, ← Real.rpow_natCast ((g : ℝ) ^ (-δ_g)) k, ← Real.rpow_mul hg_pos.le,
    show -δ_g * (k : ℝ) = (k : ℝ) * (-δ_g) by ring, Real.rpow_mul hg_pos.le,
    Real.rpow_natCast, ← Nat.cast_pow, Real.rpow_neg (by positivity)]
  have hy_div_le : (y / (g : ℝ)) ^ δ_g ≤ ((g ^ k : ℕ) : ℝ) ^ δ_g :=
    Real.rpow_le_rpow (by positivity) hgk_ge hδ_pos.le
  have hinv_le : (((g ^ k : ℕ) : ℝ) ^ δ_g)⁻¹ ≤ (y / (g : ℝ)) ^ (-δ_g) := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hy_div_le
  have hy_g_eq : (y / (g : ℝ)) ^ (-δ_g) = (g : ℝ) ^ δ_g * y ^ (-δ_g) := by
    rw [Real.div_rpow hy_pos.le hg_pos.le, Real.rpow_neg hy_pos.le, Real.rpow_neg hg_pos.le]
    field_simp [(Real.rpow_pos_of_pos hg_pos δ_g).ne']
  have hgδ_le_g : (g : ℝ) ^ δ_g ≤ (g : ℝ) := by
    calc (g : ℝ) ^ δ_g ≤ (g : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hg_gt1.le hδ_le1
      _ = (g : ℝ) := Real.rpow_one _
  calc (((g ^ k : ℕ) : ℝ) ^ δ_g)⁻¹ ≤ (g : ℝ) ^ δ_g * y ^ (-δ_g) := hinv_le.trans_eq hy_g_eq
    _ ≤ (g : ℝ) * y ^ (-δ_g) := mul_le_mul_of_nonneg_right hgδ_le_g (Real.rpow_nonneg hy_pos.le _)

/-- Helper: exponential absorption for the small-`m` bound `x ^ (1 - α) ≤ x * exp(-c √(log x))`. -/
private lemma rpow_one_sub_le_mul_exp {x α c : ℝ} (hx_pos : 0 < x) (hlog_nonneg : 0 ≤ Real.log x)
    (hα_pos : 0 < α) (hc_le1 : c ≤ 1) (ht_ge : 1 / α ≤ Real.sqrt (Real.log x)) :
    x ^ (1 - α) ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  set t : ℝ := Real.sqrt (Real.log x)
  have ht2 : t ^ 2 = Real.log x := Real.sq_sqrt hlog_nonneg
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have h1α : 1 ≤ α * t := by
    have := (div_le_iff₀ hα_pos).mp ht_ge
    linarith
  have hc_le : c * t ≤ α * t ^ 2 := by nlinarith
  have hx_pow : x ^ (1 - α) = x * Real.exp (-(α * t ^ 2)) := by
    calc x ^ (1 - α) = x ^ (1 : ℝ) * x ^ (-α) := by
            rw [← Real.rpow_add hx_pos]; ring_nf
      _ = x * Real.exp (-α * Real.log x) := by
          rw [Real.rpow_one, Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) (-α)]
      _ = x * Real.exp (-(α * t ^ 2)) := by rw [ht2]; ring_nf
  rw [hx_pow]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx_pos.le

/-- Helper: exponential absorption `(log x + 1) * y ^ (-δ) ≤ 2 * exp(-c √(log x))`. -/
private lemma log_add_one_mul_rpow_neg_le_exp {x c δ : ℝ} (hlog_nonneg : 0 ≤ Real.log x)
    (hδ_pos : 0 < δ) (hc_le : c ≤ δ / 2) (ht_ge1 : 1 ≤ Real.sqrt (Real.log x))
    (ht_ge : ((3 : ℕ).factorial : ℝ) / (δ / 2) ^ 3 ≤ Real.sqrt (Real.log x)) :
    (Real.log x + 1) * (Real.exp (Real.sqrt (Real.log x))) ^ (-δ) ≤
      2 * Real.exp (-c * Real.sqrt (Real.log x)) := by
  set t : ℝ := Real.sqrt (Real.log x)
  have ht2 : t ^ 2 = Real.log x := Real.sq_sqrt hlog_nonneg
  have hlogx_le : Real.log x + 1 ≤ 2 * t ^ 2 := by nlinarith
  have ht2_exp : t ^ 2 ≤ Real.exp ((δ / 2) * t) :=
    pow_le_exp_mul_of_ge (by positivity) 2 ht_ge
  have hy_exp : (Real.exp t) ^ (-δ) = Real.exp (-(δ * t)) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [hy_exp]
  calc (Real.log x + 1) * Real.exp (-(δ * t))
      ≤ (2 * t ^ 2) * Real.exp (-(δ * t)) :=
        mul_le_mul_of_nonneg_right hlogx_le (Real.exp_nonneg _)
    _ ≤ (2 * Real.exp ((δ / 2) * t)) * Real.exp (-(δ * t)) := by gcongr
    _ = 2 * Real.exp ((δ / 2) * t + -(δ * t)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ 2 * Real.exp (-c * t) := by gcongr; nlinarith

/-- Helper: exponential absorption `(log x + 1) ^ 3 / y ^ β ≤ 8 * exp(-c √(log x))`. -/
private lemma log_add_one_cube_div_rpow_le_exp {x c β : ℝ} (hlog_nonneg : 0 ≤ Real.log x)
    (hβ_pos : 0 < β) (hc_le : c ≤ β / 2) (ht_ge1 : 1 ≤ Real.sqrt (Real.log x))
    (ht_ge : ((7 : ℕ).factorial : ℝ) / (β / 2) ^ 7 ≤ Real.sqrt (Real.log x)) :
    (Real.log x + 1) ^ 3 / (Real.exp (Real.sqrt (Real.log x))) ^ β ≤
      8 * Real.exp (-c * Real.sqrt (Real.log x)) := by
  set t : ℝ := Real.sqrt (Real.log x)
  have ht2 : t ^ 2 = Real.log x := Real.sq_sqrt hlog_nonneg
  have hlogx_le : Real.log x + 1 ≤ 2 * t ^ 2 := by nlinarith
  have ht6_exp : t ^ 6 ≤ Real.exp ((β / 2) * t) :=
    pow_le_exp_mul_of_ge (by positivity) 6 ht_ge
  have hlog3_le : (Real.log x + 1) ^ 3 ≤ 8 * t ^ 6 := by
    calc (Real.log x + 1) ^ 3 ≤ (2 * t ^ 2) ^ 3 :=
          pow_le_pow_left₀ (by linarith) hlogx_le 3
      _ = 8 * t ^ 6 := by ring
  have hyβ_eq : ((Real.exp t) ^ β)⁻¹ = Real.exp (-(β * t)) := by
    rw [← Real.exp_mul, ← Real.exp_neg]; congr 1; ring
  rw [div_eq_mul_inv, hyβ_eq]
  calc (Real.log x + 1) ^ 3 * Real.exp (-(β * t))
      ≤ (8 * t ^ 6) * Real.exp (-(β * t)) :=
        mul_le_mul_of_nonneg_right hlog3_le (Real.exp_nonneg _)
    _ ≤ (8 * Real.exp ((β / 2) * t)) * Real.exp (-(β * t)) := by gcongr
    _ = 8 * Real.exp ((β / 2) * t + -(β * t)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ 8 * Real.exp (-c * t) := by gcongr; nlinarith

/-! ### 3. Counting estimates for the three main regimes -/

/-- Helper: counting integers `P ∈ (y, x/m]` in a single residue class mod `g'`. -/
private lemma card_Icc_modEq_le {x y : ℝ} {m g' r : ℕ} (hm : 1 ≤ m) (hg' : 1 ≤ g')
    (hy_ge : (g' : ℝ) ≤ x / (m : ℝ)) :
    (((Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter
        (fun P : ℕ ↦ y < (P : ℝ) ∧ P ≡ r [MOD g'])).card : ℝ) ≤
      2 * (x / (m : ℝ)) / (g' : ℝ) := by
  set M : ℕ := ⌊x / (m : ℝ)⌋₊
  set F := (Finset.Icc 1 M).filter (fun P : ℕ ↦ y < (P : ℝ) ∧ P ≡ r [MOD g'])
  have hF_sub : F ⊆ (Finset.range (M / g' + 1)).image (fun t ↦ g' * t + r % g') := by
    intro P hP
    have hPf := Finset.mem_filter.mp hP
    have hPIcc := Finset.mem_Icc.mp hPf.1
    refine Finset.mem_image.mpr ⟨P / g', Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right hPIcc.2)
    · have hmod : P % g' = r % g' := hPf.2.2
      rw [← hmod]
      exact Nat.div_add_mod P g'
  have hcard_le : F.card ≤ M / g' + 1 :=
    (Finset.card_le_card hF_sub).trans
      (Finset.card_image_le.trans (by rw [Finset.card_range]))
  have hg'_pos : (0 : ℝ) < (g' : ℝ) := Nat.cast_pos.mpr hg'
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hM_le : (M : ℝ) ≤ x / (m : ℝ) := Nat.floor_le (by linarith)
  have hdiv_le : ((M / g' : ℕ) : ℝ) ≤ x / (m : ℝ) / (g' : ℝ) := by
    rw [le_div_iff₀ hg'_pos]
    calc ((M / g' : ℕ) : ℝ) * (g' : ℝ) = ((M / g' * g' : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (M : ℝ) := by exact_mod_cast Nat.div_mul_le_self M g'
      _ ≤ x / (m : ℝ) := hM_le
  have h1_le : (1 : ℝ) ≤ x / (m : ℝ) / (g' : ℝ) := by
    rw [le_div_iff₀ hg'_pos]
    linarith
  calc (F.card : ℝ) ≤ ((M / g' : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    _ ≤ x / (m : ℝ) / (g' : ℝ) + x / (m : ℝ) / (g' : ℝ) := add_le_add hdiv_le h1_le
    _ = 2 * (x / (m : ℝ)) / (g' : ℝ) := by ring

/-- Helper: counting composite `n ≤ x` with `s(n)` missing digit `a₀` in the large-`m`,
small-gcd regime (`gcd(s(m), g^k) ≤ y₁`). -/
private lemma card_ellipsephic_small_gcd_le {g a₀ k : ℕ} (hg : 3 ≤ g)
    (ha₀g : a₀ < g) {x y y₁ : ℝ} (hx_ge2 : 2 ≤ x) (hy_ge2 : 2 ≤ y) (hy₁_ge1 : 1 ≤ y₁)
    (hgk_le : ((g ^ k : ℕ) : ℝ) ≤ y)
    (hgk_le_sqrt_s : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime →
      y < (n.maxPrimeFac : ℝ) → x ^ (1 / (2 * (g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2)) <
        ((n / n.maxPrimeFac : ℕ) : ℝ) → (n : ℝ) ≤ x →
      g ^ k ≤ Nat.sumProperDivisors n) :
    let α_g : ℝ := 1 / (2 * (g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2)
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
        2 ≤ n ∧ ¬ n.Prime ∧ a₀ ∉ Nat.digits g (Nat.sumProperDivisors n) ∧
        y < (n.maxPrimeFac : ℝ) ∧ ¬ n.maxPrimeFac ^ 2 ∣ n ∧
        x ^ α_g < ((n / n.maxPrimeFac : ℕ) : ℝ) ∧
        (Nat.gcd (Nat.sumProperDivisors (n / n.maxPrimeFac)) (g ^ k) : ℝ) ≤ y₁)).card : ℝ) ≤
      2 * x * y₁ * (Real.log x + 1) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ k := by
  intro α_g
  have hx_pos : 0 < x := by linarith
  set D : Finset ℕ := (Finset.range g).erase a₀
  have hD_sub : D ⊆ Finset.range g := Finset.erase_subset _ _
  have hD_card : D.card = g - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr ha₀g), Finset.card_range]
  set B := suffixDigitsFinset g D k
  have hB_card : B.card = (g - 1) ^ k := by
    rw [card_suffixDigitsFinset (by omega) hD_sub k, hD_card]
  set S_sg := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
    2 ≤ n ∧ ¬ n.Prime ∧ a₀ ∉ Nat.digits g (Nat.sumProperDivisors n) ∧
    y < (n.maxPrimeFac : ℝ) ∧ ¬ n.maxPrimeFac ^ 2 ∣ n ∧
    x ^ α_g < ((n / n.maxPrimeFac : ℕ) : ℝ) ∧
    (Nat.gcd (Nat.sumProperDivisors (n / n.maxPrimeFac)) (g ^ k) : ℝ) ≤ y₁)
  set M_set := (Finset.Icc 1 ⌊x / y⌋₊).filter (fun m : ℕ ↦
    x ^ α_g < (m : ℝ) ∧ (Nat.gcd (Nat.sumProperDivisors m) (g ^ k) : ℝ) ≤ y₁)
  let F : ℕ → ℕ → Finset ℕ := fun b m ↦
    (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter (fun P : ℕ ↦
      y < (P : ℝ) ∧ P * Nat.sumProperDivisors m + ArithmeticFunction.sigma 1 m ≡ b [MOD g ^ k])
  have hsub :
      S_sg ⊆ B.biUnion (fun b ↦ M_set.biUnion (fun m ↦ (F b m).image (fun P ↦ m * P))) := by
    intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hnIcc := Finset.mem_Icc.mp hnf.1
    rcases hnf.2 with ⟨hn2, hnp, hdig, hPy, hnsq, hm_gt, hgcd_le⟩
    set P := n.maxPrimeFac
    set m := n / P
    have hmP : m * P = n := Nat.div_mul_cancel Nat.maxPrimeFac_dvd
    have hP_gt1 : 1 < P := by
      have : (1 : ℝ) < (P : ℝ) := by linarith
      exact_mod_cast this
    have hP_prime : P.Prime :=
      Nat.prime_maxPrimeFac_of_one_lt (Nat.one_lt_maxPrimeFac_iff.mp hP_gt1)
    have hndvd : ¬ P ∣ m := by
      intro hd
      apply hnsq
      rw [sq]
      refine dvd_trans (mul_dvd_mul_right hd P) ?_
      rw [hmP]
    have hs_eq : Nat.sumProperDivisors n =
        P * Nat.sumProperDivisors m + ArithmeticFunction.sigma 1 m := by
      calc Nat.sumProperDivisors n
          = Nat.sumProperDivisors (m * P) := congrArg Nat.sumProperDivisors hmP.symm
        _ = P * Nat.sumProperDivisors m + ArithmeticFunction.sigma 1 m :=
            Nat.sumProperDivisors_mul_prime_of_not_dvd hP_prime hndvd
    have hn_le_x : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnIcc.2).trans (Nat.floor_le hx_pos.le)
    have hgk_le_sn : g ^ k ≤ Nat.sumProperDivisors n :=
      hgk_le_sqrt_s n hn2 hnp hPy hm_gt hn_le_x
    set b : ℕ := Nat.sumProperDivisors n % g ^ k
    have hb_mem : b ∈ B := by
      apply mod_pow_mem_suffixDigitsFinset_of_digits_subset (by omega) hgk_le_sn
      intro d hd
      have hd_mem := List.mem_of_mem_take hd
      have hd_lt := Nat.digits_lt_base (by omega : 1 < g) hd_mem
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hdig (heq ▸ hd_mem), Finset.mem_range.mpr hd_lt⟩
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hp
      · exfalso; have : n = 0 := by rw [← hmP, hm0, zero_mul]
        omega
      · exact hp
    have hm_le : m ≤ ⌊x / y⌋₊ := by
      apply Nat.le_floor
      rw [le_div_iff₀ (by linarith)]
      have hcast : (m : ℝ) * (P : ℝ) = (n : ℝ) := by exact_mod_cast hmP
      nlinarith
    have hm_mem : m ∈ M_set :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_gt, hgcd_le⟩
    have hP_le : P ≤ ⌊x / (m : ℝ)⌋₊ := by
      apply Nat.le_floor
      rw [le_div_iff₀ (Nat.cast_pos.mpr hm_pos)]
      have hcast : (P : ℝ) * (m : ℝ) = (n : ℝ) := by exact_mod_cast (mul_comm m P ▸ hmP)
      linarith
    have hcong : P * Nat.sumProperDivisors m + ArithmeticFunction.sigma 1 m ≡ b [MOD g ^ k] := by
      rw [← hs_eq]
      exact (Nat.mod_modEq (Nat.sumProperDivisors n) (g ^ k)).symm
    have hP_mem : P ∈ F b m :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hP_prime.pos, hP_le⟩, hPy, hcong⟩
    refine Finset.mem_biUnion.mpr ⟨b, hb_mem, Finset.mem_biUnion.mpr ⟨m, hm_mem, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨P, hP_mem, hmP⟩
  have hsum_card : (S_sg.card : ℝ) ≤ ∑ b ∈ B, ∑ m ∈ M_set, ((F b m).card : ℝ) := by
    have h1 : S_sg.card ≤
        ∑ b ∈ B, (M_set.biUnion (fun m ↦ (F b m).image (fun P ↦ m * P))).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∀ b ∈ B,
        (M_set.biUnion (fun m ↦ (F b m).image (fun P ↦ m * P))).card ≤
          ∑ m ∈ M_set, (F b m).card := by
      intro b _
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun m _ ↦ Finset.card_image_le)
    exact_mod_cast h1.trans (Finset.sum_le_sum h2)
  have hinner : ∀ b ∈ B, ∀ m ∈ M_set, ((F b m).card : ℝ) ≤
      2 * (x / (m : ℝ)) * (Nat.gcd (Nat.sumProperDivisors m) (g ^ k) : ℝ) /
        ((g ^ k : ℕ) : ℝ) := by
    intro b _ m hm
    have hm_f := Finset.mem_filter.mp hm
    have hm_Icc := Finset.mem_Icc.mp hm_f.1
    have hm_pos : 1 ≤ m := hm_Icc.1
    have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hgk_pos : 1 ≤ g ^ k := Nat.one_le_pow k g (by omega)
    set d : ℕ := Nat.gcd (Nat.sumProperDivisors m) (g ^ k)
    have hd_dvd : d ∣ g ^ k := Nat.gcd_dvd_right _ _
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hgk_pos
    set g' : ℕ := g ^ k / d
    have hg'_dvd : g' ∣ g ^ k := Nat.div_dvd_of_dvd hd_dvd
    have hg'_pos : 1 ≤ g' := Nat.pos_of_dvd_of_pos hg'_dvd hgk_pos
    have hd_mul_g' : d * g' = g ^ k := Nat.mul_div_cancel' hd_dvd
    have hy_le_xm : y ≤ x / (m : ℝ) := by
      rw [le_div_iff₀ hm_rpos]
      have hm_le : (m : ℝ) ≤ x / y :=
        (Nat.cast_le.mpr hm_Icc.2).trans (Nat.floor_le (div_nonneg hx_pos.le (by linarith)))
      have := (le_div_iff₀ (by linarith : 0 < y)).mp hm_le
      linarith
    have hg'_le_xm : (g' : ℝ) ≤ x / (m : ℝ) := by
      have hg'_le : (g' : ℝ) ≤ ((g ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.div_le_self (g ^ k) d
      linarith
    by_cases hFne : (F b m).Nonempty
    · obtain ⟨P₀, hP₀⟩ := hFne
      have hP₀_cong := (Finset.mem_filter.mp hP₀).2.2
      have hsub_F : F b m ⊆ (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter
          (fun P : ℕ ↦ y < (P : ℝ) ∧ P ≡ P₀ [MOD g']) := by
        intro P hP
        have hPf := Finset.mem_filter.mp hP
        refine Finset.mem_filter.mpr ⟨hPf.1, hPf.2.1, ?_⟩
        have hcong : P * Nat.sumProperDivisors m + ArithmeticFunction.sigma 1 m ≡
            P₀ * Nat.sumProperDivisors m + ArithmeticFunction.sigma 1 m [MOD g ^ k] :=
          hPf.2.2.trans hP₀_cong.symm
        have hmul_cong :
            P * Nat.sumProperDivisors m ≡ P₀ * Nat.sumProperDivisors m [MOD d * g'] := by
          rw [hd_mul_g']
          exact Nat.ModEq.add_right_cancel' _ hcong
        have hcancel_d : P * (Nat.sumProperDivisors m / d) ≡
            P₀ * (Nat.sumProperDivisors m / d) [MOD g'] := by
          have hd_dvd_s : d ∣ Nat.sumProperDivisors m := Nat.gcd_dvd_left _ _
          have hmul1 : d * (P * (Nat.sumProperDivisors m / d)) = P * Nat.sumProperDivisors m := by
            rw [← mul_assoc, mul_comm d P, mul_assoc, Nat.mul_div_cancel' hd_dvd_s]
          have hmul2 :
              d * (P₀ * (Nat.sumProperDivisors m / d)) = P₀ * Nat.sumProperDivisors m := by
            rw [← mul_assoc, mul_comm d P₀, mul_assoc, Nat.mul_div_cancel' hd_dvd_s]
          rw [← hmul1, ← hmul2] at hmul_cong
          exact Nat.ModEq.mul_left_cancel' (by omega : d ≠ 0) hmul_cong
        have hcop : Nat.Coprime (Nat.sumProperDivisors m / d) g' := by
          dsimp only [d, g']
          exact Nat.coprime_div_gcd_div_gcd hd_pos
        exact hcancel_d.cancel_right_of_coprime hcop.symm
      have hbd := (Nat.cast_le.mpr (Finset.card_le_card hsub_F)).trans
        (card_Icc_modEq_le hm_pos hg'_pos hg'_le_xm)
      have heq_rhs : 2 * (x / (m : ℝ)) / (g' : ℝ) =
          2 * (x / (m : ℝ)) * (d : ℝ) / ((g ^ k : ℕ) : ℝ) := by
        have hcast : (d : ℝ) * (g' : ℝ) = ((g ^ k : ℕ) : ℝ) := by exact_mod_cast hd_mul_g'
        have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
        have hg'_rpos : (0 : ℝ) < (g' : ℝ) := Nat.cast_pos.mpr hg'_pos
        rw [← hcast]
        field_simp [hd_rpos.ne', hg'_rpos.ne']
      exact hbd.trans_eq heq_rhs
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hgk_rpos : (0 : ℝ) < ((g ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) k)
  have hy₁_le_sum : ∑ m ∈ M_set, (2 * (x / (m : ℝ)) *
        (Nat.gcd (Nat.sumProperDivisors m) (g ^ k) : ℝ) / ((g ^ k : ℕ) : ℝ)) ≤
      2 * x * y₁ * (Real.log x + 1) / ((g ^ k : ℕ) : ℝ) := by
    have hterm_le : ∀ m ∈ M_set,
        2 * (x / (m : ℝ)) * (Nat.gcd (Nat.sumProperDivisors m) (g ^ k) : ℝ) /
          ((g ^ k : ℕ) : ℝ) ≤ (2 * x * y₁ / ((g ^ k : ℕ) : ℝ)) * (m : ℝ)⁻¹ := by
      intro m hm
      have hgcd_le : (Nat.gcd (Nat.sumProperDivisors m) (g ^ k) : ℝ) ≤ y₁ :=
        (Finset.mem_filter.mp hm).2.2
      calc 2 * (x / (m : ℝ)) * (Nat.gcd (Nat.sumProperDivisors m) (g ^ k) : ℝ) /
              ((g ^ k : ℕ) : ℝ)
          = (2 * x * (Nat.gcd (Nat.sumProperDivisors m) (g ^ k) : ℝ) /
              ((g ^ k : ℕ) : ℝ)) * (m : ℝ)⁻¹ := by ring
        _ ≤ (2 * x * y₁ / ((g ^ k : ℕ) : ℝ)) * (m : ℝ)⁻¹ := by
            have h1 : 2 * x * (Nat.gcd (Nat.sumProperDivisors m) (g ^ k) : ℝ) ≤ 2 * x * y₁ :=
              mul_le_mul_of_nonneg_left hgcd_le (by linarith)
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right h1 hgk_rpos.le) (inv_nonneg.mpr (Nat.cast_nonneg m))
    have hfl_le : (⌊x / y⌋₊ : ℝ) ≤ x := by
      calc (⌊x / y⌋₊ : ℝ) ≤ x / y := Nat.floor_le (div_nonneg hx_pos.le (by linarith))
        _ ≤ x / 1 := div_le_div_of_nonneg_left hx_pos.le zero_lt_one (by linarith)
        _ = x := div_one x
    have hharm : ∑ m ∈ Finset.Icc 1 ⌊x / y⌋₊, (m : ℝ)⁻¹ ≤ Real.log x + 1 :=
      sum_Icc_inv_le_log_add_one_of_le (by linarith) hfl_le
    calc ∑ m ∈ M_set, 2 * (x / (m : ℝ)) *
            (Nat.gcd (Nat.sumProperDivisors m) (g ^ k) : ℝ) / ((g ^ k : ℕ) : ℝ)
        ≤ ∑ m ∈ M_set, (2 * x * y₁ / ((g ^ k : ℕ) : ℝ)) * (m : ℝ)⁻¹ :=
            Finset.sum_le_sum hterm_le
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊x / y⌋₊, (2 * x * y₁ / ((g ^ k : ℕ) : ℝ)) * (m : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity
      _ = (2 * x * y₁ / ((g ^ k : ℕ) : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊x / y⌋₊, (m : ℝ)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * x * y₁ / ((g ^ k : ℕ) : ℝ)) * (Real.log x + 1) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = 2 * x * y₁ * (Real.log x + 1) / ((g ^ k : ℕ) : ℝ) := by ring
  calc (S_sg.card : ℝ) ≤ ∑ b ∈ B, ∑ m ∈ M_set, ((F b m).card : ℝ) := hsum_card
    _ ≤ ∑ _b ∈ B, ∑ m ∈ M_set, 2 * (x / (m : ℝ)) *
          (Nat.gcd (Nat.sumProperDivisors m) (g ^ k) : ℝ) / ((g ^ k : ℕ) : ℝ) :=
        Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun m hm ↦ hinner b hb m hm
    _ ≤ ∑ _b ∈ B, 2 * x * y₁ * (Real.log x + 1) / ((g ^ k : ℕ) : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ hy₁_le_sum
    _ = (B.card : ℝ) * (2 * x * y₁ * (Real.log x + 1) / ((g ^ k : ℕ) : ℝ)) := by
        simp [Finset.sum_const]
    _ = 2 * x * y₁ * (Real.log x + 1) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ k := by
        rw [hB_card, Nat.cast_pow, Nat.cast_pow, div_pow]; ring

/-- Helper: counting composite `n ≤ x` with `s(n)` missing digit `a₀` in the small-`m` regime
(`m = n / P⁺(n) ≤ x ^ α_g`). -/
private lemma card_ellipsephic_small_m_le {g a₀ : ℕ} (hg : 3 ≤ g) (ha₀ : 1 ≤ a₀)
    (ha₀g : a₀ < g) :
    ∃ C > 0, ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      let α_g : ℝ := 1 / (2 * (g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2)
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
          2 ≤ n ∧ ¬ n.Prime ∧ a₀ ∉ Nat.digits g (Nat.sumProperDivisors n) ∧
          ¬ n.maxPrimeFac ^ 2 ∣ n ∧ ((n / n.maxPrimeFac : ℕ) : ℝ) ≤ x ^ α_g)).card : ℝ) ≤
        C * x ^ (1 - α_g) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos hg_gt1
  set ε : ℝ := 1 / (2 * (g : ℝ) * Real.log (g : ℝ))
  have hε_pos : 0 < ε := by positivity
  set C_div : ℝ := Nat.divisorRpowBoundConst ε
  have hCdiv_pos : 0 < C_div := Nat.divisorRpowBoundConst_pos hε_pos
  set X₀ : ℝ := max 10 (C_div ^ (2 * (g : ℝ) * Real.log (g : ℝ)))
  refine ⟨(g : ℝ) ^ 2, by positivity, X₀, fun x hx ↦ ?_⟩
  intro α_g
  have hx_10 : 10 ≤ x := le_trans (le_max_left _ _) hx
  have hx_C : C_div ^ (2 * (g : ℝ) * Real.log (g : ℝ)) ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := by linarith
  have hC_le_xε : C_div ≤ x ^ ε := by
    have h1 : (C_div ^ (2 * (g : ℝ) * Real.log (g : ℝ))) ^ ε = C_div := by
      rw [← Real.rpow_mul hCdiv_pos.le]
      have hinv : 2 * (g : ℝ) * Real.log (g : ℝ) * ε = 1 := by
        dsimp only [ε]; field_simp [hg_pos.ne', hlogg_pos.ne']
      rw [hinv, Real.rpow_one]
    calc C_div = (C_div ^ (2 * (g : ℝ) * Real.log (g : ℝ))) ^ ε := h1.symm
      _ ≤ x ^ ε := Real.rpow_le_rpow (by positivity) hx_C hε_pos.le
  set N₀ : ℕ := ⌈(1 + 2 * ε) * Real.log x / Real.log (g : ℝ)⌉₊
  set N : ℕ := N₀ + 1
  set D : Finset ℕ := (Finset.range g).erase a₀
  have hD_sub : D ⊆ Finset.range g := Finset.erase_subset _ _
  have h0D : 0 ∈ D := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have hD_card : D.card = g - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr ha₀g), Finset.card_range]
  set E₁ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
    2 ≤ n ∧ ¬ n.Prime ∧ a₀ ∉ Nat.digits g (Nat.sumProperDivisors n) ∧
    ¬ n.maxPrimeFac ^ 2 ∣ n ∧ ((n / n.maxPrimeFac : ℕ) : ℝ) ≤ x ^ α_g)
  set M_set := Finset.Icc 2 ⌊x ^ α_g⌋₊
  have hE₁_sub : E₁ ⊆ M_set.biUnion (fun m ↦
      (missingDigitsUpTo g D (g ^ N - 1)).image
        (fun a ↦ m * ((a - ArithmeticFunction.sigma 1 m) / Nat.sumProperDivisors m))) := by
    intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hnIcc := Finset.mem_Icc.mp hnf.1
    rcases hnf.2 with ⟨hn2, hnp, hdig, hnsq, hm_le⟩
    set P := n.maxPrimeFac
    set m := n / P
    have hmP : m * P = n := Nat.div_mul_cancel Nat.maxPrimeFac_dvd
    have hP_prime : P.Prime := Nat.prime_maxPrimeFac_of_one_lt (by omega : 1 < n)
    have hm_ge2 : 2 ≤ m := by
      by_contra hm2
      have hlt : m < 2 := Nat.lt_of_not_ge hm2
      have h01 : m = 0 ∨ m = 1 := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · exact Or.inl h0
        · exact Or.inr (le_antisymm (Nat.lt_succ_iff.mp hlt) hpos)
      rcases h01 with hm0 | hm1
      · rw [hm0, zero_mul] at hmP; omega
      · rw [hm1, one_mul] at hmP; exact absurd (hmP ▸ hP_prime) hnp
    have hm_le_fl : m ≤ ⌊x ^ α_g⌋₊ := Nat.le_floor hm_le
    have hndvd : ¬ P ∣ m := by
      intro hd; apply hnsq; rw [sq]
      refine dvd_trans (mul_dvd_mul_right hd P) ?_; rw [hmP]
    have hs_eq : Nat.sumProperDivisors n =
        P * Nat.sumProperDivisors m + ArithmeticFunction.sigma 1 m := by
      calc Nat.sumProperDivisors n
          = Nat.sumProperDivisors (m * P) := congrArg Nat.sumProperDivisors hmP.symm
        _ = P * Nat.sumProperDivisors m + ArithmeticFunction.sigma 1 m :=
            Nat.sumProperDivisors_mul_prime_of_not_dvd hP_prime hndvd
    have hsn_pos : 1 ≤ Nat.sumProperDivisors n := Nat.sumProperDivisors_pos_of_two_le hn2
    have hsm_pos : 0 < Nat.sumProperDivisors m := Nat.sumProperDivisors_pos_of_two_le hm_ge2
    have hsn_lt_gN : Nat.sumProperDivisors n ≤ g ^ N - 1 := by
      have hn_le_x : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnIcc.2).trans (Nat.floor_le hx_pos.le)
      have htau : (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ ε :=
        Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε_pos n
      have hsn_le_sig : Nat.sumProperDivisors n ≤ ArithmeticFunction.sigma 1 n :=
        Nat.sumProperDivisors_le_sigma n
      have hsig_le : ArithmeticFunction.sigma 1 n ≤ n * n.divisors.card := by
        rw [ArithmeticFunction.sigma_apply]
        calc ∑ d ∈ n.divisors, d ^ 1
            = ∑ d ∈ n.divisors, d := by simp
          _ ≤ ∑ _d ∈ n.divisors, n := Finset.sum_le_sum fun d hd ↦
              Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
          _ = n.divisors.card * n := by simp [Finset.sum_const]
          _ = n * n.divisors.card := mul_comm _ _
      have hsn_real : (Nat.sumProperDivisors n : ℝ) ≤ x ^ (1 + 2 * ε) := by
        calc (Nat.sumProperDivisors n : ℝ)
            ≤ (ArithmeticFunction.sigma 1 n : ℝ) := by exact_mod_cast hsn_le_sig
          _ ≤ (n : ℝ) * (n.divisors.card : ℝ) := by exact_mod_cast hsig_le
          _ ≤ (n : ℝ) * (C_div * (n : ℝ) ^ ε) :=
              mul_le_mul_of_nonneg_left htau (Nat.cast_nonneg n)
          _ ≤ x * (x ^ ε * x ^ ε) := by
              have h2 : (n : ℝ) ^ ε ≤ x ^ ε :=
                Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_x hε_pos.le
              have h3 : C_div * (n : ℝ) ^ ε ≤ x ^ ε * x ^ ε :=
                mul_le_mul hC_le_xε h2 (Real.rpow_nonneg (Nat.cast_nonneg n) ε) (by positivity)
              exact mul_le_mul hn_le_x h3 (by positivity) (by positivity)
          _ = x ^ (1 + 2 * ε) := by
              rw [show x * (x ^ ε * x ^ ε) = x ^ (1 : ℝ) * (x ^ ε * x ^ ε) by rw [Real.rpow_one]]
              rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; ring_nf
      have hx_pow_le : x ^ (1 + 2 * ε) ≤ ((g ^ N₀ : ℕ) : ℝ) := by
        have hN_ge : (1 + 2 * ε) * Real.log x / Real.log (g : ℝ) ≤ (N₀ : ℝ) := Nat.le_ceil _
        have hmul_le : (1 + 2 * ε) * Real.log x ≤ (N₀ : ℝ) * Real.log (g : ℝ) :=
          (div_le_iff₀ hlogg_pos).mp hN_ge
        calc x ^ (1 + 2 * ε) = Real.exp ((1 + 2 * ε) * Real.log x) := by
                rw [Real.rpow_def_of_pos hx_pos, mul_comm]
          _ ≤ Real.exp ((N₀ : ℝ) * Real.log (g : ℝ)) := Real.exp_le_exp.mpr hmul_le
          _ = ((g ^ N₀ : ℕ) : ℝ) := by
              rw [mul_comm, ← Real.rpow_def_of_pos hg_pos, Real.rpow_natCast, Nat.cast_pow]
      have hsn_le_gN₀ : Nat.sumProperDivisors n ≤ g ^ N₀ := by
        exact_mod_cast hsn_real.trans hx_pow_le
      have hgN₀_lt : g ^ N₀ < g ^ N := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self N₀)
      omega
    have hsn_mem : Nat.sumProperDivisors n ∈ missingDigitsUpTo g D (g ^ N - 1) := by
      rw [mem_missingDigitsUpTo]
      refine ⟨hsn_pos, hsn_lt_gN, fun d hd ↦ ?_⟩
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hdig (heq ▸ hd),
        Finset.mem_range.mpr (Nat.digits_lt_base (by omega) hd)⟩
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_ge2, hm_le_fl⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨Nat.sumProperDivisors n, hsn_mem, ?_⟩
    rw [hs_eq, Nat.add_sub_cancel, Nat.mul_div_cancel _ hsm_pos, hmP]
  have hsum_card : (E₁.card : ℝ) ≤ (M_set.card : ℝ) * ((g - 1 : ℕ) : ℝ) ^ N := by
    have h1 : E₁.card ≤ ∑ _m ∈ M_set, (missingDigitsUpTo g D (g ^ N - 1)).card := by
      refine (Finset.card_le_card hE₁_sub).trans ?_
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
    have h2 : (missingDigitsUpTo g D (g ^ N - 1)).card ≤ (g - 1) ^ N := by
      simpa [hD_card] using
        card_missingDigitsUpTo_pow_sub_one_le_of_zero_mem (by omega) hD_sub h0D N
    calc (E₁.card : ℝ) ≤ (∑ _m ∈ M_set, (missingDigitsUpTo g D (g ^ N - 1)).card : ℕ) := by
          exact_mod_cast h1
      _ = (M_set.card : ℝ) * ((missingDigitsUpTo g D (g ^ N - 1)).card : ℝ) := by
          simp [Finset.sum_const]
      _ ≤ (M_set.card : ℝ) * ((g - 1 : ℕ) : ℝ) ^ N := by
          apply mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (Nat.cast_nonneg _)
  have hM_card : (M_set.card : ℝ) ≤ x ^ α_g := by
    have h1 : M_set.card ≤ ⌊x ^ α_g⌋₊ := by
      have : M_set ⊆ Finset.Icc 1 ⌊x ^ α_g⌋₊ := Finset.Icc_subset_Icc_left (by norm_num)
      exact (Finset.card_le_card this).trans (by simp)
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.rpow_nonneg hx_pos.le _))
  have hg1_pos : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg1_ge1 : (1 : ℝ) ≤ ((g - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ g - 1)
  have hN_pow : ((g - 1 : ℕ) : ℝ) ^ N ≤ (g : ℝ) ^ 2 * x ^ (1 - 2 * α_g) := by
    have hN_lt : (N : ℝ) < (1 + 2 * ε) * Real.log x / Real.log (g : ℝ) + 2 := by
      have h0 : (N₀ : ℝ) < (1 + 2 * ε) * Real.log x / Real.log (g : ℝ) + 1 := by
        apply Nat.ceil_lt_add_one
        have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
        positivity
      have hN_cast : (N : ℝ) = (N₀ : ℝ) + 1 := by dsimp only [N]; push_cast; ring
      linarith
    have hpow_le : ((g - 1 : ℕ) : ℝ) ^ N ≤
        ((g - 1 : ℕ) : ℝ) ^ ((1 + 2 * ε) * Real.log x / Real.log (g : ℝ) + 2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hg1_ge1 hN_lt.le
    rw [Real.rpow_add hg1_pos] at hpow_le
    have hg1_le_g : ((g - 1 : ℕ) : ℝ) ^ (2 : ℝ) ≤ (g : ℝ) ^ 2 := by
      have h1 : ((g - 1 : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.sub_le g 1
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ hg1_pos.le h1 2
    have hexp_eq : ((g - 1 : ℕ) : ℝ) ^ ((1 + 2 * ε) * Real.log x / Real.log (g : ℝ)) =
        x ^ ((1 + 2 * ε) * (Real.log ((g - 1 : ℕ) : ℝ) / Real.log (g : ℝ))) := by
      rw [Real.rpow_def_of_pos hg1_pos, Real.rpow_def_of_pos hx_pos]
      congr 1; ring
    have hexp_le : (1 + 2 * ε) * (Real.log ((g - 1 : ℕ) : ℝ) / Real.log (g : ℝ)) ≤
        1 - 2 * α_g := by
      have h2ε : 2 * ε = 1 / ((g : ℝ) * Real.log (g : ℝ)) := by
        dsimp only [ε]; field_simp [hg_pos.ne', hlogg_pos.ne']
      have h2α : 2 * α_g = 1 / ((g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2) := by
        dsimp only [α_g]; field_simp [hg_pos.ne', hlogg_pos.ne']
      rw [h2ε, h2α]
      exact exp_small_m_exponent_le hg
    have hx_ge1 : 1 ≤ x := by linarith
    have hxpow_le : x ^ ((1 + 2 * ε) * (Real.log ((g - 1 : ℕ) : ℝ) / Real.log (g : ℝ))) ≤
        x ^ (1 - 2 * α_g) := Real.rpow_le_rpow_of_exponent_le hx_ge1 hexp_le
    calc ((g - 1 : ℕ) : ℝ) ^ N
        ≤ ((g - 1 : ℕ) : ℝ) ^ ((1 + 2 * ε) * Real.log x / Real.log (g : ℝ)) *
            ((g - 1 : ℕ) : ℝ) ^ (2 : ℝ) := hpow_le
      _ ≤ x ^ (1 - 2 * α_g) * (g : ℝ) ^ 2 := mul_le_mul (hexp_eq ▸ hxpow_le) hg1_le_g
          (by positivity) (Real.rpow_nonneg hx_pos.le _)
      _ = (g : ℝ) ^ 2 * x ^ (1 - 2 * α_g) := mul_comm _ _
  calc (E₁.card : ℝ) ≤ (M_set.card : ℝ) * ((g - 1 : ℕ) : ℝ) ^ N := hsum_card
    _ ≤ x ^ α_g * ((g : ℝ) ^ 2 * x ^ (1 - 2 * α_g)) :=
        mul_le_mul hM_card hN_pow (by positivity) (Real.rpow_nonneg hx_pos.le _)
    _ = (g : ℝ) ^ 2 * (x ^ α_g * x ^ (1 - 2 * α_g)) := by ring
    _ = (g : ℝ) ^ 2 * x ^ (1 - α_g) := by
        rw [← Real.rpow_add hx_pos]; congr 2; ring

/-- Helper: `gcd a (∏ p ∈ S, p ^ e p) = ∏ p ∈ S, gcd a (p ^ e p)` for distinct primes `S`. -/
private lemma gcd_prod_prime_pow (a : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) :
    Nat.gcd a (∏ p ∈ S, p ^ e p) = ∏ p ∈ S, Nat.gcd a (p ^ e p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps, Finset.prod_insert hps]
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) := by
      apply Nat.Coprime.prod_right
      intro q hqs
      have hq : q.Prime := hs q hqs
      have hne : p ≠ q := fun heq ↦ hps (heq ▸ hqs)
      exact ((Nat.coprime_primes hp hq).mpr hne).pow (e p) (e q)
    rw [hcop.gcd_mul a, ih hs]

/-- Helper: if `Y < gcd(s, g^k)` with `g ≥ 2`, there is a prime factor `p ∣ g` with
`p ^ Nat.log p ⌊Y ^ (1 / ω(g))⌋₊ ∣ s`. -/
private lemma exists_primeFactor_pow_dvd_of_gcd_gt {s g k : ℕ} (hg : 2 ≤ g) {Y : ℝ} (hY : 1 ≤ Y)
    (hgcd : Y < (Nat.gcd s (g ^ k) : ℝ)) :
    ∃ p ∈ g.primeFactors,
      p ^ Nat.log p ⌊Y ^ (1 / (g.primeFactors.card : ℝ))⌋₊ ∣ s := by
  set r : ℕ := g.primeFactors.card
  have hr_pos : 1 ≤ r := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hgk_prod : g ^ k = ∏ p ∈ g.primeFactors, p ^ (k * g.factorization p) := by
    calc g ^ k = (∏ p ∈ g.primeFactors, p ^ g.factorization p) ^ k := by
          congr 1; exact Nat.prod_primeFactors_pow_factorization (by omega : g ≠ 0)
      _ = ∏ p ∈ g.primeFactors, (p ^ g.factorization p) ^ k := (Finset.prod_pow _ _ _).symm
      _ = ∏ p ∈ g.primeFactors, p ^ (k * g.factorization p) := by
          refine Finset.prod_congr rfl fun p _ ↦ by rw [← pow_mul, mul_comm]
  have hgcd_prod : Nat.gcd s (g ^ k) =
      ∏ p ∈ g.primeFactors, Nat.gcd s (p ^ (k * g.factorization p)) := by
    rw [hgk_prod]
    exact gcd_prod_prime_pow s g.primeFactors (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) _
  have hprod_real : Y < ∏ p ∈ g.primeFactors, (Nat.gcd s (p ^ (k * g.factorization p)) : ℝ) := by
    have := hgcd
    rw [hgcd_prod, Nat.cast_prod] at this
    exact this
  obtain ⟨p, hp_mem, hp_gt⟩ := exists_factor_gt_rpow_of_prod_gt g.primeFactors
    (fun p ↦ (Nat.gcd s (p ^ (k * g.factorization p)) : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) (by linarith) (Nat.nonempty_primeFactors.mpr (by omega))
    hprod_real
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  set Z : ℝ := Y ^ (1 / (r : ℝ))
  have hZ_ge1 : 1 ≤ Z := Real.one_le_rpow hY (by positivity)
  set ℓ : ℕ := Nat.log p ⌊Z⌋₊
  have hgcd_dvd_pow : Nat.gcd s (p ^ (k * g.factorization p)) ∣ p ^ (k * g.factorization p) :=
    Nat.gcd_dvd_right _ _
  obtain ⟨e, _, he_eq⟩ := (Nat.dvd_prime_pow hpp).mp hgcd_dvd_pow
  have hZ_lt_pe : Z < ((p ^ e : ℕ) : ℝ) := by rwa [← he_eq]
  have hfl_lt_pe : ⌊Z⌋₊ < p ^ e := by
    have hfl_le : (⌊Z⌋₊ : ℝ) ≤ Z := Nat.floor_le (by linarith)
    exact_mod_cast lt_of_le_of_lt hfl_le hZ_lt_pe
  have hle_e : ℓ ≤ e := by
    have hpow_le : p ^ ℓ ≤ ⌊Z⌋₊ := Nat.pow_log_le_self p (Nat.floor_pos.mpr hZ_ge1).ne'
    have hpow_lt : p ^ ℓ < p ^ e := lt_of_le_of_lt hpow_le hfl_lt_pe
    exact ((Nat.pow_lt_pow_iff_right hpp.one_lt).mp hpow_lt).le
  refine ⟨p, hp_mem, ?_⟩
  exact (Nat.pow_dvd_pow p hle_e).trans (he_eq ▸ Nat.gcd_dvd_left _ _)

/-- Helper: size and divisor-totient bounds for the prime power `q = p ^ Nat.log p ⌊y^(2β)⌋₊`. -/
private lemma prime_pow_log_bounds {p g : ℕ} {x β : ℝ} (hg : 3 ≤ g) (hpp : p.Prime)
    (hp_le_g : (p : ℝ) ≤ (g : ℝ)) (hlog_nonneg : 0 ≤ Real.log x) (hβ0 : 0 < β)
    (h2β_lt1 : 2 * β < 1) (ht_ge10 : 10 ≤ Real.sqrt (Real.log x))
    (hyβ_ge_2g : 2 * (g : ℝ) ≤ Real.exp (Real.sqrt (Real.log x)) ^ β) :
    let y : ℝ := Real.exp (Real.sqrt (Real.log x))
    let q : ℕ := p ^ Nat.log p ⌊y ^ (2 * β)⌋₊
    y ^ β < (q : ℝ) ∧ (q : ℝ) ≤ y ∧
      ((q.divisors.card : ℝ) / (q.totient : ℝ)) ≤
        2 * (2 * β / Real.log 2 + 1) * Real.log x / y ^ β := by
  intro y q
  set t : ℝ := Real.sqrt (Real.log x)
  set ℓ : ℕ := Nat.log p ⌊y ^ (2 * β)⌋₊
  have hy_pos : 0 < y := Real.exp_pos t
  have hy1 : 1 ≤ y := by linarith [Real.add_one_le_exp t]
  have hyβ_pos : 0 < y ^ β := Real.rpow_pos_of_pos hy_pos β
  have hy2β_eq : y ^ (2 * β) = y ^ β * y ^ β := by
    rw [show (2 : ℝ) * β = β + β by ring, Real.rpow_add hy_pos]
  have hy2β_le_y : y ^ (2 * β) ≤ y :=
    (Real.rpow_le_rpow_of_exponent_le hy1 h2β_lt1.le).trans_eq (Real.rpow_one y)
  have hfl_pos : 0 < ⌊y ^ (2 * β)⌋₊ := by
    apply Nat.floor_pos.mpr
    have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 2 ≤ g)
    have h1 : 1 ≤ y ^ β := Real.one_le_rpow hy1 hβ0.le
    nlinarith [hy2β_eq]
  have hq_le_fl : q ≤ ⌊y ^ (2 * β)⌋₊ := Nat.pow_log_le_self p hfl_pos.ne'
  have hfl_lt_qp : ⌊y ^ (2 * β)⌋₊ < q * p := by
    rw [← pow_succ]; exact Nat.lt_pow_succ_log_self hpp.one_lt _
  have hq_le_y : (q : ℝ) ≤ y :=
    (by exact_mod_cast hq_le_fl : (q : ℝ) ≤ (⌊y ^ (2 * β)⌋₊ : ℝ)).trans
      ((Nat.floor_le (by positivity)).trans hy2β_le_y)
  have hq_gt_yβ : y ^ β < (q : ℝ) := by
    have h1 : y ^ (2 * β) < (q : ℝ) * (p : ℝ) := by
      have hlt : (⌊y ^ (2 * β)⌋₊ : ℝ) + 1 ≤ ((q * p : ℕ) : ℝ) := by exact_mod_cast hfl_lt_qp
      have h2 := Nat.lt_floor_add_one (y ^ (2 * β))
      push_cast at hlt
      linarith
    have h2 : y ^ β * (p : ℝ) < (q : ℝ) * (p : ℝ) := by
      have hp_le_yβ : (p : ℝ) ≤ y ^ β := by linarith
      calc y ^ β * (p : ℝ) ≤ y ^ β * y ^ β := mul_le_mul_of_nonneg_left hp_le_yβ hyβ_pos.le
        _ = y ^ (2 * β) := hy2β_eq.symm
        _ < (q : ℝ) * (p : ℝ) := h1
    exact lt_of_mul_lt_mul_right h2 (Nat.cast_nonneg p)
  have hℓ_pos : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
    · exfalso
      have hq1 : (q : ℝ) = 1 := by
        change ((p ^ ℓ : ℕ) : ℝ) = 1
        rw [h0, pow_zero, Nat.cast_one]
      have : (6 : ℝ) ≤ 2 * (g : ℝ) := by exact_mod_cast (by omega : 6 ≤ 2 * g)
      linarith
    · exact hpos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht2 : t ^ 2 = Real.log x := Real.sq_sqrt hlog_nonneg
  have hℓ_le : (ℓ : ℝ) ≤ 2 * β * Real.log x / Real.log 2 := by
    have hpℓ_le_y : ((2 ^ ℓ : ℕ) : ℝ) ≤ y ^ (2 * β) := by
      have h1 : ((2 ^ ℓ : ℕ) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_left hpp.two_le ℓ
      have h2 : (q : ℝ) ≤ (⌊y ^ (2 * β)⌋₊ : ℝ) := by exact_mod_cast hq_le_fl
      exact h1.trans (h2.trans (Nat.floor_le (by positivity)))
    have hlog_le : (ℓ : ℝ) * Real.log 2 ≤ 2 * β * Real.log x := by
      have h1 : Real.log ((2 ^ ℓ : ℕ) : ℝ) ≤ Real.log (y ^ (2 * β)) :=
        Real.log_le_log (by positivity) hpℓ_le_y
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_rpow hy_pos, Real.log_exp] at h1
      have ht_le_logx : t ≤ Real.log x := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left ht_le_logx (by positivity))
    exact (le_div_iff₀ hlog2_pos).mpr hlog_le
  have htau_phi : (q.divisors.card : ℝ) / (q.totient : ℝ) ≤
      2 * (2 * β / Real.log 2 + 1) * Real.log x / y ^ β := by
    have h1 := tau_div_totient_prime_pow_le hpp hℓ_pos
    have hq_pos' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (pow_pos hpp.pos ℓ)
    have hlogx_ge1 : 1 ≤ Real.log x := by nlinarith
    have hnum : (ℓ : ℝ) + 1 ≤ (2 * β / Real.log 2 + 1) * Real.log x := by
      have : (ℓ : ℝ) ≤ 2 * β / Real.log 2 * Real.log x := by
        linarith [show 2 * β * Real.log x / Real.log 2 = 2 * β / Real.log 2 * Real.log x by ring]
      nlinarith
    calc ((q.divisors.card : ℝ) / (q.totient : ℝ))
        ≤ 2 * ((ℓ : ℝ) + 1) / (q : ℝ) := h1
      _ ≤ 2 * ((2 * β / Real.log 2 + 1) * Real.log x) / (q : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hq_pos'.le
      _ ≤ 2 * ((2 * β / Real.log 2 + 1) * Real.log x) / y ^ β :=
          div_le_div_of_nonneg_left (by positivity) hyβ_pos hq_gt_yβ.le
      _ = 2 * (2 * β / Real.log 2 + 1) * Real.log x / y ^ β := by ring
  exact ⟨hq_gt_yβ, hq_le_y, htau_phi⟩

/-- Helper: summing Lemma 4.3 over `P ∈ P_set` for a fixed prime power `q`. -/
private lemma sum_large_gcd_fiber_le {x y α β C₃ : ℝ} {q : ℕ} (hx_ge1 : 1 ≤ x)
    (hα_pos : 0 < α) (hβ0 : 0 < β) (hC₃_pos : 0 < C₃) (hyβ_pos : 0 < y ^ β)
    (htau_phi : (q.divisors.card : ℝ) / (q.totient : ℝ) ≤
      2 * (2 * β / Real.log 2 + 1) * Real.log x / y ^ β)
    (h_lem3 : ∀ X : ℝ, x ^ α ≤ X →
      (((Finset.Icc 1 ⌊X⌋₊).filter
        (fun m : ℕ ↦ x ^ α < (m : ℝ) ∧ q ∣ Nat.sumProperDivisors m)).card : ℝ) ≤
        C₃ * ((q.divisors.card : ℝ) / (q.totient : ℝ)) * X * Real.log X) :
    ∑ P ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun P : ℕ ↦ y < (P : ℝ) ∧ (P : ℝ) ≤ x ^ (1 - α)),
        (((Finset.Icc 1 ⌊x / (P : ℝ)⌋₊).filter
          (fun m : ℕ ↦ x ^ α < (m : ℝ) ∧ q ∣ Nat.sumProperDivisors m)).card : ℝ) ≤
      C₃ * (2 * (2 * β / Real.log 2 + 1)) * x * (Real.log x + 1) ^ 3 / y ^ β := by
  have hx_pos : 0 < x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
  set P_set := (Finset.Icc 1 ⌊x⌋₊).filter (fun P : ℕ ↦ y < (P : ℝ) ∧ (P : ℝ) ≤ x ^ (1 - α))
  set K : ℝ := C₃ * (2 * (2 * β / Real.log 2 + 1)) * x * (Real.log x + 1) ^ 2 / y ^ β
  have hK_nonneg : 0 ≤ K := by dsimp only [K]; positivity
  have hterm_P : ∀ P ∈ P_set,
      (((Finset.Icc 1 ⌊x / (P : ℝ)⌋₊).filter
        (fun m : ℕ ↦ x ^ α < (m : ℝ) ∧ q ∣ Nat.sumProperDivisors m)).card : ℝ) ≤
        K * (P : ℝ)⁻¹ := by
    intro P hP
    have hPf := Finset.mem_filter.mp hP
    have hPIcc := Finset.mem_Icc.mp hPf.1
    have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hPIcc.1
    have hXP : x ^ α ≤ x / (P : ℝ) := by
      rw [le_div_iff₀ hP_pos]
      have h1 : x ^ α * (P : ℝ) ≤ x ^ α * x ^ (1 - α) :=
        mul_le_mul_of_nonneg_left hPf.2.2 (Real.rpow_nonneg hx_pos.le _)
      have h2 : x ^ α * x ^ (1 - α) = x := by
        rw [← Real.rpow_add hx_pos]; ring_nf; exact Real.rpow_one x
      linarith
    have hlem := h_lem3 (x / (P : ℝ)) hXP
    have hlog_XP : Real.log (x / (P : ℝ)) ≤ Real.log x + 1 := by
      have h1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hPIcc.1
      have h2 : x / (P : ℝ) ≤ x := div_le_self hx_pos.le h1
      linarith [Real.log_le_log (div_pos hx_pos hP_pos) h2]
    have hlog_XP_nonneg : 0 ≤ Real.log (x / (P : ℝ)) :=
      Real.log_nonneg ((Real.one_le_rpow hx_ge1 hα_pos.le).trans hXP)
    have hlog_sq : Real.log x * (Real.log x + 1) ≤ (Real.log x + 1) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    calc (((Finset.Icc 1 ⌊x / (P : ℝ)⌋₊).filter
            (fun m : ℕ ↦ x ^ α < (m : ℝ) ∧ q ∣ Nat.sumProperDivisors m)).card : ℝ)
        ≤ C₃ * ((q.divisors.card : ℝ) / (q.totient : ℝ)) * (x / (P : ℝ)) *
            Real.log (x / (P : ℝ)) := hlem
      _ ≤ C₃ * (2 * (2 * β / Real.log 2 + 1) * Real.log x / y ^ β) *
            (x / (P : ℝ)) * (Real.log x + 1) := by
            have h1 := mul_le_mul_of_nonneg_left htau_phi hC₃_pos.le
            have h2 := mul_le_mul h1 (le_refl (x / (P : ℝ)))
              (div_nonneg hx_pos.le hP_pos.le) (by positivity)
            exact mul_le_mul h2 hlog_XP hlog_XP_nonneg (by positivity)
      _ = C₃ * (2 * (2 * β / Real.log 2 + 1)) * x * (Real.log x * (Real.log x + 1)) /
            y ^ β * (P : ℝ)⁻¹ := by ring
      _ ≤ K * (P : ℝ)⁻¹ := by
            dsimp only [K]
            have hfac : 0 ≤ C₃ * (2 * (2 * β / Real.log 2 + 1)) * x := by positivity
            have hd := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_sq hfac) hyβ_pos.le
            exact mul_le_mul_of_nonneg_right hd (inv_nonneg.mpr hP_pos.le)
  have hharm_P : ∑ P ∈ Finset.Icc 1 ⌊x⌋₊, (P : ℝ)⁻¹ ≤ Real.log x + 1 :=
    sum_Icc_inv_le_log_add_one_of_le hx_ge1 (Nat.floor_le hx_pos.le)
  calc ∑ P ∈ P_set, (((Finset.Icc 1 ⌊x / (P : ℝ)⌋₊).filter
          (fun m : ℕ ↦ x ^ α < (m : ℝ) ∧ q ∣ Nat.sumProperDivisors m)).card : ℝ)
      ≤ ∑ P ∈ P_set, K * (P : ℝ)⁻¹ := Finset.sum_le_sum hterm_P
    _ ≤ ∑ P ∈ Finset.Icc 1 ⌊x⌋₊, K * (P : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ mul_nonneg hK_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = K * ∑ P ∈ Finset.Icc 1 ⌊x⌋₊, (P : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ K * (Real.log x + 1) := mul_le_mul_of_nonneg_left hharm_P hK_nonneg
    _ = C₃ * (2 * (2 * β / Real.log 2 + 1)) * x * (Real.log x + 1) ^ 3 / y ^ β := by
        dsimp only [K]; ring

/-- Helper: counting composite `n ≤ x` in the large-`m`, large-gcd regime
(`y₁ < gcd(s(m), g^k)`), reduced via Lemma 4.3. -/
private lemma card_ellipsephic_large_gcd_le {g : ℕ} (hg : 3 ≤ g) {β : ℝ} (hβ0 : 0 < β)
    (hβ_lt : β < 1 / (8 * (g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2))
    (h2β_lt1 : 2 * β < 1) :
    ∃ C > 0, ∃ X₀ : ℝ, ∀ (x : ℝ) (k : ℕ), X₀ ≤ x →
      let y : ℝ := Real.exp (Real.sqrt (Real.log x))
      let y₁ : ℝ := y ^ (2 * (g.primeFactors.card : ℝ) * β)
      let α_g : ℝ := 1 / (2 * (g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2)
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
          2 ≤ n ∧ ¬ n.Prime ∧ y < (n.maxPrimeFac : ℝ) ∧ ¬ n.maxPrimeFac ^ 2 ∣ n ∧
          x ^ α_g < ((n / n.maxPrimeFac : ℕ) : ℝ) ∧
          y₁ < (Nat.gcd (Nat.sumProperDivisors (n / n.maxPrimeFac)) (g ^ k) : ℝ))).card : ℝ) ≤
        C * x * (Real.log x + 1) ^ 3 / y ^ β := by
  set α_g : ℝ := 1 / (2 * (g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2)
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos hg_gt1
  have hα_pos : 0 < α_g := by positivity
  have hα_lt1 : α_g < 1 := by
    dsimp only [α_g]
    rw [div_lt_one (by positivity)]
    have hlog3_gt1 : 1 < Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    have hlogg_gt1 : 1 < Real.log (g : ℝ) :=
      hlog3_gt1.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hg))
    have hg3 : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have h1 : (1 : ℝ) < Real.log (g : ℝ) ^ 2 := by nlinarith
    have h2 : (9 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hβ_α4 : β < α_g / 4 := by
    have h1 : α_g / 4 = 1 / (8 * (g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2) := by
      dsimp only [α_g]; ring
    linarith
  obtain ⟨C₃, hC₃_pos, X₃, h_lem3⟩ := lem_dvd_sumProperDivisors_range hα_pos hα_lt1 hβ0 hβ_α4
  set r : ℕ := g.primeFactors.card
  have hr_pos : 1 ≤ r := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  set M : ℝ := max 10 ((1 / β) * Real.log (2 * (g : ℝ)))
  set X₀ : ℝ := max X₃ (Real.exp (M ^ 2))
  set C : ℝ := C₃ * (r : ℝ) * (2 * (2 * β / Real.log 2 + 1))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, by positivity, X₀, fun x k hx ↦ ?_⟩
  intro y y₁ α_g'
  have hx_X₃ : X₃ ≤ x := le_trans (le_max_left _ _) hx
  have hx_exp : Real.exp (M ^ 2) ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_exp
  have hlog_ge : M ^ 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_exp
    rwa [Real.log_exp] at this
  have hlog_nonneg : 0 ≤ Real.log x := le_trans (sq_nonneg M) hlog_ge
  set t : ℝ := Real.sqrt (Real.log x)
  have ht_ge_M : M ≤ t := by
    have hM0 : 0 ≤ M := by have : 10 ≤ M := le_max_left _ _; linarith
    rw [show M = Real.sqrt (M ^ 2) by rw [Real.sqrt_sq hM0]]
    exact Real.sqrt_le_sqrt hlog_ge
  have ht_ge10 : 10 ≤ t := le_trans (le_max_left _ _) ht_ge_M
  have hx_ge1 : 1 ≤ x := by
    have hsq10 : Real.exp (10 ^ 2) ≤ x :=
      (Real.exp_le_exp.mpr (by have : 10 ≤ M := le_max_left _ _; nlinarith)).trans hx_exp
    linarith [Real.add_one_le_exp (10 ^ 2 : ℝ)]
  have hy_pos : 0 < y := Real.exp_pos t
  have hy1 : 1 ≤ y := by linarith [Real.add_one_le_exp t]
  have hyβ_pos : 0 < y ^ β := Real.rpow_pos_of_pos hy_pos β
  have hyβ_ge_2g : 2 * (g : ℝ) ≤ y ^ β := by
    have h1 : Real.log (2 * (g : ℝ)) ≤ β * t := by
      have hM : (1 / β) * Real.log (2 * (g : ℝ)) ≤ t := le_trans (le_max_right _ _) ht_ge_M
      have hmul := mul_le_mul_of_nonneg_left hM hβ0.le
      have hc : β * ((1 / β) * Real.log (2 * (g : ℝ))) = Real.log (2 * (g : ℝ)) := by
        field_simp [hβ0.ne']
      linarith
    calc 2 * (g : ℝ) = Real.exp (Real.log (2 * (g : ℝ))) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (t * β) := Real.exp_le_exp.mpr (by linarith)
      _ = y ^ β := by rw [← Real.exp_mul]
  have hy1_ge1 : 1 ≤ y₁ := Real.one_le_rpow hy1 (by positivity)
  have hy1_rpow : y₁ ^ (1 / (r : ℝ)) = y ^ (2 * β) := by
    dsimp only [y₁, r]
    rw [← Real.rpow_mul hy_pos.le]
    congr 1
    have hr_ne : (g.primeFactors.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega : g.primeFactors.card ≠ 0)
    field_simp [hr_ne]
  set V := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
    2 ≤ n ∧ ¬ n.Prime ∧ y < (n.maxPrimeFac : ℝ) ∧ ¬ n.maxPrimeFac ^ 2 ∣ n ∧
    x ^ α_g < ((n / n.maxPrimeFac : ℕ) : ℝ) ∧
    y₁ < (Nat.gcd (Nat.sumProperDivisors (n / n.maxPrimeFac)) (g ^ k) : ℝ))
  let F : ℕ → ℕ → Finset ℕ := fun p P ↦
    (Finset.Icc 1 ⌊x / (P : ℝ)⌋₊).filter (fun m : ℕ ↦
      x ^ α_g < (m : ℝ) ∧ p ^ Nat.log p ⌊y ^ (2 * β)⌋₊ ∣ Nat.sumProperDivisors m)
  set P_set := (Finset.Icc 1 ⌊x⌋₊).filter (fun P : ℕ ↦ y < (P : ℝ) ∧ (P : ℝ) ≤ x ^ (1 - α_g))
  have hV_sub : V ⊆ g.primeFactors.biUnion (fun p ↦
      P_set.biUnion (fun P ↦ (F p P).image (fun m ↦ m * P))) := by
    intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hnIcc := Finset.mem_Icc.mp hnf.1
    rcases hnf.2 with ⟨hn2, _, hPy, _, hm_gt, hgcd_gt⟩
    set P := n.maxPrimeFac
    set m := n / P
    have hmP : m * P = n := Nat.div_mul_cancel Nat.maxPrimeFac_dvd
    have hn_le_x : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnIcc.2).trans (Nat.floor_le hx_pos.le)
    have hP_pos : 1 ≤ P := Nat.one_le_maxPrimeFac_iff.mpr (by omega)
    have hP_le_x : P ≤ ⌊x⌋₊ := le_trans (Nat.le_of_dvd (by omega) Nat.maxPrimeFac_dvd) hnIcc.2
    have hP_le_x1α : (P : ℝ) ≤ x ^ (1 - α_g) := by
      have hmul_le : x ^ α_g * (P : ℝ) ≤ x := by
        have h1 : (m : ℝ) * (P : ℝ) = (n : ℝ) := by exact_mod_cast hmP
        nlinarith [mul_le_mul_of_nonneg_right hm_gt.le (Nat.cast_nonneg P)]
      calc (P : ℝ) ≤ x / x ^ α_g := (le_div_iff₀' (Real.rpow_pos_of_pos hx_pos α_g)).mpr hmul_le
        _ = x ^ (1 : ℝ) * x ^ (-α_g) := by
            rw [Real.rpow_one, Real.rpow_neg hx_pos.le, div_eq_mul_inv]
        _ = x ^ (1 - α_g) := by rw [← Real.rpow_add hx_pos]; ring_nf
    have hP_mem : P ∈ P_set :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hP_pos, hP_le_x⟩, hPy, hP_le_x1α⟩
    have hm_le_xP : m ≤ ⌊x / (P : ℝ)⌋₊ := by
      apply Nat.le_floor
      rw [le_div_iff₀ (Nat.cast_pos.mpr hP_pos)]
      have h1 : (m : ℝ) * (P : ℝ) = (n : ℝ) := by exact_mod_cast hmP
      linarith
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hp
      · exfalso; have : n = 0 := by rw [← hmP, hm0, zero_mul]
        omega
      · exact hp
    obtain ⟨p, hp_mem, hp_dvd⟩ :=
      exists_primeFactor_pow_dvd_of_gcd_gt (by omega) hy1_ge1 hgcd_gt
    rw [hy1_rpow] at hp_dvd
    have hm_mem : m ∈ F p P :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le_xP⟩, hm_gt, hp_dvd⟩
    refine Finset.mem_biUnion.mpr ⟨p, hp_mem, Finset.mem_biUnion.mpr ⟨P, hP_mem, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨m, hm_mem, hmP⟩
  have hsum_V : (V.card : ℝ) ≤ ∑ p ∈ g.primeFactors, ∑ P ∈ P_set, ((F p P).card : ℝ) := by
    have h1 : V.card ≤
        ∑ p ∈ g.primeFactors, (P_set.biUnion (fun P ↦ (F p P).image (fun m ↦ m * P))).card :=
      (Finset.card_le_card hV_sub).trans Finset.card_biUnion_le
    have h2 : ∀ p ∈ g.primeFactors,
        (P_set.biUnion (fun P ↦ (F p P).image (fun m ↦ m * P))).card ≤
          ∑ P ∈ P_set, (F p P).card := fun _ _ ↦
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
    exact_mod_cast h1.trans (Finset.sum_le_sum h2)
  have hp_bound : ∀ p ∈ g.primeFactors,
      ∑ P ∈ P_set, ((F p P).card : ℝ) ≤
        C₃ * (2 * (2 * β / Real.log 2 + 1)) * x * (Real.log x + 1) ^ 3 / y ^ β := by
    intro p hp_mem
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_le_g : (p : ℝ) ≤ (g : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
    obtain ⟨hq_gt_yβ, hq_le_y, htau_phi⟩ :=
      prime_pow_log_bounds hg hpp hp_le_g hlog_nonneg hβ0 h2β_lt1 ht_ge10 hyβ_ge_2g
    exact sum_large_gcd_fiber_le hx_ge1 hα_pos hβ0 hC₃_pos hyβ_pos htau_phi
      (fun X hX ↦ h_lem3 x X _ hx_X₃ hX hq_gt_yβ hq_le_y)
  calc (V.card : ℝ) ≤ ∑ p ∈ g.primeFactors, ∑ P ∈ P_set, ((F p P).card : ℝ) := hsum_V
    _ ≤ ∑ _p ∈ g.primeFactors,
          C₃ * (2 * (2 * β / Real.log 2 + 1)) * x * (Real.log x + 1) ^ 3 / y ^ β :=
        Finset.sum_le_sum hp_bound
    _ = (r : ℝ) * (C₃ * (2 * (2 * β / Real.log 2 + 1)) * x * (Real.log x + 1) ^ 3 / y ^ β) := by
        simp [r, Finset.sum_const]
    _ = C * x * (Real.log x + 1) ^ 3 / y ^ β := by dsimp only [C]; ring

/-! ### 4. Main theorem (Theorem 1.5) -/

/-- Helper: 5-way decomposition of composite ellipsephic integers up to `x` into smooth,
square-divisible, small-`m`, large-`m` small-gcd, and large-`m` large-gcd pieces. -/
private lemma card_ellipsephic_five_way_split {g a₀ k : ℕ} {x y y₁ α : ℝ}
    (hx_nonneg : 0 ≤ x) (hy_ge1 : 1 ≤ y) :
    (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ ↦ 2 ≤ n ∧ ¬ n.Prime ∧ a₀ ∉ Nat.digits g (Nat.sumProperDivisors n))).card : ℝ) ≤
      ((Nat.smoothUpToReal x y).card : ℝ) +
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ y < (n.maxPrimeFac : ℝ) ∧ n.maxPrimeFac ^ 2 ∣ n)).card : ℝ) +
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
        2 ≤ n ∧ ¬ n.Prime ∧ a₀ ∉ Nat.digits g (Nat.sumProperDivisors n) ∧
        ¬ n.maxPrimeFac ^ 2 ∣ n ∧ ((n / n.maxPrimeFac : ℕ) : ℝ) ≤ x ^ α)).card : ℝ) +
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
        2 ≤ n ∧ ¬ n.Prime ∧ a₀ ∉ Nat.digits g (Nat.sumProperDivisors n) ∧
        y < (n.maxPrimeFac : ℝ) ∧ ¬ n.maxPrimeFac ^ 2 ∣ n ∧
        x ^ α < ((n / n.maxPrimeFac : ℕ) : ℝ) ∧
        (Nat.gcd (Nat.sumProperDivisors (n / n.maxPrimeFac)) (g ^ k) : ℝ) ≤ y₁)).card : ℝ) +
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
        2 ≤ n ∧ ¬ n.Prime ∧ y < (n.maxPrimeFac : ℝ) ∧ ¬ n.maxPrimeFac ^ 2 ∣ n ∧
        x ^ α < ((n / n.maxPrimeFac : ℕ) : ℝ) ∧
        y₁ < (Nat.gcd (Nat.sumProperDivisors (n / n.maxPrimeFac)) (g ^ k) : ℝ))).card : ℝ) := by
  set S_all := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun n : ℕ ↦ 2 ≤ n ∧ ¬ n.Prime ∧ a₀ ∉ Nat.digits g (Nat.sumProperDivisors n))
  set T₁ := Nat.smoothUpToReal x y
  set T₂ := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun n : ℕ ↦ y < (n.maxPrimeFac : ℝ) ∧ n.maxPrimeFac ^ 2 ∣ n)
  set T₃ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
    2 ≤ n ∧ ¬ n.Prime ∧ a₀ ∉ Nat.digits g (Nat.sumProperDivisors n) ∧
    ¬ n.maxPrimeFac ^ 2 ∣ n ∧ ((n / n.maxPrimeFac : ℕ) : ℝ) ≤ x ^ α)
  set T₄ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
    2 ≤ n ∧ ¬ n.Prime ∧ a₀ ∉ Nat.digits g (Nat.sumProperDivisors n) ∧
    y < (n.maxPrimeFac : ℝ) ∧ ¬ n.maxPrimeFac ^ 2 ∣ n ∧
    x ^ α < ((n / n.maxPrimeFac : ℕ) : ℝ) ∧
    (Nat.gcd (Nat.sumProperDivisors (n / n.maxPrimeFac)) (g ^ k) : ℝ) ≤ y₁)
  set T₅ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
    2 ≤ n ∧ ¬ n.Prime ∧ y < (n.maxPrimeFac : ℝ) ∧ ¬ n.maxPrimeFac ^ 2 ∣ n ∧
    x ^ α < ((n / n.maxPrimeFac : ℕ) : ℝ) ∧
    y₁ < (Nat.gcd (Nat.sumProperDivisors (n / n.maxPrimeFac)) (g ^ k) : ℝ))
  have hsub : S_all ⊆ T₁ ∪ T₂ ∪ T₃ ∪ T₄ ∪ T₅ := by
    intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hIcc := Finset.mem_Icc.mp hnf.1
    rcases hnf.2 with ⟨hn2, hnp, hdig⟩
    by_cases h1 : (n.maxPrimeFac : ℝ) ≤ y
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ ?_)))
      rw [Nat.mem_smoothUpToReal_iff_maxPrimeFac_le hy_ge1]
      exact ⟨hIcc.1, (Nat.cast_le.mpr hIcc.2).trans (Nat.floor_le hx_nonneg), h1⟩
    · push Not at h1
      by_cases h2 : n.maxPrimeFac ^ 2 ∣ n
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnf.1, h1, h2⟩))))
      · by_cases h3 : ((n / n.maxPrimeFac : ℕ) : ℝ) ≤ x ^ α
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnf.1, hn2, hnp, hdig, h2, h3⟩)))
        · push Not at h3
          by_cases h4 : (Nat.gcd (Nat.sumProperDivisors (n / n.maxPrimeFac)) (g ^ k) : ℝ) ≤ y₁
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hnf.1, hn2, hnp, hdig, h1, h2, h3, h4⟩))
          · push Not at h4
            exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hnf.1, hn2, hnp, h1, h2, h3, h4⟩)
  have hcard : S_all.card ≤ T₁.card + T₂.card + T₃.card + T₄.card + T₅.card := by
    have h0 := Finset.card_le_card hsub
    have h5 := Finset.card_union_le (T₁ ∪ T₂ ∪ T₃ ∪ T₄) T₅
    have h4 := Finset.card_union_le (T₁ ∪ T₂ ∪ T₃) T₄
    have h3 := Finset.card_union_le (T₁ ∪ T₂) T₃
    have h2 := Finset.card_union_le T₁ T₂
    omega
  exact_mod_cast hcard

/-- Helper: exponential bound for the large-`m`, small-gcd contribution `S₄` in Theorem 1.5. -/
private lemma card_small_gcd_exp_bound {g a₀ : ℕ} {x c β : ℝ} (hg3 : 3 ≤ g) (ha₀g : a₀ < g)
    (hx_ge2 : 2 ≤ x) (hlog_nonneg : 0 ≤ Real.log x) (hβ_pos : 0 < β)
    (hc_le : c ≤ (1 - Real.log ((g - 1 : ℕ) : ℝ) / Real.log (g : ℝ)) / 4)
    (h2rβ_le : 2 * (g.primeFactors.card : ℝ) * β ≤
      (1 - Real.log ((g - 1 : ℕ) : ℝ) / Real.log (g : ℝ)) / 2)
    (ht_100 : 100 ≤ Real.sqrt (Real.log x))
    (ht_logg : Real.log (g : ℝ) ≤ Real.sqrt (Real.log x))
    (ht_12α : 12 / (1 / (2 * (g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2)) ≤ Real.sqrt (Real.log x))
    (ht_δ : ((3 : ℕ).factorial : ℝ) /
      ((1 - Real.log ((g - 1 : ℕ) : ℝ) / Real.log (g : ℝ)) / 4) ^ 3 ≤ Real.sqrt (Real.log x)) :
    let y : ℝ := Real.exp (Real.sqrt (Real.log x))
    let y₁ : ℝ := y ^ (2 * (g.primeFactors.card : ℝ) * β)
    let α_g : ℝ := 1 / (2 * (g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2)
    let k : ℕ := Nat.log g ⌊y⌋₊
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
        2 ≤ n ∧ ¬ n.Prime ∧ a₀ ∉ Nat.digits g (Nat.sumProperDivisors n) ∧
        y < (n.maxPrimeFac : ℝ) ∧ ¬ n.maxPrimeFac ^ 2 ∣ n ∧
        x ^ α_g < ((n / n.maxPrimeFac : ℕ) : ℝ) ∧
        (Nat.gcd (Nat.sumProperDivisors (n / n.maxPrimeFac)) (g ^ k) : ℝ) ≤ y₁)).card : ℝ) ≤
      4 * (g : ℝ) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  intro y y₁ α_g k
  set t : ℝ := Real.sqrt (Real.log x)
  set δ_g : ℝ := 1 - Real.log ((g - 1 : ℕ) : ℝ) / Real.log (g : ℝ)
  have hx_pos : 0 < x := by linarith
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg1_pos : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos hg_gt1
  have hδ_pos : 0 < δ_g := by
    dsimp only [δ_g]
    rw [sub_pos, div_lt_one hlogg_pos]
    exact Real.log_lt_log hg1_pos (by exact_mod_cast Nat.sub_lt (by omega) zero_lt_one)
  have hα_pos : 0 < α_g := by dsimp only [α_g]; positivity
  have hy_ge2 : 2 ≤ y := by dsimp only [y]; linarith [Real.add_one_le_exp t]
  have hy_pos : 0 < y := by linarith
  have hy₁_ge1 : 1 ≤ y₁ := Real.one_le_rpow (by linarith) (by positivity)
  have hfl_y_ge_g : g ≤ ⌊y⌋₊ := by
    apply Nat.le_floor
    calc (g : ℝ) = Real.exp (Real.log (g : ℝ)) := (Real.exp_log hg_pos).symm
      _ ≤ Real.exp t := Real.exp_le_exp.mpr ht_logg
      _ = y := rfl
  have hfl_y_pos : 0 < ⌊y⌋₊ := lt_of_lt_of_le (by omega) hfl_y_ge_g
  have hgk_le_y : ((g ^ k : ℕ) : ℝ) ≤ y := by
    have h1 : ((g ^ k : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self g hfl_y_pos.ne'
    exact h1.trans (Nat.floor_le hy_pos.le)
  have hy_lt_gk1 : y < ((g ^ (k + 1) : ℕ) : ℝ) := by
    have h1 : ⌊y⌋₊ < g ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) _
    have h2 : (⌊y⌋₊ : ℝ) + 1 ≤ ((g ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    linarith [Nat.lt_floor_add_one y]
  have hgk_le_sqrt_s : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → y < (n.maxPrimeFac : ℝ) →
      x ^ α_g < ((n / n.maxPrimeFac : ℕ) : ℝ) → (n : ℝ) ≤ x →
      g ^ k ≤ Nat.sumProperDivisors n := by
    intro n hn2 hnp hPy hm_gt _
    have hmul : (n / n.maxPrimeFac) * n.maxPrimeFac = n :=
      Nat.div_mul_cancel Nat.maxPrimeFac_dvd
    have hxy_le_n : x ^ α_g * y < (n : ℝ) := by
      have hn_cast : (n : ℝ) = ((n / n.maxPrimeFac : ℕ) : ℝ) * (n.maxPrimeFac : ℝ) := by
        exact_mod_cast hmul.symm
      rw [hn_cast]
      exact mul_lt_mul' hm_gt.le hPy hy_pos.le ((Real.rpow_pos_of_pos hx_pos _).trans hm_gt)
    have hy2_le_n : y ^ 2 ≤ (n : ℝ) := by
      have ht2 : t ^ 2 = Real.log x := Real.sq_sqrt hlog_nonneg
      have h1 : t ≤ α_g * Real.log x := by
        have h12 : 12 ≤ α_g * t := by
          have := (div_le_iff₀ hα_pos).mp ht_12α; linarith
        rw [← ht2]; nlinarith only [h12, ht_100]
      have hy_le_xα : y ≤ x ^ α_g := by
        calc y = Real.exp t := rfl
          _ ≤ Real.exp (α_g * Real.log x) := Real.exp_le_exp.mpr h1
          _ = x ^ α_g := by rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      have : y ^ 2 ≤ x ^ α_g * y := by nlinarith only [hy_le_xα, hy_pos]
      linarith only [this, hxy_le_n]
    have hsqrt_le : ((g ^ k : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy_pos.le).symm
      exact hgk_le_y.trans (this ▸ Real.sqrt_le_sqrt hy2_le_n)
    have hreal : ((g ^ k : ℕ) : ℝ) ≤ (Nat.sumProperDivisors n : ℝ) :=
      hsqrt_le.trans (Nat.real_sqrt_le_sumProperDivisors_of_not_prime hn2 hnp)
    exact_mod_cast hreal
  have hsg := card_ellipsephic_small_gcd_le hg3 ha₀g hx_ge2 hy_ge2 hy₁_ge1 hgk_le_y hgk_le_sqrt_s
  have hpow_le : (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ k ≤ (g : ℝ) * y ^ (-δ_g) :=
    ratio_pow_le_base_mul_rpow_neg_delta hg3 hy_pos hy_lt_gk1
  have hy1_mul : y₁ * y ^ (-δ_g) ≤ y ^ (-(δ_g / 2)) := by
    dsimp only [y₁]
    rw [← Real.rpow_add hy_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hy_ge2]) (by linarith only [h2rβ_le])
  have hlogx_exp : (Real.log x + 1) * y ^ (-(δ_g / 2)) ≤ 2 * Real.exp (-c * t) := by
    have ht_δ' : ((3 : ℕ).factorial : ℝ) / (δ_g / 2 / 2) ^ 3 ≤ t := by
      rw [show δ_g / 2 / 2 = δ_g / 4 by ring]; exact ht_δ
    have hc_le' : c ≤ (δ_g / 2) / 2 := by
      rw [show δ_g / 2 / 2 = δ_g / 4 by ring]; exact hc_le
    exact log_add_one_mul_rpow_neg_le_exp hlog_nonneg (by linarith only [hδ_pos]) hc_le'
      (by linarith only [ht_100]) ht_δ'
  have hlogx1_nonneg : 0 ≤ Real.log x + 1 := by linarith only [hlog_nonneg]
  have h2xy1 : 0 ≤ 2 * x * y₁ * (Real.log x + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx_pos.le) (by linarith only [hy₁_ge1]))
      hlogx1_nonneg
  have h2gx : 0 ≤ 2 * (g : ℝ) * x := mul_nonneg (mul_nonneg (by norm_num) hg_pos.le) hx_pos.le
  calc _ ≤ 2 * x * y₁ * (Real.log x + 1) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ k := hsg
    _ ≤ 2 * x * y₁ * (Real.log x + 1) * ((g : ℝ) * y ^ (-δ_g)) :=
        mul_le_mul_of_nonneg_left hpow_le h2xy1
    _ = 2 * (g : ℝ) * x * (Real.log x + 1) * (y₁ * y ^ (-δ_g)) := by ring
    _ ≤ 2 * (g : ℝ) * x * (Real.log x + 1) * y ^ (-(δ_g / 2)) :=
        mul_le_mul_of_nonneg_left hy1_mul (mul_nonneg h2gx hlogx1_nonneg)
    _ = 2 * (g : ℝ) * x * ((Real.log x + 1) * y ^ (-(δ_g / 2))) := by ring
    _ ≤ 2 * (g : ℝ) * x * (2 * Real.exp (-c * t)) :=
        mul_le_mul_of_nonneg_left hlogx_exp h2gx
    _ = 4 * (g : ℝ) * x * Real.exp (-c * t) := by ring

/-- Theorem 1.5 of Benli–Dartyge–Dombrowsky–Pollack–Thompson
(`arXiv:2607.18981`): for every base $g \ge 2$ and every nonzero digit $a_0 \in \{1,\dots,g-1\}$,
there exist constants $c = c(g) > 0$, $C > 0$, and $X_0$ such that for all $x \ge X_0$,
the number of composite $n \le x$ for which $s(n)$ has no digit $a_0$ in base $g$ is at most
$C x \exp(-c \sqrt{\log x})$. -/
theorem thm_ellipsephic_composite {g a₀ : ℕ} (hg : 2 ≤ g) (ha₀ : 1 ≤ a₀) (ha₀g : a₀ < g) :
    ∃ c > 0, ∃ C > 0, ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ 2 ≤ n ∧ ¬ n.Prime ∧ a₀ ∉ Nat.digits g (Nat.sumProperDivisors n))).card : ℝ) ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  rcases Nat.eq_or_lt_of_le hg with rfl | hg3
  · have ha1 : a₀ = 1 := by omega
    subst ha1
    refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, fun x hx ↦ ?_⟩
    have hempty : (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ 2 ≤ n ∧ ¬ n.Prime ∧ 1 ∉ Nat.digits 2 (Nat.sumProperDivisors n)) = ∅ := by
      ext n
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hn2 _ hnot
      have hs_pos : 0 < Nat.sumProperDivisors n := Nat.sumProperDivisors_pos_of_two_le hn2
      have hne : Nat.digits 2 (Nat.sumProperDivisors n) ≠ [] :=
        Nat.digits_ne_nil_iff_ne_zero.mpr hs_pos.ne'
      have hlast_mem := List.getLast_mem hne
      have hlast_ne := Nat.getLast_digit_ne_zero 2 (m := Nat.sumProperDivisors n) hs_pos.ne'
      have hlast_lt := Nat.digits_lt_base (by norm_num : 1 < 2) hlast_mem
      have hlast_eq : (Nat.digits 2 (Nat.sumProperDivisors n)).getLast hne = 1 := by omega
      exact hnot (hlast_eq ▸ hlast_mem)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
    have hg1_pos : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
    have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos hg_gt1
    have hlogg1_lt : Real.log ((g - 1 : ℕ) : ℝ) < Real.log (g : ℝ) :=
      Real.log_lt_log hg1_pos (by exact_mod_cast Nat.sub_lt (by omega) zero_lt_one)
    set δ_g : ℝ := 1 - Real.log ((g - 1 : ℕ) : ℝ) / Real.log (g : ℝ)
    have hδ_pos : 0 < δ_g := by
      dsimp only [δ_g]
      rw [sub_pos, div_lt_one hlogg_pos]
      exact hlogg1_lt
    have hδ_le1 : δ_g ≤ 1 := by
      dsimp only [δ_g]
      have hg1_ge1 : (1 : ℝ) ≤ ((g - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ g - 1)
      have : 0 ≤ Real.log ((g - 1 : ℕ) : ℝ) / Real.log (g : ℝ) :=
        div_nonneg (Real.log_nonneg hg1_ge1) hlogg_pos.le
      linarith
    set α_g : ℝ := 1 / (2 * (g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2)
    have hα_pos : 0 < α_g := by positivity
    set r : ℕ := g.primeFactors.card
    have hr_pos : 1 ≤ r := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
    set β : ℝ := min (α_g / 8) (δ_g / (4 * (r : ℝ)))
    have hβ_pos : 0 < β := lt_min (by positivity) (by positivity)
    have hβ_lt : β < 1 / (8 * (g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2) := by
      have h1 : α_g / 8 = 1 / (16 * (g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2) := by
        dsimp only [α_g]; ring
      have h2 : 1 / (16 * (g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2) <
          1 / (8 * (g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2) := by
        apply div_lt_div_of_pos_left zero_lt_one (by positivity)
        have : 0 < (g : ℝ) ^ 2 * (Real.log (g : ℝ)) ^ 2 := by positivity
        linarith
      linarith [min_le_left (α_g / 8) (δ_g / (4 * (r : ℝ)))]
    have h2rβ_le : 2 * (r : ℝ) * β ≤ δ_g / 2 := by
      have h1 : β ≤ δ_g / (4 * (r : ℝ)) := min_le_right _ _
      have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
      calc 2 * (r : ℝ) * β ≤ 2 * (r : ℝ) * (δ_g / (4 * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = δ_g / 2 := by field_simp [hr_rpos.ne']; ring
    have h2β_lt1 : 2 * β < 1 := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
      have h1 : 2 * β ≤ 2 * (r : ℝ) * β := by nlinarith only [hr1, hβ_pos]
      linarith only [h1, h2rβ_le, hδ_le1]
    obtain ⟨C₁, hC₁_pos, X₁, h_lem1⟩ := lem_smooth_exp_sqrt_log
    obtain ⟨C₂, hC₂_pos, h_lem2⟩ := lem_large_prime_sq_dvd
    obtain ⟨C_sm, hCsm_pos, X_sm, h_small_m⟩ := card_ellipsephic_small_m_le hg3 ha₀ ha₀g
    obtain ⟨C_lg, hClg_pos, X_lg, h_large_gcd⟩ :=
      card_ellipsephic_large_gcd_le hg3 hβ_pos hβ_lt h2β_lt1
    set c : ℝ := min (1 / 2) (min (δ_g / 4) (β / 2))
    have hc_pos : 0 < c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    set B : ℝ := max (1 / α_g)
      (max (((3 : ℕ).factorial : ℝ) / (δ_g / 4) ^ 3) (((7 : ℕ).factorial : ℝ) / (β / 2) ^ 7))
    set T : ℝ := max 100 (max B (max (Real.log (g : ℝ)) (12 / α_g)))
    set X₀ : ℝ := max (max X₁ X_sm) (max X_lg (Real.exp (T ^ 2)))
    set C : ℝ := C₁ + C₂ + C_sm + 4 * (g : ℝ) + C_lg * 8
    refine ⟨c, hc_pos, C, by positivity, X₀, fun x hx ↦ ?_⟩
    have hx_X₁ : X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hx_sm : X_sm ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hx_lg : X_lg ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    have hx_exp : Real.exp (T ^ 2) ≤ x :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_exp
    have hlog_ge : T ^ 2 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx_exp
      rwa [Real.log_exp] at this
    have hlog_nonneg : 0 ≤ Real.log x := le_trans (sq_nonneg T) hlog_ge
    set t : ℝ := Real.sqrt (Real.log x)
    have ht_ge_T : T ≤ t := by
      have hT0 : 0 ≤ T := by have : 100 ≤ T := le_max_left _ _; linarith only [this]
      rw [show T = Real.sqrt (T ^ 2) by rw [Real.sqrt_sq hT0]]
      exact Real.sqrt_le_sqrt hlog_ge
    have ht_100 : 100 ≤ t := le_trans (le_max_left _ _) ht_ge_T
    have ht_B : B ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_ge_T
    have ht_logg : Real.log (g : ℝ) ≤ t :=
      le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))) ht_ge_T
    have ht_12α : 12 / α_g ≤ t :=
      le_trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))) ht_ge_T
    set y : ℝ := Real.exp t
    have hy_ge2 : 2 ≤ y := by linarith only [ht_100, Real.add_one_le_exp t]
    have hy_le_x : y ≤ x := by
      have ht_le_log : t ≤ Real.log x := by
        have ht2 : t ^ 2 = Real.log x := Real.sq_sqrt hlog_nonneg
        nlinarith only [ht2, ht_100]
      calc y = Real.exp t := rfl
        _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr ht_le_log
        _ = x := Real.exp_log hx_pos
    have hx_ge2 : 2 ≤ x := le_trans hy_ge2 hy_le_x
    set y₁ : ℝ := y ^ (2 * (r : ℝ) * β)
    set k : ℕ := Nat.log g ⌊y⌋₊
    have hsplit := card_ellipsephic_five_way_split (g := g) (a₀ := a₀) (k := k) (x := x)
      (y := y) (y₁ := y₁) (α := α_g) hx_pos.le (by linarith only [hy_ge2])
    have hc_half : c ≤ 1 / 2 := min_le_left _ _
    have hc_one : c ≤ 1 := by linarith only [hc_half]
    have hS₁ : ((Nat.smoothUpToReal x y).card : ℝ) ≤ C₁ * x * Real.exp (-c * t) := by
      have h1 := h_lem1 x hx_X₁
      have hexp : Real.exp (-t / 2) ≤ Real.exp (-c * t) :=
        Real.exp_le_exp.mpr (by nlinarith only [hc_half, ht_100])
      exact h1.trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg hC₁_pos.le hx_pos.le))
    have hS₂ : (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ y < (n.maxPrimeFac : ℝ) ∧ n.maxPrimeFac ^ 2 ∣ n)).card : ℝ) ≤
        C₂ * x * Real.exp (-c * t) := by
      have h1 := h_lem2 x y hy_ge2 hy_le_x
      have hexp : Real.exp (-t) ≤ Real.exp (-c * t) :=
        Real.exp_le_exp.mpr (by nlinarith only [hc_one, ht_100])
      calc _ ≤ C₂ * x / y := h1
        _ = C₂ * x * Real.exp (-t) := by dsimp only [y]; rw [Real.exp_neg]; ring
        _ ≤ C₂ * x * Real.exp (-c * t) :=
            mul_le_mul_of_nonneg_left hexp (mul_nonneg hC₂_pos.le hx_pos.le)
    have hS₃ : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
        2 ≤ n ∧ ¬ n.Prime ∧ a₀ ∉ Nat.digits g (Nat.sumProperDivisors n) ∧
        ¬ n.maxPrimeFac ^ 2 ∣ n ∧ ((n / n.maxPrimeFac : ℕ) : ℝ) ≤ x ^ α_g)).card : ℝ) ≤
        C_sm * x * Real.exp (-c * t) := by
      have h1 := h_small_m x hx_sm
      have h2 := rpow_one_sub_le_mul_exp hx_pos hlog_nonneg hα_pos hc_one
        (le_trans (le_max_left _ _) ht_B)
      calc _ ≤ C_sm * x ^ (1 - α_g) := h1
        _ ≤ C_sm * (x * Real.exp (-c * t)) := mul_le_mul_of_nonneg_left h2 hCsm_pos.le
        _ = C_sm * x * Real.exp (-c * t) := by ring
    have hS₄ : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
        2 ≤ n ∧ ¬ n.Prime ∧ a₀ ∉ Nat.digits g (Nat.sumProperDivisors n) ∧
        y < (n.maxPrimeFac : ℝ) ∧ ¬ n.maxPrimeFac ^ 2 ∣ n ∧
        x ^ α_g < ((n / n.maxPrimeFac : ℕ) : ℝ) ∧
        (Nat.gcd (Nat.sumProperDivisors (n / n.maxPrimeFac)) (g ^ k) : ℝ) ≤ y₁)).card : ℝ) ≤
        4 * (g : ℝ) * x * Real.exp (-c * t) :=
      card_small_gcd_exp_bound hg3 ha₀g hx_ge2 hlog_nonneg hβ_pos
        ((min_le_right _ _).trans (min_le_left _ _)) h2rβ_le ht_100 ht_logg ht_12α
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht_B))
    have hS₅ : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
        2 ≤ n ∧ ¬ n.Prime ∧ y < (n.maxPrimeFac : ℝ) ∧ ¬ n.maxPrimeFac ^ 2 ∣ n ∧
        x ^ α_g < ((n / n.maxPrimeFac : ℕ) : ℝ) ∧
        y₁ < (Nat.gcd (Nat.sumProperDivisors (n / n.maxPrimeFac)) (g ^ k) : ℝ))).card : ℝ) ≤
        C_lg * 8 * x * Real.exp (-c * t) := by
      have hlg := h_large_gcd x k hx_lg
      have hlog_exp : (Real.log x + 1) ^ 3 / y ^ β ≤ 8 * Real.exp (-c * t) :=
        log_add_one_cube_div_rpow_le_exp hlog_nonneg hβ_pos
          ((min_le_right _ _).trans (min_le_right _ _)) (by linarith only [ht_100])
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht_B))
      calc _ ≤ C_lg * x * (Real.log x + 1) ^ 3 / y ^ β := hlg
        _ = C_lg * x * ((Real.log x + 1) ^ 3 / y ^ β) := by ring
        _ ≤ C_lg * x * (8 * Real.exp (-c * t)) :=
            mul_le_mul_of_nonneg_left hlog_exp (mul_nonneg hClg_pos.le hx_pos.le)
        _ = C_lg * 8 * x * Real.exp (-c * t) := by ring
    calc (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n ↦ 2 ≤ n ∧ ¬ n.Prime ∧ a₀ ∉ Nat.digits g (Nat.sumProperDivisors n))).card : ℝ)
        ≤ C₁ * x * Real.exp (-c * t) + C₂ * x * Real.exp (-c * t) +
            C_sm * x * Real.exp (-c * t) + 4 * (g : ℝ) * x * Real.exp (-c * t) +
            C_lg * 8 * x * Real.exp (-c * t) := by
          linarith only [hsplit, hS₁, hS₂, hS₃, hS₄, hS₅]
      _ = C * x * Real.exp (-c * t) := by dsimp only [C]; ring

end Papers.arxiv_2607_18981
