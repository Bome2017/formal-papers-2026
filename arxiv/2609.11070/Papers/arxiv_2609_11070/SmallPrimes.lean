module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Effective estimates for
   exponential sums with multiplicative coefficients", arXiv:2609.11070v1,
   https://arxiv.org/abs/2609.11070v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11070.Defs
public import Papers.arxiv_2609_11070.LogarithmicIdentity

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2609_11070.MontgomeryVaughanInput

/-!
# Coarse Near-Rational Bound and Small-Prime Bilinear Estimates

Effective coarse near-rational exponential sum estimates and small-prime bilinear sum bounds under
standard Lean axioms for Nicolas Robles, *Effective estimates for exponential sums with
multiplicative coefficients* (`arXiv:2609.11070`):

- Coarse near-rational exponential sum bound (`exists_coarse_near_rational_le`), combining
  Dirichlet approximation (`exists_rat_approx_le`) with the effective Montgomery–Vaughan minor-arc
  estimate (`exists_montgomery_vaughan_minor_arc_bound`).
- General small-prime bilinear sum estimate (`exists_small_primes_sum_general_le`) up to $Y \le
  \sqrt{N}$ when $N / Y \ge 16 D^2$, separating primes $p \nmid r$ from prime divisors $p \mid r$.
- Effective dyadic cutoff bound (`exists_small_primes_dyadic_cutoff_le`) at $Y =
  \mathrm{leastDyadicGe}(16 D^2)$ when $D \le (\log N)^3$, together with the uniform parameter
  bounds $Y < \sqrt{N}$, $N / Y \ge 16 D^2$, $Y < N / r$, and $r^2 < N$ beyond an explicit
  effective threshold.

## Main declarations

- `Papers.«arxiv-2609.11070».exists_coarse_near_rational_le`
- `Papers.«arxiv-2609.11070».exists_small_primes_sum_general_le`
- `Papers.«arxiv-2609.11070».exists_small_primes_dyadic_cutoff_le`

## Source correspondence

`mv_bachman_exp_sum.tex`:
- `\label{lem:coarse}`, `\label{eq:coarse}`: `exists_coarse_near_rational_le`.
- `\label{lem:small}`, `\label{eq:small-primes-general}`, `\label{eq:small-primes}`,
  `\label{eq:polynomial-cutoff}`, `\label{eq:uniform-parameters}`:
  `exists_small_primes_sum_general_le`, `exists_small_primes_dyadic_cutoff_le`.

-/

public section

namespace Papers.arxiv_2609_11070

open scoped Finset

/-! ### Coarse near-rational bound -/

/-- **Coarse near-rational exponential sum bound**: for every $A \ge 1$, there exists an effective
constant $C > 0$ depending only on $A$ such that for every $f \in \mathcal{F}_A$, coprime $b \in
\mathbb{Z}$ and $s \in \mathbb{N}$ ($s \ge 1$), and reals $x, \delta$ satisfying $x \ge 16 D_0^2$
with $H = \max(1, x |\delta|)$ and $D_0 = s H$,
$$|S_f(x, b/s + \delta)| \le C \left(\frac{x}{\log(2x)}
  + \frac{x (\log(2 D_0))^{3/2}}{\sqrt{D_0}}\right).$$ -/
theorem exists_coarse_near_rational_le {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > 0, ∀ ⦃f : ℕ → ℂ⦄ ⦃b : ℤ⦄ ⦃s : ℕ⦄ ⦃x δ : ℝ⦄,
      IsMontgomeryVaughanClass A f → 1 ≤ s → IsCoprime b (s : ℤ) →
      16 * ((s : ℝ) * max 1 (x * |δ|)) ^ 2 ≤ x →
      ‖multExpSum f x ((b : ℝ) / (s : ℝ) + δ)‖ ≤
        C * (x / Real.log (2 * x) +
          x * Real.log (2 * ((s : ℝ) * max 1 (x * |δ|))) ^ ((3 : ℝ) / 2) /
            Real.sqrt ((s : ℝ) * max 1 (x * |δ|))) := by
  obtain ⟨C_mv, hCmv_pos, hCmv⟩ := exists_montgomery_vaughan_minor_arc_bound hA
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  refine ⟨max (16 * A) (2 * C_mv), by positivity, fun {f b s x δ} hf hs1 hcop hx16 ↦ ?_⟩
  set H : ℝ := max 1 (x * |δ|)
  set D₀ : ℝ := (s : ℝ) * H
  set γ : ℝ := (b : ℝ) / (s : ℝ) + δ
  have hsR1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hs_pos : (0 : ℝ) < s := zero_lt_one.trans_le hsR1
  have hH1 : 1 ≤ H := le_max_left _ _
  have hD₀1 : 1 ≤ D₀ := one_le_mul_of_one_le_of_one_le hsR1 hH1
  have hD₀_pos : 0 < D₀ := zero_lt_one.trans_le hD₀1
  have hx_ge16 : 16 ≤ x := by nlinarith [one_le_pow₀ hD₀1 (n := 2)]
  have hx3 : 3 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hxlog_nn : 0 ≤ x / Real.log (2 * x) :=
    div_nonneg hx_pos.le (Real.log_nonneg (by linarith))
  have hterm2_nn : 0 ≤ x * Real.log (2 * D₀) ^ ((3 : ℝ) / 2) / Real.sqrt D₀ :=
    div_nonneg (mul_nonneg hx_pos.le (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _))
      (Real.sqrt_nonneg _)
  rcases lt_or_ge D₀ 16 with hD₀16 | hD₀16
  · have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2⁻¹)
      rw [Real.log_inv] at h; linarith
    have hlog_lb : (1 / 2 : ℝ) ≤ Real.log (2 * D₀) :=
      hlog2_ge.trans (Real.log_le_log two_pos (by linarith))
    have hrpow_lb : (1 / 4 : ℝ) ≤ Real.log (2 * D₀) ^ ((3 : ℝ) / 2) := by
      have h1 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) (by norm_num)
      exact h1.trans (Real.rpow_le_rpow (by positivity) hlog_lb (by positivity))
    have hsq_le : Real.sqrt D₀ ≤ 4 :=
      (Real.sqrt_le_left (by positivity)).mpr (by norm_num; linarith)
    have hsq_pos : 0 < Real.sqrt D₀ := Real.sqrt_pos.mpr hD₀_pos
    have hquot_lb : (1 / 16 : ℝ) ≤ Real.log (2 * D₀) ^ ((3 : ℝ) / 2) / Real.sqrt D₀ := by
      rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) / 4 by norm_num]
      exact div_le_div₀ (by positivity) hrpow_lb hsq_pos hsq_le
    have hx_le : x ≤ 16 * (x * Real.log (2 * D₀) ^ ((3 : ℝ) / 2) / Real.sqrt D₀) := by
      have hm := mul_le_mul_of_nonneg_left hquot_lb hx_pos.le
      rw [mul_one_div, ← mul_div_assoc] at hm; linarith
    have htriv := hf.norm_multExpSum_le (by linarith : 1 ≤ x) γ
    have hC_ge : 16 * A ≤ max (16 * A) (2 * C_mv) := le_max_left _ _
    calc ‖multExpSum f x γ‖
        ≤ A * x := htriv
      _ ≤ 16 * A * (x * Real.log (2 * D₀) ^ ((3 : ℝ) / 2) / Real.sqrt D₀) :=
          (mul_le_mul_of_nonneg_left hx_le hA_pos.le).trans_eq (by ring)
      _ ≤ 16 * A * (x / Real.log (2 * x) +
            x * Real.log (2 * D₀) ^ ((3 : ℝ) / 2) / Real.sqrt D₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ max (16 * A) (2 * C_mv) * (x / Real.log (2 * x) +
            x * Real.log (2 * D₀) ^ ((3 : ℝ) / 2) / Real.sqrt D₀) :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)
  · rcases eq_or_lt_of_le hH1 with hH_eq1 | hH_gt1
    · have hD₀_eq : D₀ = (s : ℝ) := by dsimp [D₀]; rw [← hH_eq1, mul_one]
      have hs2 : 2 ≤ (s : ℝ) := by linarith
      have hxδ : x * |δ| ≤ 1 := by
        have : max 1 (x * |δ|) = 1 := hH_eq1.symm
        exact (le_max_right 1 (x * |δ|)).trans_eq this
      have hs_sq_x : (s : ℝ) ^ 2 ≤ x := by rw [← hD₀_eq]; linarith
      have hδ_le : |γ - (b : ℝ) / (s : ℝ)| ≤ 1 / (s : ℝ) ^ 2 := by
        dsimp [γ]; rw [add_sub_cancel_left]
        exact ((le_div_iff₀' hx_pos).mpr hxδ).trans
          (one_div_le_one_div_of_le (by positivity) hs_sq_x)
      have hs_x_div : (s : ℝ) ≤ x / (s : ℝ) := (le_div_iff₀ hs_pos).mpr (by nlinarith)
      have hmv := hCmv hf hx3 hs2 hcop hδ_le le_rfl hs_x_div
      rw [← hD₀_eq, div_mul_eq_mul_div] at hmv
      have hC_ge : C_mv ≤ max (16 * A) (2 * C_mv) :=
        (by linarith : C_mv ≤ 2 * C_mv).trans (le_max_right _ _)
      exact hmv.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity))
    · have hxδ_gt1 : 1 < x * |δ| := by
        by_contra! hle
        have : H = 1 := max_eq_left hle
        linarith
      have hH_eq : H = x * |δ| := max_eq_right hxδ_gt1.le
      set Q : ℝ := 2 * x / D₀
      have hQ_ge : 32 ≤ Q := by
        dsimp [Q]; rw [le_div_iff₀ hD₀_pos]; nlinarith
      obtain ⟨c, t, hc_cop, ht1, htQ, hγc⟩ := exists_rat_approx_le (by linarith : 1 ≤ Q) γ
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
      have hne_frac : (b : ℝ) / (s : ℝ) ≠ (c : ℝ) / (t : ℝ) := fun heq ↦ by
        have hmulZ : b * (t : ℤ) = c * (s : ℤ) := by
          exact_mod_cast (div_eq_div_iff hs_pos.ne' ht_pos.ne').mp heq
        have hst : s = t := Nat.dvd_antisymm
          (Int.ofNat_dvd.mp (hcop.symm.dvd_of_dvd_mul_left ⟨c, by linarith⟩))
          (Int.ofNat_dvd.mp (hc_cop.symm.dvd_of_dvd_mul_left ⟨b, by linarith⟩))
        subst hst
        have hδ_le : |δ| ≤ 1 / ((s : ℝ) * Q) := by
          have hsub : γ - (c : ℝ) / (s : ℝ) = δ := by dsimp [γ]; linarith
          rwa [hsub] at hγc
        have hmul := mul_le_mul_of_nonneg_left hδ_le (by positivity : 0 ≤ (s : ℝ) * Q)
        have h1 : (s : ℝ) * Q * (1 / ((s : ℝ) * Q)) = 1 := by
          have hQ_pos : 0 < Q := by linarith
          field_simp [hs_pos.ne', hQ_pos.ne']
        have h2 : (s : ℝ) * Q * |δ| = 2 := by
          have hD₀_eq : D₀ = (s : ℝ) * (x * |δ|) := by dsimp [D₀]; rw [hH_eq]
          dsimp [Q]
          rw [hD₀_eq]
          have hδ_ne : |δ| ≠ 0 := (pos_of_mul_pos_right (zero_lt_one.trans hxδ_gt1) hx_pos.le).ne'
          field_simp [hs_pos.ne', hx_pos.ne', hδ_ne]
        linarith
      have hgap : 1 / ((s : ℝ) * (t : ℝ)) ≤ |(b : ℝ) / (s : ℝ) - (c : ℝ) / (t : ℝ)| := by
        have hmul_ne : b * (t : ℤ) ≠ (s : ℤ) * c := fun h ↦ hne_frac <| by
          rw [div_eq_div_iff hs_pos.ne' ht_pos.ne']
          have hR : (b : ℝ) * (t : ℝ) = (s : ℝ) * (c : ℝ) := by exact_mod_cast h
          linarith
        have habs : (1 : ℝ) ≤ |(b : ℝ) * (t : ℝ) - (s : ℝ) * (c : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmul_ne)
        rw [div_sub_div _ _ hs_pos.ne' ht_pos.ne', abs_div, abs_of_pos (mul_pos hs_pos ht_pos)]
        exact div_le_div_of_nonneg_right habs (mul_pos hs_pos ht_pos).le
      have htri : |(b : ℝ) / (s : ℝ) - (c : ℝ) / (t : ℝ)| ≤ |δ| + 1 / ((t : ℝ) * Q) := by
        rw [show (b : ℝ) / (s : ℝ) - (c : ℝ) / (t : ℝ) = (γ - (c : ℝ) / (t : ℝ)) + (-δ) by
          dsimp [γ]; ring]
        exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
      have ht_lb : x / (2 * D₀) ≤ (t : ℝ) := by
        have hQ_pos : 0 < Q := by linarith
        have hmul := mul_le_mul_of_nonneg_left (hgap.trans htri) (mul_pos hs_pos ht_pos).le
        have h1 : (s : ℝ) * (t : ℝ) * (1 / ((s : ℝ) * (t : ℝ))) = 1 := by
          field_simp [hs_pos.ne', ht_pos.ne']
        have h2 : (s : ℝ) * (t : ℝ) * (|δ| + 1 / ((t : ℝ) * Q)) =
            D₀ * (t : ℝ) / x + (s : ℝ) / Q := by
          have hD₀_eq : D₀ = (s : ℝ) * (x * |δ|) := by dsimp [D₀]; rw [hH_eq]
          rw [hD₀_eq]; field_simp [hs_pos.ne', ht_pos.ne', hx_pos.ne', hQ_pos.ne']
        have hsQ_le : (s : ℝ) / Q ≤ 1 / 32 := by
          dsimp [Q]
          rw [div_div_eq_mul_div, div_le_div_iff₀ (mul_pos two_pos hx_pos) (by positivity)]
          have hsD₀ : (s : ℝ) ≤ D₀ := le_mul_of_one_le_right hs_pos.le hH1
          nlinarith
        have hDt_x : 1 / 2 ≤ D₀ * (t : ℝ) / x := by linarith
        rw [div_le_iff₀ (mul_pos two_pos hD₀_pos)]
        have := (le_div_iff₀ hx_pos).mp hDt_x
        linarith
      set R₀ : ℝ := D₀ / 4
      have hR₀2 : 2 ≤ R₀ := by dsimp [R₀]; linarith
      have hR₀_le_t : R₀ ≤ (t : ℝ) := by
        refine le_trans ?_ ht_lb
        dsimp [R₀]
        rw [div_le_div_iff₀ four_pos (mul_pos two_pos hD₀_pos)]
        nlinarith
      have ht_le_xR₀ : (t : ℝ) ≤ x / R₀ :=
        htQ.trans (by
          dsimp [Q, R₀]
          rw [div_div_eq_mul_div]
          exact div_le_div_of_nonneg_right (by linarith) hD₀_pos.le)
      have hγc_sq : |γ - (c : ℝ) / (t : ℝ)| ≤ 1 / (t : ℝ) ^ 2 :=
        hγc.trans (one_div_le_one_div_of_le (sq_pos_of_pos ht_pos)
          (by rw [sq]; exact mul_le_mul_of_nonneg_left htQ ht_pos.le))
      have hmv := hCmv hf hx3 hR₀2 hc_cop hγc_sq hR₀_le_t ht_le_xR₀
      have hrhs_cmp : x / Real.sqrt R₀ * Real.log (2 * R₀) ^ ((3 : ℝ) / 2) ≤
          2 * (x * Real.log (2 * D₀) ^ ((3 : ℝ) / 2) / Real.sqrt D₀) := by
        have hsq : Real.sqrt R₀ = Real.sqrt D₀ / 2 := by
          dsimp [R₀]
          rw [Real.sqrt_div hD₀_pos.le,
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
        have hlog : Real.log (2 * R₀) ≤ Real.log (2 * D₀) :=
          Real.log_le_log (by positivity) (by dsimp [R₀]; linarith)
        have hrpow : Real.log (2 * R₀) ^ ((3 : ℝ) / 2) ≤ Real.log (2 * D₀) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (Real.log_nonneg (by dsimp [R₀]; linarith)) hlog (by positivity)
        have hsqD_pos : 0 < Real.sqrt D₀ := Real.sqrt_pos.mpr hD₀_pos
        rw [hsq, show x / (Real.sqrt D₀ / 2) * Real.log (2 * R₀) ^ ((3 : ℝ) / 2) =
          2 * (x * Real.log (2 * R₀) ^ ((3 : ℝ) / 2) / Real.sqrt D₀) by
          field_simp [hsqD_pos.ne']]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hx_pos.le) hsqD_pos.le)
          two_pos.le
      have hC_ge : 2 * C_mv ≤ max (16 * A) (2 * C_mv) := le_max_right _ _
      calc ‖multExpSum f x γ‖
          ≤ C_mv * (x / Real.log (2 * x) +
              2 * (x * Real.log (2 * D₀) ^ ((3 : ℝ) / 2) / Real.sqrt D₀)) :=
            hmv.trans (mul_le_mul_of_nonneg_left (by linarith) hCmv_pos.le)
        _ ≤ (2 * C_mv) * (x / Real.log (2 * x) +
              x * Real.log (2 * D₀) ^ ((3 : ℝ) / 2) / Real.sqrt D₀) := by nlinarith
        _ ≤ max (16 * A) (2 * C_mv) * (x / Real.log (2 * x) +
              x * Real.log (2 * D₀) ^ ((3 : ℝ) / 2) / Real.sqrt D₀) :=
            mul_le_mul_of_nonneg_right hC_ge (by positivity)

/-! ### Small-prime bilinear estimates and dyadic cutoff -/

private lemma sum_primeFactors_log_le_log {r : ℕ} (hr : 1 ≤ r) :
    ∑ p ∈ r.primeFactors, Real.log (p : ℝ) ≤ Real.log (r : ℝ) := by
  have hprod_le : (∏ p ∈ r.primeFactors, (p : ℝ)) ≤ (r : ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r))
  have hprod_pos : 0 < ∏ p ∈ r.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  rw [← Real.log_prod fun p hp ↦
    (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos).ne']
  exact Real.log_le_log hprod_pos hprod_le

/-- **General small-prime bilinear sum bound**: for every $A \ge 1$, there exists an effective
constant $C > 0$ depending only on $A$ such that for every $f \in \mathcal{F}_A$, real $N \ge 3$
($L = \log N$), coprime $a \in \mathbb{Z}$ and $r \in \mathbb{N}$ ($r \ge 1$), $\beta \in
\mathbb{R}$ ($B = \max(1, N |\beta|)$, $D = r B$), and real $2 \le Y \le \sqrt{N}$ satisfying
$N / Y \ge 16 D^2$,
$$\left|\sum_{p \le Y} f(p) S_f(N / p, p(a/r + \beta)) \log p\right|
  \le C N \left(\frac{\log(2Y)}{L}
    + \frac{(\log(2D))^{3/2} \log(2Y)}{\sqrt{D}}
    + \frac{(\log(2D))^{5/2}}{\sqrt{D}}\right).$$ -/
theorem exists_small_primes_sum_general_le {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > 0, ∀ ⦃f : ℕ → ℂ⦄ ⦃N Y : ℝ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄,
      IsMontgomeryVaughanClass A f → 3 ≤ N → 1 ≤ r → IsCoprime a (r : ℤ) →
      2 ≤ Y → Y ≤ Real.sqrt N →
      16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ N / Y →
      ‖∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
          f p * multExpSum f (N / (p : ℝ)) ((p : ℝ) * ((a : ℝ) / (r : ℝ) + β)) *
            (Real.log (p : ℝ) : ℂ)‖ ≤
        C * N * (Real.log (2 * Y) / Real.log N +
          Real.log (2 * ((r : ℝ) * max 1 (N * |β|))) ^ ((3 : ℝ) / 2) *
            Real.log (2 * Y) / Real.sqrt ((r : ℝ) * max 1 (N * |β|)) +
          Real.log (2 * ((r : ℝ) * max 1 (N * |β|))) ^ ((5 : ℝ) / 2) /
            Real.sqrt ((r : ℝ) * max 1 (N * |β|))) := by
  obtain ⟨C_c, hCc_pos, hCc⟩ := exists_coarse_near_rational_le hA
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  refine ⟨24 * A * C_c, by positivity, fun {f N Y a r β} hf hN3 hr1 hcop hY2 hYsq hNY ↦ ?_⟩
  set L : ℝ := Real.log N
  set B : ℝ := max 1 (N * |β|)
  set D : ℝ := (r : ℝ) * B
  set α : ℝ := (a : ℝ) / (r : ℝ) + β
  set P_Y : Finset ℕ := (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime
  have hN_pos : 0 < N := by linarith
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hY_pos : 0 < Y := by linarith
  have hrR1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr_pos : 0 < (r : ℝ) := zero_lt_one.trans_le hrR1
  have hB1 : 1 ≤ B := le_max_left _ _
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hrR1 hB1
  have hD_pos : 0 < D := zero_lt_one.trans_le hD1
  have hsqD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hlog2D_pos : 0 < Real.log (2 * D) := Real.log_pos (by linarith)
  have hpt : ∀ p ∈ P_Y,
      ‖f p * multExpSum f (N / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ)‖ ≤
        A * C_c * N * (2 * (Real.log (p : ℝ) / (p : ℝ)) / L +
          (if p ∣ r then
            Real.log (2 * D) ^ ((3 : ℝ) / 2) / Real.sqrt D * Real.log (p : ℝ)
          else
            Real.log (2 * D) ^ ((3 : ℝ) / 2) / Real.sqrt D *
              (Real.log (p : ℝ) / (p : ℝ)))) := fun p hp_mem ↦ by
    obtain ⟨hp_Icc, hp_pr⟩ := Finset.mem_filter.mp hp_mem
    have hp1 : 1 ≤ p := hp_pr.one_le
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp1
    have hpY : (p : ℝ) ≤ Y := (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_Icc).2).trans
      (Nat.floor_le hY_pos.le)
    have hpsqN : (p : ℝ) ≤ Real.sqrt N := hpY.trans hYsq
    set x : ℝ := N / (p : ℝ)
    have hx_ge_NY : N / Y ≤ x := div_le_div_of_nonneg_left hN_pos.le hp_pos hpY
    have hx_ge_sq : Real.sqrt N ≤ x := by
      have h1 : N / Real.sqrt N ≤ x := div_le_div_of_nonneg_left hN_pos.le hp_pos hpsqN
      have hsqN : N / Real.sqrt N = Real.sqrt N := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hN_pos).ne', Real.mul_self_sqrt hN_pos.le]
      rwa [hsqN] at h1
    have hlog2x : L / 2 ≤ Real.log (2 * x) := by
      have hN_le : N ≤ (2 * x) ^ (2 : ℕ) := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg N) hx_ge_sq 2
        rw [Real.sq_sqrt hN_pos.le] at hsq
        nlinarith
      have h1 : Real.log N ≤ 2 * Real.log (2 * x) :=
        (Real.log_le_log hN_pos hN_le).trans_eq (by rw [Real.log_pow]; push_cast; rfl)
      dsimp [L]; linarith
    have ht1 : x / Real.log (2 * x) ≤ 2 * N * (1 / (p : ℝ)) / L := by
      calc x / Real.log (2 * x)
          ≤ x / (L / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hlog2x
        _ = 2 * N * (1 / (p : ℝ)) / L := by dsimp [x]; field_simp [hp_pos.ne', hL_pos.ne']
    set d_p : ℕ := p.gcd r
    have hd_pos : 1 ≤ d_p := Nat.gcd_pos_of_pos_right p hr1
    set s : ℕ := r / d_p
    have hs1 : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd hr1 (Nat.gcd_dvd_right p r)) hd_pos
    set b_p : ℤ := ((p / d_p : ℕ) : ℤ) * a
    have hb_cop : IsCoprime b_p (s : ℤ) :=
      IsCoprime.mul_left (Nat.isCoprime_iff_coprime.mpr (Nat.coprime_div_gcd_div_gcd hd_pos))
        (hcop.of_isCoprime_of_dvd_right
          (by rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right p r)]
              exact Int.ofNat_dvd.mpr (dvd_mul_left s d_p)))
    have hphase_eq : (p : ℝ) * α = (b_p : ℝ) / (s : ℝ) + (p : ℝ) * β := by
      have hd_ne : (d_p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp_mul : (d_p : ℝ) * ((p / d_p : ℕ) : ℝ) = (p : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left p r)
      have hr_mul : (d_p : ℝ) * (s : ℝ) = (r : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right p r)
      have hb_p_cast : (b_p : ℝ) = ((p / d_p : ℕ) : ℝ) * (a : ℝ) := by
        rw [show b_p = Nat.cast (p / d_p) * a from rfl, Int.cast_mul, Int.cast_natCast]
      rw [show α = (a : ℝ) / (r : ℝ) + β from rfl, hb_p_cast, mul_add, ← hp_mul, ← hr_mul]
      field_simp [hd_ne, hs_ne]
    have hH_eq : max 1 (x * |(p : ℝ) * β|) = B := by
      dsimp [x, B]
      rw [abs_mul, abs_of_pos hp_pos]
      congr 1; field_simp [hp_pos.ne']
    set D₀ : ℝ := (s : ℝ) * B
    have hD₀_eq : D₀ = D / (d_p : ℝ) := by
      have hr_mul : (d_p : ℝ) * (s : ℝ) = (r : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right p r)
      have hd_ne : (d_p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [D₀, D]; rw [← hr_mul]; field_simp [hd_ne]
    have hD₀_le_D : D₀ ≤ D := by
      rw [hD₀_eq]; exact div_le_self hD_pos.le (by exact_mod_cast hd_pos)
    have h16D₀ : 16 * ((s : ℝ) * max 1 (x * |(p : ℝ) * β|)) ^ 2 ≤ x := by
      rw [hH_eq]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by dsimp [D₀]; positivity) hD₀_le_D 2) (by positivity)).trans
        (hNY.trans hx_ge_NY)
    have hc := hCc hf hs1 hb_cop h16D₀
    rw [← hphase_eq, hH_eq] at hc
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogp_nn]
    have hfp : ‖f p‖ ≤ A := hf.norm_prime_le hp_pr
    have hprod_le : ‖f p‖ * ‖multExpSum f x ((p : ℝ) * α)‖ * Real.log (p : ℝ) ≤
        A * C_c * ((x / Real.log (2 * x) +
          x * Real.log (2 * D₀) ^ ((3 : ℝ) / 2) / Real.sqrt D₀) * Real.log (p : ℝ)) := by
      have hm := mul_le_mul hfp hc (norm_nonneg _) hA_pos.le
      exact (mul_le_mul_of_nonneg_right hm hlogp_nn).trans_eq (by ring)
    rw [mul_assoc (A * C_c) N]
    refine hprod_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    by_cases hpr : p ∣ r
    · simp only [hpr, ↓reduceIte]
      have hdp_eq : d_p = p := Nat.gcd_eq_left hpr
      have hsqD₀ : Real.sqrt D₀ = Real.sqrt D / Real.sqrt (p : ℝ) := by
        rw [hD₀_eq, hdp_eq, Real.sqrt_div hD_pos.le]
      have hD₀1 : 1 ≤ D₀ := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hs1) hB1
      have hlog2D₀_nn : 0 ≤ Real.log (2 * D₀) := Real.log_nonneg (by linarith)
      have hlog_cmp : Real.log (2 * D₀) ^ ((3 : ℝ) / 2) ≤ Real.log (2 * D) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hlog2D₀_nn (Real.log_le_log (by linarith) (by linarith)) (by positivity)
      have ht2 : x * Real.log (2 * D₀) ^ ((3 : ℝ) / 2) / Real.sqrt D₀ ≤
          N * (Real.log (2 * D) ^ ((3 : ℝ) / 2) / Real.sqrt D) := by
        have hsqp_ge1 : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp1)
        have hsqp_le_p : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
          nlinarith [Real.sq_sqrt hp_pos.le, hsqp_ge1]
        have hxp : x * Real.sqrt (p : ℝ) ≤ N := by
          dsimp [x]; rw [div_mul_eq_mul_div, div_le_iff₀ hp_pos]
          exact mul_le_mul_of_nonneg_left hsqp_le_p hN_pos.le
        rw [hsqD₀, show x * Real.log (2 * D₀) ^ ((3 : ℝ) / 2) / (Real.sqrt D / Real.sqrt (p : ℝ)) =
          (x * Real.sqrt (p : ℝ)) * Real.log (2 * D₀) ^ ((3 : ℝ) / 2) / Real.sqrt D by
          field_simp [hsqD_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne']]
        exact (div_le_div_of_nonneg_right
          (mul_le_mul hxp hlog_cmp (Real.rpow_nonneg hlog2D₀_nn _) hN_pos.le)
          hsqD_pos.le).trans_eq (by ring)
      have h1 := mul_le_mul_of_nonneg_right ht1 hlogp_nn
      have h2 := mul_le_mul_of_nonneg_right ht2 hlogp_nn
      linarith [show (2 * N * (1 / (p : ℝ)) / L) * Real.log (p : ℝ) =
        N * (2 * (Real.log (p : ℝ) / (p : ℝ)) / L) by ring,
        show (N * (Real.log (2 * D) ^ ((3 : ℝ) / 2) / Real.sqrt D)) * Real.log (p : ℝ) =
          N * (Real.log (2 * D) ^ ((3 : ℝ) / 2) / Real.sqrt D * Real.log (p : ℝ)) by ring]
    · simp only [hpr, ↓reduceIte]
      have hdp_eq : d_p = 1 := (hp_pr.coprime_iff_not_dvd.mpr hpr).gcd_eq_one
      have hD₀_D : D₀ = D := by rw [hD₀_eq, hdp_eq, Nat.cast_one, div_one]
      rw [hD₀_D]
      have h1 := mul_le_mul_of_nonneg_right ht1 hlogp_nn
      linarith [show (2 * N * (1 / (p : ℝ)) / L) * Real.log (p : ℝ) =
        N * (2 * (Real.log (p : ℝ) / (p : ℝ)) / L) by ring,
        show (x * Real.log (2 * D) ^ ((3 : ℝ) / 2) / Real.sqrt D) * Real.log (p : ℝ) =
          N * (Real.log (2 * D) ^ ((3 : ℝ) / 2) / Real.sqrt D * (Real.log (p : ℝ) / (p : ℝ))) by
          dsimp [x]; ring]
  have hmert := sum_prime_log_div_le (x := Y) (by linarith)
  have hdiv_sum : ∑ p ∈ P_Y,
      (if p ∣ r then Real.log (p : ℝ) else 0) ≤ Real.log (2 * D) := by
    rw [← Finset.sum_filter]
    have hsub_pf : P_Y.filter (· ∣ r) ⊆ r.primeFactors := fun p hp ↦ by
      obtain ⟨hp_PY, hpr⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp_PY).2, hpr, by omega⟩
    calc ∑ p ∈ P_Y.filter (· ∣ r), Real.log (p : ℝ)
        ≤ ∑ p ∈ r.primeFactors, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_pf fun p _ _ ↦ Real.log_natCast_nonneg p
      _ ≤ Real.log (r : ℝ) := sum_primeFactors_log_le_log hr1
      _ ≤ Real.log (2 * D) := Real.log_le_log hr_pos (by dsimp [D]; nlinarith)
  have hndiv_sum : ∑ p ∈ P_Y,
      (if p ∣ r then (0 : ℝ) else Real.log (p : ℝ) / (p : ℝ)) ≤ 12 * Real.log (2 * Y) := by
    refine (Finset.sum_le_sum fun p _ ↦ ?_).trans hmert
    split_ifs with hpr
    · exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    · exact le_rfl
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
  rw [← Finset.mul_sum]
  have hsum_inner : ∑ p ∈ P_Y, (2 * (Real.log (p : ℝ) / (p : ℝ)) / L +
        (if p ∣ r then
          Real.log (2 * D) ^ ((3 : ℝ) / 2) / Real.sqrt D * Real.log (p : ℝ)
        else
          Real.log (2 * D) ^ ((3 : ℝ) / 2) / Real.sqrt D *
            (Real.log (p : ℝ) / (p : ℝ)))) ≤
      24 * (Real.log (2 * Y) / L +
        Real.log (2 * D) ^ ((3 : ℝ) / 2) * Real.log (2 * Y) / Real.sqrt D +
        Real.log (2 * D) ^ ((5 : ℝ) / 2) / Real.sqrt D) := by
    have hsplit : ∑ p ∈ P_Y, (2 * (Real.log (p : ℝ) / (p : ℝ)) / L +
          (if p ∣ r then
            Real.log (2 * D) ^ ((3 : ℝ) / 2) / Real.sqrt D * Real.log (p : ℝ)
          else
            Real.log (2 * D) ^ ((3 : ℝ) / 2) / Real.sqrt D *
              (Real.log (p : ℝ) / (p : ℝ)))) =
        (2 / L) * (∑ p ∈ P_Y, Real.log (p : ℝ) / (p : ℝ)) +
          (Real.log (2 * D) ^ ((3 : ℝ) / 2) / Real.sqrt D) *
            (∑ p ∈ P_Y, if p ∣ r then Real.log (p : ℝ) else 0) +
          (Real.log (2 * D) ^ ((3 : ℝ) / 2) / Real.sqrt D) *
            (∑ p ∈ P_Y, if p ∣ r then (0 : ℝ) else Real.log (p : ℝ) / (p : ℝ)) := by
      simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
      rw [add_assoc]; congr 1
      · refine Finset.sum_congr rfl fun p _ ↦ by ring
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hpr : p ∣ r <;> simp [hpr]
    rw [hsplit]
    have hrpow52 : (Real.log (2 * D) ^ ((3 : ℝ) / 2) / Real.sqrt D) * Real.log (2 * D) =
        Real.log (2 * D) ^ ((5 : ℝ) / 2) / Real.sqrt D := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add_one hlog2D_pos.ne']; norm_num
    have hs1 := mul_le_mul_of_nonneg_left hmert (by positivity : 0 ≤ 2 / L)
    have hs2 := (mul_le_mul_of_nonneg_left hdiv_sum
      (by positivity : 0 ≤ Real.log (2 * D) ^ ((3 : ℝ) / 2) / Real.sqrt D)).trans_eq hrpow52
    have hs3 := mul_le_mul_of_nonneg_left hndiv_sum
      (by positivity : 0 ≤ Real.log (2 * D) ^ ((3 : ℝ) / 2) / Real.sqrt D)
    have hnn1 : 0 ≤ Real.log (2 * Y) / L := div_nonneg (Real.log_nonneg (by linarith)) hL_pos.le
    have hnn2 : 0 ≤ Real.log (2 * D) ^ ((3 : ℝ) / 2) * Real.log (2 * Y) / Real.sqrt D :=
      div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) hsqD_pos.le
    have hnn3 : 0 ≤ Real.log (2 * D) ^ ((5 : ℝ) / 2) / Real.sqrt D := by positivity
    linarith [show (2 / L) * (12 * Real.log (2 * Y)) = 24 * (Real.log (2 * Y) / L) by ring,
      show (Real.log (2 * D) ^ ((3 : ℝ) / 2) / Real.sqrt D) * (12 * Real.log (2 * Y)) =
        12 * (Real.log (2 * D) ^ ((3 : ℝ) / 2) * Real.log (2 * Y) / Real.sqrt D) by ring]
  exact (mul_le_mul_of_nonneg_left hsum_inner (by positivity)).trans_eq (by ring)

private lemma log_two_mul_rpow_five_halves_div_sqrt_le {D : ℝ} (hD : 1 ≤ D) :
    Real.log (2 * D) ^ ((5 : ℝ) / 2) / Real.sqrt D ≤ 250 := by
  have hD_pos : 0 < D := zero_lt_one.trans_le hD
  have h2D_pos : 0 < 2 * D := by positivity
  set u : ℝ := (2 * D) ^ ((1 : ℝ) / 5)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos h2D_pos _
  have hu5 : u ^ (5 : ℕ) = 2 * D := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul h2D_pos.le]; norm_num
  have hlog_le : Real.log (2 * D) ≤ 5 * u := by
    rw [← hu5, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hrpow_le : Real.log (2 * D) ^ ((5 : ℝ) / 2) ≤ 250 * Real.sqrt D := by
    have hlu_nn : 0 ≤ Real.log (2 * D) := Real.log_nonneg (by linarith)
    have h5_rpow : (5 : ℝ) ^ ((5 : ℝ) / 2) ≤ 125 := by
      rw [show (125 : ℝ) = (5 : ℝ) ^ (3 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hu_rpow : u ^ ((5 : ℝ) / 2) = Real.sqrt 2 * Real.sqrt D := by
      dsimp [u]
      rw [← Real.rpow_mul h2D_pos.le, show (1 : ℝ) / 5 * (5 / 2) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul two_pos.le]
    have hsq2_le : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left two_pos.le).mpr (by norm_num)
    calc Real.log (2 * D) ^ ((5 : ℝ) / 2)
        ≤ (5 * u) ^ ((5 : ℝ) / 2) := Real.rpow_le_rpow hlu_nn hlog_le (by positivity)
      _ = (5 : ℝ) ^ ((5 : ℝ) / 2) * (Real.sqrt 2 * Real.sqrt D) := by
          rw [Real.mul_rpow (by positivity) hu_pos.le, hu_rpow]
      _ ≤ 125 * (2 * Real.sqrt D) :=
          mul_le_mul h5_rpow (mul_le_mul_of_nonneg_right hsq2_le (Real.sqrt_nonneg _))
            (by positivity) (by positivity)
      _ = 250 * Real.sqrt D := by ring
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hD_pos)).mpr hrpow_le

/-- **Effective dyadic small-prime cutoff bound and uniform parameter regime**: for every $A \ge 1$,
there exist an effective absolute threshold $N_0 \ge 3$ and an effective constant $C > 0$ depending
only on $A$ such that for every $f \in \mathcal{F}_A$, every real $N \ge N_0$ ($L = \log N$), and
all $a \in \mathbb{Z}$, $r \in \mathbb{N}$ ($r \ge 1$), $\beta \in \mathbb{R}$ with $\gcd(a, r) =
1$ and $D = r \max(1, N |\beta|) \le L^3$, setting $Y = \mathrm{leastDyadicGe}(16 D^2)$ yields
$$Y < \sqrt{N}, \qquad 16 D^2 \le \frac{N}{Y}, \qquad Y < \frac{N}{r}, \qquad r^2 < N,$$
and
$$\left|\sum_{p \le Y} f(p) S_f(N / p, p(a/r + \beta)) \log p\right| \le C N.$$ -/
theorem exists_small_primes_dyadic_cutoff_le {A : ℝ} (hA : 1 ≤ A) :
    ∃ N₀ ≥ 3, ∃ C > 0, ∀ ⦃f : ℕ → ℂ⦄ ⦃N : ℝ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄,
      IsMontgomeryVaughanClass A f → N₀ ≤ N → 1 ≤ r → IsCoprime a (r : ℤ) →
      ((r : ℝ) * max 1 (N * |β|)) ≤ Real.log N ^ 3 →
      let D : ℝ := (r : ℝ) * max 1 (N * |β|)
      let Y : ℝ := (leastDyadicGe (16 * D ^ 2) : ℝ)
      Y < Real.sqrt N ∧ 16 * D ^ 2 ≤ N / Y ∧ Y < N / (r : ℝ) ∧ (r : ℝ) ^ 2 < N ∧
        ‖∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
            f p * multExpSum f (N / (p : ℝ)) ((p : ℝ) * ((a : ℝ) / (r : ℝ) + β)) *
              (Real.log (p : ℝ) : ℂ)‖ ≤ C * N := by
  obtain ⟨C_gen, hCgen_pos, hCgen⟩ := exists_small_primes_sum_general_le hA
  set N₀ : ℝ := (1024 * (24 : ℝ) ^ (12 : ℕ) + 1) ^ (2 : ℕ)
  have hN₀3 : 3 ≤ N₀ := by dsimp [N₀]; norm_num
  refine ⟨N₀, hN₀3, 1800 * C_gen, by positivity, fun {f N a r β} hf hN hr1 hcop hDL3 ↦ ?_⟩
  intro D Y
  have hN3 : 3 ≤ N := hN₀3.trans hN
  have hN_pos : 0 < N := by linarith
  set L : ℝ := Real.log N
  have hL1 : 1 ≤ L := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2⁻¹)
      rw [Real.log_inv] at h; linarith
    have hlog4_ge : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith
    have hN4 : 4 ≤ N := le_trans (by dsimp [N₀]; norm_num) hN
    exact hlog4_ge.trans (Real.log_le_log four_pos hN4)
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hrR1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr_pos : 0 < (r : ℝ) := zero_lt_one.trans_le hrR1
  have hB1 : 1 ≤ max 1 (N * |β|) := le_max_left _ _
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hrR1 hB1
  have hr_le_D : (r : ℝ) ≤ D := le_mul_of_one_le_right hr_pos.le hB1
  have hr_le_L3 : (r : ℝ) ≤ L ^ 3 := hr_le_D.trans hDL3
  have hY_ge : 16 * D ^ 2 ≤ Y := le_leastDyadicGe (by positivity)
  have hY_lt : Y < 32 * D ^ 2 := by
    have h1 := leastDyadicGe_lt_two_mul (X := 16 * D ^ 2) (by nlinarith)
    dsimp [Y]; linarith
  have hY16 : 16 ≤ Y := by nlinarith [one_le_pow₀ hD1 (n := 2)]
  have hY_pos : 0 < Y := by linarith
  have h1024_L12 : 1024 * L ^ 12 < N := by
    set u : ℝ := N ^ ((1 : ℝ) / 24)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hN_pos _
    have hu24 : u ^ (24 : ℕ) = N := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
    have hL_le : L ≤ 24 * u := by
      dsimp [L]; rw [← hu24, Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos hu_pos]
    have hL12_le : L ^ (12 : ℕ) ≤ (24 : ℝ) ^ (12 : ℕ) * Real.sqrt N := by
      have hu12 : u ^ (12 : ℕ) = Real.sqrt N := by
        dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
          show (1 : ℝ) / 24 * (12 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      calc L ^ (12 : ℕ) ≤ (24 * u) ^ (12 : ℕ) := pow_le_pow_left₀ hL_pos.le hL_le 12
        _ = (24 : ℝ) ^ (12 : ℕ) * Real.sqrt N := by rw [mul_pow, hu12]
    have hsqN_gt : 1024 * (24 : ℝ) ^ (12 : ℕ) < Real.sqrt N := by
      have h1 : 1024 * (24 : ℝ) ^ (12 : ℕ) + 1 ≤ Real.sqrt N := by
        simpa [N₀, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1024 * 24 ^ 12 + 1)] using
          Real.sqrt_le_sqrt hN
      linarith
    calc 1024 * L ^ 12 ≤ 1024 * ((24 : ℝ) ^ (12 : ℕ) * Real.sqrt N) := by linarith
      _ = (1024 * (24 : ℝ) ^ (12 : ℕ)) * Real.sqrt N := by ring
      _ < Real.sqrt N * Real.sqrt N := mul_lt_mul_of_pos_right hsqN_gt (Real.sqrt_pos.mpr hN_pos)
      _ = N := Real.mul_self_sqrt hN_pos.le
  have hD2_L6 : D ^ 2 ≤ L ^ 6 :=
    (pow_le_pow_left₀ (by positivity) hDL3 2).trans_eq (by ring)
  have hY_lt_sqN : Y < Real.sqrt N := by
    have hY_32L6 : Y < 32 * L ^ 6 := lt_of_lt_of_le hY_lt (by linarith)
    have h32L6_sq : (32 * L ^ 6) ^ 2 < N := by
      calc (32 * L ^ 6) ^ 2 = 1024 * L ^ 12 := by ring
        _ < N := h1024_L12
    exact hY_32L6.trans ((Real.lt_sqrt (by positivity)).mpr h32L6_sq)
  have hNY_16D2 : 16 * D ^ 2 ≤ N / Y := by
    rw [le_div_iff₀ hY_pos]
    have hD4_L12 : D ^ 4 ≤ L ^ 12 :=
      (pow_le_pow_left₀ (by positivity) hDL3 4).trans_eq (by ring)
    have hmul : 16 * D ^ 2 * Y < 512 * D ^ 4 := by
      calc 16 * D ^ 2 * Y < 16 * D ^ 2 * (32 * D ^ 2) :=
            mul_lt_mul_of_pos_left hY_lt (by positivity)
        _ = 512 * D ^ 4 := by ring
    linarith [pow_pos hL_pos 12]
  have hY_lt_Nr : Y < N / (r : ℝ) := by
    rw [lt_div_iff₀ hr_pos]
    have hrD2_L9 : (r : ℝ) * D ^ 2 ≤ L ^ 9 :=
      (mul_le_mul hr_le_L3 hD2_L6 (by positivity) (by positivity)).trans_eq (by ring)
    have hL9_L12 : L ^ 9 ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by omega)
    calc Y * (r : ℝ) < (32 * D ^ 2) * (r : ℝ) := mul_lt_mul_of_pos_right hY_lt hr_pos
      _ = 32 * ((r : ℝ) * D ^ 2) := by ring
      _ ≤ 32 * L ^ 12 := by linarith
      _ < N := by linarith [pow_pos hL_pos 12]
  have hr2_lt_N : (r : ℝ) ^ 2 < N := by
    have hr2_L6 : (r : ℝ) ^ 2 ≤ L ^ 6 :=
      (pow_le_pow_left₀ hr_pos.le hr_le_L3 2).trans_eq (by ring)
    have hL6_L12 : L ^ 6 ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by omega)
    linarith [pow_pos hL_pos 12]
  refine ⟨hY_lt_sqN, hNY_16D2, hY_lt_Nr, hr2_lt_N, ?_⟩
  have hgen := hCgen hf hN3 hr1 hcop (by linarith : 2 ≤ Y) hY_lt_sqN.le hNY_16D2
  have hlog2Y_D : Real.log (2 * Y) ≤ 6 * Real.log (2 * D) := by
    have h2Y_pow : 2 * Y ≤ (2 * D) ^ (6 : ℕ) := by
      have hD2_D6 : D ^ 2 ≤ D ^ 6 := pow_le_pow_right₀ hD1 (by omega)
      calc 2 * Y ≤ 64 * D ^ 2 := by linarith
        _ ≤ 64 * D ^ 6 := by linarith
        _ = (2 * D) ^ (6 : ℕ) := by ring
    exact (Real.log_le_log (by positivity) h2Y_pow).trans_eq (by rw [Real.log_pow]; norm_num)
  have hlog2Y_L : Real.log (2 * Y) / L ≤ 12 := by
    rw [div_le_iff₀ hL_pos]
    have h2Y_L6 : 2 * Y ≤ (2 * L) ^ (6 : ℕ) := by
      calc 2 * Y ≤ 64 * D ^ 2 := by linarith
        _ ≤ 64 * L ^ 6 := by linarith
        _ = (2 * L) ^ (6 : ℕ) := by ring
    have hl1 : Real.log (2 * Y) ≤ 6 * Real.log (2 * L) :=
      (Real.log_le_log (by positivity) h2Y_L6).trans_eq (by rw [Real.log_pow]; norm_num)
    have hl2 : Real.log (2 * L) ≤ 2 * L :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    linarith
  have hd_52 := log_two_mul_rpow_five_halves_div_sqrt_le hD1
  have hd_mid : Real.log (2 * D) ^ ((3 : ℝ) / 2) * Real.log (2 * Y) / Real.sqrt D ≤ 1500 := by
    have hlog2D_pos : 0 < Real.log (2 * D) := Real.log_pos (by linarith)
    have hnum : Real.log (2 * D) ^ ((3 : ℝ) / 2) * Real.log (2 * Y) ≤
        6 * Real.log (2 * D) ^ ((5 : ℝ) / 2) := by
      calc Real.log (2 * D) ^ ((3 : ℝ) / 2) * Real.log (2 * Y)
          ≤ Real.log (2 * D) ^ ((3 : ℝ) / 2) * (6 * Real.log (2 * D)) :=
            mul_le_mul_of_nonneg_left hlog2Y_D (by positivity)
        _ = 6 * (Real.log (2 * D) ^ ((3 : ℝ) / 2) * Real.log (2 * D)) := by ring
        _ = 6 * Real.log (2 * D) ^ ((5 : ℝ) / 2) := by
            rw [← Real.rpow_add_one hlog2D_pos.ne']; norm_num
    calc Real.log (2 * D) ^ ((3 : ℝ) / 2) * Real.log (2 * Y) / Real.sqrt D
        ≤ (6 * Real.log (2 * D) ^ ((5 : ℝ) / 2)) / Real.sqrt D :=
          div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
      _ = 6 * (Real.log (2 * D) ^ ((5 : ℝ) / 2) / Real.sqrt D) := by ring
      _ ≤ 1500 := by linarith
  calc ‖∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
        f p * multExpSum f (N / (p : ℝ)) ((p : ℝ) * ((a : ℝ) / (r : ℝ) + β)) *
          (Real.log (p : ℝ) : ℂ)‖
      ≤ C_gen * N * (12 + 1500 + 250) :=
        hgen.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ ≤ 1800 * C_gen * N := by nlinarith

end Papers.arxiv_2609_11070
