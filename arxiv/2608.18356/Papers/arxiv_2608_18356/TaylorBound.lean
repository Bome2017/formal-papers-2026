module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ataleshvara Bhargava, "Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem",
arXiv:2608.18356 (staged 2026-08-18), https://arxiv.org/abs/2608.18356. Original paper
copyright (c) 2026 Ataleshvara Bhargava, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/
public import Papers.arxiv_2608_18356.ArkhipovZhitkov
public import Papers.arxiv_2608_18356.CountingIntegral

import PaperLib.NumberTheory.Analytic.VinogradovMeanValue.Theorem
import Mathlib.Analysis.Calculus.Taylor

/-!
# Subinterval Taylor Mean Value Bound for Mixed Exponential Sums

Formalizes the subinterval Taylor-series mean value bound (`\label{lem:taylor}`) for mixed
real-exponent exponential polynomials from Ataleshvara Bhargava, *Mean Value Estimates for a
Real-Exponent Analogue of Waring's Problem* (`arXiv:2608.18356`,
`MeanValEstimates.tex`), combining counting-to-integral comparison,
mean-value Taylor expansion of $x^\theta$, Vinogradov's mean value theorem, and the
Arkhipov--Zhitkov linear-inequality bound.

## Main declarations

- `Papers.«arxiv-2608.18356».integral_mixedExpPoly_le_of_subinterval`: uniform mean value bound over
  $[-1, 1] \times [0, 1]^{u - 1}$ for
  `Papers.«arxiv-2608.18356».mixedExpPoly θ (u - 1) (intFinsetIoc a b)`
  across all subintervals $(a, b] \subseteq [X, 2X]$ of length $b - a \le C_1 X^{1/v}$, with
  constants $C > 0$ and $X_0 \ge 1$ independent of the endpoints $a, b$.
- `Papers.«arxiv-2608.18356».integral_mixedExpPoly_le_of_Icc_Ioc`: specialization to intervals
  $I = (X_0, X_0 + X_1] \cap \mathbb{Z}$ with $X \le X_0$, $X_0 + X_1 \le 2X$, and
  $c_1 X^{1/v} \le X_1 \le c_2 X^{1/v}$ ($0 < c_1 \le c_2$).

## Source correspondence

Corresponds to `MeanValEstimates.tex` (`arXiv:2608.18356`):
- `\label{lem:taylor}` (lines 627--674):
  `Papers.«arxiv-2608.18356».integral_mixedExpPoly_le_of_subinterval`,
  `Papers.«arxiv-2608.18356».integral_mixedExpPoly_le_of_Icc_Ioc`.

## Formalization notes

- In the proof of `\label{lem:taylor}` (`arXiv:2608.18356`, lines 642--659), the basepoint is
  written as $T = X_0$ while shifting integer variables $z_i = x_i - T$ into integer solutions in
  $[1, X_1 + 1] \cap \mathbb{Z}$; when $X_0 \notin \mathbb{Z}$, $x_i - X_0$ need not be an integer
  (resolved as on lines 422 and 531 of the source by taking $T = \lfloor a \rfloor$). Line 635 also
  prints $V_{r_0}^{n-1}(I; 1/2)$ with $n$ in place of $u$.
-/

@[expose] public section

namespace Papers.arxiv_2608_18356

open CircleMethod

/-! ### 1. Arithmetic, exponent, and Taylor-remainder helpers -/

private lemma taylor_order_props {θ : ℝ} (hθ : 3 < θ) {v r Mv : ℕ} (hv2 : 2 ≤ v)
    (hr : (Nat.ceil (θ * (1 - (v : ℝ)⁻¹)⁻¹) : ℝ) *
      ((Nat.ceil (θ * (1 - (v : ℝ)⁻¹)⁻¹) : ℝ) + 1) + 2 * (Mv : ℝ) ≤ 2 * (r : ℝ)) :
    let k : ℕ := ⌈θ * (1 - (v : ℝ)⁻¹)⁻¹⌉₊
    let r₀ : ℕ := r - Mv
    0 < (v : ℝ) ∧ 0 < 1 - (v : ℝ)⁻¹ ∧
      1 ≤ k ∧ θ * (1 - (v : ℝ)⁻¹)⁻¹ ≤ (k : ℝ) ∧
      θ - ((k : ℝ) + 1) * (1 - (v : ℝ)⁻¹) < 0 ∧
      Mv ≤ r ∧ 2 * r₀ = 2 * r - 2 * Mv ∧
      k * (k + 1) / 2 ≤ r₀ ∧ 1 ≤ r₀ := by
  intro k r₀
  have hv_ge2 : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv2
  have hv_pos : 0 < (v : ℝ) := by linarith
  have hvinv_pos : 0 < (v : ℝ)⁻¹ := inv_pos.mpr hv_pos
  have hvinv_le : (v : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact (inv_le_inv₀ hv_pos zero_lt_two).mpr hv_ge2
  have h1mv_pos : 0 < 1 - (v : ℝ)⁻¹ := by linarith
  have hk_ge : θ * (1 - (v : ℝ)⁻¹)⁻¹ ≤ (k : ℝ) := Nat.le_ceil _
  have hinv_ge1 : 1 ≤ (1 - (v : ℝ)⁻¹)⁻¹ := (one_le_inv₀ h1mv_pos).mpr (by linarith)
  have hθ_prod_gt : 3 < θ * (1 - (v : ℝ)⁻¹)⁻¹ := by
    calc (3 : ℝ) < θ := hθ
      _ = θ * 1 := (mul_one θ).symm
      _ ≤ θ * (1 - (v : ℝ)⁻¹)⁻¹ := mul_le_mul_of_nonneg_left hinv_ge1 (by linarith)
  have hk_ge1 : 1 ≤ k := by
    have hkR : (3 : ℝ) < (k : ℝ) := lt_of_lt_of_le hθ_prod_gt hk_ge
    have hk3 : 3 < k := by exact_mod_cast hkR
    omega
  have hrem_neg : θ - ((k : ℝ) + 1) * (1 - (v : ℝ)⁻¹) < 0 := by
    have h1 : θ = (θ * (1 - (v : ℝ)⁻¹)⁻¹) * (1 - (v : ℝ)⁻¹) := by
      rw [mul_assoc, inv_mul_cancel₀ h1mv_pos.ne', mul_one]
    have h2 : θ * (1 - (v : ℝ)⁻¹)⁻¹ < (k : ℝ) + 1 := by linarith
    have h3 : θ < ((k : ℝ) + 1) * (1 - (v : ℝ)⁻¹) := by
      rw [h1]; exact mul_lt_mul_of_pos_right h2 h1mv_pos
    linarith
  have hkk_pos : 0 < (k : ℝ) * ((k : ℝ) + 1) := by positivity
  have hMv_le_r : Mv ≤ r := by
    have hR : (Mv : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast hR
  have h2r₀ : 2 * r₀ = 2 * r - 2 * Mv := by dsimp [r₀]; omega
  have hcrit_le : k * (k + 1) / 2 ≤ r₀ := by
    have hr₀_cast : (r₀ : ℝ) = (r : ℝ) - (Mv : ℝ) := Nat.cast_sub hMv_le_r
    have htri_le : ((k * (k + 1) / 2 : ℕ) : ℝ) ≤ (r₀ : ℝ) := by
      rw [cast_mul_succ_div_two, hr₀_cast]; linarith
    exact_mod_cast htri_le
  have hcrit_ge1 : 1 ≤ k * (k + 1) / 2 := by
    have h2 : 2 ≤ k * (k + 1) := by nlinarith
    omega
  exact ⟨hv_pos, h1mv_pos, hk_ge1, hk_ge, hrem_neg, hMv_le_r, h2r₀, hcrit_le,
    hcrit_ge1.trans hcrit_le⟩

private lemma rpow_bound_on_interval {q T X : ℝ} (hX : 2 ≤ X) (hlo : X / 2 ≤ T) :
    ∀ ξ ∈ Set.Icc T (2 * X), ξ ^ q ≤ max (2 ^ (-q)) (2 ^ q) * X ^ q := by
  intro ξ hξ
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T := by linarith
  have hξ_lo : X / 2 ≤ ξ := hlo.trans hξ.1
  have hξ_pos : 0 < ξ := lt_of_lt_of_le hT_pos hξ.1
  rcases le_or_gt 0 q with hq | hq
  · calc ξ ^ q ≤ (2 * X) ^ q := Real.rpow_le_rpow hξ_pos.le hξ.2 hq
      _ = 2 ^ q * X ^ q := Real.mul_rpow zero_le_two hX_pos.le
      _ ≤ max (2 ^ (-q)) (2 ^ q) * X ^ q :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hX_pos.le _)
  · calc ξ ^ q ≤ (X / 2) ^ q := Real.rpow_le_rpow_of_nonpos (by positivity) hξ_lo hq.le
      _ = (2⁻¹ * X) ^ q := by ring_nf
      _ = (2⁻¹ : ℝ) ^ q * X ^ q := Real.mul_rpow (by positivity) hX_pos.le
      _ = 2 ^ (-q) * X ^ q := by
          rw [Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
      _ ≤ max (2 ^ (-q)) (2 ^ q) * X ^ q :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hX_pos.le _)

private lemma taylorWithinEval_rpow_eq {θ T x b : ℝ} (hT : 0 < T) (hb : x ≤ b)
    (htx : T ≤ x) (k : ℕ) :
    taylorWithinEval (fun t : ℝ ↦ t ^ θ) k (Set.Icc T b) T x =
      T ^ θ + ∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
        (x - T) ^ (j.val + 1) := by
  rcases eq_or_lt_of_le (htx.trans hb) with hTb | hTb
  · have hxT : x = T := le_antisymm (hb.trans_eq hTb.symm) htx
    subst hxT
    rw [taylorWithinEval_self]
    simp
  · rw [taylor_within_apply, Finset.sum_range_succ']
    have h0 : (((0 : ℕ).factorial : ℝ)⁻¹ * (x - T) ^ 0) •
        iteratedDerivWithin 0 (fun t : ℝ ↦ t ^ θ) (Set.Icc T b) T = T ^ θ := by
      simp
    rw [h0, add_comm, ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcont : ContDiffAt ℝ (j.val + 1) (fun t : ℝ ↦ t ^ θ) T :=
      Real.contDiffAt_rpow_const_of_ne hT.ne'
    have hderiv : iteratedDerivWithin (j.val + 1) (fun t : ℝ ↦ t ^ θ) (Set.Icc T b) T =
        ((j.val + 1).factorial : ℝ) * realBinom θ (j.val + 1) *
          T ^ (θ - ((j.val + 1 : ℕ) : ℝ)) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hTb) hcont
        (Set.left_mem_Icc.mpr hTb.le), iteratedDeriv_rpow_eq_factorial_mul_realBinom hT]
    rw [hderiv, smul_eq_mul]
    have hfac : (((j.val + 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp [hfac]

private lemma taylor_rpow_pointwise_bound {θ X T x Y : ℝ} (k : ℕ) (hX : 2 ≤ X)
    (hT_lo : X / 2 ≤ T) (hx_lo : T ≤ x) (hx_2X : x ≤ 2 * X) (hx_TY : x - T ≤ Y)
    (hY_nn : 0 ≤ Y) :
    ∃ R : ℝ,
      x ^ θ = T ^ θ +
        (∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
          (x - T) ^ (j.val + 1)) + R ∧
      |R| ≤ ((k + 1 : ℝ) * |realBinom θ (k + 1)| *
        max (2 ^ (-(θ - (k + 1 : ℝ)))) (2 ^ (θ - (k + 1 : ℝ)))) *
        X ^ (θ - (k + 1 : ℝ)) * Y ^ (k + 1) := by
  have hT_pos : 0 < T := by linarith
  let R : ℝ := x ^ θ - taylorWithinEval (fun t : ℝ ↦ t ^ θ) k (Set.Icc T x) T x
  refine ⟨R, ?_, ?_⟩
  · dsimp [R]
    rw [taylorWithinEval_rpow_eq hT_pos le_rfl hx_lo k]
    ring
  · rcases eq_or_lt_of_le hx_lo with hTx | hTx
    · subst hTx
      dsimp [R]
      rw [taylorWithinEval_self, sub_self, abs_zero]
      have hX_pos : 0 < X := by linarith
      positivity
    · let M : ℝ := ((k + 1).factorial : ℝ) * |realBinom θ (k + 1)| *
        max (2 ^ (-(θ - (k + 1 : ℝ)))) (2 ^ (θ - (k + 1 : ℝ))) * X ^ (θ - (k + 1 : ℝ))
      have hcd : ContDiffOn ℝ (k + 1) (fun t : ℝ ↦ t ^ θ) (Set.Icc T x) := fun y hy ↦ by
        have hy_pos : 0 < y := lt_of_lt_of_le hT_pos hy.1
        exact (Real.contDiffAt_rpow_const_of_ne hy_pos.ne').contDiffWithinAt
      have hderiv_bd : ∀ y ∈ Set.Icc T x,
          ‖iteratedDerivWithin (k + 1) (fun t : ℝ ↦ t ^ θ) (Set.Icc T x) y‖ ≤ M := by
        intro y hy
        have hy_pos : 0 < y := lt_of_lt_of_le hT_pos hy.1
        have hcont_y : ContDiffAt ℝ (k + 1) (fun t : ℝ ↦ t ^ θ) y :=
          Real.contDiffAt_rpow_const_of_ne hy_pos.ne'
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hTx) hcont_y hy,
          iteratedDeriv_rpow_eq_factorial_mul_realBinom hy_pos, Real.norm_eq_abs,
          abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
        have hy_Icc : y ∈ Set.Icc T (2 * X) := ⟨hy.1, hy.2.trans hx_2X⟩
        have hrpow := rpow_bound_on_interval (q := θ - ((k + 1 : ℕ) : ℝ)) hX hT_lo y hy_Icc
        dsimp [M]
        push_cast at hrpow ⊢
        calc (((k + 1).factorial : ℝ) * |realBinom θ (k + 1)|) * y ^ (θ - ((k : ℝ) + 1))
            ≤ (((k + 1).factorial : ℝ) * |realBinom θ (k + 1)|) *
                (max (2 ^ (-(θ - ((k : ℝ) + 1)))) (2 ^ (θ - ((k : ℝ) + 1))) *
                  X ^ (θ - ((k : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hrpow (by positivity)
          _ = ((k + 1).factorial : ℝ) * |realBinom θ (k + 1)| *
                max (2 ^ (-(θ - ((k : ℝ) + 1)))) (2 ^ (θ - ((k : ℝ) + 1))) *
                X ^ (θ - ((k : ℝ) + 1)) := by ring
      have htaylor := taylor_mean_remainder_bound hcd ⟨hx_lo, le_rfl⟩ hderiv_bd
      rw [Real.norm_eq_abs] at htaylor
      have hsub_le : (x - T) ^ (k + 1) ≤ Y ^ (k + 1) :=
        pow_le_pow_left₀ (by linarith) hx_TY (k + 1)
      have hM_nn : 0 ≤ M := by
        dsimp [M]
        have hX_pos : 0 < X := by linarith
        positivity
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      calc |R|
          ≤ M * (x - T) ^ (k + 1) / (k.factorial : ℝ) := htaylor
        _ ≤ M * Y ^ (k + 1) / (k.factorial : ℝ) := by gcongr
        _ = ((k + 1 : ℝ) * |realBinom θ (k + 1)| *
              max (2 ^ (-(θ - (k + 1 : ℝ)))) (2 ^ (θ - (k + 1 : ℝ)))) *
              X ^ (θ - (k + 1 : ℝ)) * Y ^ (k + 1) := by
            dsimp [M]
            rw [Nat.factorial_succ]
            push_cast
            field_simp [hfac_ne]

/-! ### 2. Subinterval counting reduction via Taylor, Vinogradov, and Arkhipov--Zhitkov -/

private lemma exists_large_cutoff_of_neg_exp {A η : ℝ} (hA : 0 ≤ A) (hη : η < 0) :
    ∃ X₁ ≥ (1 : ℝ), ∀ X : ℝ, X₁ ≤ X → A * X ^ η ≤ 1 / 2 := by
  let X₁ : ℝ := max 1 ((2 * A + 1) ^ ((-η)⁻¹))
  have hneg_pos : 0 < -η := neg_pos.mpr hη
  refine ⟨X₁, le_max_left _ _, fun X hX ↦ ?_⟩
  have hX1 : 1 ≤ X := (le_max_left _ _).trans hX
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hbase_le : (2 * A + 1) ^ ((-η)⁻¹) ≤ X := (le_max_right _ _).trans hX
  have hrpow_ge : 2 * A + 1 ≤ X ^ (-η) := by
    have h2A1_pos : 0 < 2 * A + 1 := by linarith
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg h2A1_pos.le _) hbase_le hneg_pos.le
    rw [← Real.rpow_mul h2A1_pos.le, inv_mul_cancel₀ hneg_pos.ne', Real.rpow_one] at hr
    exact hr
  have hinv_le : X ^ η ≤ (2 * A + 1)⁻¹ := by
    have heq : X ^ η = (X ^ (-η))⁻¹ := by rw [Real.rpow_neg hX_pos.le, inv_inv]
    rw [heq]
    exact inv_anti₀ (by linarith) hrpow_ge
  calc A * X ^ η
      ≤ A * (2 * A + 1)⁻¹ := mul_le_mul_of_nonneg_left hinv_le hA
    _ ≤ (1 / 2 : ℝ) * ((2 * A + 1) * (2 * A + 1)⁻¹) := by
        have hpos : 0 < (2 * A + 1)⁻¹ := inv_pos.mpr (by linarith)
        nlinarith
    _ = 1 / 2 := by rw [mul_inv_cancel₀ (by linarith), mul_one]

private lemma taylor_pair_sum_decomp {θ X T Y : ℝ} {r₀ k : ℕ} (hX : 2 ≤ X)
    (hT_lo : X / 2 ≤ T) (hY_nn : 0 ≤ Y) {x y : Fin r₀ → ℤ}
    (hx_lo : ∀ i, T ≤ (x i : ℝ)) (hx_2X : ∀ i, (x i : ℝ) ≤ 2 * X)
    (hx_TY : ∀ i, (x i : ℝ) - T ≤ Y)
    (hy_lo : ∀ i, T ≤ (y i : ℝ)) (hy_2X : ∀ i, (y i : ℝ) ≤ 2 * X)
    (hy_TY : ∀ i, (y i : ℝ) - T ≤ Y) :
    ∃ E : ℝ,
      (∑ i : Fin r₀, ((x i : ℝ) ^ θ - (y i : ℝ) ^ θ)) =
        (∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
          ∑ i : Fin r₀, (((x i : ℝ) - T) ^ (j.val + 1) - ((y i : ℝ) - T) ^ (j.val + 1))) + E ∧
      |E| ≤ 2 * (r₀ : ℝ) *
        (((k + 1 : ℝ) * |realBinom θ (k + 1)| *
          max (2 ^ (-(θ - (k + 1 : ℝ)))) (2 ^ (θ - (k + 1 : ℝ)))) *
          X ^ (θ - (k + 1 : ℝ)) * Y ^ (k + 1)) := by
  let B : ℝ := ((k + 1 : ℝ) * |realBinom θ (k + 1)| *
    max (2 ^ (-(θ - (k + 1 : ℝ)))) (2 ^ (θ - (k + 1 : ℝ)))) *
    X ^ (θ - (k + 1 : ℝ)) * Y ^ (k + 1)
  have hx_rem : ∀ i : Fin r₀, ∃ Rx : ℝ,
      (x i : ℝ) ^ θ = T ^ θ +
        (∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
          ((x i : ℝ) - T) ^ (j.val + 1)) + Rx ∧ |Rx| ≤ B :=
    fun i ↦ taylor_rpow_pointwise_bound k hX hT_lo (hx_lo i) (hx_2X i) (hx_TY i) hY_nn
  have hy_rem : ∀ i : Fin r₀, ∃ Ry : ℝ,
      (y i : ℝ) ^ θ = T ^ θ +
        (∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
          ((y i : ℝ) - T) ^ (j.val + 1)) + Ry ∧ |Ry| ≤ B :=
    fun i ↦ taylor_rpow_pointwise_bound k hX hT_lo (hy_lo i) (hy_2X i) (hy_TY i) hY_nn
  choose Rx hRx_eq hRx_bd using hx_rem
  choose Ry hRy_eq hRy_bd using hy_rem
  refine ⟨∑ i : Fin r₀, (Rx i - Ry i), ?_, ?_⟩
  · have hterm : ∀ i : Fin r₀, ((x i : ℝ) ^ θ - (y i : ℝ) ^ θ) =
        (∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
          (((x i : ℝ) - T) ^ (j.val + 1) - ((y i : ℝ) - T) ^ (j.val + 1))) + (Rx i - Ry i) := by
      intro i
      rw [hRx_eq i, hRy_eq i]
      have hsub : (∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
            ((x i : ℝ) - T) ^ (j.val + 1)) -
          (∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
            ((y i : ℝ) - T) ^ (j.val + 1)) =
          ∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
            (((x i : ℝ) - T) ^ (j.val + 1) - ((y i : ℝ) - T) ^ (j.val + 1)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  · calc |∑ i : Fin r₀, (Rx i - Ry i)|
        ≤ ∑ i : Fin r₀, |Rx i - Ry i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin r₀, (2 * B) := Finset.sum_le_sum fun i _ ↦ by
          linarith [abs_sub (Rx i) (Ry i), hRx_bd i, hRy_bd i]
      _ = 2 * (r₀ : ℝ) * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma mixedMomentDiagCount_subinterval_le {θ C₁ : ℝ} (hθ : 3 < θ) (hC₁ : 0 < C₁)
    {v r₀ n : ℕ} (hv2 : 2 ≤ v) (hvθ : (v : ℝ) ≤ θ) (hr₀1 : 1 ≤ r₀)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_ge : θ * (1 - (v : ℝ)⁻¹)⁻¹ ≤ (k : ℝ))
    (hrem_neg : θ - ((k : ℝ) + 1) * (1 - (v : ℝ)⁻¹) < 0)
    (hcrit : k * (k + 1) / 2 ≤ r₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ D > 0, ∃ X₀ ≥ (1 : ℝ), ∀ X : ℝ, X₀ ≤ X →
      ∀ a b : ℝ, X ≤ a → a ≤ b → b ≤ 2 * X → b - a ≤ C₁ * X ^ ((v : ℝ)⁻¹) →
        (mixedMomentDiagCount θ r₀ n (intFinsetIoc a b) (1 / 2) 0 : ℝ) ≤
          D * X ^ (2 * (r₀ : ℝ) / (v : ℝ) + ((v - 1 : ℝ) / 2) - θ + ε) := by
  have hv_ge2 : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv2
  have hv_pos : (0 : ℝ) < (v : ℝ) := by linarith
  have hεv : 0 < ε * (v : ℝ) := mul_pos hε hv_pos
  obtain ⟨Cv, hCv_pos, hCv⟩ :=
    vinogradovCountWithTarget_le_of_mean_value r₀ k hk1 hcrit hεv
  let c : Fin k → ℝ := fun j ↦ (2 * (C₁ + 1)) ^ (j.val + 1)
  have hc_pos : ∀ j : Fin k, 0 < c j := fun j ↦ by dsimp [c]; positivity
  obtain ⟨Caz, hCaz_pos, P₀, hP₀1, hCaz⟩ :=
    arkhipovZhitkov_card_le_inv_nat (by linarith : 1 < θ) hv2 hvθ hk_ge hc_pos
  let Krem : ℝ := 2 * (r₀ : ℝ) *
    (((k + 1 : ℝ) * |realBinom θ (k + 1)| *
      max (2 ^ (-(θ - (k + 1 : ℝ)))) (2 ^ (θ - (k + 1 : ℝ)))) * (C₁ + 1) ^ (k + 1))
  have hKrem_nn : 0 ≤ Krem := by dsimp [Krem]; positivity
  obtain ⟨X_rem, hX_rem1, hX_rem⟩ :=
    exists_large_cutoff_of_neg_exp hKrem_nn hrem_neg
  let X₀ : ℝ := max (max 2 (2 * P₀)) X_rem
  have hX₀_ge1 : 1 ≤ X₀ := by
    have : (2 : ℝ) ≤ X₀ := (le_max_left 2 (2 * P₀)).trans (le_max_left _ _)
    linarith
  let e_v : ℝ := (2 * (r₀ : ℝ)) - ((k * (k + 1) / 2 : ℕ) : ℝ) + ε * (v : ℝ)
  let e_az : ℝ := ((k : ℝ) * ((k : ℝ) + 1)) / (2 * (v : ℝ)) + (((v : ℝ) - 1) / 2) - θ
  have he_v_pos : 0 < e_v := by
    have hnat : k * (k + 1) / 2 ≤ 2 * r₀ := by omega
    have hcast : ((k * (k + 1) / 2 : ℕ) : ℝ) ≤ 2 * (r₀ : ℝ) := by exact_mod_cast hnat
    dsimp [e_v]; linarith
  let K_T : ℝ := max (2 ^ (-e_az)) (2 ^ e_az)
  have hK_T_pos : 0 < K_T := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let D : ℝ := Cv * (C₁ + 1) ^ e_v * Caz * (r₀ : ℝ) ^ k * K_T
  have hr₀_pos : 0 < (r₀ : ℝ) := by exact_mod_cast hr₀1
  have hD_pos : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD_pos, X₀, hX₀_ge1, fun X hX a b haX hab hb2X hlen ↦ ?_⟩
  have hX2 : 2 ≤ X := (le_max_left 2 (2 * P₀)).trans ((le_max_left _ _).trans hX)
  have hX_P₀ : 2 * P₀ ≤ X := (le_max_right 2 (2 * P₀)).trans ((le_max_left _ _).trans hX)
  have hX_rem_le : X_rem ≤ X := (le_max_right _ _).trans hX
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  let T : ℤ := ⌊a⌋
  let Y : ℝ := (C₁ + 1) * X ^ ((v : ℝ)⁻¹)
  have hX_inv_ge1 : 1 ≤ X ^ ((v : ℝ)⁻¹) := Real.one_le_rpow hX1 (by positivity)
  have hY_ge1 : 1 ≤ Y := by dsimp [Y]; nlinarith
  have hY_nn : 0 ≤ Y := by linarith
  have hT_le_a : (T : ℝ) ≤ a := Int.floor_le a
  have ha_lt_T1 : a < (T : ℝ) + 1 := Int.lt_floor_add_one a
  have hT_lo : X / 2 ≤ (T : ℝ) := by linarith
  have hT_hi2 : (T : ℝ) ≤ 2 * X := by linarith
  have hT_ge_P₀ : P₀ ≤ (T : ℝ) := by linarith
  have hT_pos : 0 < (T : ℝ) := by linarith
  have hX_le_2T : X ≤ 2 * (T : ℝ) := by linarith
  have hX_inv_le_2T : X ^ ((v : ℝ)⁻¹) ≤ 2 * (T : ℝ) ^ ((v : ℝ)⁻¹) := by
    have h2_inv : (2 : ℝ) ^ ((v : ℝ)⁻¹) ≤ 2 := by
      have hinv1 : (v : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hinv1
    calc X ^ ((v : ℝ)⁻¹)
        ≤ (2 * (T : ℝ)) ^ ((v : ℝ)⁻¹) := Real.rpow_le_rpow hX_pos.le hX_le_2T (by positivity)
      _ = (2 : ℝ) ^ ((v : ℝ)⁻¹) * (T : ℝ) ^ ((v : ℝ)⁻¹) := Real.mul_rpow zero_le_two hT_pos.le
      _ ≤ 2 * (T : ℝ) ^ ((v : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right h2_inv (Real.rpow_nonneg hT_pos.le _)
  have hY_le_T : Y ≤ 2 * (C₁ + 1) * (T : ℝ) ^ ((v : ℝ)⁻¹) := by
    dsimp [Y]
    calc (C₁ + 1) * X ^ ((v : ℝ)⁻¹)
        ≤ (C₁ + 1) * (2 * (T : ℝ) ^ ((v : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left hX_inv_le_2T (by positivity)
      _ = 2 * (C₁ + 1) * (T : ℝ) ^ ((v : ℝ)⁻¹) := by ring
  let I : Finset ℤ := intFinsetIoc a b
  let Sol := mixedMomentSolFinset θ r₀ r₀ n
    ((Fintype.piFinset fun _ : Fin r₀ ↦ I) ×ˢ (Fintype.piFinset fun _ : Fin r₀ ↦ I)) I (1 / 2) 0
  let AZ := arkhipovZhitkovSolFinset θ (v : ℝ)⁻¹ (T : ℝ) (r₀ : ℝ) k c
  let shiftPair : (Fin r₀ → ℤ) × (Fin r₀ → ℤ) → (Fin r₀ → ℤ) × (Fin r₀ → ℤ) :=
    fun p ↦ (fun i ↦ p.1 i - T, fun i ↦ p.2 i - T)
  let hMap : (Fin r₀ → ℤ) × (Fin r₀ → ℤ) → Fin k → ℤ :=
    fun p j ↦ ∑ i : Fin r₀, ((p.1 i - T) ^ (j.val + 1) - (p.2 i - T) ^ (j.val + 1))
  have hcoord_bounds : ∀ z ∈ I,
      1 ≤ z - T ∧ z - T ≤ (⌊Y⌋₊ : ℤ) ∧ (T : ℝ) ≤ (z : ℝ) ∧
        (z : ℝ) ≤ 2 * X ∧ (z : ℝ) - (T : ℝ) ≤ Y := by
    intro z hz
    rcases mem_intFinsetIoc.mp hz with ⟨haz, hzb⟩
    have hz_gt_T : (T : ℝ) < (z : ℝ) := lt_of_le_of_lt hT_le_a haz
    have hz_gt_int : T < z := Int.cast_lt.mp hz_gt_T
    have hz_ge1 : 1 ≤ z - T := by omega
    have hz_sub_le : (z : ℝ) - (T : ℝ) ≤ Y := by
      have h1 : (z : ℝ) - (T : ℝ) ≤ b - a + 1 := by linarith
      have h2 : b - a + 1 ≤ C₁ * X ^ ((v : ℝ)⁻¹) + 1 := by linarith
      have h3 : C₁ * X ^ ((v : ℝ)⁻¹) + 1 ≤ Y := by dsimp [Y]; nlinarith
      linarith
    have hz_nat_le : z - T ≤ (⌊Y⌋₊ : ℤ) := by
      have hnn : 0 ≤ z - T := by omega
      have htoNat : ((z - T).toNat : ℝ) ≤ Y := by
        have hcast : ((z - T).toNat : ℝ) = (z : ℝ) - (T : ℝ) := by
          have h1 : (((z - T).toNat : ℤ) : ℝ) = ((z - T : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hnn
          push_cast at h1; exact h1
        rw [hcast]; exact hz_sub_le
      have hfl : (z - T).toNat ≤ ⌊Y⌋₊ := (Nat.le_floor_iff hY_nn).mpr htoNat
      omega
    exact ⟨hz_ge1, hz_nat_le, hz_gt_T.le, hzb.trans hb2X, hz_sub_le⟩
  have h_in_AZ : ∀ p ∈ Sol, hMap p ∈ AZ := by
    intro p hp
    rw [mem_mixedMomentSolFinset_of_le le_rfl] at hp
    rcases hp with ⟨hpI, -, hδ, -⟩
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hpI
    have hx_b := fun i ↦ hcoord_bounds (p.1 i) (hpI.1 i)
    have hy_b := fun i ↦ hcoord_bounds (p.2 i) (hpI.2 i)
    rw [mem_arkhipovZhitkovSolFinset]
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hterm_le : ∀ i : Fin r₀,
          |(((p.1 i - T) ^ (j.val + 1) - (p.2 i - T) ^ (j.val + 1) : ℤ) : ℝ)| ≤
            Y ^ (j.val + 1) := by
        intro i
        have h1_nn : 0 ≤ (p.1 i : ℝ) - (T : ℝ) := sub_nonneg.mpr (hx_b i).2.2.1
        have h2_nn : 0 ≤ (p.2 i : ℝ) - (T : ℝ) := sub_nonneg.mpr (hy_b i).2.2.1
        have hp1_pow_nn : 0 ≤ ((p.1 i : ℝ) - (T : ℝ)) ^ (j.val + 1) := pow_nonneg h1_nn _
        have hp2_pow_nn : 0 ≤ ((p.2 i : ℝ) - (T : ℝ)) ^ (j.val + 1) := pow_nonneg h2_nn _
        have hp1_pow : ((p.1 i : ℝ) - (T : ℝ)) ^ (j.val + 1) ≤ Y ^ (j.val + 1) :=
          pow_le_pow_left₀ h1_nn (hx_b i).2.2.2.2 _
        have hp2_pow : ((p.2 i : ℝ) - (T : ℝ)) ^ (j.val + 1) ≤ Y ^ (j.val + 1) :=
          pow_le_pow_left₀ h2_nn (hy_b i).2.2.2.2 _
        push_cast
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      have hY_pow_le : Y ^ (j.val + 1) ≤ c j * (T : ℝ) ^ ((v : ℝ)⁻¹ * (j.val + 1 : ℝ)) := by
        calc Y ^ (j.val + 1)
            ≤ (2 * (C₁ + 1) * (T : ℝ) ^ ((v : ℝ)⁻¹)) ^ (j.val + 1) :=
              pow_le_pow_left₀ hY_nn hY_le_T _
          _ = c j * ((T : ℝ) ^ ((v : ℝ)⁻¹)) ^ (j.val + 1) := by dsimp [c]; rw [mul_pow]
          _ = c j * (T : ℝ) ^ ((v : ℝ)⁻¹ * (j.val + 1 : ℝ)) := by
              rw [← Real.rpow_natCast ((T : ℝ) ^ ((v : ℝ)⁻¹)) (j.val + 1),
                ← Real.rpow_mul hT_pos.le]
              push_cast; rfl
      calc |(hMap p j : ℝ)|
          = |∑ i : Fin r₀,
              (((p.1 i - T) ^ (j.val + 1) - (p.2 i - T) ^ (j.val + 1) : ℤ) : ℝ)| := by
            dsimp [hMap]; push_cast; rfl
        _ ≤ ∑ i : Fin r₀,
              |(((p.1 i - T) ^ (j.val + 1) - (p.2 i - T) ^ (j.val + 1) : ℤ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin r₀, Y ^ (j.val + 1) := Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = (r₀ : ℝ) * Y ^ (j.val + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (r₀ : ℝ) * (c j * (T : ℝ) ^ ((v : ℝ)⁻¹ * (j.val + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_left hY_pow_le (Nat.cast_nonneg _)
        _ = c j * (r₀ : ℝ) * (T : ℝ) ^ ((v : ℝ)⁻¹ * (j.val + 1 : ℝ)) := by ring
    · obtain ⟨E, hdecomp, hE_bd⟩ := taylor_pair_sum_decomp (k := k) hX2 hT_lo hY_nn
        (fun i ↦ (hx_b i).2.2.1) (fun i ↦ (hx_b i).2.2.2.1) (fun i ↦ (hx_b i).2.2.2.2)
        (fun i ↦ (hy_b i).2.2.1) (fun i ↦ (hy_b i).2.2.2.1) (fun i ↦ (hy_b i).2.2.2.2)
      have hE_half : |E| ≤ 1 / 2 := by
        have hY_pow : X ^ (θ - (k + 1 : ℝ)) * Y ^ (k + 1) =
            (C₁ + 1) ^ (k + 1) * X ^ (θ - ((k : ℝ) + 1) * (1 - (v : ℝ)⁻¹)) := by
          dsimp [Y]
          rw [mul_pow, ← Real.rpow_natCast (X ^ ((v : ℝ)⁻¹)) (k + 1), ← Real.rpow_mul hX_pos.le]
          calc X ^ (θ - (k + 1 : ℝ)) * ((C₁ + 1) ^ (k + 1) * X ^ ((v : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ)))
              = (C₁ + 1) ^ (k + 1) *
                  (X ^ (θ - (k + 1 : ℝ)) * X ^ ((v : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ))) := by ring
            _ = (C₁ + 1) ^ (k + 1) * X ^ (θ - ((k : ℝ) + 1) * (1 - (v : ℝ)⁻¹)) := by
                rw [← Real.rpow_add hX_pos]
                congr 2; push_cast; ring
        have hKrem_eq : 2 * (r₀ : ℝ) *
            (((k + 1 : ℝ) * |realBinom θ (k + 1)| *
              max (2 ^ (-(θ - (k + 1 : ℝ)))) (2 ^ (θ - (k + 1 : ℝ)))) *
              X ^ (θ - (k + 1 : ℝ)) * Y ^ (k + 1)) =
            Krem * X ^ (θ - ((k : ℝ) + 1) * (1 - (v : ℝ)⁻¹)) := by
          dsimp [Krem]; rw [mul_assoc _ (X ^ _), hY_pow]; ring
        exact (hE_bd.trans_eq hKrem_eq).trans (hX_rem X hX_rem_le)
      have hcast_hMap : ∀ j : Fin k, (hMap p j : ℝ) =
          ∑ i : Fin r₀, (((p.1 i : ℝ) - (T : ℝ)) ^ (j.val + 1) -
            ((p.2 i : ℝ) - (T : ℝ)) ^ (j.val + 1)) := by
        intro j; dsimp [hMap]; push_cast; rfl
      simp_rw [hcast_hMap]
      set L : ℝ := ∑ j : Fin k, realBinom θ (j.val + 1) * (T : ℝ) ^ (θ - (j.val + 1 : ℝ)) *
        ∑ i : Fin r₀, (((p.1 i : ℝ) - (T : ℝ)) ^ (j.val + 1) -
          ((p.2 i : ℝ) - (T : ℝ)) ^ (j.val + 1))
      have hL_lt1 : |L| < 1 := by
        have hsum_eq : ∑ i : Fin r₀, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ) = L + E := hdecomp
        have htri : |L| ≤ |L + E| + |E| := by
          simpa using abs_sub (L + E) E
        rw [← hsum_eq] at htri
        linarith
      have hr₀_ge1 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀1
      linarith
  have hfiber_le : ∀ h ∈ AZ,
      (Sol.filter fun p ↦ hMap p = h).card ≤ vinogradovCountWithTarget r₀ k Y h := by
    intro h _
    rw [vinogradovCountWithTarget_def]
    refine Finset.card_le_card_of_injOn shiftPair ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, mem_mixedMomentSolFinset_of_le le_rfl] at hp
      rcases hp with ⟨⟨hpI, -, -, -⟩, hh⟩
      rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hpI
      rw [Finset.mem_coe, mem_vinogradovSolFinset]
      refine ⟨fun i ↦ Finset.mem_Icc.mpr ⟨(hcoord_bounds _ (hpI.1 i)).1,
          (hcoord_bounds _ (hpI.1 i)).2.1⟩,
        fun i ↦ Finset.mem_Icc.mpr ⟨(hcoord_bounds _ (hpI.2 i)).1,
          (hcoord_bounds _ (hpI.2 i)).2.1⟩, fun j ↦ ?_⟩
      have hj := congr_fun hh j
      dsimp [hMap, shiftPair] at hj ⊢
      rw [Finset.sum_sub_distrib] at hj
      linarith
    · intro p _ q _ hpq
      have h1 := congr_arg Prod.fst hpq
      have h2 := congr_arg Prod.snd hpq
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · have hi := congr_fun h1 i; dsimp [shiftPair] at hi; omega
      · have hi := congr_fun h2 i; dsimp [shiftPair] at hi; omega
  have hcard_nat :
      mixedMomentDiagCount θ r₀ n I (1 / 2) 0 ≤
        ∑ h ∈ AZ, vinogradovCountWithTarget r₀ k Y h := by
    rw [mixedMomentDiagCount_def, mixedMomentIntervalCount_def, mixedMomentCount_def]
    change Sol.card ≤ _
    rw [Finset.card_eq_sum_card_fiberwise h_in_AZ]
    exact Finset.sum_le_sum hfiber_le
  have hcard_real :
      (mixedMomentDiagCount θ r₀ n I (1 / 2) 0 : ℝ) ≤
        (AZ.card : ℝ) * (Cv * Y ^ e_v) := by
    calc (mixedMomentDiagCount θ r₀ n I (1 / 2) 0 : ℝ)
        ≤ ∑ h ∈ AZ, (vinogradovCountWithTarget r₀ k Y h : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ ∑ _h ∈ AZ, (Cv * Y ^ e_v) := Finset.sum_le_sum fun h _ ↦ hCv Y hY_ge1 h
      _ = (AZ.card : ℝ) * (Cv * Y ^ e_v) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hr₀_ge1 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀1
  have hAZ_bd : (AZ.card : ℝ) ≤ Caz * (r₀ : ℝ) ^ k * K_T * X ^ e_az := by
    have h1 := hCaz (T : ℝ) hT_ge_P₀ (r₀ : ℝ) hr₀_ge1
    have hT_pow := rpow_bound_on_interval (q := e_az) hX2 hT_lo (T : ℝ) ⟨le_rfl, hT_hi2⟩
    calc (AZ.card : ℝ)
        ≤ Caz * (r₀ : ℝ) ^ k * (T : ℝ) ^ e_az := h1
      _ ≤ Caz * (r₀ : ℝ) ^ k * (K_T * X ^ e_az) :=
          mul_le_mul_of_nonneg_left hT_pow (by positivity)
      _ = Caz * (r₀ : ℝ) ^ k * K_T * X ^ e_az := by ring
  have hY_pow_eq : Y ^ e_v = (C₁ + 1) ^ e_v * X ^ (e_v / (v : ℝ)) := by
    dsimp [Y]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hX_pos.le _),
      ← Real.rpow_mul hX_pos.le, div_eq_inv_mul]
  have hexp_sum : e_az + e_v / (v : ℝ) =
      2 * (r₀ : ℝ) / (v : ℝ) + ((v - 1 : ℝ) / 2) - θ + ε := by
    dsimp [e_az, e_v]
    rw [cast_mul_succ_div_two]
    field_simp [hv_pos.ne']
    ring
  calc (mixedMomentDiagCount θ r₀ n I (1 / 2) 0 : ℝ)
      ≤ (AZ.card : ℝ) * (Cv * Y ^ e_v) := hcard_real
    _ ≤ (Caz * (r₀ : ℝ) ^ k * K_T * X ^ e_az) *
          (Cv * ((C₁ + 1) ^ e_v * X ^ (e_v / (v : ℝ)))) := by
        rw [← hY_pow_eq]
        exact mul_le_mul hAZ_bd le_rfl (by positivity) (by positivity)
    _ = D * (X ^ e_az * X ^ (e_v / (v : ℝ))) := by dsimp [D]; ring
    _ = D * X ^ (e_az + e_v / (v : ℝ)) := by rw [← Real.rpow_add hX_pos]
    _ = D * X ^ (2 * (r₀ : ℝ) / (v : ℝ) + ((v - 1 : ℝ) / 2) - θ + ε) := by rw [hexp_sum]

/-! ### 3. Main subinterval Taylor bounds (`\label{lem:taylor}`) -/

/-- **Uniform subinterval Taylor bound**:
for `θ > 3`, `C₁ > 0`, integers `2 ≤ v ≤ ⌊θ⌋` (written `(v : ℝ) ≤ θ`), `1 ≤ u ≤ v`, `r`, `Mv`,
and `ε > 0` satisfying `⌈θ * (1 - v⁻¹)⁻¹⌉₊ * (⌈θ * (1 - v⁻¹)⁻¹⌉₊ + 1) + 2 * Mv ≤ 2 * r`,
there exist constants `C > 0` and `X₀ ≥ 1` (independent of `a` and `b`) such that for every
`X ≥ X₀` and every subinterval `(a, b] ⊆ (X, 2X]` with `X ≤ a ≤ b ≤ 2 * X` and
`b - a ≤ C₁ * X ^ (v⁻¹)`, the `(2 * r - 2 * Mv)`-th mixed mean value of
`Papers.«arxiv-2608.18356».mixedExpPoly θ (u - 1) (intFinsetIoc a b)` over
`[-1, 1] × [0, 1]^(u - 1)` is at
most `C * X ^ (2 * r / v - 2 * Mv / v + (v - 1) / 2 - θ + ε)`. -/
theorem integral_mixedExpPoly_le_of_subinterval {θ C₁ : ℝ} (hθ : 3 < θ) (hC₁ : 0 < C₁)
    {v u r Mv : ℕ} (hv2 : 2 ≤ v) (hvθ : (v : ℝ) ≤ θ) (hu1 : 1 ≤ u) (huv : u ≤ v)
    (hr : (Nat.ceil (θ * (1 - (v : ℝ)⁻¹)⁻¹) : ℝ) *
      ((Nat.ceil (θ * (1 - (v : ℝ)⁻¹)⁻¹) : ℝ) + 1) + 2 * (Mv : ℝ) ≤ 2 * (r : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ X₀ ≥ (1 : ℝ), ∀ X : ℝ, X₀ ≤ X →
      ∀ a b : ℝ, X ≤ a → a ≤ b → b ≤ 2 * X → b - a ≤ C₁ * X ^ ((v : ℝ)⁻¹) →
        ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin (u - 1) ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ (u - 1) (intFinsetIoc a b) α β‖ ^ (2 * r - 2 * Mv) ≤
          C * X ^ (2 * (r : ℝ) / (v : ℝ) - 2 * (Mv : ℝ) / (v : ℝ) + ((v - 1 : ℝ) / 2) - θ + ε) := by
  have hv2' : 2 ≤ v := le_trans (by omega : 1 ≤ u) huv |>.trans_eq rfl |> fun _ ↦ hv2
  obtain ⟨hv_pos, -, hk1, hk_ge, hrem_neg, hMv_le_r, h2r₀, hcrit, hr₀1⟩ :=
    taylor_order_props hθ hv2' hr
  obtain ⟨D, hD_pos, X₀, hX₀, hD⟩ := mixedMomentDiagCount_subinterval_le hθ hC₁ hv2' hvθ hr₀1
    hk1 hk_ge hrem_neg hcrit (n := u - 1) hε
  refine ⟨(Real.pi ^ 2 / 2) * D, by positivity, X₀, hX₀, fun X hX a b haX hab hb2X hlen ↦ ?_⟩
  have hint := integral_Icc_one_le_mixedMomentDiagCount_half θ (r - Mv) (u - 1) (intFinsetIoc a b)
  rw [h2r₀] at hint
  have hcount := hD X hX a b haX hab hb2X hlen
  have hexp_eq :
      2 * ((r - Mv : ℕ) : ℝ) / (v : ℝ) + ((v - 1 : ℝ) / 2) - θ + ε =
        2 * (r : ℝ) / (v : ℝ) - 2 * (Mv : ℝ) / (v : ℝ) + ((v - 1 : ℝ) / 2) - θ + ε := by
    rw [Nat.cast_sub hMv_le_r]
    field_simp [hv_pos.ne']
  calc ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin (u - 1) ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ (u - 1) (intFinsetIoc a b) α β‖ ^ (2 * r - 2 * Mv)
      ≤ (Real.pi ^ 2 / 2) *
          (mixedMomentDiagCount θ (r - Mv) (u - 1) (intFinsetIoc a b) (1 / 2) 0 : ℝ) := hint
    _ ≤ (Real.pi ^ 2 / 2) *
          (D * X ^ (2 * ((r - Mv : ℕ) : ℝ) / (v : ℝ) + ((v - 1 : ℝ) / 2) - θ + ε)) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = (Real.pi ^ 2 / 2) * D *
          X ^ (2 * (r : ℝ) / (v : ℝ) - 2 * (Mv : ℝ) / (v : ℝ) + ((v - 1 : ℝ) / 2) - θ + ε) := by
        rw [hexp_eq]; ring

/-- **Subinterval Taylor bound for `(X₀, X₀ + X₁]` with `X₁ ≍ X ^ (1 / v)`**:
for `θ > 3`, `0 < c₁ ≤ c₂`, integers `2 ≤ v` with `(v : ℝ) ≤ θ`, `1 ≤ u ≤ v`, `r`, `Mv`, and `ε > 0`
satisfying `⌈θ * (1 - v⁻¹)⁻¹⌉₊ * (⌈θ * (1 - v⁻¹)⁻¹⌉₊ + 1) + 2 * Mv ≤ 2 * r`, there exist `C > 0`
and `X_min ≥ 1` (independent of `X₀` and `X₁`) such that whenever `X ≥ X_min`, `X ≤ X₀`,
`X₀ + X₁ ≤ 2 * X`, and `c₁ * X ^ (v⁻¹) ≤ X₁ ≤ c₂ * X ^ (v⁻¹)`, the `(2 * r - 2 * Mv)`-th mixed
mean value over `intFinsetIoc X₀ (X₀ + X₁)` is bounded by
`C * X ^ (2 * r / v - 2 * Mv / v + (v - 1) / 2 - θ + ε)`. -/
theorem integral_mixedExpPoly_le_of_Icc_Ioc {θ c₁ c₂ : ℝ} (hθ : 3 < θ) (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) {v u r Mv : ℕ} (hv2 : 2 ≤ v) (hvθ : (v : ℝ) ≤ θ) (hu1 : 1 ≤ u)
    (huv : u ≤ v)
    (hr : (Nat.ceil (θ * (1 - (v : ℝ)⁻¹)⁻¹) : ℝ) *
      ((Nat.ceil (θ * (1 - (v : ℝ)⁻¹)⁻¹) : ℝ) + 1) + 2 * (Mv : ℝ) ≤ 2 * (r : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ X_min ≥ (1 : ℝ), ∀ X : ℝ, X_min ≤ X →
      ∀ X₀ X₁ : ℝ, X ≤ X₀ → X₀ + X₁ ≤ 2 * X →
        c₁ * X ^ ((v : ℝ)⁻¹) ≤ X₁ → X₁ ≤ c₂ * X ^ ((v : ℝ)⁻¹) →
        ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin (u - 1) ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ (u - 1) (intFinsetIoc X₀ (X₀ + X₁)) α β‖ ^ (2 * r - 2 * Mv) ≤
          C * X ^ (2 * (r : ℝ) / (v : ℝ) - 2 * (Mv : ℝ) / (v : ℝ) + ((v - 1 : ℝ) / 2) - θ + ε) := by
  obtain ⟨C, hC, X_min, hX_min, hbound⟩ :=
    integral_mixedExpPoly_le_of_subinterval hθ (lt_of_lt_of_le hc₁ hc₁₂) hv2 hvθ hu1 huv hr hε
  refine ⟨C, hC, X_min, hX_min, fun X hX X₀ X₁ hX₀ hX₀₁ hc₁_le hc₂_le ↦ ?_⟩
  have hX₁_nn : 0 ≤ X₁ := le_trans (mul_nonneg hc₁.le (Real.rpow_nonneg (by linarith) _)) hc₁_le
  exact hbound X hX X₀ (X₀ + X₁) hX₀ (by linarith) hX₀₁ (by linarith)

end Papers.arxiv_2608_18356
