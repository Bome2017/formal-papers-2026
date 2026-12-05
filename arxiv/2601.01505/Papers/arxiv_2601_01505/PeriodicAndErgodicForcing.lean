module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Ioffredi, Stefano Marmi, Matteo
   Tanzi, "Chaos and Synchronization in Financial Leverages Dynamics: Modeling Systemic Risk
   with Coupled Unimodal Maps", arXiv:2601.01505 (v2), https://arxiv.org/abs/2601.01505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Papers.arxiv_2601_01505.ForcingDynamics

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.BirkhoffSum.Maximal
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Probability.Ergodic.CondExpProjection

/-!
# Periodic Attractor Basin Convergence and Ergodic Frequency of Visit

This module formalizes the remaining two analytical skew-product theorems of Section 3.3.1 and
`anc/Supplementary_Material.pdf` (Theorems 6 and 9) of Ioffredi, Marmi,
and Tanzi (`arXiv:2601.01505v2`), proved unconditionally under standard Lean axioms:

1. **Periodic attractor basin convergence (`main.tex`, line 537;
   `anc/Supplementary_Material.pdf`, Theorem 6)**:
   `periodic_forcing_of_tendsto_periodicOrbit` proves that if $y_0 \in I$ lies in the basin of
   attraction of a periodic point $\varphi \in I$ of $T$ of period $p > 0$
   ($|T^n(y_0) - T^n(\varphi)| \to 0$), then lifting $\varphi$ to its $p$-periodic bi-infinite
   orbit $\pmb{\eta}_\varphi \in \hat{I}$ with $(\pmb{\eta}_\varphi)_0 = \varphi$, every initial
   leverage $x_0 \in [1, \infty)$ converges asymptotically to
   $n \mapsto x(\hat{T}^n(\pmb{\eta}_\varphi))$.
2. **Ergodic frequency-of-visit lower bound (`main.tex`, line 570;
   `anc/Supplementary_Material.pdf`, Theorem 9)**:
   `partialFiberResponse` defines the $N$-step partial fiber response $P_N(y) = f^N_y(1)$,
   `partialFiberResponse_eq_geom` establishes its geometric series formula, and
   `ergodic_frequency_of_visit_ge` proves via Birkhoff's pointwise ergodic theorem that for an
   ergodic probability measure $\mu$ on $I$ and any measurable $J' \subseteq \mathbb{R}$ whose
   $\varepsilon$-neighborhood lies in $B$, there exists $N_0$ such that for all $N \ge N_0$,
   $\mu$-almost every $y_0 \in I$, and every $x_0 \ge 1$, the lower asymptotic visit frequency of
   $f^k_{y_0}(x_0)$ to $B$ is bounded below by $\mu(P_N^{-1}(J'))$.

## Main declarations

- `periodic_forcing_of_tendsto_periodicOrbit`: Theorem 4 full basin-convergence form.
- `partialFiberResponse`, `partialFiberResponse_def`, `partialFiberResponse_eq_geom`: $N$-step
  truncated fiber response map and geometric expansion.
- `ergodic_frequency_of_visit_ge`: ergodic frequency-of-visit lower bound.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.01505v2`), lines 537 and
570, and `anc/Supplementary_Material.pdf`, Theorems 6 and 9.

## Formalization notes

- None.
-/

namespace Papers.arxiv_2601_01505

open Filter Topology MeasureTheory

public section

/-! ### Exact $w = x^{-2}$ Reduction and Uniform Contraction Helpers -/

private lemma fiberIter_congr (p : ModelParams) {ω₁ : ℝ} {ζ₁ ζ₂ : ℤ → ℝ} {n : ℕ}
    (h : ∀ m : ℕ, m < n → ζ₁ (m : ℤ) = ζ₂ (m : ℤ)) (x : ℝ) :
    fiberIter p ω₁ ζ₁ n x = fiberIter p ω₁ ζ₂ n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fiberIter_succ, fiberIter_succ, ih fun m hm ↦ h m (Nat.lt_succ_of_lt hm),
      h n (Nat.lt_succ_self n)]

private lemma fiberIter_eq_rpow_sum (p : ModelParams) {ω₁ : ℝ} (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1)
    {ζ : ℤ → ℝ} {k : ℕ} (hζ : ∀ m : ℕ, m < k → ζ (m : ℤ) < 1 + p.γ)
    {x : ℝ} (hx : 0 < x) :
    fiberIter p ω₁ ζ k x =
      (ω₁ ^ k / x ^ 2 +
        (1 - ω₁) *
          ∑ i ∈ Finset.range k, forcingCoeff p (ζ ((k : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i) ^
        (-(1 / 2 : ℝ)) := by
  induction k with
  | zero =>
    simp only [fiberIter_zero, pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    rw [one_div, Real.inv_rpow (sq_nonneg x), ← Real.rpow_neg (sq_nonneg x),
      ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
    norm_num
  | succ k ih =>
    have hζ_k : ∀ m : ℕ, m < k → ζ (m : ℤ) < 1 + p.γ := fun m hm ↦ hζ m (Nat.lt_succ_of_lt hm)
    set S : ℝ := ω₁ ^ k / x ^ 2 +
      (1 - ω₁) * ∑ i ∈ Finset.range k, forcingCoeff p (ζ ((k : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i
    have hS_pos : 0 < S := by
      have hterm1 : 0 ≤ ω₁ ^ k / x ^ 2 := div_nonneg (pow_nonneg hω0 k) (sq_nonneg x)
      cases k with
      | zero => simpa [S] using div_pos one_pos (sq_pos_of_pos hx)
      | succ m =>
        have hnn : ∀ i ∈ Finset.range (m + 1),
            0 ≤ forcingCoeff p (ζ (((m + 1 : ℕ) : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i := fun i hi ↦ by
          have hi_lt : i < m + 1 := Finset.mem_range.mp hi
          have hidx : ((m + 1 : ℕ) : ℤ) - 1 - (i : ℤ) = ((m - i : ℕ) : ℤ) := by omega
          have hdm : 0 < 1 + p.γ - ζ (((m + 1 : ℕ) : ℤ) - 1 - (i : ℤ)) := by
            rw [hidx]; exact sub_pos.mpr (hζ_k (m - i) (by omega))
          rw [forcingCoeff_def]
          exact mul_nonneg (div_nonneg (by positivity [p.hγ, p.hα, p.hSigma]) (sq_nonneg _))
            (pow_nonneg hω0 i)
        have h0_le := Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.succ_pos m))
        have h0_pos : 0 < forcingCoeff p (ζ (m : ℤ)) := by
          rw [forcingCoeff_def]
          positivity [p.hγ, p.hα, p.hSigma, sub_pos.mpr (hζ_k m (Nat.lt_succ_self m))]
        have h0_eq : forcingCoeff p (ζ (((m + 1 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ))) * ω₁ ^ 0 =
            forcingCoeff p (ζ (m : ℤ)) := by simp
        exact add_pos_of_nonneg_of_pos hterm1
          (mul_pos (sub_pos.mpr hω1) (lt_of_lt_of_le h0_pos (h0_eq ▸ h0_le)))
    have hinv_sq : 1 / (fiberIter p ω₁ ζ k x) ^ 2 = S := by
      rw [ih hζ_k, one_div, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hS_pos.le,
        ← Real.rpow_neg hS_pos.le]
      norm_num
    rw [fiberIter_succ, fiberMap_eq_forcingCoeff, div_eq_mul_one_div, hinv_sq]
    congr 1
    have hsum_split : ∑ i ∈ Finset.range (k + 1),
        forcingCoeff p (ζ (((k + 1 : ℕ) : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i =
        (∑ i ∈ Finset.range k,
          forcingCoeff p (ζ ((k : ℤ) - 1 - (i : ℤ))) * (ω₁ * ω₁ ^ i)) +
          forcingCoeff p (ζ (k : ℤ)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, pow_zero, mul_one]
      have h0_idx : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      rw [h0_idx]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_idx : (k : ℤ) - ((i : ℤ) + 1) = (k : ℤ) - 1 - (i : ℤ) := by ring
      rw [hi_idx, pow_succ']
    have hpull : ∑ i ∈ Finset.range k,
        forcingCoeff p (ζ ((k : ℤ) - 1 - (i : ℤ))) * (ω₁ * ω₁ ^ i) =
        ω₁ * ∑ i ∈ Finset.range k, forcingCoeff p (ζ ((k : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_split, hpull, pow_succ']
    dsimp [S]
    ring

private lemma abs_rpow_neg_half_sub_le {c u v : ℝ} (hc : 0 < c) (hcu : c ≤ u) (hcv : c ≤ v) :
    |u ^ (-(1 / 2 : ℝ)) - v ^ (-(1 / 2 : ℝ))| ≤ (2 * (Real.sqrt c) ^ 3)⁻¹ * |u - v| := by
  have hu : 0 < u := lt_of_lt_of_le hc hcu
  have hv : 0 < v := lt_of_lt_of_le hc hcv
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hur : u ^ (-(1 / 2 : ℝ)) = (Real.sqrt u)⁻¹ := by
    rw [Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
  have hvr : v ^ (-(1 / 2 : ℝ)) = (Real.sqrt v)⁻¹ := by
    rw [Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow]
  have hid : (Real.sqrt u)⁻¹ - (Real.sqrt v)⁻¹ =
      (v - u) / (Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v)) := by
    have hden3 : Real.sqrt u + Real.sqrt v ≠ 0 := (add_pos hsu hsv).ne'
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hsu.ne' hsv.ne') hden3)]
    have hsq : v - u = Real.sqrt v * Real.sqrt v - Real.sqrt u * Real.sqrt u := by
      rw [Real.mul_self_sqrt hv.le, Real.mul_self_sqrt hu.le]
    rw [hsq]
    field_simp [hsu.ne', hsv.ne']
    ring
  have hden_pos : 0 < Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v) := by positivity
  have h1 : Real.sqrt c ≤ Real.sqrt u := Real.sqrt_le_sqrt hcu
  have h2 : Real.sqrt c ≤ Real.sqrt v := Real.sqrt_le_sqrt hcv
  have hden_lo : 2 * (Real.sqrt c) ^ 3 ≤
      Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v) := by
    calc
      2 * (Real.sqrt c) ^ 3 = Real.sqrt c * Real.sqrt c * (Real.sqrt c + Real.sqrt c) := by ring
      _ ≤ Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v) := by gcongr
  rw [hur, hvr, hid, abs_div, abs_of_pos hden_pos, abs_sub_comm u v, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hden_lo) (abs_nonneg _)

private lemma forcingCoeff_bounds_of_mem_Icc (p : ModelParams) {M₂ y : ℝ}
    (hM₂ : M₂ < 1 + p.γ) (hy : y ∈ Set.Icc (1 : ℝ) M₂) :
    0 < forcingCoeff p 1 ∧ forcingCoeff p 1 ≤ forcingCoeff p y ∧
      forcingCoeff p y ≤ forcingCoeff p M₂ := by
  have hd1 : 0 < 1 + p.γ - 1 := by linarith [p.hγ]
  have hdM : 0 < 1 + p.γ - M₂ := sub_pos.mpr hM₂
  have hdy : 0 < 1 + p.γ - y := by linarith [hy.2]
  have hA1 : 0 < forcingCoeff p 1 := by
    rw [forcingCoeff_def]; positivity [p.hγ, p.hα, p.hSigma, hd1]
  refine ⟨hA1, ?_, ?_⟩
  · rw [forcingCoeff_def, forcingCoeff_def]
    exact div_le_div_of_nonneg_left (by positivity [p.hγ, p.hα, p.hSigma])
      (pow_pos hdy 2) (pow_le_pow_left₀ hdy.le (by linarith [hy.1]) 2)
  · rw [forcingCoeff_def, forcingCoeff_def]
    exact div_le_div_of_nonneg_left (by positivity [p.hγ, p.hα, p.hSigma])
      (pow_pos hdM 2) (pow_le_pow_left₀ hdM.le (by linarith [hy.2]) 2)

private lemma abs_forcingCoeff_sub_le (p : ModelParams) {M₂ y₁ y₂ : ℝ}
    (hM₂ : M₂ < 1 + p.γ) (hy₁ : y₁ ∈ Set.Icc (1 : ℝ) M₂) (hy₂ : y₂ ∈ Set.Icc (1 : ℝ) M₂) :
    |forcingCoeff p y₁ - forcingCoeff p y₂| ≤
      ((p.γ ^ 2 * p.α ^ 2 * p.sigmaEps) * (2 * p.γ) / (1 + p.γ - M₂) ^ 4) * |y₁ - y₂| := by
  set C : ℝ := p.γ ^ 2 * p.α ^ 2 * p.sigmaEps
  have hC : 0 ≤ C := by dsimp [C]; positivity [p.hγ, p.hα, p.hSigma]
  have hdM : 0 < 1 + p.γ - M₂ := sub_pos.mpr hM₂
  have hd₁ : 1 + p.γ - M₂ ≤ 1 + p.γ - y₁ := by linarith [hy₁.2]
  have hd₂ : 1 + p.γ - M₂ ≤ 1 + p.γ - y₂ := by linarith [hy₂.2]
  have hd₁_pos : 0 < 1 + p.γ - y₁ := lt_of_lt_of_le hdM hd₁
  have hd₂_pos : 0 < 1 + p.γ - y₂ := lt_of_lt_of_le hdM hd₂
  have heq : forcingCoeff p y₁ - forcingCoeff p y₂ =
      C * (y₁ - y₂) * ((1 + p.γ - y₁) + (1 + p.γ - y₂)) /
        ((1 + p.γ - y₁) ^ 2 * (1 + p.γ - y₂) ^ 2) := by
    simp only [forcingCoeff_def, C]; field_simp [hd₁_pos.ne', hd₂_pos.ne']; ring
  have hden_pos : 0 < (1 + p.γ - y₁) ^ 2 * (1 + p.γ - y₂) ^ 2 := by positivity
  have hsum_pos : 0 < (1 + p.γ - y₁) + (1 + p.γ - y₂) := by positivity
  have hden_lo : (1 + p.γ - M₂) ^ 4 ≤ (1 + p.γ - y₁) ^ 2 * (1 + p.γ - y₂) ^ 2 := by
    have h1 : (1 + p.γ - M₂) ^ 2 ≤ (1 + p.γ - y₁) ^ 2 := pow_le_pow_left₀ hdM.le hd₁ 2
    have h2 : (1 + p.γ - M₂) ^ 2 ≤ (1 + p.γ - y₂) ^ 2 := pow_le_pow_left₀ hdM.le hd₂ 2
    calc
      (1 + p.γ - M₂) ^ 4 = (1 + p.γ - M₂) ^ 2 * (1 + p.γ - M₂) ^ 2 := by ring
      _ ≤ (1 + p.γ - y₁) ^ 2 * (1 + p.γ - y₂) ^ 2 := by gcongr
  rw [heq, abs_div, abs_mul, abs_mul, abs_of_nonneg hC, abs_of_pos hsum_pos, abs_of_pos hden_pos]
  have hnum_le : C * |y₁ - y₂| * ((1 + p.γ - y₁) + (1 + p.γ - y₂)) ≤
      C * |y₁ - y₂| * (2 * p.γ) := by gcongr; linarith [hy₁.1, hy₂.1]
  calc
    C * |y₁ - y₂| * ((1 + p.γ - y₁) + (1 + p.γ - y₂)) /
        ((1 + p.γ - y₁) ^ 2 * (1 + p.γ - y₂) ^ 2)
        ≤ C * |y₁ - y₂| * (2 * p.γ) / (1 + p.γ - M₂) ^ 4 :=
          div_le_div₀ (by positivity [p.hγ]) hnum_le (by positivity [hdM]) hden_lo
    _ = (C * (2 * p.γ) / (1 + p.γ - M₂) ^ 4) * |y₁ - y₂| := by ring

private lemma rpow_neg_half_sum_lower (p : ModelParams) {ω₁ M₂ : ℝ} (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1)
    (hM₂ : M₂ < 1 + p.γ) {ζ : ℤ → ℝ} (hζ : ∀ m : ℕ, ζ (m : ℤ) ∈ Set.Icc (1 : ℝ) M₂)
    {n : ℕ} (hn : 1 ≤ n) {z : ℝ} :
    (1 - ω₁) * forcingCoeff p 1 ≤ ω₁ ^ n / z ^ 2 +
      (1 - ω₁) * ∑ i ∈ Finset.range n, forcingCoeff p (ζ ((n : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i := by
  have hnn : ∀ i ∈ Finset.range n, 0 ≤ forcingCoeff p (ζ ((n : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i :=
    fun i hi ↦ by
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hidx : ((n : ℤ) - 1 - (i : ℤ)) = ((n - 1 - i : ℕ) : ℤ) := by omega
      have hb := forcingCoeff_bounds_of_mem_Icc p hM₂ (hidx ▸ hζ (n - 1 - i))
      exact mul_nonneg (le_trans hb.1.le hb.2.1) (pow_nonneg hω0 i)
  have h0_idx : ((n : ℤ) - 1 - ((0 : ℕ) : ℤ)) = ((n - 1 : ℕ) : ℤ) := by omega
  have h0_lb : forcingCoeff p 1 ≤
      forcingCoeff p (ζ ((n : ℤ) - 1 - ((0 : ℕ) : ℤ))) * ω₁ ^ 0 := by
    rw [h0_idx, pow_zero, mul_one]
    exact (forcingCoeff_bounds_of_mem_Icc p hM₂ (hζ (n - 1))).2.1
  have hsum_lb := le_trans h0_lb (Finset.single_le_sum hnn (Finset.mem_range.mpr hn))
  have hmul := mul_le_mul_of_nonneg_left hsum_lb (sub_nonneg.mpr hω1.le)
  linarith [div_nonneg (pow_nonneg hω0 n) (sq_nonneg z)]

private lemma fiberIter_uniform_lower_Ici (p : ModelParams) {ω₁ M₂ : ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    {η : ℤ → ℝ} (hη : ∀ k : ℕ, η (k : ℤ) ∈ Set.Icc (1 : ℝ) M₂)
    {x₀ : ℝ} (hx₀ : 1 ≤ x₀) (k : ℕ) :
    min 1 ((forcingCoeff p M₂) ^ (-(1 / 2 : ℝ))) ≤ fiberIter p ω₁ η k x₀ := by
  set c : ℝ := min 1 ((forcingCoeff p M₂) ^ (-(1 / 2 : ℝ)))
  have hAmax_pos : 0 < forcingCoeff p M₂ := by
    rw [forcingCoeff_def]; positivity [p.hγ, p.hα, p.hSigma, sub_pos.mpr hM₂]
  have hc_pos : 0 < c := lt_min zero_lt_one (Real.rpow_pos_of_pos hAmax_pos _)
  have hc_sq_le : c ^ 2 ≤ (forcingCoeff p M₂)⁻¹ := by
    have h1 : ((forcingCoeff p M₂) ^ (-(1 / 2 : ℝ))) ^ 2 = (forcingCoeff p M₂)⁻¹ := by
      rw [← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hAmax_pos.le]; norm_num; exact Real.rpow_neg_one _
    exact le_trans (pow_le_pow_left₀ hc_pos.le (min_le_right _ _) 2) h1.le
  have hAmax_le : forcingCoeff p M₂ ≤ 1 / c ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hc_pos)]
    have hmul := mul_le_mul_of_nonneg_left hc_sq_le hAmax_pos.le
    rwa [mul_inv_cancel₀ hAmax_pos.ne'] at hmul
  induction k with
  | zero => exact le_trans (min_le_left _ _) hx₀
  | succ k ih =>
    rw [fiberIter_succ, fiberMap_eq_forcingCoeff]
    have hb := forcingCoeff_bounds_of_mem_Icc p hM₂ (hη k)
    have hD_pos :
        0 < ω₁ / (fiberIter p ω₁ η k x₀) ^ 2 + (1 - ω₁) * forcingCoeff p (η (k : ℤ)) := by
      have h1 : 0 ≤ ω₁ / (fiberIter p ω₁ η k x₀) ^ 2 := div_nonneg hω0 (sq_nonneg _)
      have h2 : 0 < (1 - ω₁) * forcingCoeff p (η (k : ℤ)) :=
        mul_pos (sub_pos.mpr hω1) (lt_of_lt_of_le hb.1 hb.2.1)
      linarith
    have hD_le : ω₁ / (fiberIter p ω₁ η k x₀) ^ 2 + (1 - ω₁) * forcingCoeff p (η (k : ℤ)) ≤
        1 / c ^ 2 := by
      have h1 : ω₁ / (fiberIter p ω₁ η k x₀) ^ 2 ≤ ω₁ / c ^ 2 := by gcongr
      have h2 : (1 - ω₁) * forcingCoeff p (η (k : ℤ)) ≤ (1 - ω₁) * (1 / c ^ 2) :=
        mul_le_mul_of_nonneg_left (le_trans hb.2.2 hAmax_le) (sub_nonneg.mpr hω1.le)
      linarith [show ω₁ / c ^ 2 + (1 - ω₁) * (1 / c ^ 2) = 1 / c ^ 2 by ring]
    have hbase : (1 / c ^ 2) ^ (-(1 / 2 : ℝ)) = c := by
      rw [one_div, Real.inv_rpow (sq_nonneg c), ← Real.rpow_neg (sq_nonneg c),
        ← Real.rpow_natCast c 2, ← Real.rpow_mul hc_pos.le]; norm_num
    exact hbase ▸ Real.rpow_le_rpow_of_nonpos hD_pos hD_le (by norm_num)

/-! ### Part A: Periodic Attractor Basin Convergence -/

private lemma tendsto_fiberIter_sub_of_base_tendsto (p : ModelParams) {ω₁ ω₂ M₂ : ℝ}
    {I : Set ℝ} (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (hI_maps : Set.MapsTo (singleMap p ω₂) I I)
    {y₀ φ : ℝ} (hy₀ : y₀ ∈ I) (hφ : φ ∈ I)
    (htend : Tendsto (fun n : ℕ ↦
      |(singleMap p ω₂)^[n] y₀ - (singleMap p ω₂)^[n] φ|) atTop (nhds 0))
    {x₀ : ℝ} (hx₀ : 1 ≤ x₀) :
    Tendsto (fun n : ℕ ↦
      |fiberIter p ω₁ (fun k : ℤ ↦ (singleMap p ω₂)^[k.toNat] y₀) n x₀ -
        fiberIter p ω₁ (fun k : ℤ ↦ (singleMap p ω₂)^[k.toNat] φ) n x₀|)
      atTop (nhds 0) := by
  let ζ₁ : ℤ → ℝ := fun k ↦ (singleMap p ω₂)^[k.toNat] y₀
  let ζ₂ : ℤ → ℝ := fun k ↦ (singleMap p ω₂)^[k.toNat] φ
  have hζ₁_mem : ∀ m : ℕ, ζ₁ (m : ℤ) ∈ Set.Icc (1 : ℝ) M₂ := fun m ↦ by
    simpa [ζ₁] using hI (hI_maps.iterate m hy₀)
  have hζ₂_mem : ∀ m : ℕ, ζ₂ (m : ℤ) ∈ Set.Icc (1 : ℝ) M₂ := fun m ↦ by
    simpa [ζ₂] using hI (hI_maps.iterate m hφ)
  have h1ω : 0 < 1 - ω₁ := sub_pos.mpr hω1
  set cS : ℝ := (1 - ω₁) * forcingCoeff p 1
  have hcS_pos : 0 < cS := mul_pos h1ω (forcingCoeff_bounds_of_mem_Icc p hM₂ (hζ₁_mem 0)).1
  set Lr : ℝ := (2 * (Real.sqrt cS) ^ 3)⁻¹
  have hLr_pos : 0 < Lr := by positivity [Real.sqrt_pos.mpr hcS_pos]
  set LA : ℝ := (p.γ ^ 2 * p.α ^ 2 * p.sigmaEps) * (2 * p.γ) / (1 + p.γ - M₂) ^ 4
  have hLA_pos : 0 < LA := by dsimp [LA]; positivity [p.hγ, p.hα, p.hSigma, sub_pos.mpr hM₂]
  have hM1_nn : 0 ≤ M₂ - 1 := by linarith [(hζ₁_mem 0).1, (hζ₁_mem 0).2]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (Lr * (LA + 1))
  have hδ_pos : 0 < δ := by positivity
  have htail : Tendsto (fun K : ℕ ↦ (M₂ - 1) * ω₁ ^ K) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hω0 hω1).const_mul (M₂ - 1)
  rcases Metric.tendsto_atTop.mp htail (δ / 2) (half_pos hδ_pos) with ⟨K, hK⟩
  rcases Metric.tendsto_atTop.mp htend (δ / 2) (half_pos hδ_pos) with ⟨N₁, hN₁⟩
  refine ⟨max (K + N₁) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnK : K + N₁ ≤ n := le_trans (le_max_left _ _) hn
  set S₁ : ℝ := ω₁ ^ n / x₀ ^ 2 +
    (1 - ω₁) * ∑ i ∈ Finset.range n, forcingCoeff p (ζ₁ ((n : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i
  set S₂ : ℝ := ω₁ ^ n / x₀ ^ 2 +
    (1 - ω₁) * ∑ i ∈ Finset.range n, forcingCoeff p (ζ₂ ((n : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i
  have hf₁ := fiberIter_eq_rpow_sum p hω0 hω1 (k := n)
    (fun m _ ↦ lt_of_le_of_lt (hζ₁_mem m).2 hM₂) (lt_of_lt_of_le zero_lt_one hx₀)
  have hf₂ := fiberIter_eq_rpow_sum p hω0 hω1 (k := n)
    (fun m _ ↦ lt_of_le_of_lt (hζ₂_mem m).2 hM₂) (lt_of_lt_of_le zero_lt_one hx₀)
  have hdiff_rpow : |fiberIter p ω₁ ζ₁ n x₀ - fiberIter p ω₁ ζ₂ n x₀| ≤ Lr * |S₁ - S₂| := by
    rw [hf₁, hf₂]
    exact abs_rpow_neg_half_sub_le hcS_pos (rpow_neg_half_sum_lower p hω0 hω1 hM₂ hζ₁_mem hn1)
      (rpow_neg_half_sum_lower p hω0 hω1 hM₂ hζ₂_mem hn1)
  let d : ℕ → ℝ := fun m ↦ |(singleMap p ω₂)^[m] y₀ - (singleMap p ω₂)^[m] φ|
  have hd_bnd : ∀ m : ℕ, d m ≤ M₂ - 1 := fun m ↦ by
    have h1 := hζ₁_mem m; have h2 := hζ₂_mem m
    dsimp [d, ζ₁, ζ₂] at h1 h2 ⊢; rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hS_diff_eq : S₁ - S₂ = (1 - ω₁) * ∑ i ∈ Finset.range n,
      (forcingCoeff p (ζ₁ ((n : ℤ) - 1 - (i : ℤ))) -
        forcingCoeff p (ζ₂ ((n : ℤ) - 1 - (i : ℤ)))) * ω₁ ^ i := by
    dsimp [S₁, S₂]; rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_abs : |S₁ - S₂| ≤
      LA * ((1 - ω₁) * ∑ i ∈ Finset.range n, d (n - 1 - i) * ω₁ ^ i) := by
    rw [hS_diff_eq, abs_mul, abs_of_pos h1ω]
    have htri := Finset.abs_sum_le_sum_abs
      (fun i : ℕ ↦ (forcingCoeff p (ζ₁ ((n : ℤ) - 1 - (i : ℤ))) -
        forcingCoeff p (ζ₂ ((n : ℤ) - 1 - (i : ℤ)))) * ω₁ ^ i) (Finset.range n)
    have hterm_le : ∀ i ∈ Finset.range n,
        |(forcingCoeff p (ζ₁ ((n : ℤ) - 1 - (i : ℤ))) -
          forcingCoeff p (ζ₂ ((n : ℤ) - 1 - (i : ℤ)))) * ω₁ ^ i| ≤
          LA * (d (n - 1 - i) * ω₁ ^ i) := fun i hi ↦ by
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hidx : ((n : ℤ) - 1 - (i : ℤ)) = ((n - 1 - i : ℕ) : ℤ) := by omega
      have hlip := abs_forcingCoeff_sub_le p hM₂ (hidx ▸ hζ₁_mem (n - 1 - i))
        (hidx ▸ hζ₂_mem (n - 1 - i))
      have hd_eq : |ζ₁ ((n : ℤ) - 1 - (i : ℤ)) - ζ₂ ((n : ℤ) - 1 - (i : ℤ))| = d (n - 1 - i) := by
        rw [hidx]; simp [d, ζ₁, ζ₂]
      rw [abs_mul, abs_of_nonneg (pow_nonneg hω0 i)]
      have h1 : |forcingCoeff p (ζ₁ ((n : ℤ) - 1 - (i : ℤ))) -
          forcingCoeff p (ζ₂ ((n : ℤ) - 1 - (i : ℤ)))| ≤ LA * d (n - 1 - i) := by
        simpa only [hd_eq] using hlip
      calc
        |forcingCoeff p (ζ₁ ((n : ℤ) - 1 - (i : ℤ))) -
            forcingCoeff p (ζ₂ ((n : ℤ) - 1 - (i : ℤ)))| * ω₁ ^ i
            ≤ (LA * d (n - 1 - i)) * ω₁ ^ i := mul_le_mul_of_nonneg_right h1 (pow_nonneg hω0 i)
        _ = LA * (d (n - 1 - i) * ω₁ ^ i) := by ring
    have hsum_le := le_trans htri (Finset.sum_le_sum hterm_le)
    rw [← Finset.mul_sum] at hsum_le
    calc
      (1 - ω₁) * |∑ i ∈ Finset.range n, _ * _| ≤ (1 - ω₁) * (LA * _) :=
        mul_le_mul_of_nonneg_left hsum_le h1ω.le
      _ = LA * ((1 - ω₁) * ∑ i ∈ Finset.range n, d (n - 1 - i) * ω₁ ^ i) := by ring
  have hsplit : ∑ i ∈ Finset.range n, d (n - 1 - i) * ω₁ ^ i =
      (∑ i ∈ Finset.range K, d (n - 1 - i) * ω₁ ^ i) +
        ∑ j ∈ Finset.range (n - K), d (n - 1 - (K + j)) * ω₁ ^ (K + j) := by
    have hadd : K + (n - K) = n := by omega
    conv_lhs => rw [← hadd, Finset.sum_range_add]; simp only [hadd]
  have hhead : (1 - ω₁) * ∑ i ∈ Finset.range K, d (n - 1 - i) * ω₁ ^ i ≤ δ / 2 := by
    have hterm : ∀ i ∈ Finset.range K, d (n - 1 - i) * ω₁ ^ i ≤ (δ / 2) * ω₁ ^ i := fun i hi ↦ by
      have hiK : i < K := Finset.mem_range.mp hi
      have hN := hN₁ (n - 1 - i) (by omega)
      rw [Real.dist_eq, sub_zero, abs_abs] at hN
      exact mul_le_mul_of_nonneg_right hN.le (pow_nonneg hω0 i)
    calc
      (1 - ω₁) * ∑ i ∈ Finset.range K, d (n - 1 - i) * ω₁ ^ i
          ≤ (1 - ω₁) * ∑ i ∈ Finset.range K, (δ / 2) * ω₁ ^ i :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) h1ω.le
      _ = (δ / 2) * ((∑ i ∈ Finset.range K, ω₁ ^ i) * (1 - ω₁)) := by
            rw [← Finset.mul_sum]; ring
      _ = (δ / 2) * (1 - ω₁ ^ K) := by rw [geom_sum_mul_neg]
      _ ≤ δ / 2 := by nlinarith [pow_nonneg hω0 K]
  have htail_part : (1 - ω₁) *
      ∑ j ∈ Finset.range (n - K), d (n - 1 - (K + j)) * ω₁ ^ (K + j) < δ / 2 := by
    have hterm : ∀ j ∈ Finset.range (n - K),
        d (n - 1 - (K + j)) * ω₁ ^ (K + j) ≤ ((M₂ - 1) * ω₁ ^ K) * ω₁ ^ j := fun j _ ↦ by
      rw [pow_add]
      calc
        d (n - 1 - (K + j)) * (ω₁ ^ K * ω₁ ^ j) ≤ (M₂ - 1) * (ω₁ ^ K * ω₁ ^ j) :=
          mul_le_mul_of_nonneg_right (hd_bnd _) (mul_nonneg (pow_nonneg hω0 K) (pow_nonneg hω0 j))
        _ = ((M₂ - 1) * ω₁ ^ K) * ω₁ ^ j := by ring
    have hK_lt : (M₂ - 1) * ω₁ ^ K < δ / 2 := by
      have hKb := hK K le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM1_nn (pow_nonneg hω0 K))] at hKb
    calc
      (1 - ω₁) * ∑ j ∈ Finset.range (n - K), d (n - 1 - (K + j)) * ω₁ ^ (K + j)
          ≤ (1 - ω₁) * ∑ j ∈ Finset.range (n - K), ((M₂ - 1) * ω₁ ^ K) * ω₁ ^ j :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) h1ω.le
      _ = ((M₂ - 1) * ω₁ ^ K) * ((∑ j ∈ Finset.range (n - K), ω₁ ^ j) * (1 - ω₁)) := by
            rw [← Finset.mul_sum]; ring
      _ = ((M₂ - 1) * ω₁ ^ K) * (1 - ω₁ ^ (n - K)) := by rw [geom_sum_mul_neg]
      _ ≤ (M₂ - 1) * ω₁ ^ K := by
            nlinarith [mul_nonneg hM1_nn (pow_nonneg hω0 K), pow_nonneg hω0 (n - K)]
      _ < δ / 2 := hK_lt
  have hS_lt : |S₁ - S₂| < (LA + 1) * δ := by
    have hsum_lt : (1 - ω₁) * ∑ i ∈ Finset.range n, d (n - 1 - i) * ω₁ ^ i < δ := by
      rw [hsplit, mul_add]; linarith
    have h1 := mul_le_mul_of_nonneg_left hsum_lt.le hLA_pos.le
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_abs]
  calc
    |fiberIter p ω₁ ζ₁ n x₀ - fiberIter p ω₁ ζ₂ n x₀| ≤ Lr * |S₁ - S₂| := hdiff_rpow
    _ < Lr * ((LA + 1) * δ) := mul_lt_mul_of_pos_left hS_lt hLr_pos
    _ = ε := by dsimp [δ]; field_simp [hLr_pos.ne', (by positivity : LA + 1 ≠ 0)]

/-- **Theorem 4 (Periodic Forcing — full basin-convergence form, `main.tex`, line 537;
`anc/Supplementary_Material.pdf`, Theorem 6)**:
if $y_0 \in I$ lies in the basin of attraction of a periodic point $\varphi \in I$ of $T$ of
period $p > 0$ ($\lim_{n \to \infty} |T^n(y_0) - T^n(\varphi)| = 0$), then lifting $\varphi$ to
its $p$-periodic bi-infinite orbit $\pmb{\eta}_\varphi \in \hat{I}$ with
$(\pmb{\eta}_\varphi)_0 = \varphi$, every initial leverage $x_0 \in [1, \infty)$ of the forced
bank converges asymptotically to the $p$-periodic forced response
$n \mapsto x(\hat{T}^n(\pmb{\eta}_\varphi))$. -/
theorem periodic_forcing_of_tendsto_periodicOrbit (p : ModelParams) {ω₁ ω₂ M₂ : ℝ}
    {I : Set ℝ} (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (hI_maps : Set.MapsTo (singleMap p ω₂) I I)
    {y₀ φ : ℝ} (hy₀ : y₀ ∈ I) (hφ : φ ∈ I) {period : ℕ} (hperiod : 0 < period)
    (hper : Function.IsPeriodicPt (singleMap p ω₂) period φ)
    (htend : Tendsto (fun n : ℕ ↦
      |(singleMap p ω₂)^[n] y₀ - (singleMap p ω₂)^[n] φ|) atTop (nhds 0)) :
    ∃ ηφ : NaturalExt p ω₂ I,
      ηφ.1 0 = φ ∧ Function.IsPeriodicPt (naturalExtShift p ω₂ I) period ηφ ∧
        ∀ {x₀ : ℝ}, 1 ≤ x₀ →
          Tendsto (fun n : ℕ ↦
            |fiberIter p ω₁ (fun k : ℤ ↦ (singleMap p ω₂)^[k.toNat] y₀) n x₀ -
              randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[n] ηφ).1|)
            atTop (nhds 0) := by
  rcases periodic_forcing_of_isPeriodicPt p hω0 hω1 hM₂ hI hI_maps hφ hperiod hper with
    ⟨ηφ, hηφ0, hηφ_per, _, _, _, hηφ_conv⟩
  refine ⟨ηφ, hηφ0, hηφ_per, fun {x₀} hx₀ ↦ ?_⟩
  have hηφ_fwd : ∀ m : ℕ, ηφ.1 (m : ℤ) = (singleMap p ω₂)^[m] φ := fun m ↦ by
    induction m with
    | zero => simpa using hηφ0
    | succ m ih =>
      have hstep := (ηφ.2 (m : ℤ)).2
      rw [ih, ← Function.iterate_succ_apply' (singleMap p ω₂) m φ] at hstep
      simpa [Nat.cast_add, Nat.cast_one] using hstep.symm
  have heq : ∀ n : ℕ, fiberIter p ω₁ ηφ.1 n x₀ =
      fiberIter p ω₁ (fun k : ℤ ↦ (singleMap p ω₂)^[k.toNat] φ) n x₀ := fun n ↦
    fiberIter_congr p (fun m _ ↦ hηφ_fwd m) x₀
  have hcut : Tendsto (fun n : ℕ ↦
      |fiberIter p ω₁ (fun k : ℤ ↦ (singleMap p ω₂)^[k.toNat] y₀) n x₀ -
        fiberIter p ω₁ ηφ.1 n x₀|) atTop (nhds 0) :=
    (tendsto_fiberIter_sub_of_base_tendsto p hω0 hω1 hM₂ hI hI_maps
      hy₀ hφ htend hx₀).congr fun n ↦ by simp only [heq n]
  have hsum := hcut.add (hηφ_conv hx₀)
  rw [add_zero] at hsum
  exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_sub_le _ _ _) hsum

/-! ### Part B: Ergodic Frequency of Visit Estimate -/

/-- $N$-step partial fiber response map $P_N(y) = f^N_y(1)$ along the forward orbit of $y$ under
$T$ (`anc/Supplementary_Material.pdf`, Theorems 7 and 9). -/
@[expose] noncomputable def partialFiberResponse (p : ModelParams) (ω₁ ω₂ : ℝ) (N : ℕ) (y : ℝ)
  : ℝ :=
  fiberIter p ω₁ (fun k : ℤ ↦ (singleMap p ω₂)^[k.toNat] y) N 1

/-- Definitional unfolding for `partialFiberResponse`. -/
lemma partialFiberResponse_def (p : ModelParams) (ω₁ ω₂ : ℝ) (N : ℕ) (y : ℝ) :
    partialFiberResponse p ω₁ ω₂ N y =
      fiberIter p ω₁ (fun k : ℤ ↦ (singleMap p ω₂)^[k.toNat] y) N 1 :=
  rfl

/-- Exact closed-form geometric series formula for `partialFiberResponse p ω₁ ω₂ N y`
(`anc/Supplementary_Material.pdf`, Theorem 7):
$$P_N(y) = \left(\omega_1^N + (1 - \omega_1)\sum_{i=0}^{N-1}
  A(T^{N-1-i}(y))\omega_1^i\right)^{-1/2}.$$ -/
lemma partialFiberResponse_eq_geom (p : ModelParams) {ω₁ ω₂ : ℝ} (hω0 : 0 ≤ ω₁)
    (hω1 : ω₁ < 1) {N : ℕ} {y : ℝ}
    (hy : ∀ k : ℕ, k < N → (singleMap p ω₂)^[k] y < 1 + p.γ) :
    partialFiberResponse p ω₁ ω₂ N y =
      (ω₁ ^ N +
        (1 - ω₁) *
          ∑ i ∈ Finset.range N,
            forcingCoeff p ((singleMap p ω₂)^[N - 1 - i] y) * ω₁ ^ i) ^ (-(1 / 2 : ℝ)) := by
  let ζ : ℤ → ℝ := fun k ↦ (singleMap p ω₂)^[k.toNat] y
  rw [partialFiberResponse_def,
    fiberIter_eq_rpow_sum p hω0 hω1 (fun m hm ↦ by simpa [ζ] using hy m hm) zero_lt_one]
  congr 1
  rw [one_pow, div_one]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < N := Finset.mem_range.mp hi
  have hidx : ((N : ℤ) - 1 - (i : ℤ)) = ((N - 1 - i : ℕ) : ℤ) := by omega
  rw [hidx]; simp

private lemma ae_tendsto_birkhoffAverage_indicator_of_ergodic
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {T : α → α} (hErg : Ergodic T μ) {S : Set α} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (S.indicator (1 : α → ℝ)) n ω)
      atTop (nhds (μ.real S)) := by
  let f : α → ℝ := S.indicator (1 : α → ℝ)
  have hT : MeasurePreserving T μ μ := hErg.toMeasurePreserving
  have hf_meas : Measurable f := measurable_const.indicator hS
  have hf_bnd : ∀ x : α, |f x| ≤ 1 := fun x ↦ by by_cases hx : x ∈ S <;> simp [f, hx]
  have hf_memLp : MemLp f 2 μ := MemLp.of_bound hf_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf_bnd x)
  let g : α → ℝ := μ[f | MeasurableSpace.invariants T]
  have hg_inv : Measurable[MeasurableSpace.invariants T] g := stronglyMeasurable_condExp.measurable
  rcases hErg.ae_eq_const_of_ae_eq_comp₀
    (hg_inv.mono (MeasurableSpace.invariants_le T) le_rfl).nullMeasurable
    (EventuallyEq.of_eq (MeasurableSpace.comp_eq_of_measurable_invariants hg_inv)) with ⟨c, hgc⟩
  have hc_eq : c = μ.real S := by
    have h1 : ∫ x, g x ∂μ = ∫ x, f x ∂μ := integral_condExp (MeasurableSpace.invariants_le T)
    have h2 : ∫ x, g x ∂μ = ∫ _x : α, c ∂μ := integral_congr_ae hgc
    rw [h2, integral_const, smul_eq_mul] at h1
    have h_univ : μ.real Set.univ = 1 := by simp [Measure.real]
    rw [h_univ, one_mul] at h1
    simpa [f, integral_indicator hS] using h1
  have hg_ae : g =ᵐ[μ] fun _ ↦ μ.real S := hgc.mono fun _ hω ↦ by simpa [hc_eq] using hω
  have hL1 : Tendsto (fun n ↦ ∫ ω, |birkhoffAverage ℝ T f n ω - μ.real S| ∂μ) atTop (nhds 0) :=
    (TauCeti.Probability.tendsto_integral_abs_birkhoffAverage_sub_condExp T hT hf_memLp).congr
      fun n ↦ integral_congr_ae (hg_ae.mono fun ω hω ↦ by simp [g, hω])
  let A : ℕ → α → ℝ := fun k ↦ birkhoffAverage ℝ T f k
  have hA_meas : ∀ k : ℕ, Measurable (A k) := fun k ↦ by
    change Measurable fun ω ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, f (T^[i] ω)
    exact (Finset.measurable_sum (Finset.range k) fun i _ ↦
      hf_meas.comp (hT.measurable.iterate i)).const_mul ((k : ℝ)⁻¹)
  have havg_diff : ∀ {k n : ℕ}, 1 ≤ k → 1 ≤ n → ∀ ω : α,
      |birkhoffAverage ℝ T (A k) n ω - birkhoffAverage ℝ T f n ω| ≤
        (n : ℝ)⁻¹ * (2 * (k : ℝ)) := by
    intro k n hk _ ω
    have hshift : ∀ (j : ℕ) (x : α),
        |birkhoffAverage ℝ T (f ∘ T^[j]) n x - birkhoffAverage ℝ T f n x| ≤
          (n : ℝ)⁻¹ * (2 * (j : ℝ)) := fun j ↦ by
      induction j with
      | zero => intro x; simp
      | succ j ih =>
        intro x
        have hcomp_eq : f ∘ T^[j + 1] = (f ∘ T^[j]) ∘ T := by
          ext z; simp
        have hstep : birkhoffAverage ℝ T ((f ∘ T^[j]) ∘ T) n x -
            birkhoffAverage ℝ T (f ∘ T^[j]) n x =
            (n : ℝ)⁻¹ * (f (T^[j] (T^[n] x)) - f (T^[j] x)) := by
          rw [birkhoffAverage_comp_apply, birkhoffAverage_apply_sub_birkhoffAverage]; rfl
        have hdiff2 : |f (T^[j] (T^[n] x)) - f (T^[j] x)| ≤ 2 := by
          have h1 := hf_bnd (T^[j] (T^[n] x)); have h2 := hf_bnd (T^[j] x)
          rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
        calc
          |birkhoffAverage ℝ T (f ∘ T^[j + 1]) n x - birkhoffAverage ℝ T f n x|
              ≤ |birkhoffAverage ℝ T (f ∘ T^[j + 1]) n x -
                    birkhoffAverage ℝ T (f ∘ T^[j]) n x| +
                  |birkhoffAverage ℝ T (f ∘ T^[j]) n x - birkhoffAverage ℝ T f n x| :=
                abs_sub_le _ _ _
          _ ≤ (n : ℝ)⁻¹ * 2 + (n : ℝ)⁻¹ * (2 * (j : ℝ)) := by
                gcongr
                · rw [hcomp_eq, hstep, abs_mul, abs_of_nonneg (by positivity)]
                  exact mul_le_mul_of_nonneg_left hdiff2 (by positivity)
                · exact ih x
          _ = (n : ℝ)⁻¹ * (2 * ((j + 1 : ℕ) : ℝ)) := by push_cast; ring
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcomm : birkhoffAverage ℝ T (A k) n ω =
        (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, birkhoffAverage ℝ T (f ∘ T^[j]) n ω := by
      simp only [A, birkhoffAverage, birkhoffSum, smul_eq_mul, Function.comp_apply]
      rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm (n : ℝ)⁻¹ (k : ℝ)⁻¹,
        mul_assoc, Finset.mul_sum]
    have hconst : birkhoffAverage ℝ T f n ω =
        (k : ℝ)⁻¹ * ∑ _j ∈ Finset.range k, birkhoffAverage ℝ T f n ω := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hk_ne]
    have hdiff_sum : birkhoffAverage ℝ T (A k) n ω - birkhoffAverage ℝ T f n ω =
        (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k,
          (birkhoffAverage ℝ T (f ∘ T^[j]) n ω - birkhoffAverage ℝ T f n ω) := by
      conv_lhs => rw [hcomm, hconst]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff_sum, abs_mul, abs_of_nonneg (by positivity)]
    have htri := Finset.abs_sum_le_sum_abs
      (fun j : ℕ ↦ birkhoffAverage ℝ T (f ∘ T^[j]) n ω - birkhoffAverage ℝ T f n ω)
      (Finset.range k)
    have hterm : ∀ j ∈ Finset.range k,
        |birkhoffAverage ℝ T (f ∘ T^[j]) n ω - birkhoffAverage ℝ T f n ω| ≤
          (n : ℝ)⁻¹ * (2 * (k : ℝ)) := fun j hj ↦ by
      have hjk : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hj).le
      exact le_trans (hshift j ω) (by gcongr)
    calc
      (k : ℝ)⁻¹ * |∑ j ∈ Finset.range k, _| ≤ (k : ℝ)⁻¹ * ∑ _j ∈ Finset.range k,
          (n : ℝ)⁻¹ * (2 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_trans htri (Finset.sum_le_sum hterm)) (by positivity)
      _ = (n : ℝ)⁻¹ * (2 * (k : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hk_ne]
  let E : ℝ → Set α := fun δ ↦
    {ω : α | ∀ N : ℕ, ∃ n ≥ N, δ < |birkhoffAverage ℝ T f n ω - μ.real S|}
  have hE_null : ∀ δ : ℝ, 0 < δ → μ (E δ) = 0 := fun δ hδ ↦ by
    have hδ_real_zero : μ.real (E δ) = 0 := by
      have hle_zero : (δ / 2) * μ.real (E δ) ≤ 0 := by
        refine le_of_tendsto_of_tendsto' tendsto_const_nhds
          (hL1.comp (tendsto_add_atTop_nat 1)) (fun k₀ ↦ ?_)
        let k : ℕ := k₀ + 1
        have hk_pos : 0 < k := Nat.succ_pos k₀
        let h : α → ℝ := fun ω ↦ A k ω - μ.real S
        have hh_int : Integrable h μ := by
          refine Integrable.of_bound ((hA_meas k).sub measurable_const).aestronglyMeasurable
            (1 + |μ.real S|) (Eventually.of_forall fun ω ↦ ?_)
          have hA_bnd : |A k ω| ≤ 1 := by
            simp only [A, birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul,
              abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)⁻¹)]
            have hsum_le : ∑ i ∈ Finset.range k, |f (T^[i] ω)| ≤ (k : ℝ) :=
              le_trans (Finset.sum_le_sum fun i _ ↦ hf_bnd _) (by simp)
            calc
              (k : ℝ)⁻¹ * |∑ i ∈ Finset.range k, f (T^[i] ω)|
                  ≤ (k : ℝ)⁻¹ * (k : ℝ) := mul_le_mul_of_nonneg_left
                    (le_trans (Finset.abs_sum_le_sum_abs _ _) hsum_le) (by positivity)
              _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk_pos.ne')
          rw [Real.norm_eq_abs]; exact le_trans (abs_sub _ _) (add_le_add hA_bnd le_rfl)
        have hN_lim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (2 * (k : ℝ))) atTop (nhds 0) := by
          simpa using
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 * (k : ℝ))
        rcases Metric.tendsto_atTop.mp hN_lim (δ / 2) (by positivity) with ⟨N₀, hN₀⟩
        let N : ℕ := max N₀ 1
        have hN1 : 1 ≤ N := le_max_right _ _
        have hN_lt : (N : ℝ)⁻¹ * (2 * (k : ℝ)) < δ / 2 := by
          have h0 := hN₀ N (le_max_left _ _)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
        have hsub : E δ ⊆ {ω : α | ((δ / 2 : ℝ) : EReal) < birkhoffAverageSup T (‖h ·‖) ω} := by
          intro ω hω
          rcases hω N with ⟨n, hnN, hn_gt⟩
          have hn1 : 1 ≤ n := le_trans hN1 hnN
          have hinv_le : (n : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ :=
            inv_anti₀ (Nat.cast_pos.mpr hN1) (Nat.cast_le.mpr hnN)
          have hdiff_lt : |birkhoffAverage ℝ T (A k) n ω - birkhoffAverage ℝ T f n ω| < δ / 2 :=
            lt_of_le_of_lt (le_trans (havg_diff hk_pos hn1 ω)
              (mul_le_mul_of_nonneg_right hinv_le (by positivity))) hN_lt
          have hA_gt : δ / 2 < |birkhoffAverage ℝ T (A k) n ω - μ.real S| := by
            have htri : |birkhoffAverage ℝ T f n ω - μ.real S| ≤
                |birkhoffAverage ℝ T (A k) n ω - birkhoffAverage ℝ T f n ω| +
                  |birkhoffAverage ℝ T (A k) n ω - μ.real S| := by
              rw [abs_sub_comm (birkhoffAverage ℝ T (A k) n ω) (birkhoffAverage ℝ T f n ω)]
              exact abs_sub_le _ _ _
            linarith
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsub_eq : birkhoffAverage ℝ T (A k) n ω - μ.real S = birkhoffAverage ℝ T h n ω := by
            have hc_eq : birkhoffAverage ℝ T (fun _ ↦ μ.real S) n ω = μ.real S := by
              simp [birkhoffAverage_const ℝ T (μ.real S) hn_ne]
            rw [show h = A k - fun _ ↦ μ.real S from rfl, birkhoffAverage_sub_apply, hc_eq]
          have hnorm_le : |birkhoffAverage ℝ T h n ω| ≤
              birkhoffAverage ℝ T (fun x ↦ ‖h x‖) n ω := by
            simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul,
              abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹), Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          dsimp only [birkhoffAverageSup]
          exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr
            (lt_of_lt_of_le (hsub_eq ▸ hA_gt) hnorm_le))
            (le_iSup (fun m : ℕ ↦ ((birkhoffAverage ℝ T (fun x ↦ ‖h x‖) m ω : ℝ) : EReal)) n)
        have hmono : (δ / 2) * μ.real (E δ) ≤
            (δ / 2) * μ.real {ω : α | ((δ / 2 : ℝ) : EReal) < birkhoffAverageSup T (‖h ·‖) ω} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)
        have hmax := mul_measureReal_lt_birkhoffAverageSup_le_norm μ hT hh_int (δ / 2)
        have hint_eq : ∫ ω, ‖h ω‖ ∂μ = ∫ ω, |birkhoffAverage ℝ T f k ω - μ.real S| ∂μ :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [h, A, Real.norm_eq_abs])
        exact le_trans hmono (le_trans hmax (hint_eq.le))
      have hmul_zero := le_antisymm hle_zero (mul_nonneg (by positivity) (by positivity))
      rcases mul_eq_zero.mp hmul_zero with h1 | h2
      · linarith
      · exact h2
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hδ_real_zero
  have hae : ∀ᵐ ω ∂μ, ∀ m : ℕ, ω ∉ E ((m + 1 : ℝ)⁻¹) :=
    ae_all_iff.mpr fun m ↦ ae_iff.mpr (by simpa using hE_null ((m + 1 : ℝ)⁻¹) (by positivity))
  filter_upwards [hae] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_nat_one_div_lt hε with ⟨m, hm⟩
  have hnot := hω m
  simp only [E, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_lt] at hnot
  rcases hnot with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hN n hn) (by simpa [one_div] using hm)

private lemma dist_fiberIter_add_partialFiberResponse_le (p : ModelParams) {ω₁ ω₂ M₂ : ℝ}
    {I : Set ℝ} (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (hI_maps : Set.MapsTo (singleMap p ω₂) I I) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ (k : ℕ) {y₀ : ℝ}, y₀ ∈ I → ∀ {x₀ : ℝ}, 1 ≤ x₀ →
      dist (fiberIter p ω₁ (fun m : ℤ ↦ (singleMap p ω₂)^[m.toNat] y₀) (k + N) x₀)
        (partialFiberResponse p ω₁ ω₂ N ((singleMap p ω₂)^[k] y₀)) ≤ C₀ * ω₁ ^ N := by
  set c : ℝ := min 1 ((forcingCoeff p M₂) ^ (-(1 / 2 : ℝ)))
  have hAmax_pos : 0 < forcingCoeff p M₂ := by
    rw [forcingCoeff_def]; positivity [p.hγ, p.hα, p.hSigma, sub_pos.mpr hM₂]
  have hc_pos : 0 < c := lt_min zero_lt_one (Real.rpow_pos_of_pos hAmax_pos _)
  have hc_le_one : c ≤ 1 := min_le_left _ _
  have hA1_pos : 0 < forcingCoeff p 1 := by
    rw [forcingCoeff_def]; positivity [p.hγ, p.hα, p.hSigma, show 0 < 1 +
      p.γ - 1 by linarith [p.hγ]]
  set cS : ℝ := (1 - ω₁) * forcingCoeff p 1
  have hcS_pos : 0 < cS := mul_pos (sub_pos.mpr hω1) hA1_pos
  set Lr : ℝ := (2 * (Real.sqrt cS) ^ 3)⁻¹
  have hLr_pos : 0 < Lr := by positivity [Real.sqrt_pos.mpr hcS_pos]
  refine ⟨Lr * (1 / c ^ 2), by positivity, fun {N} hN k {y₀} hy₀ {x₀} hx₀ ↦ ?_⟩
  let η : ℤ → ℝ := fun m ↦ (singleMap p ω₂)^[m.toNat] y₀
  let yk : ℝ := (singleMap p ω₂)^[k] y₀
  let ηk : ℤ → ℝ := fun m ↦ (singleMap p ω₂)^[m.toNat] yk
  have hη_mem : ∀ m : ℕ, η (m : ℤ) ∈ Set.Icc (1 : ℝ) M₂ := fun m ↦ by
    simpa [η] using hI (hI_maps.iterate m hy₀)
  have hηk_mem : ∀ m : ℕ, ηk (m : ℤ) ∈ Set.Icc (1 : ℝ) M₂ := fun m ↦ by
    simpa [ηk] using hI (hI_maps.iterate m (hI_maps.iterate k hy₀))
  have hηk_lt : ∀ m : ℕ, m < N → ηk (m : ℤ) < 1 + p.γ := fun m _ ↦
    lt_of_le_of_lt (hηk_mem m).2 hM₂
  set zk : ℝ := fiberIter p ω₁ η k x₀
  have hzk_lb : c ≤ zk := fiberIter_uniform_lower_Ici p hω0 hω1 hM₂ hη_mem hx₀ k
  have hzk_pos : 0 < zk := lt_of_lt_of_le hc_pos hzk_lb
  have hiter_eq : fiberIter p ω₁ η (k + N) x₀ = fiberIter p ω₁ ηk N zk := by
    rw [add_comm k N, fiberIter_add p ω₁ η N k x₀]
    refine fiberIter_congr p (fun m _ ↦ ?_) zk
    simp only [η, ηk, yk]
    have htoNat : ((m : ℤ) + (k : ℤ)).toNat = m + k := by omega
    rw [htoNat, Int.toNat_natCast, Function.iterate_add_apply]
  set Su : ℝ := ω₁ ^ N / zk ^ 2 +
    (1 - ω₁) * ∑ i ∈ Finset.range N, forcingCoeff p (ηk ((N : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i
  set Sv : ℝ := ω₁ ^ N / 1 ^ 2 +
    (1 - ω₁) * ∑ i ∈ Finset.range N, forcingCoeff p (ηk ((N : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i
  have hfu := fiberIter_eq_rpow_sum p hω0 hω1 (k := N) hηk_lt hzk_pos
  have hfv : partialFiberResponse p ω₁ ω₂ N yk = Sv ^ (-(1 / 2 : ℝ)) := by
    rw [partialFiberResponse_def]
    exact fiberIter_eq_rpow_sum p hω0 hω1 (k := N) hηk_lt zero_lt_one
  have hS_diff : |Su - Sv| ≤ (1 / c ^ 2) * ω₁ ^ N := by
    have heq : Su - Sv = ω₁ ^ N * (1 / zk ^ 2 - 1) := by dsimp [Su, Sv]; ring
    have hinv_le : 1 / zk ^ 2 ≤ 1 / c ^ 2 := by gcongr
    have h1_le : 1 ≤ 1 / c ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hc_pos)]; nlinarith
    have hinv_nn : 0 ≤ 1 / zk ^ 2 := by positivity
    have habs : |1 / zk ^ 2 - 1| ≤ 1 / c ^ 2 := by rw [abs_le]; constructor <;> linarith
    rw [heq, abs_mul, abs_of_nonneg (pow_nonneg hω0 N)]
    exact (mul_le_mul_of_nonneg_left habs (pow_nonneg hω0 N)).trans_eq (by ring)
  rw [Real.dist_eq, hiter_eq, hfu, hfv]
  calc
    |Su ^ (-(1 / 2 : ℝ)) - Sv ^ (-(1 / 2 : ℝ))| ≤ Lr * |Su - Sv| :=
      abs_rpow_neg_half_sub_le hcS_pos (rpow_neg_half_sum_lower p hω0 hω1 hM₂ hηk_mem hN)
        (rpow_neg_half_sum_lower p hω0 hω1 hM₂ hηk_mem hN)
    _ ≤ Lr * ((1 / c ^ 2) * ω₁ ^ N) := mul_le_mul_of_nonneg_left hS_diff hLr_pos.le
    _ = Lr * (1 / c ^ 2) * ω₁ ^ N := by ring

private lemma continuous_partialFiberResponse (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {I : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hω₂0 : 0 ≤ ω₂) (hω₂1 : ω₂ ≤ 1)
    (hM₂ : M₂ < 1 + p.γ) (hI : I ⊆ Set.Icc (1 : ℝ) M₂)
    (hI_maps : Set.MapsTo (singleMap p ω₂) I I) (N : ℕ) :
    Continuous (fun y : I ↦ partialFiberResponse p ω₁ ω₂ N y.1) := by
  let T_I : I → I := hI_maps.restrict (singleMap p ω₂) I I
  have hT_contOn : ContinuousOn (singleMap p ω₂) I := fun y hy ↦ by
    have hyI := hI hy
    have hy0 : y ≠ 0 := by linarith [hyI.1]
    have hyγ : 1 + p.γ - y ≠ 0 := by linarith [hyI.2]
    have hD_pos : 0 < ω₂ / y ^ 2 +
        (1 - ω₂) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2 := by
      by_cases hω₂_eq : ω₂ = 1
      · subst hω₂_eq
        linarith [one_div_pos.mpr (sq_pos_of_pos (by linarith [hyI.1] : 0 < y)),
          show (0 : ℝ) ≤ (1 - 1) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2 by simp]
      · have hω₂_lt : ω₂ < 1 := lt_of_le_of_ne hω₂1 hω₂_eq
        have h1 : 0 ≤ ω₂ / y ^ 2 := div_nonneg hω₂0 (sq_nonneg y)
        have h2 : 0 < (1 - ω₂) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2 := by
          positivity [sub_pos.mpr hω₂_lt, p.hα, p.hγ, p.hSigma,
            show 0 < 1 + p.γ - y by linarith [hyI.2]]
        linarith
    rw [show singleMap p ω₂ = fun z : ℝ ↦ (ω₂ / z ^ 2 +
        (1 - ω₂) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - z) ^ 2) ^ (-(1 / 2 : ℝ))
      from funext fun z ↦ singleMap_def p ω₂ z]
    refine ContinuousAt.continuousWithinAt (ContinuousAt.rpow_const
      (f := fun z : ℝ ↦ ω₂ / z ^ 2 +
        (1 - ω₂) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - z) ^ 2) ?_ (Or.inl hD_pos.ne'))
    fun_prop (disch := first | exact pow_ne_zero 2 hy0 | exact pow_ne_zero 2 hyγ)
  have hT_cont : Continuous T_I :=
    Continuous.subtype_mk (hT_contOn.comp_continuous continuous_subtype_val fun y ↦ y.2) _
  have hiter_eq : ∀ (m : ℕ) (y : I), (T_I^[m] y).1 = (singleMap p ω₂)^[m] y.1 := fun m y ↦ by
    induction m generalizing y with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]; rfl
  have heq : (fun y : I ↦ partialFiberResponse p ω₁ ω₂ N y.1) =
      fun y : I ↦ (ω₁ ^ N + (1 - ω₁) * ∑ i ∈ Finset.range N,
        forcingCoeff p (T_I^[N - 1 - i] y).1 * ω₁ ^ i) ^ (-(1 / 2 : ℝ)) := by
    ext y
    rw [partialFiberResponse_eq_geom p hω0 hω1
      fun k _ ↦ lt_of_le_of_lt (hI (hI_maps.iterate k y.2)).2 hM₂]
    congr 3
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hiter_eq]
  rw [heq]
  have hA_cont : ContinuousOn (forcingCoeff p) I := fun y hy ↦ by
    have hdy : 1 + p.γ - y ≠ 0 := by linarith [(hI hy).2]
    rw [show forcingCoeff p = fun z : ℝ ↦ p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - z) ^ 2
      from funext fun z ↦ forcingCoeff_def p z]
    fun_prop (disch := exact pow_ne_zero 2 hdy)
  have hsum_cont_fn : ∀ (s : Finset ℕ) (g : ℕ → I → ℝ), (∀ i ∈ s, Continuous (g i)) →
      Continuous (fun y : I ↦ ∑ i ∈ s, g i y) := fun s g hg ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  have hsum_cont : Continuous (fun y : I ↦ ω₁ ^ N + (1 - ω₁) * ∑ i ∈ Finset.range N,
      forcingCoeff p (T_I^[N - 1 - i] y).1 * ω₁ ^ i) := by
    refine continuous_const.add (continuous_const.mul (hsum_cont_fn _ _ fun i _ ↦ ?_))
    have hcoord : Continuous (fun y : I ↦ (T_I^[N - 1 - i] y).1) :=
      continuous_subtype_val.comp (hT_cont.iterate _)
    exact (hA_cont.comp_continuous hcoord fun y ↦ (T_I^[N - 1 - i] y).2).mul continuous_const
  refine Continuous.rpow_const hsum_cont fun y ↦ Or.inl ?_
  cases N with
  | zero => simp
  | succ M =>
    have hnn : ∀ i ∈ Finset.range (M + 1),
        0 ≤ forcingCoeff p (T_I^[M + 1 - 1 - i] y).1 * ω₁ ^ i := fun i _ ↦ by
      have hb := forcingCoeff_bounds_of_mem_Icc p hM₂ (hI (T_I^[M + 1 - 1 - i] y).2)
      exact mul_nonneg (le_trans hb.1.le hb.2.1) (pow_nonneg hω0 i)
    have h0_pos : 0 < forcingCoeff p (T_I^[M + 1 - 1 - 0] y).1 * ω₁ ^ 0 := by
      have hb := forcingCoeff_bounds_of_mem_Icc p hM₂ (hI (T_I^[M + 1 - 1 - 0] y).2)
      simpa using lt_of_lt_of_le hb.1 hb.2.1
    have hsum_pos : 0 < (1 - ω₁) * ∑ i ∈ Finset.range (M + 1),
        forcingCoeff p (T_I^[M + 1 - 1 - i] y).1 * ω₁ ^ i :=
      mul_pos (sub_pos.mpr hω1)
        (lt_of_lt_of_le h0_pos (Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.succ_pos M))))
    exact (add_pos_of_nonneg_of_pos (pow_nonneg hω0 (M + 1)) hsum_pos).ne'

/-- **Ergodic Frequency-of-Visit Lower Bound (`main.tex`, line 570;
`anc/Supplementary_Material.pdf`, Theorem 9)**:
if $I \subseteq [1, M_2]$ ($M_2 < 1 + \gamma$) is invariant under $T = \mathrm{singleMap}\ p\
\omega_2$
with $\omega_2 \in [0, 1]$ and $\omega_1 \in [0, 1)$, and $\mu$ is an ergodic $T$-invariant
probability measure on $I$, then for every measurable set $J' \subseteq \mathbb{R}$ and every
$\varepsilon > 0$ such that the $\varepsilon$-neighborhood of $J'$ lies in $B \subseteq \mathbb{R}$,
there exists $N_0 \in \mathbb{N}$ such that for all $N \ge N_0$, $\mu$-almost every forcing initial
condition $y_0 \in I$, and every initial leverage $x_0 \in [1, \infty)$ of the forced bank,
$$\mu(P_N^{-1}(J')) \le \liminf_{n \to \infty} \frac{1}{n} \sum_{k=0}^{n-1}
  \mathbf{1}_B\!\left(f^k_{y_0}(x_0)\right).$$ -/
theorem ergodic_frequency_of_visit_ge (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {I : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hω₂0 : 0 ≤ ω₂) (hω₂1 : ω₂ ≤ 1)
    (hM₂ : M₂ < 1 + p.γ) (hI : I ⊆ Set.Icc (1 : ℝ) M₂)
    (hI_maps : Set.MapsTo (singleMap p ω₂) I I)
    {μ : MeasureTheory.Measure I} [MeasureTheory.IsProbabilityMeasure μ]
    (hErg : Ergodic (hI_maps.restrict (singleMap p ω₂) I I) μ)
    {B J' : Set ℝ} (hJ'_meas : MeasurableSet J') {ε : ℝ} (hε : 0 < ε)
    (hJB : ∀ u ∈ J', Metric.ball u ε ⊆ B) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ᵐ y₀ : I ∂μ, ∀ {x₀ : ℝ}, 1 ≤ x₀ →
      μ.real ((fun y : I ↦ partialFiberResponse p ω₁ ω₂ N y.1) ⁻¹' J') ≤
        Filter.liminf (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          B.indicator (1 : ℝ → ℝ)
            (fiberIter p ω₁ (fun m : ℤ ↦ (singleMap p ω₂)^[m.toNat] y₀.1) k x₀)) atTop := by
  have : BorelSpace I := ⟨by
    change MeasurableSpace.comap Subtype.val Real.measurableSpace = borel I
    rw [BorelSpace.measurable_eq (α := ℝ)]
    exact (@borel_comap I ℝ Subtype.val inferInstance).symm⟩
  rcases dist_fiberIter_add_partialFiberResponse_le p hω0 hω1 hM₂ hI hI_maps with
    ⟨C₀, hC₀_nn, hdist_bnd⟩
  have hlim_zero : Tendsto (fun N : ℕ ↦ C₀ * ω₁ ^ N) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hω0 hω1).const_mul C₀
  rcases Metric.tendsto_atTop.mp hlim_zero ε hε with ⟨N₁, hN₁⟩
  refine ⟨max N₁ 1, fun N hN ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hCω_lt : C₀ * ω₁ ^ N < ε := by
    have h0 := hN₁ N (le_trans (le_max_left _ _) hN)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC₀_nn (pow_nonneg hω0 N))] at h0
  let T_I : I → I := hI_maps.restrict (singleMap p ω₂) I I
  let S_N : Set I := (fun y : I ↦ partialFiberResponse p ω₁ ω₂ N y.1) ⁻¹' J'
  have hSN_meas : MeasurableSet S_N := hJ'_meas.preimage
    (continuous_partialFiberResponse p hω0 hω1 hω₂0 hω₂1 hM₂ hI hI_maps N).measurable
  have hae := ae_tendsto_birkhoffAverage_indicator_of_ergodic hErg hSN_meas
  have hiter_T : ∀ (k : ℕ) (y : I), (T_I^[k] y).1 = (singleMap p ω₂)^[k] y.1 := fun k y ↦ by
    induction k generalizing y with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]; rfl
  filter_upwards [hae] with y₀ hy₀
  intro x₀ hx₀
  let η : ℤ → ℝ := fun m ↦ (singleMap p ω₂)^[m.toNat] y₀.1
  let a : ℕ → ℝ := fun k ↦ B.indicator (1 : ℝ → ℝ) (fiberIter p ω₁ η k x₀)
  have ha_mem : ∀ k : ℕ, 0 ≤ a k ∧ a k ≤ 1 := fun k ↦ by
    by_cases hk : fiberIter p ω₁ η k x₀ ∈ B <;> simp [a, hk]
  have hind_le : ∀ k : ℕ, S_N.indicator (1 : I → ℝ) (T_I^[k] y₀) ≤ a (k + N) := fun k ↦ by
    by_cases hk : T_I^[k] y₀ ∈ S_N
    · have hmemJ' : partialFiberResponse p ω₁ ω₂ N ((singleMap p ω₂)^[k] y₀.1) ∈ J' := by
        simpa [S_N, hiter_T k y₀] using hk
      have hdist_lt : dist (fiberIter p ω₁ η (k + N) x₀)
          (partialFiberResponse p ω₁ ω₂ N ((singleMap p ω₂)^[k] y₀.1)) < ε :=
        lt_of_le_of_lt (hdist_bnd hN_ge1 k y₀.2 hx₀) hCω_lt
      simp [hk, a, hJB _ hmemJ' hdist_lt]
    · simp only [hk, Set.indicator_of_notMem, not_false_eq_true]; exact (ha_mem (k + N)).1
  have hsum_shift : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, a (k + N) ≤ (∑ k ∈ Finset.range n, a k) + (N : ℝ) := fun n ↦ by
    have h1 : ∑ k ∈ Finset.range n, a (k + N) ≤ ∑ k ∈ Finset.range (N + n), a k := by
      have hsplit := Finset.sum_range_add a N n
      have h0_nn : 0 ≤ ∑ k ∈ Finset.range N, a k := Finset.sum_nonneg fun k _ ↦ (ha_mem k).1
      have hcomm : ∑ k ∈ Finset.range n, a (N + k) = ∑ k ∈ Finset.range n, a (k + N) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]
      linarith
    have h2 : ∑ k ∈ Finset.range (N + n), a k =
        (∑ k ∈ Finset.range n, a k) + ∑ k ∈ Finset.range N, a (n + k) := by
      rw [add_comm N n]; exact Finset.sum_range_add a n N
    have h3 : ∑ k ∈ Finset.range N, a (n + k) ≤ (N : ℝ) :=
      le_trans (Finset.sum_le_sum fun k _ ↦ (ha_mem (n + k)).2) (by simp)
    linarith
  let u : ℕ → ℝ := fun n ↦ birkhoffAverage ℝ T_I (S_N.indicator (1 : I → ℝ)) n y₀ - (N : ℝ) / n
  let v : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a k
  have huv : ∀ᶠ n : ℕ in atTop, u n ≤ v n := eventually_atTop.mpr ⟨1, fun n _ ↦ by
    have hba : birkhoffAverage ℝ T_I (S_N.indicator (1 : I → ℝ)) n y₀ =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, S_N.indicator (1 : I → ℝ) (T_I^[k] y₀) := by
      simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left
      (le_trans (Finset.sum_le_sum fun k _ ↦ hind_le k) (hsum_shift n)) (by positivity : 0 ≤
        (n : ℝ)⁻¹)
    dsimp [u, v]
    rw [← hba, mul_add] at hmul
    rw [div_eq_mul_inv, mul_comm (N : ℝ) (n : ℝ)⁻¹]
    linarith⟩
  have hu_lim : Tendsto u atTop (nhds (μ.real S_N)) := by
    have hN_zero : Tendsto (fun n : ℕ ↦ (N : ℝ) / n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [u] using hy₀.sub hN_zero
  have hv_cobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop v := ⟨1, fun b hb ↦ by
    rcases eventually_atTop.mp hb with ⟨M, hM⟩
    have hsum : ∑ k ∈ Finset.range (max M 1), a k ≤ ((max M 1 : ℕ) : ℝ) :=
      le_trans (Finset.sum_le_sum fun k _ ↦ (ha_mem k).2) (by simp)
    have hvM : v (max M 1) ≤ 1 := by
      calc
        v (max M 1) ≤ ((max M 1 : ℕ) : ℝ)⁻¹ * ((max M 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    exact le_trans (hM (max M 1) (le_max_left _ _)) hvM⟩
  have hlim_le := Filter.liminf_le_liminf huv hu_lim.isBoundedUnder_ge hv_cobdd
  rwa [hu_lim.liminf_eq] at hlim_le

end

end Papers.arxiv_2601_01505
