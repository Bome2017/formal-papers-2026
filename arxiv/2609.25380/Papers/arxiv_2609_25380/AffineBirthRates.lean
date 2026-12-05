module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Eichelsbacher, "Stein Solution
   Factors via Mills Ratios: Affine Birth Rates and Symmetric Potential Distributions",
   arXiv:2609.25380 (v1), https://arxiv.org/abs/2609.25380. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.SteinMethod.BirthDeath.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Affine Birth-Rate Solution-Factor Bounds and Nonnegative-Slope Correction

Formalization under standard Lean axioms of the affine birth-rate envelope optimization and
uniform nonnegative-slope correction in Sections 3 and 4 of Peter Eichelsbacher, *Stein Solution
Factors via Mills Ratios: Affine Birth Rates and Symmetric Potential Distributions*
(`arXiv:2609.25380v1`):

1. **Affine birth-rate envelope bounds**: refined and coarse inverse square-root bounds at local
   and global maximizers (`birthDeathEnvelope_le_refined_affine`,
   `birthDeathEnvelope_le_inv_sqrt_affine`, `affine_solution_factor_bound`), together with
   asymptotic envelope decay `H_k → 0` and global maximizer attainment for `0 ≤ ρ < 1`.
2. **Uniform nonnegative-slope correction**: definition of `affineNonnegCorrection` (`κ(ρ)`),
   compactness attainment on `[0, 1 - ρ]`, uniform quadratic-rational lower bound across lattice
   indices `k ≥ 1`, strict inequality `ρ < κ(ρ)`, rational enclosure
   `23333 / 100000 < κ(0) < 23334 / 100000`, and global affine Stein-factor bounds.

## Main declarations

* `Papers.«arxiv-2609.25380».birthDeathEnvelope_le_refined_affine_of_local_max`,
  `Papers.«arxiv-2609.25380».birthDeathEnvelope_le_refined_affine`,
  `Papers.«arxiv-2609.25380».birthDeathEnvelope_le_inv_sqrt_affine_of_local_max`,
  `Papers.«arxiv-2609.25380».birthDeathEnvelope_le_inv_sqrt_affine`,
  `Papers.«arxiv-2609.25380».affine_solution_factor_bound`: refined and first-order affine
  birth-rate envelope bounds at local/global maximizers.
* `Papers.«arxiv-2609.25380».birthDeathEnvelope_tendsto_zero_of_affine`,
  `Papers.«arxiv-2609.25380».exists_max_birthDeathEnvelope_of_affine`: asymptotic decay and
  global Stein-factor attainment for `0 ≤ ρ < 1` and `a > 0`.
* `Papers.«arxiv-2609.25380».affineNonnegCorrection`,
  `Papers.«arxiv-2609.25380».exists_eq_affineNonnegCorrection`,
  `Papers.«arxiv-2609.25380».affineNonnegCorrection_le_quad`,
  `Papers.«arxiv-2609.25380».lt_affineNonnegCorrection`,
  `Papers.«arxiv-2609.25380».affineNonnegCorrection_zero_bounds`,
  `Papers.«arxiv-2609.25380».affine_nonneg_correction_lemma`,
  `Papers.«arxiv-2609.25380».affine_nonneg_correction_zero_enclosure`,
  `Papers.«arxiv-2609.25380».birthDeathSteinFactor_le_refined_affine`,
  `Papers.«arxiv-2609.25380».birthDeathSteinFactor_le_inv_sqrt_affine`,
  `Papers.«arxiv-2609.25380».geometric_affine_steinFactor_witness`: uniform nonnegative-slope
  correction `κ(ρ)`, strict lower bound `ρ < κ(ρ)`, `κ(0)` rational enclosure, and global affine
  Stein-factor bounds.

## Source correspondence

Formalizes Section 3 (`\label{sec:affine-principle}`, Theorem `thm:affine-max` with
`\label{eq:coarse-H}` and `\label{eq:refined-affine}`) and the opening of Section 4
(`\label{sec:nonnegative-slopes}`, envelope attainment and Lemma `lem:kappa-rho` with
`\label{eq:kappa-rho}`, `\label{eq:kappa-control-general}`, and `\label{eq:cstar}`) in
`MillsBirthDeath_Symmetric.tex`.

-/

@[expose] public section
noncomputable section

open Filter ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2609_25380

/-! ### 1. Affine Birth-Rate Envelope Bounds -/

section AffineMax

private lemma inv_sq_ge_of_affine_bounds {u K ρ s t : ℝ}
    (hu : 0 < u) (hK : 1 ≤ K) (hρ1 : ρ < 1) (hbk : 0 < u + ρ)
    (hs_up : s ≤ (u + ρ - K) + t / K)
    (hs_lo : (u + 1 - K) - t / u ≤ s) :
    2 * (u - ρ * K) + (K - u) ^ 2 + ((u + ρ * K) / (u + K)) ^ 2 ≤ s ^ 2 + 4 * t := by
  have hK_pos : 0 < K := by linarith
  have huK_pos : 0 < u + K := by linarith
  let t₀ : ℝ := (1 - ρ) * K * u / (u + K)
  let s₀ : ℝ := (u ^ 2 + u - K ^ 2 + ρ * K) / (u + K)
  have hs₀_up : s₀ = (u + ρ - K) + t₀ / K := by
    dsimp only [s₀, t₀]; field_simp; ring
  have hs₀_lo : s₀ = (u + 1 - K) - t₀ / u := by
    dsimp only [s₀, t₀]; field_simp; ring
  have htarget :
      2 * (u - ρ * K) + (K - u) ^ 2 + ((u + ρ * K) / (u + K)) ^ 2 = s₀ ^ 2 + 4 * t₀ := by
    dsimp only [s₀, t₀]; field_simp; ring
  let δ : ℝ := t - t₀
  have hδ_nn : 0 ≤ δ := by
    have hcomb : (u + 1 - K) - t / u ≤ (u + ρ - K) + t / K := hs_lo.trans hs_up
    have ht_split1 : t / K = t₀ / K + δ / K := by dsimp only [δ]; ring
    have ht_split2 : t / u = t₀ / u + δ / u := by dsimp only [δ]; ring
    have hs_diff : s₀ - δ / u ≤ s₀ + δ / K := by linarith
    have hdiv_nn : 0 ≤ δ * (u + K) / (u * K) := by
      have hid : δ * (u + K) / (u * K) = δ / u + δ / K := by field_simp; ring
      linarith
    have hfac : 0 < (u + K) / (u * K) := div_pos huK_pos (mul_pos hu hK_pos)
    have hmul_nn : 0 ≤ δ * ((u + K) / (u * K)) := by
      simpa [mul_div_assoc] using hdiv_nn
    exact nonneg_of_mul_nonneg_left hmul_nn hfac
  have hs_up' : s ≤ s₀ + δ / K := by
    have ht_split : t / K = t₀ / K + δ / K := by dsimp only [δ]; ring
    rw [hs₀_up]; linarith
  have hs_lo' : s₀ - δ / u ≤ s := by
    have ht_split : t / u = t₀ / u + δ / u := by dsimp only [δ]; ring
    rw [hs₀_lo]; linarith
  have hsK_pos : 0 < s₀ + 2 * K := by
    have hnum : 0 < (u + K) ^ 2 + u + ρ * K := by
      have h1 : -u * K ≤ ρ * K := mul_le_mul_of_nonneg_right (by linarith) hK_pos.le
      have h2 : 0 < u ^ 2 + u * K + K ^ 2 + u := by positivity
      linarith
    have heq : s₀ + 2 * K = ((u + K) ^ 2 + u + ρ * K) / (u + K) := by
      dsimp only [s₀]; field_simp; ring
    rw [heq]
    exact div_pos hnum huK_pos
  have hus_pos : 0 < 2 * u - s₀ := by
    have hnum : 0 < (u + K) ^ 2 - (u + ρ * K) := by
      have h1 : ρ * K ≤ 1 * K := mul_le_mul_of_nonneg_right hρ1.le hK_pos.le
      have h2 : u + K < (u + K) ^ 2 := by nlinarith
      linarith
    have heq : 2 * u - s₀ = ((u + K) ^ 2 - (u + ρ * K)) / (u + K) := by
      dsimp only [s₀]; field_simp; ring
    rw [heq]
    exact div_pos hnum huK_pos
  rw [htarget]
  rcases le_total s₀ s with hle | hge
  · let θ : ℝ := s - s₀
    have hθ_nn : 0 ≤ θ := sub_nonneg.mpr hle
    have hKθ : K * θ ≤ δ := by
      have h1 : θ ≤ δ / K := by dsimp only [θ]; linarith
      exact (le_div_iff₀' hK_pos).mp h1
    have hdecomp :
        s ^ 2 + 4 * t - (s₀ ^ 2 + 4 * t₀) =
          θ ^ 2 + 2 * (s₀ + 2 * K) * θ + 4 * (δ - K * θ) := by
      dsimp only [θ, δ]; ring
    have hnonneg : 0 ≤ θ ^ 2 + 2 * (s₀ + 2 * K) * θ + 4 * (δ - K * θ) := by positivity
    linarith
  · let θ : ℝ := s₀ - s
    have hθ_nn : 0 ≤ θ := sub_nonneg.mpr hge
    have huθ : u * θ ≤ δ := by
      have h1 : θ ≤ δ / u := by dsimp only [θ]; linarith
      exact (le_div_iff₀' hu).mp h1
    have hdecomp :
        s ^ 2 + 4 * t - (s₀ ^ 2 + 4 * t₀) =
          θ ^ 2 + 2 * (2 * u - s₀) * θ + 4 * (δ - u * θ) := by
      dsimp only [θ, δ]; ring
    have hnonneg : 0 ≤ θ ^ 2 + 2 * (2 * u - s₀) * θ + 4 * (δ - u * θ) := by positivity
    linarith

/-- Refined affine birth-rate envelope bound under local envelope maximality at state `k ≥ 1`:
when `b j = a + ρ * j` whenever `π (j + 1) ≠ 0`, with `a > 0`, `ρ < 1`, and `a ≥ ρ`, any state
`k ≥ 1` with `π k ≠ 0`, `0 < b k`, `H_{k+1} ≤ H_k`, and `(2 ≤ k → H_{k-1} ≤ H_k)` satisfies
`H_k ≤ (2(a - ρ) + ((1 - ρ)k - (a - ρ))^2 + ((a - ρ + 2ρk) / (a - ρ + (1 + ρ)k))^2)^(-1/2)`. -/
theorem birthDeathEnvelope_le_refined_affine_of_local_max
    {π b : ℕ → ℝ} [IsBirthDeathDetailedBalance π b] {a ρ : ℝ}
    (ha : 0 < a) (hρ1 : ρ < 1) (haρ : ρ ≤ a)
    (hb : ∀ j : ℕ, π (j + 1) ≠ 0 → b j = a + ρ * (j : ℝ))
    {k : ℕ} (hk1 : 1 ≤ k) (hπk : π k ≠ 0) (hbk : 0 < b k)
    (hsucc : birthDeathEnvelope π (k + 1) ≤ birthDeathEnvelope π k)
    (hpred : 2 ≤ k → birthDeathEnvelope π (k - 1) ≤ birthDeathEnvelope π k) :
    0 < 2 * (a - ρ) + ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 +
        ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2 ∧
      birthDeathEnvelope π k ≤
        1 / √(2 * (a - ρ) + ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 +
          ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2) := by
  set target : ℝ :=
    2 * (a - ρ) + ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 +
      ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2
  have haρ_nn : 0 ≤ a - ρ := sub_nonneg.mpr haρ
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have htarget_pos : 0 < target := by
    by_contra hle
    push Not at hle
    have hsq1 : 0 ≤ ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2 :=
      sq_nonneg _
    have haρ_eq0 : a - ρ = 0 := by dsimp only [target] at hle; linarith
    have hlin_eq0 : (1 - ρ) * (k : ℝ) - (a - ρ) = 0 := by
      have hsq0 : ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 ≤ 0 := by
        dsimp only [target] at hle; linarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 hsq1)
    have hmul_pos : 0 < (1 - ρ) * (k : ℝ) := mul_pos h1ρ_pos hk_pos
    linarith
  refine ⟨htarget_pos, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let K : ℝ := ((m + 1 : ℕ) : ℝ)
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; exact_mod_cast Nat.succ_pos m
  have hK_pos : 0 < K := by linarith
  have hπ_succ : π (m + 2) ≠ 0 := (birth_pos_iff (b := b) hπk).mp hbk
  have hp_pos : 0 < π (m + 1) := pi_pos_of_ne_zero (b := b) hπk
  have hb_curr : b (m + 1) = a + ρ * K := by
    simpa [K] using hb (m + 1) hπ_succ
  have hb_pred : b m = a + ρ * (m : ℝ) := hb m hπk
  let u : ℝ := b m
  have hu_pos : 0 < u := by
    by_cases hρ0 : 0 ≤ ρ
    · have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hρm_nn : 0 ≤ ρ * (m : ℝ) := mul_nonneg hρ0 hm_nn
      dsimp only [u]
      linarith [hb_pred]
    · push Not at hρ0
      have hbm1 : b (m + 1) = u + ρ := by
        dsimp only [u]
        rw [hb_pred, hb_curr]
        dsimp only [K]
        push_cast
        ring
      dsimp only [u] at hbm1 ⊢
      linarith
  have huρ_eq : u + ρ = b (m + 1) := by
    dsimp only [u]
    rw [hb_pred, hb_curr]
    dsimp only [K]
    push_cast
    ring
  have hbk_u : 0 < u + ρ := by rw [huρ_eq]; exact hbk
  have haρ_eq : a - ρ = u - ρ * K := by
    dsimp only [u]
    rw [hb_pred]
    dsimp only [K]
    push_cast
    ring
  let F : ℝ := discreteLowerTail π (m + 1)
  let Q : ℝ := discreteUpperTail π (m + 1)
  let p : ℝ := π (m + 1)
  let H : ℝ := birthDeathEnvelope π (m + 1)
  have hH_pos : 0 < H := birthDeathEnvelope_pos (b := b) (Nat.succ_pos m) hπk
  have hH_eq : H = F * Q / (K * p) := by
    dsimp only [H, F, Q, p, K]
    rw [birthDeathEnvelope_apply]
  have hKp_pos : 0 < K * p := mul_pos hK_pos hp_pos
  have hFQ_eq : F * Q = H * (K * p) := by
    rw [hH_eq, div_mul_cancel₀ _ hKp_pos.ne']
  let t : ℝ := K * p / H
  let s : ℝ := (Q - F) / H
  have ht_pos : 0 < t := div_pos hKp_pos hH_pos
  have hKp_eq : K * p = H * t := by
    dsimp only [t]
    rw [mul_div_cancel₀ _ hH_pos.ne']
  have hFQ_ht : F * Q = H ^ 2 * t := by
    rw [hFQ_eq, hKp_eq]
    ring
  have hQF_eq : Q - F = H * s := by
    dsimp only [s]
    rw [mul_div_cancel₀ _ hH_pos.ne']
  have hinv_H2 : 1 / H ^ 2 = s ^ 2 + 4 * t := by
    have hFQ1 : F + Q = 1 := discreteLowerTail_add_discreteUpperTail (b := b) (m + 1)
    have h1 : (F + Q) ^ 2 = (Q - F) ^ 2 + 4 * (F * Q) := by ring
    rw [hFQ1, one_pow, hQF_eq, hFQ_ht] at h1
    have hH2_ne : H ^ 2 ≠ 0 := (sq_pos_of_pos hH_pos).ne'
    field_simp
    linarith
  have hs_up : s ≤ (u + ρ - K) + t / K := by
    have hdb : ((m + 2 : ℕ) : ℝ) * π (m + 2) = b (m + 1) * p := by
      have h := (IsBirthDeathDetailedBalance.detailed_balance (π := π) (b := b) (m + 1)).symm
      rw [show m + 1 + 1 = m + 2 from rfl] at h
      push_cast at h ⊢
      dsimp only [p]
      linarith
    have hF_succ : discreteLowerTail π (m + 2) = F + p := discreteLowerTail_succ π (m + 1)
    have hQ_succ : discreteUpperTail π (m + 2) = Q - p := by
      have hq := discreteUpperTail_eq_succ_add (π := π) (b := b) (m + 1)
      dsimp only [Q, p]
      linarith
    have hsucc' : (F + p) * (Q - p) / (b (m + 1) * p) ≤ F * Q / (K * p) := by
      have h0 : birthDeathEnvelope π (m + 2) ≤ birthDeathEnvelope π (m + 1) := hsucc
      rw [birthDeathEnvelope_apply, birthDeathEnvelope_apply, hF_succ, hQ_succ, hdb] at h0
      exact h0
    have hbp_pos : 0 < b (m + 1) * p := mul_pos hbk hp_pos
    have hpoly : K * ((F + p) * (Q - p)) ≤ b (m + 1) * (F * Q) := by
      rw [div_le_div_iff₀ hbp_pos hKp_pos] at hsucc'
      nlinarith
    have hp_eq : p = H * t / K := by rw [← hKp_eq]; field_simp
    have hpoly2 : H ^ 2 * t * (K + s - t / K) ≤ H ^ 2 * t * (u + ρ) := by
      have hlhs : K * ((F + p) * (Q - p)) = H ^ 2 * t * (K + s - t / K) := by
        calc K * ((F + p) * (Q - p))
          _ = K * (F * Q + p * (Q - F) - p ^ 2) := by ring
          _ = K * (H ^ 2 * t + (H * t / K) * (H * s) - (H * t / K) ^ 2) := by
            rw [hFQ_ht, hp_eq, hQF_eq]
          _ = H ^ 2 * t * (K + s - t / K) := by field_simp
      have hrhs : b (m + 1) * (F * Q) = H ^ 2 * t * (u + ρ) := by
        rw [← huρ_eq, hFQ_ht]; ring
      linarith
    have hH2t_pos : 0 < H ^ 2 * t := mul_pos (sq_pos_of_pos hH_pos) ht_pos
    have hcancel : K + s - t / K ≤ u + ρ := le_of_mul_le_mul_left hpoly2 hH2t_pos
    linarith
  have hs_lo : (u + 1 - K) - t / u ≤ s := by
    have hpred_poly : (u * F - K * p) * (u * Q + K * p) ≤ u * (m : ℝ) * (F * Q) := by
      cases m with
      | zero =>
        have hF0 : F = π 0 := by
          dsimp only [F]
          rw [discreteLowerTail_apply, Finset.sum_range_one]
        have hdb0 : b 0 * π 0 = π 1 := by
          simpa using IsBirthDeathDetailedBalance.detailed_balance (π := π) (b := b) 0
        have huF : u * F = K * p := by
          dsimp only [u, K, p]
          rw [hF0, hdb0]
          push_cast
          ring
        rw [huF, sub_self, zero_mul, Nat.cast_zero, mul_zero, zero_mul]
      | succ r =>
        have hr2 : 2 ≤ r + 2 := by omega
        have hpred_r : birthDeathEnvelope π (r + 1) ≤ birthDeathEnvelope π (r + 2) := hpred hr2
        have hπ_r1 : π (r + 1) ≠ 0 :=
          IsBirthDeathDetailedBalance.support_contiguous (r + 1) hπk
        have hp_r1_pos : 0 < π (r + 1) := pi_pos_of_ne_zero (b := b) hπ_r1
        have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
        have hdb_r1 : u * π (r + 1) = K * p := by
          have h := IsBirthDeathDetailedBalance.detailed_balance (π := π) (b := b) (r + 1)
          dsimp only [u, K, p]
          push_cast at h ⊢
          linarith
        have hF_r1 : discreteLowerTail π (r + 1) = F - π (r + 1) := by
          have hs := discreteLowerTail_succ π (r + 1)
          dsimp only [F]
          linarith
        have hQ_r1 : discreteUpperTail π (r + 1) = Q + π (r + 1) := by
          rw [discreteUpperTail_eq_succ_add (π := π) (b := b) (r + 1)]
          dsimp only [Q]
          ring
        have hr1_den_pos : 0 < ((r + 1 : ℕ) : ℝ) * π (r + 1) := mul_pos hr1_pos hp_r1_pos
        have hdiv :
            (F - π (r + 1)) * (Q + π (r + 1)) / (((r + 1 : ℕ) : ℝ) * π (r + 1)) ≤
              F * Q / (K * p) := by
          have h0 := hpred_r
          rw [birthDeathEnvelope_apply, birthDeathEnvelope_apply, hF_r1, hQ_r1] at h0
          exact h0
        rw [div_le_div_iff₀ hr1_den_pos hKp_pos] at hdiv
        have hmul_u2 :
            u ^ 2 * ((F - π (r + 1)) * (Q + π (r + 1)) * (K * p)) ≤
              u ^ 2 * (F * Q * (((r + 1 : ℕ) : ℝ) * π (r + 1))) :=
          mul_le_mul_of_nonneg_left hdiv (sq_nonneg u)
        have hlhs_eq :
            u ^ 2 * ((F - π (r + 1)) * (Q + π (r + 1)) * (K * p)) =
              (K * p) * ((u * F - K * p) * (u * Q + K * p)) := by
          calc u ^ 2 * ((F - π (r + 1)) * (Q + π (r + 1)) * (K * p))
            _ = (K * p) * ((u * F - u * π (r + 1)) * (u * Q + u * π (r + 1))) := by ring
            _ = (K * p) * ((u * F - K * p) * (u * Q + K * p)) := by rw [hdb_r1]
        have hrhs_eq :
            u ^ 2 * (F * Q * (((r + 1 : ℕ) : ℝ) * π (r + 1))) =
              (K * p) * (u * ((r + 1 : ℕ) : ℝ) * (F * Q)) := by
          calc u ^ 2 * (F * Q * (((r + 1 : ℕ) : ℝ) * π (r + 1)))
            _ = (u * π (r + 1)) * (u * ((r + 1 : ℕ) : ℝ) * (F * Q)) := by ring
            _ = (K * p) * (u * ((r + 1 : ℕ) : ℝ) * (F * Q)) := by rw [hdb_r1]
        rw [hlhs_eq, hrhs_eq] at hmul_u2
        exact le_of_mul_le_mul_left hmul_u2 hKp_pos
    have hm_eq : (m : ℝ) = K - 1 := by dsimp only [K]; push_cast; ring
    have hpoly2 : H ^ 2 * t * (u ^ 2 - u * s - t) ≤ H ^ 2 * t * (u * (K - 1)) := by
      have hlhs : (u * F - K * p) * (u * Q + K * p) = H ^ 2 * t * (u ^ 2 - u * s - t) := by
        calc (u * F - K * p) * (u * Q + K * p)
          _ = u ^ 2 * (F * Q) - u * (Q - F) * (K * p) - (K * p) ^ 2 := by ring
          _ = u ^ 2 * (H ^ 2 * t) - u * (H * s) * (H * t) - (H * t) ^ 2 := by
            rw [hFQ_ht, hQF_eq, hKp_eq]
          _ = H ^ 2 * t * (u ^ 2 - u * s - t) := by ring
      have hrhs : u * (m : ℝ) * (F * Q) = H ^ 2 * t * (u * (K - 1)) := by
        rw [hm_eq, hFQ_ht]; ring
      linarith
    have hH2t_pos : 0 < H ^ 2 * t := mul_pos (sq_pos_of_pos hH_pos) ht_pos
    have hcancel : u ^ 2 - u * s - t ≤ u * (K - 1) := le_of_mul_le_mul_left hpoly2 hH2t_pos
    have hus_le : u * ((u + 1 - K) - t / u) ≤ u * s := by
      have heq : u * ((u + 1 - K) - t / u) = u ^ 2 + u - u * K - t := by field_simp
      linarith
    exact le_of_mul_le_mul_left hus_le hu_pos
  have hineq := inv_sq_ge_of_affine_bounds hu_pos hK_ge1 hρ1 hbk_u hs_up hs_lo
  have htarget_eq :
      target = 2 * (u - ρ * K) + (K - u) ^ 2 + ((u + ρ * K) / (u + K)) ^ 2 := by
    have hm_cast : ((m.succ : ℕ) : ℝ) = K := by rfl
    dsimp only [target]
    rw [hm_cast, haρ_eq]
    ring
  have hle_inv_H2 : target ≤ 1 / H ^ 2 := by linarith
  have hH2_le : H ^ 2 ≤ 1 / target := by
    rw [le_div_iff₀ htarget_pos]
    have h1 : H ^ 2 * target ≤ H ^ 2 * (1 / H ^ 2) :=
      mul_le_mul_of_nonneg_left hle_inv_H2 (sq_nonneg H)
    have h2 : H ^ 2 * (1 / H ^ 2) = 1 := mul_one_div_cancel (sq_pos_of_pos hH_pos).ne'
    linarith
  change H ≤ 1 / √target
  calc H = √(H ^ 2) := (Real.sqrt_sq hH_pos.le).symm
    _ ≤ √(1 / target) := Real.sqrt_le_sqrt hH2_le
    _ = 1 / √target := by rw [one_div, Real.sqrt_inv, one_div]

/-- Refined affine birth-rate envelope bound at a global envelope maximizer `k ≥ 1`: when
`b j = a + ρ * j` whenever `π (j + 1) ≠ 0`, with `a > 0`, `ρ < 1`, and `a ≥ ρ`, any state
`k ≥ 1` with `π k ≠ 0`, `0 < b k`, and
`∀ j ≥ 1, π j ≠ 0 → birthDeathEnvelope π j ≤ birthDeathEnvelope π k` satisfies
`H_k ≤ (2(a - ρ) + ((1 - ρ)k - (a - ρ))^2 + ((a - ρ + 2ρk) / (a - ρ + (1 + ρ)k))^2)^(-1/2)`. -/
theorem birthDeathEnvelope_le_refined_affine
    {π b : ℕ → ℝ} [IsBirthDeathDetailedBalance π b] {a ρ : ℝ}
    (ha : 0 < a) (hρ1 : ρ < 1) (haρ : ρ ≤ a)
    (hb : ∀ j : ℕ, π (j + 1) ≠ 0 → b j = a + ρ * (j : ℝ))
    {k : ℕ} (hk1 : 1 ≤ k) (hπk : π k ≠ 0) (hbk : 0 < b k)
    (hmax : ∀ j : ℕ, 1 ≤ j → π j ≠ 0 → birthDeathEnvelope π j ≤ birthDeathEnvelope π k) :
    0 < 2 * (a - ρ) + ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 +
        ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2 ∧
      birthDeathEnvelope π k ≤
        1 / √(2 * (a - ρ) + ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 +
          ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2) := by
  refine birthDeathEnvelope_le_refined_affine_of_local_max (b := b) ha hρ1 haρ hb hk1 hπk hbk ?_ ?_
  · exact hmax (k + 1) (by omega) ((birth_pos_iff (b := b) hπk).mp hbk)
  · intro hk2
    have hπ_pred : π (k - 1) ≠ 0 := by
      have hπ_succ : π ((k - 1) + 1) ≠ 0 := by rwa [show (k - 1) + 1 = k by omega]
      exact IsBirthDeathDetailedBalance.support_contiguous (k - 1) hπ_succ
    exact hmax (k - 1) (by omega) hπ_pred

/-- First-order inverse square-root affine envelope bound under local envelope maximality at
`k ≥ 1`: when `a > ρ` and `ρ < 1`, `H_k ≤ 1 / √(2(a - ρ))`. -/
theorem birthDeathEnvelope_le_inv_sqrt_affine_of_local_max
    {π b : ℕ → ℝ} [IsBirthDeathDetailedBalance π b] {a ρ : ℝ}
    (ha : 0 < a) (hρ1 : ρ < 1) (haρ : ρ < a)
    (hb : ∀ j : ℕ, π (j + 1) ≠ 0 → b j = a + ρ * (j : ℝ))
    {k : ℕ} (hk1 : 1 ≤ k) (hπk : π k ≠ 0) (hbk : 0 < b k)
    (hsucc : birthDeathEnvelope π (k + 1) ≤ birthDeathEnvelope π k)
    (hpred : 2 ≤ k → birthDeathEnvelope π (k - 1) ≤ birthDeathEnvelope π k) :
    birthDeathEnvelope π k ≤ 1 / √(2 * (a - ρ)) := by
  have href := birthDeathEnvelope_le_refined_affine_of_local_max
    (b := b) ha hρ1 haρ.le hb hk1 hπk hbk hsucc hpred
  have h2aρ : 0 < 2 * (a - ρ) := by linarith
  have hsqrt_pos : 0 < √(2 * (a - ρ)) := Real.sqrt_pos.mpr h2aρ
  have hle_rad :
      2 * (a - ρ) ≤
        2 * (a - ρ) + ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 +
          ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2 := by
    have h1 : 0 ≤ ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2 :=
      sq_nonneg _
    linarith
  have hsqrt_le :
      √(2 * (a - ρ)) ≤
        √(2 * (a - ρ) + ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 +
          ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2) :=
    Real.sqrt_le_sqrt hle_rad
  exact href.2.trans (one_div_le_one_div_of_le hsqrt_pos hsqrt_le)

/-- First-order inverse square-root affine envelope bound at a global envelope maximizer `k ≥ 1`:
when `a > ρ` and `ρ < 1`, `H_k ≤ 1 / √(2(a - ρ))`. -/
theorem birthDeathEnvelope_le_inv_sqrt_affine
    {π b : ℕ → ℝ} [IsBirthDeathDetailedBalance π b] {a ρ : ℝ}
    (ha : 0 < a) (hρ1 : ρ < 1) (haρ : ρ < a)
    (hb : ∀ j : ℕ, π (j + 1) ≠ 0 → b j = a + ρ * (j : ℝ))
    {k : ℕ} (hk1 : 1 ≤ k) (hπk : π k ≠ 0) (hbk : 0 < b k)
    (hmax : ∀ j : ℕ, 1 ≤ j → π j ≠ 0 → birthDeathEnvelope π j ≤ birthDeathEnvelope π k) :
    birthDeathEnvelope π k ≤ 1 / √(2 * (a - ρ)) := by
  have href := birthDeathEnvelope_le_refined_affine
    (b := b) ha hρ1 haρ.le hb hk1 hπk hbk hmax
  have h2aρ : 0 < 2 * (a - ρ) := by linarith
  have hsqrt_pos : 0 < √(2 * (a - ρ)) := Real.sqrt_pos.mpr h2aρ
  have hle_rad :
      2 * (a - ρ) ≤
        2 * (a - ρ) + ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 +
          ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2 := by
    have h1 : 0 ≤ ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2 :=
      sq_nonneg _
    linarith
  have hsqrt_le :
      √(2 * (a - ρ)) ≤
        √(2 * (a - ρ) + ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 +
          ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2) :=
    Real.sqrt_le_sqrt hle_rad
  exact href.2.trans (one_div_le_one_div_of_le hsqrt_pos hsqrt_le)

/-- For an affine birth--death distribution with `b j = a + ρ * j`, `0 ≤ ρ < 1`, and `a > 0`,
the pointwise Stein envelope `birthDeathEnvelope π k` vanishes as `k → ∞`. -/
theorem birthDeathEnvelope_tendsto_zero_of_affine
    {π b : ℕ → ℝ} [IsBirthDeathDetailedBalance π b] {a ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    (hb : ∀ j : ℕ, b j = a + ρ * (j : ℝ)) :
    Tendsto (birthDeathEnvelope π) atTop (𝓝 0) := by
  have hpi_ne : ∀ n : ℕ, π n ≠ 0 := by
    intro n
    cases n with
    | zero => exact IsBirthDeathDetailedBalance.pi_zero_pos.ne'
    | succ m =>
      intro hzero
      have hbm : b m = 0 := IsBirthDeathDetailedBalance.birth_zero_of_succ_zero m hzero
      rw [hb m] at hbm
      have hρm : (0 : ℝ) ≤ ρ * (m : ℝ) := mul_nonneg hρ0 (Nat.cast_nonneg m)
      linarith
  let q : ℝ := (ρ + 1) / 2
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  obtain ⟨N, hN⟩ := exists_nat_ge (a / (1 - q))
  have haN : a ≤ (1 - q) * (N : ℝ) := (div_le_iff₀' h1q).mp hN
  have hstep : ∀ k j : ℕ, N ≤ k → π (k + j) ≤ π k * q ^ j := by
    intro k j hkN
    induction j with
    | zero => simp
    | succ j ih =>
      have hkj_ge : (N : ℝ) ≤ ((k + j : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ k + j)
      have ha_kj : a ≤ (1 - q) * ((k + j : ℕ) : ℝ) :=
        haN.trans (mul_le_mul_of_nonneg_left hkj_ge h1q.le)
      have hq_id : (1 - q) + ρ = q := by dsimp only [q]; ring
      have hb_le : b (k + j) ≤ q * ((k + j + 1 : ℕ) : ℝ) := by
        rw [hb (k + j)]
        have h1 : a + ρ * ((k + j : ℕ) : ℝ) ≤ q * ((k + j : ℕ) : ℝ) := by
          calc a + ρ * ((k + j : ℕ) : ℝ)
            _ ≤ (1 - q) * ((k + j : ℕ) : ℝ) + ρ * ((k + j : ℕ) : ℝ) := by linarith
            _ = ((1 - q) + ρ) * ((k + j : ℕ) : ℝ) := by ring
            _ = q * ((k + j : ℕ) : ℝ) := by rw [hq_id]
        have h2 : q * ((k + j : ℕ) : ℝ) ≤ q * ((k + j + 1 : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hq0.le
          exact_mod_cast Nat.le_succ (k + j)
        exact h1.trans h2
      have hdb : ((k + j + 1 : ℕ) : ℝ) * π (k + j + 1) = b (k + j) * π (k + j) := by
        have h := (IsBirthDeathDetailedBalance.detailed_balance (π := π) (b := b) (k + j)).symm
        rw [show k + j + 1 = (k + j) + 1 from rfl]
        push_cast at h ⊢
        linarith
      have hmul :
          ((k + j + 1 : ℕ) : ℝ) * π (k + j + 1) ≤
            ((k + j + 1 : ℕ) : ℝ) * (q * π (k + j)) := by
        rw [hdb]
        calc b (k + j) * π (k + j)
          _ ≤ (q * ((k + j + 1 : ℕ) : ℝ)) * π (k + j) :=
            mul_le_mul_of_nonneg_right hb_le (IsBirthDeathDetailedBalance.pi_nonneg _)
          _ = ((k + j + 1 : ℕ) : ℝ) * (q * π (k + j)) := by ring
      have hkj1_pos : (0 : ℝ) < ((k + j + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos (k + j)
      have hpi_succ : π (k + j + 1) ≤ q * π (k + j) :=
        le_of_mul_le_mul_left hmul hkj1_pos
      calc π (k + (j + 1))
        _ = π (k + j + 1) := by rw [add_assoc]
        _ ≤ q * π (k + j) := hpi_succ
        _ ≤ q * (π k * q ^ j) := mul_le_mul_of_nonneg_left ih hq0.le
        _ = π k * q ^ (j + 1) := by ring
  let M : ℕ := max N 1
  have hle : ∀ k : ℕ, M ≤ k → birthDeathEnvelope π k ≤ 1 / ((k : ℝ) * (1 - q)) := by
    intro k hkM
    have hkN : N ≤ k := (le_max_left N 1).trans hkM
    have hk1 : 1 ≤ k := (le_max_right N 1).trans hkM
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hpk_pos : 0 < π k := pi_pos_of_ne_zero (b := b) (hpi_ne k)
    have hQ : discreteUpperTail π k ≤ π k / (1 - q) := by
      rw [discreteUpperTail_apply]
      have hsum_geom : Summable (fun j : ℕ ↦ π k * q ^ j) :=
        (summable_geometric_of_lt_one hq0.le hq1).mul_left (π k)
      have htsum_le : ∑' j : ℕ, π (k + j) ≤ ∑' j : ℕ, π k * q ^ j :=
        (summable_pi_shift (b := b) k).tsum_le_tsum (fun j ↦ hstep k j hkN) hsum_geom
      have htsum_eq : ∑' j : ℕ, π k * q ^ j = π k / (1 - q) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1, div_eq_mul_inv]
      linarith
    have hF1 : discreteLowerTail π k ≤ 1 := discreteLowerTail_le_one (b := b) k
    have hQ_nn : 0 ≤ discreteUpperTail π k := discreteUpperTail_nonneg (b := b) k
    have hden_pos : 0 < (k : ℝ) * π k := mul_pos hk_pos hpk_pos
    rw [birthDeathEnvelope_apply]
    calc discreteLowerTail π k * discreteUpperTail π k / ((k : ℝ) * π k)
      _ ≤ 1 * (π k / (1 - q)) / ((k : ℝ) * π k) := by
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        exact mul_le_mul hF1 hQ hQ_nn zero_le_one
      _ = 1 / ((k : ℝ) * (1 - q)) := by
        have hpk_ne : π k ≠ 0 := hpk_pos.ne'
        have h1q_ne : 1 - q ≠ 0 := h1q.ne'
        field_simp
  have htend_rhs : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) * (1 - q))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const h1q)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (eventually_atTop.mpr ⟨M, fun k _ ↦ birthDeathEnvelope_nonneg (b := b) k⟩)
    (eventually_atTop.mpr ⟨M, hle⟩)

/-- For an affine birth--death distribution with `b j = a + ρ * j`, `0 ≤ ρ < 1`, and `a > 0`,
there exists a state `k ≥ 1` with `π k ≠ 0` and `0 < b k` attaining `birthDeathSteinFactor π`. -/
theorem exists_max_birthDeathEnvelope_of_affine
    {π b : ℕ → ℝ} [IsBirthDeathDetailedBalance π b] {a ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    (hb : ∀ j : ℕ, b j = a + ρ * (j : ℝ)) :
    ∃ k : ℕ, 1 ≤ k ∧ π k ≠ 0 ∧ 0 < b k ∧
      birthDeathEnvelope π k = birthDeathSteinFactor π := by
  have htend := birthDeathEnvelope_tendsto_zero_of_affine (π := π) (b := b) hρ0 hρ1 ha hb
  have hπ1 : π 1 ≠ 0 := by
    intro hzero
    have hb0 : b 0 = 0 := IsBirthDeathDetailedBalance.birth_zero_of_succ_zero (π := π) 0 hzero
    rw [hb 0] at hb0
    simp only [Nat.cast_zero, mul_zero, add_zero] at hb0
    linarith
  obtain ⟨k, hk1, hπk, hmax⟩ := exists_max_birthDeathEnvelope_of_tendsto_zero (b := b) htend hπ1
  have hbk : 0 < b k := by
    rw [hb k]
    have hρk : (0 : ℝ) ≤ ρ * (k : ℝ) := mul_nonneg hρ0 (Nat.cast_nonneg k)
    linarith
  exact ⟨k, hk1, hπk, hbk, hmax⟩

end AffineMax

/-! ### 2. Uniform Correction for Nonnegative Affine Slopes -/

section KappaRho

/-- Uniform affine correction factor
`κ(ρ) = sInf ((fun e ↦ e^2 + ((1 + ρ - e) / (2 - e))^2) '' Set.Icc 0 (1 - ρ))`
for nonnegative affine birth-rate slopes `ρ ∈ [0, 1)`. -/
def affineNonnegCorrection (ρ : ℝ) : ℝ :=
  sInf ((fun e : ℝ ↦ e ^ 2 + ((1 + ρ - e) / (2 - e)) ^ 2) '' Set.Icc 0 (1 - ρ))

/-- Definitional equation for `affineNonnegCorrection`. -/
theorem affineNonnegCorrection_def (ρ : ℝ) :
    affineNonnegCorrection ρ =
      sInf ((fun e : ℝ ↦ e ^ 2 + ((1 + ρ - e) / (2 - e)) ^ 2) '' Set.Icc 0 (1 - ρ)) := by
  rfl

/-- Pointwise evaluation of `affineNonnegCorrection ρ`. -/
@[simp, grind =] theorem affineNonnegCorrection_apply (ρ : ℝ) :
    affineNonnegCorrection ρ =
      sInf ((fun e : ℝ ↦ e ^ 2 + ((1 + ρ - e) / (2 - e)) ^ 2) '' Set.Icc 0 (1 - ρ)) := by
  rfl

/-- Nonnegativity of `affineNonnegCorrection ρ`. -/
theorem affineNonnegCorrection_nonneg (ρ : ℝ) : 0 ≤ affineNonnegCorrection ρ := by
  rw [affineNonnegCorrection_apply]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨e, -, rfl⟩
  positivity

/-- Pointwise upper bound `affineNonnegCorrection ρ ≤ e^2 + ((1 + ρ - e) / (2 - e))^2` for any
`e ∈ Set.Icc 0 (1 - ρ)`. -/
theorem affineNonnegCorrection_le {ρ e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) (1 - ρ)) :
    affineNonnegCorrection ρ ≤ e ^ 2 + ((1 + ρ - e) / (2 - e)) ^ 2 := by
  rw [affineNonnegCorrection_apply]
  refine csInf_le ⟨0, ?_⟩ ⟨e, he, rfl⟩
  rintro _ ⟨x, -, rfl⟩
  positivity

/-- Attainment of `affineNonnegCorrection ρ` on the compact interval `Set.Icc 0 (1 - ρ)` for
`0 ≤ ρ < 1`. -/
theorem exists_eq_affineNonnegCorrection {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ e ∈ Set.Icc (0 : ℝ) (1 - ρ),
      affineNonnegCorrection ρ = e ^ 2 + ((1 + ρ - e) / (2 - e)) ^ 2 := by
  let f : ℝ → ℝ := fun e ↦ e ^ 2 + ((1 + ρ - e) / (2 - e)) ^ 2
  have hne : (Set.Icc (0 : ℝ) (1 - ρ)).Nonempty := ⟨0, le_rfl, sub_nonneg.mpr hρ1.le⟩
  have hcont : ContinuousOn f (Set.Icc 0 (1 - ρ)) := by
    refine ContinuousOn.add (continuousOn_id.pow 2) (ContinuousOn.pow ?_ 2)
    refine ContinuousOn.div (continuousOn_const.sub continuousOn_id)
      (continuousOn_const.sub continuousOn_id) ?_
    intro e he
    have he_le : e ≤ 1 - ρ := he.2
    linarith
  obtain ⟨e, he_mem, he_min⟩ := isCompact_Icc.exists_isMinOn hne hcont
  refine ⟨e, he_mem, ?_⟩
  rw [affineNonnegCorrection_apply]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, by rintro _ ⟨x, -, rfl⟩; positivity⟩ ⟨e, he_mem, rfl⟩
  · refine le_csInf ⟨f e, e, he_mem, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact he_min hx

/-- Uniform quadratic-rational lower bound for `affineNonnegCorrection ρ`: for `0 ≤ ρ < 1`,
`a ≥ ρ`, and every `k : ℕ` with `1 ≤ k`,
`affineNonnegCorrection ρ ≤ ((1 - ρ) * k - (a - ρ))^2 + ((a - ρ + 2ρk) / (a - ρ + (1 + ρ)k))^2`. -/
theorem affineNonnegCorrection_le_quad {a ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (haρ : ρ ≤ a)
    {k : ℕ} (hk1 : 1 ≤ k) :
    affineNonnegCorrection ρ ≤
      ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 +
        ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  let e : ℝ := (1 - ρ) - (a - ρ) / (k : ℝ)
  have he_le : e ≤ 1 - ρ := by
    have hdiv_nn : 0 ≤ (a - ρ) / (k : ℝ) := div_nonneg (sub_nonneg.mpr haρ) hk_pos.le
    dsimp only [e]
    linarith
  have h2e_pos : 0 < 2 - e := by
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    linarith
  have hterm1 : (1 - ρ) * (k : ℝ) - (a - ρ) = (k : ℝ) * e := by
    dsimp only [e]; field_simp
  have hterm2 :
      (a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ)) = (1 + ρ - e) / (2 - e) := by
    have hden1 : a - ρ + (1 + ρ) * (k : ℝ) = (k : ℝ) * (2 - e) := by
      dsimp only [e]; field_simp; ring
    have hnum1 : a - ρ + 2 * ρ * (k : ℝ) = (k : ℝ) * (1 + ρ - e) := by
      dsimp only [e]; field_simp; ring
    rw [hnum1, hden1, mul_div_mul_left _ _ hk_pos.ne']
  rw [hterm1, hterm2]
  by_cases he0 : 0 ≤ e
  · have he_mem : e ∈ Set.Icc (0 : ℝ) (1 - ρ) := ⟨he0, he_le⟩
    have hle := affineNonnegCorrection_le he_mem
    have hke_sq : e ^ 2 ≤ ((k : ℝ) * e) ^ 2 := by
      have hk2 : 1 ≤ (k : ℝ) ^ 2 := by nlinarith
      calc e ^ 2 = 1 * e ^ 2 := (one_mul _).symm
        _ ≤ (k : ℝ) ^ 2 * e ^ 2 := mul_le_mul_of_nonneg_right hk2 (sq_nonneg e)
        _ = ((k : ℝ) * e) ^ 2 := by ring
    linarith
  · push Not at he0
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 - ρ) := ⟨le_rfl, sub_nonneg.mpr hρ1.le⟩
    have hle0 := affineNonnegCorrection_le h0_mem
    have hratio_lt : (1 + ρ - 0) / (2 - 0) < (1 + ρ - e) / (2 - e) := by
      rw [div_lt_div_iff₀ (by norm_num) h2e_pos]
      have hneg_e : 0 < -e := neg_pos.mpr he0
      have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
      have hprod : 0 < (-e) * (1 - ρ) := mul_pos hneg_e h1ρ
      linarith
    have hratio0_pos : 0 < (1 + ρ - 0) / (2 - 0) := by linarith
    have hsq_le : ((1 + ρ - 0) / (2 - 0)) ^ 2 ≤ ((1 + ρ - e) / (2 - e)) ^ 2 := by
      nlinarith
    have hke_nn : 0 ≤ ((k : ℝ) * e) ^ 2 := sq_nonneg _
    linarith

/-- Strict lower bound `ρ < affineNonnegCorrection ρ` for all `0 ≤ ρ < 1`. -/
theorem lt_affineNonnegCorrection {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ρ < affineNonnegCorrection ρ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hmargin : 0 < (3 / 16 : ℝ) * (1 - ρ) ^ 2 := by positivity
  have hle_inf : ρ + (3 / 16 : ℝ) * (1 - ρ) ^ 2 ≤ affineNonnegCorrection ρ := by
    rw [affineNonnegCorrection_apply]
    refine le_csInf ⟨_, 0, ⟨le_rfl, h1ρ.le⟩, rfl⟩ ?_
    rintro _ ⟨e, he, rfl⟩
    have he0 : 0 ≤ e := he.1
    have he1 : e ≤ 1 - ρ := he.2
    have h2e_ge : 1 ≤ 2 - e := by linarith
    have h2e_le : 2 - e ≤ 2 := by linarith
    have h2e_sq_pos : 0 < (2 - e) ^ 2 := by positivity
    have h2e_sq_le : (2 - e) ^ 2 ≤ 4 := by nlinarith
    have hid :
        (2 - e) ^ 2 * e ^ 2 + (1 + ρ - e) ^ 2 - ρ * (2 - e) ^ 2 =
          (e * (2 - e) - (1 - ρ) / 2) ^ 2 + (3 / 4 : ℝ) * (1 - ρ) ^ 2 := by
      ring
    have hnum_ge : (3 / 4 : ℝ) * (1 - ρ) ^ 2 ≤
        (2 - e) ^ 2 * e ^ 2 + (1 + ρ - e) ^ 2 - ρ * (2 - e) ^ 2 := by
      have hsq : 0 ≤ (e * (2 - e) - (1 - ρ) / 2) ^ 2 := sq_nonneg _
      linarith
    have hdiv_ge :
        (3 / 16 : ℝ) * (1 - ρ) ^ 2 ≤
          ((2 - e) ^ 2 * e ^ 2 + (1 + ρ - e) ^ 2 - ρ * (2 - e) ^ 2) / (2 - e) ^ 2 := by
      rw [le_div_iff₀ h2e_sq_pos]
      have h1 : (3 / 16 : ℝ) * (1 - ρ) ^ 2 * (2 - e) ^ 2 ≤ (3 / 16 : ℝ) * (1 - ρ) ^ 2 * 4 :=
        mul_le_mul_of_nonneg_left h2e_sq_le (by positivity)
      linarith
    have hrew :
        ((2 - e) ^ 2 * e ^ 2 + (1 + ρ - e) ^ 2 - ρ * (2 - e) ^ 2) / (2 - e) ^ 2 =
          e ^ 2 + ((1 + ρ - e) / (2 - e)) ^ 2 - ρ := by
      field_simp
    linarith
  linarith

/-- Strict positivity of `affineNonnegCorrection ρ` for `0 ≤ ρ < 1`. -/
theorem affineNonnegCorrection_pos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    0 < affineNonnegCorrection ρ :=
  hρ0.trans_lt (lt_affineNonnegCorrection hρ0 hρ1)

/-- Tight rational enclosure `23333 / 100000 < affineNonnegCorrection 0 < 23334 / 100000`
(`κ(0) ≈ 0.23333899`). -/
theorem affineNonnegCorrection_zero_bounds :
    (23333 / 100000 : ℝ) < affineNonnegCorrection 0 ∧
      affineNonnegCorrection 0 < 23334 / 100000 := by
  constructor
  · have hle : (7 / 30 : ℝ) ≤ affineNonnegCorrection 0 := by
      rw [affineNonnegCorrection_apply]
      refine le_csInf ⟨_, 0, ⟨le_rfl, by norm_num⟩, rfl⟩ ?_
      rintro _ ⟨e, he, rfl⟩
      have he0 : 0 ≤ e := he.1
      have he1 : e ≤ 1 := by linarith [he.2]
      have h2e_ne : 2 - e ≠ 0 := by linarith
      have h2e_pos : 0 < (2 - e) ^ 2 := by positivity
      have hid :
          (2 - e) ^ 2 * e ^ 2 + (1 + 0 - e) ^ 2 - (7 / 30 : ℝ) * (2 - e) ^ 2 =
            119 / 6125625 + (121 / 450 : ℝ) * (e - 16 / 121) ^ 2 +
              (e - 2 / 15) ^ 2 * (e - 28 / 15) ^ 2 := by
        ring
      have hpos :
          0 ≤ (2 - e) ^ 2 * e ^ 2 + (1 + 0 - e) ^ 2 - (7 / 30 : ℝ) * (2 - e) ^ 2 := by
        have h1 : 0 ≤ (121 / 450 : ℝ) * (e - 16 / 121) ^ 2 := by positivity
        have h2 : 0 ≤ (e - 2 / 15) ^ 2 * (e - 28 / 15) ^ 2 := by positivity
        linarith
      have hdiv :
          0 ≤ ((2 - e) ^ 2 * e ^ 2 + (1 + 0 - e) ^ 2 - (7 / 30 : ℝ) * (2 - e) ^ 2) /
            (2 - e) ^ 2 :=
        div_nonneg hpos h2e_pos.le
      have hrew :
          ((2 - e) ^ 2 * e ^ 2 + (1 + 0 - e) ^ 2 - (7 / 30 : ℝ) * (2 - e) ^ 2) / (2 - e) ^ 2 =
            e ^ 2 + ((1 + 0 - e) / (2 - e)) ^ 2 - 7 / 30 := by
        field_simp
      linarith
    linarith
  · have hmem : (2 / 15 : ℝ) ∈ Set.Icc (0 : ℝ) (1 - 0) := ⟨by norm_num, by norm_num⟩
    have hle := affineNonnegCorrection_le hmem
    linarith

end KappaRho

/-! ### 3. Global Affine Stein Factor Bounds and Canonical Witnesses -/

section GlobalAffineBounds

/-- Global birth--death Stein factor bound for affine birth rates `b j = a + ρ * j` with
`0 ≤ ρ < 1`, `a > 0`, and `a ≥ ρ`:
`birthDeathSteinFactor π ≤ 1 / √(2(a - ρ) + affineNonnegCorrection ρ)`. -/
theorem birthDeathSteinFactor_le_refined_affine
    {π b : ℕ → ℝ} [IsBirthDeathDetailedBalance π b] {a ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ha : 0 < a) (haρ : ρ ≤ a)
    (hb : ∀ j : ℕ, b j = a + ρ * (j : ℝ)) :
    birthDeathSteinFactor π ≤ 1 / √(2 * (a - ρ) + affineNonnegCorrection ρ) := by
  obtain ⟨k, hk1, hπk, hbk, hmax⟩ :=
    exists_max_birthDeathEnvelope_of_affine (π := π) (b := b) hρ0 hρ1 ha hb
  have hmax_all : ∀ j : ℕ, 1 ≤ j → π j ≠ 0 → birthDeathEnvelope π j ≤ birthDeathEnvelope π k := by
    intro j hj1 hπj
    rw [hmax, birthDeathSteinFactor_def]
    have htend := birthDeathEnvelope_tendsto_zero_of_affine (π := π) (b := b) hρ0 hρ1 ha hb
    obtain ⟨M, hM⟩ := bddAbove_range_birthDeathEnvelope_of_tendsto_zero (b := b) htend
    have hbdd : BddAbove
        ((fun i : {i : ℕ // 1 ≤ i ∧ π i ≠ 0} ↦ birthDeathEnvelope π i.1) '' Set.univ) :=
      ⟨M, by rintro _ ⟨i, -, rfl⟩; exact hM ⟨i.1, rfl⟩⟩
    exact le_csSup hbdd ⟨⟨j, hj1, hπj⟩, Set.mem_univ _, rfl⟩
  have href := birthDeathEnvelope_le_refined_affine
    (b := b) ha hρ1 haρ (fun j _ ↦ hb j) hk1 hπk hbk hmax_all
  have hquad := affineNonnegCorrection_le_quad hρ0 hρ1 haρ hk1
  have hκ_pos : 0 < affineNonnegCorrection ρ := affineNonnegCorrection_pos hρ0 hρ1
  have hden_pos : 0 < 2 * (a - ρ) + affineNonnegCorrection ρ := by linarith
  have hsqrt_pos : 0 < √(2 * (a - ρ) + affineNonnegCorrection ρ) := Real.sqrt_pos.mpr hden_pos
  have hle_rad :
      2 * (a - ρ) + affineNonnegCorrection ρ ≤
        2 * (a - ρ) + ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 +
          ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2 := by
    linarith
  have hsqrt_le :
      √(2 * (a - ρ) + affineNonnegCorrection ρ) ≤
        √(2 * (a - ρ) + ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 +
          ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2) :=
    Real.sqrt_le_sqrt hle_rad
  rw [← hmax]
  exact href.2.trans (one_div_le_one_div_of_le hsqrt_pos hsqrt_le)

/-- First-order global birth--death Stein factor bound for affine birth rates `b j = a + ρ * j`
with `0 ≤ ρ < 1` and `a > ρ`: `birthDeathSteinFactor π ≤ 1 / √(2(a - ρ))`. -/
theorem birthDeathSteinFactor_le_inv_sqrt_affine
    {π b : ℕ → ℝ} [IsBirthDeathDetailedBalance π b] {a ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ha : 0 < a) (haρ : ρ < a)
    (hb : ∀ j : ℕ, b j = a + ρ * (j : ℝ)) :
    birthDeathSteinFactor π ≤ 1 / √(2 * (a - ρ)) := by
  have href := birthDeathSteinFactor_le_refined_affine (π := π) (b := b) hρ0 hρ1 ha haρ.le hb
  have h2aρ : 0 < 2 * (a - ρ) := by linarith
  have hsqrt_pos : 0 < √(2 * (a - ρ)) := Real.sqrt_pos.mpr h2aρ
  have hκ_nn : 0 ≤ affineNonnegCorrection ρ := affineNonnegCorrection_nonneg ρ
  have hsqrt_le : √(2 * (a - ρ)) ≤ √(2 * (a - ρ) + affineNonnegCorrection ρ) :=
    Real.sqrt_le_sqrt (by linarith)
  exact href.trans (one_div_le_one_div_of_le hsqrt_pos hsqrt_le)

/-- Canonical benchmark witness on geometric distributions (`a = p`, `ρ = p`, `0 < p < 1`):
`birthDeathSteinFactor (geometricWeights p) ≤ 1 / √(affineNonnegCorrection p)`. -/
theorem geometric_affine_steinFactor_witness {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    birthDeathSteinFactor (geometricWeights p) ≤ 1 / √(affineNonnegCorrection p) := by
  have := geometricBirthDeathDetailedBalance hp0 hp1
  have hle := birthDeathSteinFactor_le_refined_affine
    (π := geometricWeights p) (b := geometricBirthRate p)
    hp0.le hp1 hp0 le_rfl (fun j ↦ by simp only [geometricBirthRate_apply]; ring)
  simpa using hle

end GlobalAffineBounds


/-! ### Section 3: Affine Birth Rates and Bounds for the Solution Envelope -/

section AffinePrinciple

/-- Affine solution-factor bound: for detailed-balance birth rates `b j = a + ρ * j` with
`0 < a`, `ρ < 1`, and `ρ ≤ a`, at any maximizer `k ≥ 1` with `μ k ≠ 0` and `0 < b k`:
- Part (a): if `ρ < a`, then `H_k ≤ 1 / √(2 * (a - ρ))`.
- Part (b): `H_k ≤ (2(a - ρ) + ((1 - ρ)k - (a - ρ))^2 +
  ((a - ρ + 2ρk) / (a - ρ + (1 + ρ)k))^2)^(-1/2)`. -/
theorem affine_solution_factor_bound
    {μ b : ℕ → ℝ} [IsBirthDeathDetailedBalance μ b] {a ρ : ℝ}
    (ha : 0 < a) (hρ1 : ρ < 1) (haρ : ρ ≤ a)
    (hb : ∀ j : ℕ, μ (j + 1) ≠ 0 → b j = a + ρ * (j : ℝ))
    {k : ℕ} (hk1 : 1 ≤ k) (hμk : μ k ≠ 0) (hbk : 0 < b k)
    (hmax : ∀ j : ℕ, 1 ≤ j → μ j ≠ 0 → birthDeathEnvelope μ j ≤ birthDeathEnvelope μ k) :
    (ρ < a → birthDeathEnvelope μ k ≤ 1 / √(2 * (a - ρ))) ∧
      birthDeathEnvelope μ k ≤
        1 / √(2 * (a - ρ) + ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 +
          ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2) :=
  ⟨fun hlt ↦ birthDeathEnvelope_le_inv_sqrt_affine ha hρ1 hlt hb hk1 hμk hbk hmax,
    (birthDeathEnvelope_le_refined_affine ha hρ1 haρ hb hk1 hμk hbk hmax).2⟩

end AffinePrinciple

/-! ### Section 4: Nonnegative Affine Slopes, Poisson, and Negative Binomial Laws -/

section NonnegativeSlopes

/-- Uniform correction lemma for nonnegative affine slopes `0 ≤ ρ < 1` and `ρ ≤ a`:
1. `affineNonnegCorrection ρ` is attained on `Set.Icc 0 (1 - ρ)`.
2. For every `k ≥ 1`, `affineNonnegCorrection ρ ≤ ((1 - ρ)k - (a - ρ))^2 +
   ((a - ρ + 2ρk) / (a - ρ + (1 + ρ)k))^2`.
3. `ρ < affineNonnegCorrection ρ` (covering both `0 < ρ < 1` and `ρ = 0`). -/
theorem affine_nonneg_correction_lemma {a ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (haρ : ρ ≤ a) :
    (∃ e ∈ Set.Icc (0 : ℝ) (1 - ρ),
        affineNonnegCorrection ρ = e ^ 2 + ((1 + ρ - e) / (2 - e)) ^ 2) ∧
      (∀ k : ℕ, 1 ≤ k →
        affineNonnegCorrection ρ ≤
          ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 +
            ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2) ∧
      ρ < affineNonnegCorrection ρ :=
  ⟨exists_eq_affineNonnegCorrection hρ0 hρ1,
    fun _ hk1 ↦ affineNonnegCorrection_le_quad hρ0 hρ1 haρ hk1,
    lt_affineNonnegCorrection hρ0 hρ1⟩

/-- Rational enclosure `23333 / 100000 < affineNonnegCorrection 0 < 23334 / 100000`. -/
theorem affine_nonneg_correction_zero_enclosure :
    (23333 / 100000 : ℝ) < affineNonnegCorrection 0 ∧
      affineNonnegCorrection 0 < 23334 / 100000 :=
  affineNonnegCorrection_zero_bounds

end NonnegativeSlopes


end Papers.arxiv_2609_25380
