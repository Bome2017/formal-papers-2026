module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maha Daoud, Hichem Hajaiej, "Lower and
   Upper Bounds for Sums of Eigenvalues of the Fractional-Logarithmic Laplacian",
   arXiv:2603.14250 (v2), https://arxiv.org/abs/2603.14250v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14250.CutoffEstimates

import Papers.arxiv_2603_14250.LowerBound
import Papers.arxiv_2603_14250.BallRayleighRitz
import Papers.arxiv_2603_14250.UpperBoundAlgebra
import Papers.arxiv_2603_14250.UpperBoundEstimates

/-!
# Kröger-Type Upper Bounds for Sums of Eigenvalues of the Fractional-Logarithmic Laplacian

This module completes Step 5 of Section 3 of `arXiv:2603.14250v2`, establishing the Kröger-type
eigenvalue sum upper bound **Theorem 3.2**: if $\Omega \subset E$ is a bounded open domain
admitting a boundary-layer volume estimate $|\Omega_t| \le C_\Omega t$ for $0 < t \le t_0$ and
$0 < s < 1$, then there exists $C = C(n, s, \Omega) > 0$ such that for all
$k > \frac{\omega_n|\Omega|}{(2\pi)^n}\exp\bigl(\frac{n}{n+2s}\bigr)$,
$$\sum_{j=0}^{k-1} \lambda_j \le
  \frac{2}{n+2s}(2\pi)^{2s}(\omega_n|\Omega|)^{-2s/n} k^{1+2s/n}\ln k + C k^{1+2s/n}.$$
Using the coupled remainder bound `lemma_3_1_coupled` with $\beta = \frac{1}{2}\min\{1, 2s\}$
and $\alpha = 1 - \beta / n$ yields $|\Psi_{s,\ln}(r_k, \sigma_k)| \le C' k^{1 + 2s/n}$,
completing the proof of Theorem 3.2 across $0 < s < 1$.

## Main declarations

- `Papers.arxiv_2603_14250.theorem_3_2`: Kröger-type upper bound for Dirichlet eigenvalue sums
  of $(-\Delta)^{s+\ln}$ (Theorem 3.2).

## Source correspondence

Corresponds to `arXiv:2603.14250v2` (`..._With_Numerical_Part_V2-26aout2026.tex`):
- `\label{Theorem 3.2}` (`lines 1304–1323`): `theorem_3_2`.
- Proof Steps 4–5 (`lines 1505–1861`): `theorem_3_2`.
-/

public section
noncomputable section

open Filter FractionalLogLaplacian MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2603_14250

section Theorem32

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma upperBound_bessel_step {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ)
    {k : ℕ} {rk σk : ℝ} (hrk_pos : 0 < rk) (hσk_pos : 0 < σk)
    (h_lamk_pos : 0 < lam k)
    (h_denom_pos : 0 < unitBallVolume E * rk ^ (Module.finrank ℝ E : ℝ) *
      (∫ y in Ω, (domainCutoff Ω σk y) ^ 2) -
      (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * (k : ℝ)) :
    (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * ∑ j ∈ Finset.range k, lam j ≤
      ∫ z in ball (0 : E) rk,
        ∫ ξ : E, fracLogSymbol s ξ * ‖bochnerFourier (planeWaveCutoff Ω σk z) ξ‖ ^ 2 := by
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hΩ_fin : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  have h_rr := rayleigh_ritz_projPlaneWave_ball hΩ_open hΩ_bdd hs0 hs1 hspec k hrk_pos hσk_pos
  have h_bessel_sum : lam k * (∑ j ∈ Finset.range k,
      ∫ z in ball (0 : E) rk, ‖projCoeff Ω φ σk j z‖ ^ 2) -
      ∑ j ∈ Finset.range k, lam j * ∫ z in ball (0 : E) rk, ‖projCoeff Ω φ σk j z‖ ^ 2 ≤
      (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * (k : ℝ) * lam k -
        (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * ∑ j ∈ Finset.range k, lam j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h_term : ∀ j ∈ Finset.range k,
        lam k * (∫ z in ball (0 : E) rk, ‖projCoeff Ω φ σk j z‖ ^ 2) -
          lam j * (∫ z in ball (0 : E) rk, ‖projCoeff Ω φ σk j z‖ ^ 2) ≤
        (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * lam k -
          (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * lam j := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hlam_le : 0 ≤ lam k - lam j := sub_nonneg.mpr (hspec.monotone hj.le)
      have hI_le := integral_norm_projCoeff_sq_le hΩ_meas hΩ_fin hspec σk rk j
      have h1 : (lam k - lam j) *
          (∫ z in ball (0 : E) rk, ‖projCoeff Ω φ σk j z‖ ^ 2) ≤
          (lam k - lam j) * (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) :=
        mul_le_mul_of_nonneg_left hI_le hlam_le
      linarith
    calc ∑ j ∈ Finset.range k,
          (lam k * (∫ z in ball (0 : E) rk, ‖projCoeff Ω φ σk j z‖ ^ 2) -
            lam j * (∫ z in ball (0 : E) rk, ‖projCoeff Ω φ σk j z‖ ^ 2))
        ≤ ∑ j ∈ Finset.range k,
            ((2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * lam k -
              (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * lam j) :=
          Finset.sum_le_sum h_term
      _ = (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * (k : ℝ) * lam k -
            (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * ∑ j ∈ Finset.range k, lam j := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
  have h_prod_pos : 0 < lam k * (unitBallVolume E * rk ^ (Module.finrank ℝ E : ℝ) *
      (∫ y in Ω, (domainCutoff Ω σk y) ^ 2) -
      (2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * (k : ℝ)) :=
    mul_pos h_lamk_pos h_denom_pos
  linarith


/-- Asymptotic regime `k ≥ K₁` for Theorem 3.2 (`arXiv:2603.14250v2`). -/
private lemma theorem_3_2_large_k (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {t₀ CΩ : ℝ} (ht₀ : 0 < t₀) (hCΩ : 0 ≤ CΩ)
    (hbl : ∀ t ∈ Ioc (0 : ℝ) t₀, volume.real (boundaryLayer Ω t) ≤ CΩ * t)
    {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) :
    ∃ (K₁ : ℕ) (C_big : ℝ), 0 < C_big ∧ ∀ k : ℕ, K₁ ≤ k →
      (unitBallVolume E * volume.real Ω / (2 * Real.pi) ^ (Module.finrank ℝ E)) *
          Real.exp ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2 * s)) < (k : ℝ) →
      ∑ j ∈ Finset.range k, lam j ≤
        weylSumLeadingCoeff E Ω s * (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) *
          Real.log k +
          C_big * (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) := by
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have hΩ_pos : 0 < volume.real Ω := volume_real_domain_pos hΩ_open hΩ_ne hΩ_bdd
  have hω_pos : 0 < unitBallVolume E := unitBallVolume_pos hd
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  let β : ℝ := (1 / 2) * min 1 (2 * s)
  let α : ℝ := 1 - β / d
  have hβ_pos : 0 < β := by
    have hmin : 0 < min (1 : ℝ) (2 * s) := lt_min zero_lt_one (by positivity)
    dsimp [β]; positivity
  have hβ_lt : β < min 1 (2 * s) := by
    have hmin : 0 < min (1 : ℝ) (2 * s) := lt_min zero_lt_one (by positivity)
    dsimp [β]; linarith
  have hα_pos : 0 < α := by
    dsimp [α]
    have hβ_lt_one : β < 1 := hβ_lt.trans_le (min_le_left _ _)
    have h1 : β / d < 1 := by
      rw [div_lt_one hd_pos]
      have : 1 ≤ d := by dsimp [d]; exact_mod_cast hd
      linarith
    linarith
  have hα_lt1 : α < 1 := by
    dsimp [α]
    have : 0 < β / d := by positivity
    linarith
  have hβ_eq : β = d * (1 - α) := by
    dsimp [α]
    field_simp [hd_pos.ne']
    ring
  let A : ℝ := (2 * Real.pi) * (unitBallVolume E * volume.real Ω) ^ (-(1 : ℝ) / d)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let c₀ : ℝ := min 1 ((2 * Real.pi) ^ (Module.finrank ℝ E) /
    (2 * (unitBallVolume E * (CΩ + 1) * A ^ (d - β) * 2 ^ (1 - β / d))))
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  obtain ⟨r₀, hr₀_pos, C₁, hC₁_pos, hlem31⟩ :=
    lemma_3_1_coupled hd hΩ_open hΩ_ne hΩ_bdd hs0 hs1 ht₀ hCΩ hbl hc₀_pos hβ_pos hβ_lt
  let r : ℕ → ℝ := fun k ↦ A * ((k : ℝ) + (k : ℝ) ^ α) ^ ((1 : ℝ) / d)
  let σ : ℕ → ℝ := fun k ↦ c₀ * (r k) ^ (-β)
  have hr_tendsto : Tendsto r atTop atTop := by
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + (k : ℝ) ^ α) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add_nonneg
        fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) α
    have h2 := (tendsto_rpow_atTop (show 0 < (1 : ℝ) / d by positivity)).comp h1
    simpa [r] using Tendsto.const_mul_atTop hA_pos h2
  obtain ⟨Ka, hKa⟩ := eventually_atTop.mp (hr_tendsto.eventually_ge_atTop (max r₀ 4))
  let K₁ : ℕ := max 1 Ka
  let L_A : ℝ := |Real.log (A ^ 2 * 2 ^ ((2 : ℝ) / d))|
  let C_main : ℝ := weylSumLeadingCoeff E Ω s *
    ((1 + 2 * s / d) * 2 ^ (2 * s / d) * (1 / (1 - α)) +
      (d / 2) * (1 + (1 + 2 * s / d) * 2 ^ (2 * s / d)) * L_A)
  let C_rem : ℝ := (2 * Real.pi) ^ (-d) * C₁ * c₀ * A ^ (d + 2 * s) * 2 ^ (1 + 2 * s / d)
  let C_big : ℝ := C_main + C_rem + 1
  have hC_big_pos : 0 < C_big := by
    have := weylSumLeadingCoeff_pos hd hΩ_pos hs0
    have h1α : 0 < 1 - α := sub_pos.mpr hα_lt1
    dsimp [C_big, C_main, C_rem]
    positivity
  refine ⟨K₁, C_big, hC_big_pos, fun k hkK₁ hk_thresh ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left 1 _).trans hkK₁
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk1
  have hr_ge : max r₀ 4 ≤ r k := hKa k ((le_max_right 1 _).trans hkK₁)
  have hr₀_le : r₀ ≤ r k := (le_max_left _ _).trans hr_ge
  have hr4 : 4 ≤ r k := (le_max_right _ _).trans hr_ge
  have hrk_pos : 0 < r k := by dsimp [r]; positivity
  obtain ⟨hσk_pos, hσ_le_min, h_ek_eq, _, h_rem_le⟩ := hlem31 hr₀_le
  have hσ_le : σ k ≤ t₀ := hσ_le_min.trans ((min_le_left _ _).trans (by linarith))
  have h_bl_σ : volume.real (boundaryLayer Ω (σ k)) ≤ CΩ * σ k :=
    hbl (σ k) ⟨hσk_pos, hσ_le⟩
  have h_w2_bounds := integral_domainCutoff_sq_bounds hΩ_open hΩ_bdd hσk_pos
  have h_diff_w2 : volume.real Ω - ∫ y in Ω, (domainCutoff Ω (σ k) y) ^ 2 ≤
      CΩ * c₀ * (r k) ^ (-β) := by
    dsimp [σ]
    linarith
  have h_denom_pos := upperBound_denom_pos (Module.finrank ℝ E) hd hω_pos hΩ_pos hCΩ hα_pos
    hα_lt1 hβ_eq rfl hc₀_pos (min_le_right _ _) hk1 rfl h_diff_w2
  have h_lamk_pos : 0 < lam k :=
    (corollary_2_7_i hd hΩ_open hΩ_ne hΩ_bdd hs0 hspec hk1 hk_thresh).2.trans_le
      (hspec.monotone (by omega))
  have h_step4 := upperBound_bessel_step hΩ_open hΩ_bdd hs0 hs1 hspec hrk_pos hσk_pos
    h_lamk_pos h_denom_pos
  have h_sum_le_ek : ∑ j ∈ Finset.range k, lam j ≤
      (2 * Real.pi) ^ (-d) * (ballSymbolIntegral E s (r k) *
        (∫ y in Ω, (domainCutoff Ω (σ k) y) ^ 2) + cutoffRemainder Ω s (r k) (σ k)) := by
    have h1 : (2 * Real.pi) ^ (-d) *
        ((2 * Real.pi) ^ (Module.finrank ℝ E : ℝ) * ∑ j ∈ Finset.range k, lam j) =
        ∑ j ∈ Finset.range k, lam j := by
      rw [← mul_assoc, ← Real.rpow_add hpi_pos]
      dsimp [d]
      rw [neg_add_cancel, Real.rpow_zero, one_mul]
    rw [← h1]
    exact mul_le_mul_of_nonneg_left (h_step4.trans h_ek_eq.le) (by positivity)
  have h_w2_le_vol : ∫ y in Ω, (domainCutoff Ω (σ k) y) ^ 2 ≤ volume.real Ω := by
    linarith [h_w2_bounds.1]
  have h_main_bound : (2 * Real.pi) ^ (-d) *
      (ballSymbolIntegral E s (r k) * ∫ y in Ω, (domainCutoff Ω (σ k) y) ^ 2) ≤
      weylSumLeadingCoeff E Ω s * (k : ℝ) ^ (1 + 2 * s / d) * Real.log k +
        C_main * (k : ℝ) ^ (1 + 2 * s / d) := by
    simpa [C_main, L_A, d] using
      upperBound_main_term_le hd hΩ_pos hs0 hα_pos hα_lt1 rfl hk1 hr4 rfl h_w2_le_vol
  have h_rem_bound : (2 * Real.pi) ^ (-d) * cutoffRemainder Ω s (r k) (σ k) ≤
      C_rem * (k : ℝ) ^ (1 + 2 * s / d) := by
    have h_rk_ge1 : 1 ≤ r k := by linarith
    have h_rk_pow_sum : (r k) ^ (d + 2 * s) =
        A ^ (d + 2 * s) * ((k : ℝ) + (k : ℝ) ^ α) ^ (1 + 2 * s / d) := by
      dsimp [r]
      rw [Real.mul_rpow hA_pos.le (by positivity), ← Real.rpow_mul (by positivity)]
      congr 2
      field_simp [hd_pos.ne']
    have h_rk_pow_le : (r k) ^ (d + 2 * s) ≤
        A ^ (d + 2 * s) * 2 ^ (1 + 2 * s / d) * (k : ℝ) ^ (1 + 2 * s / d) := by
      have hkα_le : (k : ℝ) ^ α ≤ (k : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (k : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hk_ge1 hα_lt1.le
      rw [h_rk_pow_sum]
      calc A ^ (d + 2 * s) * ((k : ℝ) + (k : ℝ) ^ α) ^ (1 + 2 * s / d)
          ≤ A ^ (d + 2 * s) * (2 * (k : ℝ)) ^ (1 + 2 * s / d) := by gcongr; linarith
        _ = A ^ (d + 2 * s) * (2 ^ (1 + 2 * s / d) * (k : ℝ) ^ (1 + 2 * s / d)) := by
            rw [Real.mul_rpow (by norm_num) hk_pos.le]
        _ = A ^ (d + 2 * s) * 2 ^ (1 + 2 * s / d) * (k : ℝ) ^ (1 + 2 * s / d) :=
            (mul_assoc _ _ _).symm
    have hσ_le_c₀ : σ k ≤ c₀ := by
      dsimp [σ]
      have h1 : (r k) ^ (-β) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h_rk_ge1 (neg_nonpos.mpr hβ_pos.le)
      nlinarith
    have h_rem_le' : cutoffRemainder Ω s (r k) (σ k) ≤ C₁ * (r k) ^ (d + 2 * s) * c₀ :=
      (le_abs_self _).trans (h_rem_le.trans (mul_le_mul_of_nonneg_left hσ_le_c₀ (by positivity)))
    calc (2 * Real.pi) ^ (-d) * cutoffRemainder Ω s (r k) (σ k)
        ≤ (2 * Real.pi) ^ (-d) * (C₁ * (r k) ^ (d + 2 * s) * c₀) :=
          mul_le_mul_of_nonneg_left h_rem_le' (by positivity)
      _ ≤ (2 * Real.pi) ^ (-d) *
            (C₁ * (A ^ (d + 2 * s) * 2 ^ (1 + 2 * s / d) * (k : ℝ) ^ (1 + 2 * s / d)) *
              c₀) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h_rk_pow_le hC₁_pos.le) hc₀_pos.le
      _ = C_rem * (k : ℝ) ^ (1 + 2 * s / d) := by
          dsimp [C_rem]
          ring
  rw [mul_add] at h_sum_le_ek
  dsimp [C_big]
  have hk_pow_nn : 0 ≤ (k : ℝ) ^ (1 + 2 * s / d) := Real.rpow_nonneg hk_pos.le _
  calc ∑ j ∈ Finset.range k, lam j
      ≤ (2 * Real.pi) ^ (-d) *
          (ballSymbolIntegral E s (r k) * ∫ y in Ω, (domainCutoff Ω (σ k) y) ^ 2) +
        (2 * Real.pi) ^ (-d) * cutoffRemainder Ω s (r k) (σ k) := h_sum_le_ek
    _ ≤ (weylSumLeadingCoeff E Ω s * (k : ℝ) ^ (1 + 2 * s / d) * Real.log k +
          C_main * (k : ℝ) ^ (1 + 2 * s / d)) +
        C_rem * (k : ℝ) ^ (1 + 2 * s / d) := add_le_add h_main_bound h_rem_bound
    _ = weylSumLeadingCoeff E Ω s * (k : ℝ) ^ (1 + 2 * s / d) * Real.log k +
          (C_main + C_rem) * (k : ℝ) ^ (1 + 2 * s / d) := by
        rw [add_assoc, ← add_mul]
    _ ≤ weylSumLeadingCoeff E Ω s * (k : ℝ) ^ (1 + 2 * s / d) * Real.log k +
          (C_main + C_rem + 1) * (k : ℝ) ^ (1 + 2 * s / d) :=
        add_le_add_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hk_pow_nn) _

/-- Theorem 3.2 (`arXiv:2603.14250v2`): if `Ω ⊂ E` is a bounded open domain admitting a
boundary-layer volume bound `|Ω_t| ≤ C_Ω t` for all `0 < t ≤ t₀` and `0 < s < 1`, then there
exists `C > 0` such that for all `k > (ω_n |Ω| / (2π)^n) * exp (n / (n + 2s))`,
`∑ j ∈ Finset.range k, lam j ≤ weylSumLeadingCoeff E Ω s * k^(1 + 2s/n) * Real.log k +
  C * k^(1 + 2s/n)`. -/
theorem theorem_3_2 (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {t₀ CΩ : ℝ} (ht₀ : 0 < t₀) (hCΩ : 0 ≤ CΩ)
    (hbl : ∀ t ∈ Ioc (0 : ℝ) t₀, volume.real (boundaryLayer Ω t) ≤ CΩ * t)
    {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) :
    ∃ C > 0, ∀ {k : ℕ},
      (unitBallVolume E * volume.real Ω / (2 * Real.pi) ^ (Module.finrank ℝ E)) *
          Real.exp ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2 * s)) < (k : ℝ) →
      ∑ j ∈ Finset.range k, lam j ≤
        weylSumLeadingCoeff E Ω s * (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) *
          Real.log k +
          C * (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) := by
  have hΩ_pos : 0 < volume.real Ω := volume_real_domain_pos hΩ_open hΩ_ne hΩ_bdd
  have hω_pos : 0 < unitBallVolume E := unitBallVolume_pos hd
  obtain ⟨K₁, C_big, hC_big_pos, h_large_k⟩ :=
    theorem_3_2_large_k hd hΩ_open hΩ_ne hΩ_bdd hs0 hs1 ht₀ hCΩ hbl hspec
  -- Combine `k ≥ K₁` with the finitely many `k < K₁`
  obtain ⟨C_small, hC_small_pos, hC_small_sum⟩ :
      ∃ C_small > 0, ∑ j ∈ Finset.range K₁, |lam j| ≤ C_small :=
    ⟨∑ j ∈ Finset.range K₁, |lam j| + 1,
      by linarith [Finset.sum_nonneg (s := Finset.range K₁) (fun j _ ↦ abs_nonneg (lam j))],
      by linarith⟩
  refine ⟨max C_big C_small, lt_of_lt_of_le hC_big_pos (le_max_left _ _), fun {k} hk_thresh ↦ ?_⟩
  by_cases hkK₁ : K₁ ≤ k
  · have h1 := h_large_k k hkK₁ hk_thresh
    have hc : C_big ≤ max C_big C_small := le_max_left _ _
    have hk_nn : 0 ≤ (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg k) _
    have h2 : C_big * (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) ≤
        max C_big C_small * (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) :=
      mul_le_mul_of_nonneg_right hc hk_nn
    exact h1.trans (add_le_add_right h2 _)
  · push Not at hkK₁
    have hk1 : 1 ≤ k := by
      by_contra h0
      push Not at h0
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [CharP.cast_eq_zero] at hk_thresh
      have : 0 < (unitBallVolume E * volume.real Ω / (2 * Real.pi) ^ (Module.finrank ℝ E)) *
          Real.exp ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
        positivity
      linarith
    have hk_ge1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk1
    have h_sum_le_small : ∑ j ∈ Finset.range k, lam j ≤ C_small := by
      calc ∑ j ∈ Finset.range k, lam j
          ≤ ∑ j ∈ Finset.range k, |lam j| := Finset.sum_le_sum fun j _ ↦ le_abs_self _
        _ ≤ ∑ j ∈ Finset.range K₁, |lam j| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkK₁.le)
              fun _ _ _ ↦ abs_nonneg _
        _ ≤ C_small := hC_small_sum
    have hk_pow_ge1 : 1 ≤ (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) :=
      Real.one_le_rpow hk_ge1 (by positivity)
    have hlead_nn : 0 ≤ weylSumLeadingCoeff E Ω s *
        (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) * Real.log k := by
      have hW := weylSumLeadingCoeff_pos hd hΩ_pos hs0
      have hlog := Real.log_nonneg hk_ge1
      positivity
    have hc : C_small ≤ max C_big C_small := le_max_right _ _
    have h_c_mul : C_small ≤ max C_big C_small *
        (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) := by
      calc C_small = C_small * 1 := (mul_one _).symm
        _ ≤ C_small * (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) :=
            mul_le_mul_of_nonneg_left hk_pow_ge1 hC_small_pos.le
        _ ≤ max C_big C_small * (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) :=
            mul_le_mul_of_nonneg_right hc (zero_le_one.trans hk_pow_ge1)
    exact h_sum_le_small.trans (le_add_of_nonneg_of_le hlead_nn h_c_mul)

end Theorem32

end Papers.arxiv_2603_14250
