module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.PartitionLimit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Partition Function Exponent-Ratio and Shifted-Temperature Limits (Lemma 6.4)

Formalization of the remaining asymptotic identities of Lemma 6.4 (`\label{lemmaClimit}`),
equations `(6.22)`–`(6.23)` and `(6.25)`–`(6.29)`, of *Morrey's Derivation of Hydrodynamics from
Statistical Mechanics: A Modern Exposition* (`arXiv:2608.10612`, Section 6.1, lines 2148–2347)
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».f_Nl`, `Papers.«arxiv-2608.10612».convexOn_f_Nl`,
  `Papers.«arxiv-2608.10612».f_Nl_bounds`, `Papers.«arxiv-2608.10612».f_Nl_nat_eq_sum`,
  `Papers.«arxiv-2608.10612».tendsto_f_Nl`: log-partition ratio `(6.25)`, its convexity in `k`,
  bilateral estimates `(6.27)`, finite-sum telescoping `(6.28)`, and limit `(6.29)`.
* `Papers.«arxiv-2608.10612».tendsto_C_Nkl_pow_div_C_N0l_pow`: limiting `k`-shift power ratio
  `(6.22)` for all `k : ℝ`.
* `Papers.«arxiv-2608.10612».tendstoUniformlyOn_C_Nkl_ratio_pow_of_n_sub`,
  `Papers.«arxiv-2608.10612».tendsto_C_Nkl_ratio_pow_of_n_sub`,
  `Papers.«arxiv-2608.10612».tendsto_C_Nkl_ratio_pow_of_N_sub`,
  `Papers.«arxiv-2608.10612».errata_6_23_factor_discrepancy`: parameter-uniform and pointwise
  shifted-temperature limit `(6.23)`, together with the `3 / 2` scaling discrepancy between
  `n (b'_N - b₀) → β` and `N (b'_N - b₀) → β`.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`, Section 6.1, lines 2154–2347):
  - `(6.25)`–`(6.29)`: `f_Nl`, `convexOn_f_Nl`, `f_Nl_bounds`, `f_Nl_nat_eq_sum`, `tendsto_f_Nl`.
  - `(6.22)`: `tendsto_C_Nkl_pow_div_C_N0l_pow`.
  - `(6.23)`: `tendstoUniformlyOn_C_Nkl_ratio_pow_of_n_sub`,
    `tendsto_C_Nkl_ratio_pow_of_n_sub`, `tendsto_C_Nkl_ratio_pow_of_N_sub`,
    `errata_6_23_factor_discrepancy`.

## Formalization notes

* Equation `(6.23)` (lines 2172–2187) assumes `N (b'_N - b₀) → β`, under which the true limit of
  the `(n - k)`-th power is `exp ((3 / 2) * β / C * ∂_b C)` because `n = 3 N / 2`; assuming
  `n (b'_N - b₀) → β` recovers `exp (β / C * ∂_b C)` (`tendsto_C_Nkl_ratio_pow_of_n_sub`,
  `errata_6_23_factor_discrepancy`).
* The lower bound below `(6.26)` (line 2254) prints `L_1` and omits `K`; the sharp lower bound
  proved in `f_Nl_bounds` uses `K * L` (`1 + (2 / 3) * b * K * L`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. Log-Ratio `f_{N,l}(k; ρ, b)` `(6.25)`, Convexity in `k`, and Estimates `(6.27)` -/

/-- Log-partition ratio `f_{N,l}(k; ρ, b) = log (C_{Nkl}^{n-k} / C_{N0l}^n)` from `(6.25)`. -/
def f_Nl (N l : ℕ) (K D : ℝ) (Φ : ℝ → ℝ) (R : Set Space3) (ρ b k : ℝ) : ℝ :=
  Real.log (C_Nkl_rho N k l K D Φ R ρ b ^ (3 * (N : ℝ) / 2 - k) /
    C_Nkl_rho N 0 l K D Φ R ρ b ^ (3 * (N : ℝ) / 2))

theorem f_Nl_def (N l : ℕ) (K D : ℝ) (Φ : ℝ → ℝ) (R : Set Space3) (ρ b k : ℝ) :
    f_Nl N l K D Φ R ρ b k =
      Real.log (C_Nkl_rho N k l K D Φ R ρ b ^ (3 * (N : ℝ) / 2 - k) /
        C_Nkl_rho N 0 l K D Φ R ρ b ^ (3 * (N : ℝ) / 2)) := by
  unfold f_Nl; rfl

private lemma eps_rho_pos {N : ℕ} (hN : 1 ≤ N) {D ρ : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    {R : Set Space3} (hR_pos : 0 < volume.real R) :
    0 < (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ) :=
  Real.rpow_pos_of_pos (div_pos (mul_pos hρ hR_pos)
    (mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)) hD)) _

private lemma C_Nkl_rho_rpow_eq_pow {N l : ℕ} {k K D ρ b : ℝ} {Φ : ℝ → ℝ} {R : Set Space3}
    (hkn : k < 3 * (N : ℝ) / 2) :
    C_Nkl_rho N k l K D Φ R ρ b ^ (3 * (N : ℝ) / 2 - k) =
      C_Nkl_pow N k l K ((ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ)) Φ R b := by
  have hp : 0 < 3 * (N : ℝ) / 2 - k := sub_pos.mpr hkn
  rw [C_Nkl_rho_def, C_Nkl_def, ← Real.rpow_mul (C_Nkl_pow_nonneg ..),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- Convexity of `k ↦ f_{N,l}(k; ρ, b)` on `(-∞, 3 N / 2)` via Hölder's inequality for
weighted `L^p` integrals. -/
theorem convexOn_f_Nl {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {N l : ℕ} (hN : 1 ≤ N) {K D ρ b : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ : 0 < ρ) (hb : 0 ≤ b)
    {R : Set Space3} (hR_pos : 0 < volume.real R)
    (hC0 : 0 < C_Nkl_rho N 0 l K D Φ R ρ b) :
    ConvexOn ℝ (Iio (3 * (N : ℝ) / 2)) (f_Nl N l K D Φ R ρ b) := by
  let n : ℝ := 3 * (N : ℝ) / 2
  let ε : ℝ := (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ)
  have hn_pos : 0 < n := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; dsimp only [n]; linarith
  have hε : 0 < ε := eps_rho_pos hN hD hρ hR_pos
  have hC0' : 0 < C_Nkl N 0 l K ε Φ R b := by rwa [← C_Nkl_rho_def]
  have hpow0 : 0 < C_Nkl_pow N 0 l K ε Φ R b :=
    (c_nkl_pos_iff_pow_pos (by dsimp only [n] at hn_pos; linarith)).mp hC0'
  refine ⟨convex_Iio n, fun k₁ hk₁ k₂ hk₂ a c ha hc hac ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_smul, zero_add] at hac ⊢; rw [hac, one_smul, one_smul]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul, add_zero] at hac ⊢; rw [hac, one_smul, one_smul]
  let k : ℝ := a • k₁ + c • k₂
  have hk_lt : k < n := by
    change a * k₁ + c * k₂ < n
    calc a * k₁ + c * k₂ < a * n + c * n :=
          add_lt_add (mul_lt_mul_of_pos_left hk₁ ha_pos) (mul_lt_mul_of_pos_left hk₂ hc_pos)
      _ = (a + c) * n := by ring
      _ = n := by rw [hac, one_mul]
  have hp1 : 0 < C_Nkl_pow N k₁ l K ε Φ R b :=
    (c_nkl_pos_iff_pow_pos (sub_pos.mpr hk₁)).mp
      (c_nkl_pos_of_zero_pos hΦ hN hk₁ hK hε hb hR_pos hC0')
  have hp2 : 0 < C_Nkl_pow N k₂ l K ε Φ R b :=
    (c_nkl_pos_iff_pow_pos (sub_pos.mpr hk₂)).mp
      (c_nkl_pos_of_zero_pos hΦ hN hk₂ hK hε hb hR_pos hC0')
  have hp : 0 < C_Nkl_pow N k l K ε Φ R b :=
    (c_nkl_pos_iff_pow_pos (sub_pos.mpr hk_lt)).mp
      (c_nkl_pos_of_zero_pos hΦ hN hk_lt hK hε hb hR_pos hC0')
  let m : ℕ := N - l
  let S : Set (Config3 m) := Set.pi Set.univ (fun _ : Fin m ↦ R)
  let μ : Measure (Config3 m) := volume.restrict S
  have h_fin_S := fact_volume_pi_lt_top m hR_pos
  have hW_meas := aestronglyMeasurable_wFree K ε (hasMorreyPairPotential_continuousOn hΦ) hε S
  obtain ⟨L, hL_nn, hL⟩ := morrey_pair_sum_lower_bound_rescaled hΦ
  have hW_lb' : ∀ᵐ y ∂μ, -(K * (m : ℝ) * L) ≤ W_Nl_free K ε Φ y := by
    filter_upwards [ae_restrict_of_ae (ae_injective_config3 m)] with y hy
    rw [W_Nl_free_def]
    exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (hL hε m y hy) hK)
  let u : Config3 m → ℝ := fun y ↦ posPart (1 - (b / n) * W_Nl_free K ε Φ y)
  have hu_nn : ∀ y, 0 ≤ u y := fun _ ↦ posPart_nonneg _
  have hint_fn : ∀ r : ℝ, 0 ≤ r → Integrable (fun y ↦ u y ^ r) μ := fun r hr ↦
    integrableOn_posPart_energy hW_meas hW_lb' (by positivity) (div_nonneg hb hn_pos.le) hr hR_pos
  let f1 : Config3 m → ℝ := fun y ↦ u y ^ (a * (n - k₁))
  let g1 : Config3 m → ℝ := fun y ↦ u y ^ (c * (n - k₂))
  let p_exp : ℝ := a⁻¹
  let q_exp : ℝ := c⁻¹
  have ha1 : a < 1 := by linarith
  have hc1 : c < 1 := by linarith
  have hp_gt : 1 < p_exp := one_lt_inv₀ ha_pos |>.mpr ha1
  have hq_gt : 1 < q_exp := one_lt_inv₀ hc_pos |>.mpr hc1
  have hpq : p_exp.HolderConjugate q_exp :=
    Real.holderConjugate_iff.mpr ⟨hp_gt, by simp [p_exp, q_exp, hac]⟩
  have hf1_meas : AEStronglyMeasurable f1 μ :=
    (hint_fn _ (mul_nonneg ha (sub_nonneg.mpr hk₁.le))).aestronglyMeasurable
  have hg1_meas : AEStronglyMeasurable g1 μ :=
    (hint_fn _ (mul_nonneg hc (sub_nonneg.mpr hk₂.le))).aestronglyMeasurable
  have hf1_int : MemLp f1 (ENNReal.ofReal p_exp) μ := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (by simp [lt_trans zero_lt_one hp_gt]) (by simp) hf1_meas).mpr ?_
    have hpow_eq : (fun y ↦ ‖f1 y‖ₑ ^ p_exp) = fun y ↦ ENNReal.ofReal (u y ^ (n - k₁)) := by
      ext y; dsimp only [f1, p_exp]
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (hu_nn y) _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hu_nn y) _) (inv_nonneg.mpr ha),
        ← Real.rpow_mul (hu_nn y), show a * (n - k₁) * a⁻¹ = n - k₁ by field_simp [ha_pos.ne']]
    rw [ENNReal.toReal_ofReal (lt_trans zero_lt_one hp_gt).le, hpow_eq]
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (hu_nn _) _)] using (hint_fn _ (sub_nonneg.mpr hk₁.le)).2
  have hg1_int : MemLp g1 (ENNReal.ofReal q_exp) μ := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (by simp [lt_trans zero_lt_one hq_gt]) (by simp) hg1_meas).mpr ?_
    have hpow_eq : (fun y ↦ ‖g1 y‖ₑ ^ q_exp) = fun y ↦ ENNReal.ofReal (u y ^ (n - k₂)) := by
      ext y; dsimp only [g1, q_exp]
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (hu_nn y) _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hu_nn y) _) (inv_nonneg.mpr hc),
        ← Real.rpow_mul (hu_nn y), show c * (n - k₂) * c⁻¹ = n - k₂ by field_simp [hc_pos.ne']]
    rw [ENNReal.toReal_ofReal (lt_trans zero_lt_one hq_gt).le, hpow_eq]
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (hu_nn _) _)] using (hint_fn _ (sub_nonneg.mpr hk₂.le)).2
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun y ↦ Real.rpow_nonneg (hu_nn y) _)
    (Eventually.of_forall fun y ↦ Real.rpow_nonneg (hu_nn y) _) hf1_int hg1_int
  have hmul_eq : (fun y ↦ f1 y * g1 y) = fun y ↦ u y ^ (n - k) := by
    ext y; dsimp only [f1, g1]
    rcases (hu_nn y).eq_or_lt with hu0 | hu_pos
    · rw [← hu0, Real.zero_rpow (mul_pos ha_pos (sub_pos.mpr hk₁)).ne',
        Real.zero_rpow (mul_pos hc_pos (sub_pos.mpr hk₂)).ne', zero_mul,
        Real.zero_rpow (sub_pos.mpr hk_lt).ne']
    · rw [← Real.rpow_add hu_pos]; congr 1
      calc a * (n - k₁) + c * (n - k₂)
          = (a + c) * n - (a * k₁ + c * k₂) := by ring
        _ = 1 * n - k := by rw [hac]; rfl
        _ = n - k := by ring
  have hnorm_f1 : (∫ y, f1 y ^ p_exp ∂μ) ^ (1 / p_exp) = (∫ y, u y ^ (n - k₁) ∂μ) ^ a := by
    have heq : (fun y ↦ f1 y ^ p_exp) = fun y ↦ u y ^ (n - k₁) := by
      ext y; dsimp only [f1, p_exp]
      rw [← Real.rpow_mul (hu_nn y), show a * (n - k₁) * a⁻¹ = n - k₁ by field_simp [ha_pos.ne']]
    rw [heq, one_div, inv_inv]
  have hnorm_g1 : (∫ y, g1 y ^ q_exp ∂μ) ^ (1 / q_exp) = (∫ y, u y ^ (n - k₂) ∂μ) ^ c := by
    have heq : (fun y ↦ g1 y ^ q_exp) = fun y ↦ u y ^ (n - k₂) := by
      ext y; dsimp only [g1, q_exp]
      rw [← Real.rpow_mul (hu_nn y), show c * (n - k₂) * c⁻¹ = n - k₂ by field_simp [hc_pos.ne']]
    rw [heq, one_div, inv_inv]
  have hholder2 : ∫ y, u y ^ (n - k) ∂μ ≤
      (∫ y, u y ^ (n - k₁) ∂μ) ^ a * (∫ y, u y ^ (n - k₂) ∂μ) ^ c := by
    rwa [hmul_eq, hnorm_f1, hnorm_g1] at hholder
  have hr_pos : 0 < volume.real R ^ (-((m : ℕ) : ℝ)) := Real.rpow_pos_of_pos hR_pos _
  have hpow_le : C_Nkl_pow N k l K ε Φ R b ≤
      C_Nkl_pow N k₁ l K ε Φ R b ^ a * C_Nkl_pow N k₂ l K ε Φ R b ^ c := by
    have hr_split : volume.real R ^ (-((m : ℕ) : ℝ)) =
        (volume.real R ^ (-((m : ℕ) : ℝ))) ^ a * (volume.real R ^ (-((m : ℕ) : ℝ))) ^ c := by
      rw [← Real.rpow_add hr_pos, hac, Real.rpow_one]
    rw [C_Nkl_pow_def, C_Nkl_pow_def, C_Nkl_pow_def]
    calc volume.real R ^ (-((m : ℕ) : ℝ)) * ∫ y in S, u y ^ (n - k)
        ≤ volume.real R ^ (-((m : ℕ) : ℝ)) *
            ((∫ y in S, u y ^ (n - k₁)) ^ a * (∫ y in S, u y ^ (n - k₂)) ^ c) :=
          mul_le_mul_of_nonneg_left hholder2 hr_pos.le
      _ = ((volume.real R ^ (-((m : ℕ) : ℝ))) ^ a * (∫ y in S, u y ^ (n - k₁)) ^ a) *
            ((volume.real R ^ (-((m : ℕ) : ℝ))) ^ c * (∫ y in S, u y ^ (n - k₂)) ^ c) := by
          conv_lhs => rw [hr_split]
          ring
      _ = (volume.real R ^ (-((m : ℕ) : ℝ)) * ∫ y in S, u y ^ (n - k₁)) ^ a *
            (volume.real R ^ (-((m : ℕ) : ℝ)) * ∫ y in S, u y ^ (n - k₂)) ^ c := by
          rw [← Real.mul_rpow hr_pos.le (integral_nonneg fun y ↦ Real.rpow_nonneg (hu_nn y) _),
            ← Real.mul_rpow hr_pos.le (integral_nonneg fun y ↦ Real.rpow_nonneg (hu_nn y) _)]
  have hdiv_le : C_Nkl_pow N k l K ε Φ R b / C_Nkl_pow N 0 l K ε Φ R b ≤
      (C_Nkl_pow N k₁ l K ε Φ R b / C_Nkl_pow N 0 l K ε Φ R b) ^ a *
        (C_Nkl_pow N k₂ l K ε Φ R b / C_Nkl_pow N 0 l K ε Φ R b) ^ c := by
    have h0_split : C_Nkl_pow N 0 l K ε Φ R b =
        C_Nkl_pow N 0 l K ε Φ R b ^ a * C_Nkl_pow N 0 l K ε Φ R b ^ c := by
      rw [← Real.rpow_add hpow0, hac, Real.rpow_one]
    rw [Real.div_rpow hp1.le hpow0.le, Real.div_rpow hp2.le hpow0.le]
    calc C_Nkl_pow N k l K ε Φ R b / C_Nkl_pow N 0 l K ε Φ R b
        ≤ (C_Nkl_pow N k₁ l K ε Φ R b ^ a * C_Nkl_pow N k₂ l K ε Φ R b ^ c) /
            (C_Nkl_pow N 0 l K ε Φ R b ^ a * C_Nkl_pow N 0 l K ε Φ R b ^ c) := by
          rw [← h0_split]; exact div_le_div_of_nonneg_right hpow_le hpow0.le
      _ = _ := by ring
  have hlog := Real.log_le_log (div_pos hp hpow0) hdiv_le
  rw [Real.log_mul (Real.rpow_pos_of_pos (div_pos hp1 hpow0) _).ne'
      (Real.rpow_pos_of_pos (div_pos hp2 hpow0) _).ne',
    Real.log_rpow (div_pos hp1 hpow0), Real.log_rpow (div_pos hp2 hpow0)] at hlog
  dsimp only [f_Nl]
  have hfk := C_Nkl_rho_rpow_eq_pow hk_lt (l := l) (K := K) (D := D) (ρ := ρ) (Φ := Φ)
    (R := R) (b := b)
  have hfk1 := C_Nkl_rho_rpow_eq_pow hk₁ (l := l) (K := K) (D := D) (ρ := ρ) (Φ := Φ)
    (R := R) (b := b)
  have hfk2 := C_Nkl_rho_rpow_eq_pow hk₂ (l := l) (K := K) (D := D) (ρ := ρ) (Φ := Φ)
    (R := R) (b := b)
  have hf0 : C_Nkl_rho N 0 l K D Φ R ρ b ^ n = C_Nkl_pow N 0 l K ε Φ R b := by
    simpa [n, ε] using C_Nkl_rho_rpow_eq_pow hn_pos (l := l) (K := K) (D := D) (ρ := ρ)
      (Φ := Φ) (R := R) (b := b)
  change Real.log (C_Nkl_rho N k l K D Φ R ρ b ^ (n - k) / C_Nkl_rho N 0 l K D Φ R ρ b ^ n) ≤
    a * Real.log (C_Nkl_rho N k₁ l K D Φ R ρ b ^ (n - k₁) / C_Nkl_rho N 0 l K D Φ R ρ b ^ n) +
    c * Real.log (C_Nkl_rho N k₂ l K D Φ R ρ b ^ (n - k₂) / C_Nkl_rho N 0 l K D Φ R ρ b ^ n)
  rwa [hfk, hfk1, hfk2, hf0]

/-- Bilateral estimates `(6.27)` for `f_{N,l}(k; ρ, b)` for both `k ≥ 0` and `k ≤ 0`, using
the sharp upper factor `1 + (2 / 3) * b * K * L` (see Source Discrepancies for line 2254). -/
theorem f_Nl_bounds {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ L ≥ 0, ∀ {N l : ℕ} {k K D ρ b : ℝ} {R : Set Space3},
      1 ≤ N → k < 3 * (N : ℝ) / 2 → 0 ≤ K → 0 < D → 0 < ρ → 0 ≤ b → 0 < volume.real R →
      0 < C_Nkl_rho N 0 l K D Φ R ρ b →
      (0 ≤ k → -k * Real.log (1 + (2 / 3) * b * K * L) ≤ f_Nl N l K D Φ R ρ b k ∧
        f_Nl N l K D Φ R ρ b k ≤ -k * Real.log (C_Nkl_rho N 0 l K D Φ R ρ b)) ∧
      (k ≤ 0 → -k * Real.log (C_Nkl_rho N 0 l K D Φ R ρ b) ≤ f_Nl N l K D Φ R ρ b k ∧
        f_Nl N l K D Φ R ρ b k ≤ -k * Real.log (1 + (2 / 3) * b * K * L)) := by
  obtain ⟨L, hL_nn, hL⟩ := morrey_pair_sum_lower_bound_rescaled hΦ
  refine ⟨L, hL_nn, fun {N l k K D ρ b R} hN hk hK hD hρ hb hR_pos hC0 ↦ ?_⟩
  let n : ℝ := 3 * (N : ℝ) / 2
  let ε : ℝ := (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ)
  let A : ℝ := 1 + (2 / 3) * b * K * L
  have hn_pos : 0 < n := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; dsimp only [n]; linarith
  have hε : 0 < ε := eps_rho_pos hN hD hρ hR_pos
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hC0_pos : 0 < C_Nkl N 0 l K ε Φ R b := by rwa [← C_Nkl_rho_def]
  have hCk_pos : 0 < C_Nkl N k l K ε Φ R b := c_nkl_pos_of_zero_pos hΦ hN hk hK hε hb hR_pos hC0_pos
  have hCk_rho : 0 < C_Nkl_rho N k l K D Φ R ρ b := by rwa [C_Nkl_rho_def]
  have hsq : ∀ {k₁ k₂ : ℝ}, k₁ ≤ k₂ → k₂ < n →
      C_Nkl_rho N k₁ l K D Φ R ρ b ^ (n - k₁) ≤
        C_Nkl_rho N k₂ l K D Φ R ρ b ^ (n - k₂) * A ^ (k₂ - k₁) := fun {k₁ k₂} hk₁₂ hk₂ ↦ by
    let m : ℕ := N - l; let S : Set (Config3 m) := Set.pi Set.univ (fun _ : Fin m ↦ R)
    have h_fin_S := fact_volume_pi_lt_top m hR_pos
    have hW_lb : ∀ᵐ y ∂(volume.restrict S), -((N : ℝ) * K * L) ≤ W_Nl_free K ε Φ y := by
      filter_upwards [ae_restrict_of_ae (ae_injective_config3 m)] with y hy
      rw [W_Nl_free_def]
      have h1 := mul_le_mul_of_nonneg_left (hL hε m y hy) hK
      have hmN : (m : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N l
      nlinarith [mul_nonneg hK hL_nn]
    have hW_meas := aestronglyMeasurable_wFree K ε (hasMorreyPairPotential_continuousOn hΦ) hε S
    have hi1 := integrableOn_posPart_energy hW_meas hW_lb (by positivity)
      (div_nonneg hb hn_pos.le) (p := n - k₁) (by linarith) hR_pos
    have hi2 := integrableOn_posPart_energy hW_meas hW_lb (by positivity)
      (div_nonneg hb hn_pos.le) (p := n - k₂) (by linarith) hR_pos
    have hae : ∀ᵐ y ∂(volume.restrict S),
        posPart (1 - (b / n) * W_Nl_free K ε Φ y) ^ (n - k₁) ≤
          posPart (1 - (b / n) * W_Nl_free K ε Φ y) ^ (n - k₂) * A ^ (k₂ - k₁) := by
      filter_upwards [hW_lb] with y hy
      let u : ℝ := posPart (1 - (b / n) * W_Nl_free K ε Φ y)
      have hu_nn : 0 ≤ u := posPart_nonneg _
      have hu_le : u ≤ A := by
        dsimp only [u, A]; rw [posPart_def]
        have h1 := mul_le_mul_of_nonneg_left hy (div_nonneg hb hn_pos.le)
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcalc : (b / n) * ((N : ℝ) * K * L) = (2 / 3) * b * K * L := by
          dsimp only [n]; field_simp [hN_ne]
        exact max_le (by linarith) (by positivity)
      rcases hu_nn.eq_or_lt with hu0 | hu_pos
      · change u ^ (n - k₁) ≤ u ^ (n - k₂) * A ^ (k₂ - k₁)
        rw [← hu0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul]
      · rw [show posPart (1 - b / n * W_Nl_free K ε Φ y) = u from rfl,
          show n - k₁ = (n - k₂) + (k₂ - k₁) by ring, Real.rpow_add hu_pos]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu_nn hu_le (sub_nonneg.mpr hk₁₂))
          (Real.rpow_nonneg hu_nn _)
    have hint := (integral_mono_ae hi1 (hi2.mul_const _) hae).trans_eq (integral_mul_const _ _)
    rw [C_Nkl_rho_rpow_eq_pow (hk₁₂.trans_lt hk₂), C_Nkl_rho_rpow_eq_pow hk₂,
      C_Nkl_pow_def, C_Nkl_pow_def]
    exact (mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg hR_pos.le _)).trans_eq (by ring)
  refine ⟨fun hk0 ↦ ⟨?_, ?_⟩, fun hk0 ↦ ⟨?_, ?_⟩⟩
  · have h1 := hsq hk0 hk
    have h2 : A ^ (-k) ≤ C_Nkl_rho N k l K D Φ R ρ b ^ (n - k) /
        C_Nkl_rho N 0 l K D Φ R ρ b ^ n := by
      rw [sub_zero, sub_zero] at h1
      rw [Real.rpow_neg hA_pos.le, le_div_iff₀ (Real.rpow_pos_of_pos hC0 _),
        inv_mul_le_iff₀ (Real.rpow_pos_of_pos hA_pos k)]
      exact h1.trans_eq (mul_comm _ _)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hA_pos _) h2
    rwa [Real.log_rpow hA_pos] at hlog
  · have hanti : C_Nkl_rho N k l K D Φ R ρ b ≤ C_Nkl_rho N 0 l K D Φ R ρ b :=
      C_Nkl_rho_anti_k hΦ hN hk0 hk hK hD hρ hb hR_pos
    have h1 : C_Nkl_rho N k l K D Φ R ρ b ^ (n - k) / C_Nkl_rho N 0 l K D Φ R ρ b ^ n ≤
        C_Nkl_rho N 0 l K D Φ R ρ b ^ (-k) := by
      have hpow := Real.rpow_le_rpow hCk_rho.le hanti (sub_nonneg.mpr hk.le)
      calc C_Nkl_rho N k l K D Φ R ρ b ^ (n - k) / C_Nkl_rho N 0 l K D Φ R ρ b ^ n
          ≤ C_Nkl_rho N 0 l K D Φ R ρ b ^ (n - k) / C_Nkl_rho N 0 l K D Φ R ρ b ^ n :=
            div_le_div_of_nonneg_right hpow (Real.rpow_nonneg hC0.le _)
        _ = C_Nkl_rho N 0 l K D Φ R ρ b ^ (-k) := by
            rw [← Real.rpow_sub hC0]; congr 1; ring
    have hlog := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hCk_rho _)
      (Real.rpow_pos_of_pos hC0 _)) h1
    rwa [Real.log_rpow hC0] at hlog
  · have hanti : C_Nkl_rho N 0 l K D Φ R ρ b ≤ C_Nkl_rho N k l K D Φ R ρ b :=
      C_Nkl_rho_anti_k hΦ hN hk0 hn_pos hK hD hρ hb hR_pos
    have h1 : C_Nkl_rho N 0 l K D Φ R ρ b ^ (-k) ≤
        C_Nkl_rho N k l K D Φ R ρ b ^ (n - k) / C_Nkl_rho N 0 l K D Φ R ρ b ^ n := by
      have hpow := Real.rpow_le_rpow hC0.le hanti (sub_nonneg.mpr hk.le)
      calc C_Nkl_rho N 0 l K D Φ R ρ b ^ (-k)
          = C_Nkl_rho N 0 l K D Φ R ρ b ^ (n - k) / C_Nkl_rho N 0 l K D Φ R ρ b ^ n := by
            rw [← Real.rpow_sub hC0]; congr 1; ring
        _ ≤ C_Nkl_rho N k l K D Φ R ρ b ^ (n - k) / C_Nkl_rho N 0 l K D Φ R ρ b ^ n :=
            div_le_div_of_nonneg_right hpow (Real.rpow_nonneg hC0.le _)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hC0 _) h1
    rwa [Real.log_rpow hC0] at hlog
  · have h1 := hsq hk0 hn_pos
    have h2 : C_Nkl_rho N k l K D Φ R ρ b ^ (n - k) / C_Nkl_rho N 0 l K D Φ R ρ b ^ n ≤
        A ^ (-k) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hC0 _)]
      calc C_Nkl_rho N k l K D Φ R ρ b ^ (n - k)
          ≤ C_Nkl_rho N 0 l K D Φ R ρ b ^ n * A ^ (0 - k) := by simpa [sub_zero] using h1
        _ = A ^ (-k) * C_Nkl_rho N 0 l K D Φ R ρ b ^ n := by rw [zero_sub]; ring
    have hlog := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hCk_rho _)
      (Real.rpow_pos_of_pos hC0 _)) h2
    rwa [Real.log_rpow hA_pos] at hlog

/-- Finite telescoping sum `(6.28)` for integer steps `k : ℕ`:
`f_{N,l}(m; ρ, b) = ∑ i ∈ range m, log (1 - b * C_{N,i,l}^{-1} * ∂_b C_{N,i,l})`. -/
theorem f_Nl_nat_eq_sum {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {N l m : ℕ} (hN : 1 ≤ N) (hm : (m : ℝ) < 3 * (N : ℝ) / 2)
    {K D ρ b : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ : 0 < ρ) (hb : 0 < b)
    {R : Set Space3} (hR_pos : 0 < volume.real R) (hC0 : 0 < C_Nkl_rho N 0 l K D Φ R ρ b) :
    f_Nl N l K D Φ R ρ b m = ∑ i ∈ Finset.range m,
      Real.log (1 - b * (C_Nkl_rho N i l K D Φ R ρ b)⁻¹ * deriv (C_Nkl_rho N i l K D Φ R ρ) b) := by
  let n : ℝ := 3 * (N : ℝ) / 2
  let ε : ℝ := (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ)
  have hε : 0 < ε := eps_rho_pos hN hD hρ hR_pos
  have hC0' : 0 < C_Nkl N 0 l K ε Φ R b := by rwa [← C_Nkl_rho_def]
  induction m with
  | zero => simp [f_Nl_def]
  | succ m ih =>
    have hm' : (m : ℝ) < n := by
      dsimp only [n]; exact lt_of_le_of_lt (by exact_mod_cast Nat.le_succ m) hm
    have hcast_m1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hpi : 1 < n - (m : ℝ) := by dsimp only [n]; linarith
    have hCm : 0 < C_Nkl_rho N m l K D Φ R ρ b := by
      rw [C_Nkl_rho_def]; exact c_nkl_pos_of_zero_pos hΦ hN hm' hK hε hb.le hR_pos hC0'
    have hCm1 : 0 < C_Nkl_rho N ((m : ℝ) + 1) l K D Φ R ρ b := by
      rw [C_Nkl_rho_def, ← hcast_m1]
      exact c_nkl_pos_of_zero_pos hΦ hN (by exact_mod_cast hm) hK hε hb.le hR_pos hC0'
    have hstep := b_mul_inv_C_Nkl_deriv_eq hΦ hN hpi hK hε hb hR_pos (by rwa [← C_Nkl_rho_def])
    have hfn_eq : C_Nkl_rho N (m : ℝ) l K D Φ R ρ = C_Nkl N (m : ℝ) l K ε Φ R :=
      funext fun _ ↦ C_Nkl_rho_def ..
    have hstep' : 1 - b * (C_Nkl_rho N (m : ℝ) l K D Φ R ρ b)⁻¹ *
        deriv (C_Nkl_rho N (m : ℝ) l K D Φ R ρ) b =
        C_Nkl_rho N (m : ℝ) l K D Φ R ρ b ^ (-(n - (m : ℝ))) *
          C_Nkl_pow N ((m : ℝ) + 1) l K ε Φ R b := by
      rw [hfn_eq, hstep]; dsimp only [n]; ring
    have h1 := C_Nkl_rho_rpow_eq_pow (k := (m : ℝ) + 1) (by rw [← hcast_m1]; exact hm)
      (l := l) (K := K) (D := D) (ρ := ρ) (Φ := Φ) (R := R) (b := b)
    have hstep_pos : 0 < 1 - b * (C_Nkl_rho N m l K D Φ R ρ b)⁻¹ *
        deriv (C_Nkl_rho N m l K D Φ R ρ) b := by
      rw [hstep']
      have hp1 : 0 < C_Nkl_pow N ((m : ℝ) + 1) l K ε Φ R b := by
        dsimp only [ε]; rw [← h1]; exact Real.rpow_pos_of_pos hCm1 _
      exact mul_pos (Real.rpow_pos_of_pos hCm _) hp1
    have hratio : 1 - b * (C_Nkl_rho N m l K D Φ R ρ b)⁻¹ *
          deriv (C_Nkl_rho N m l K D Φ R ρ) b =
        (C_Nkl_rho N ((m : ℝ) + 1) l K D Φ R ρ b ^ (n - ((m : ℝ) + 1))) /
          (C_Nkl_rho N (m : ℝ) l K D Φ R ρ b ^ (n - (m : ℝ))) := by
      rw [hstep']; dsimp only [ε, n] at h1 ⊢
      rw [← h1, Real.rpow_neg hCm.le, div_eq_mul_inv]; ring
    have hnum_pos : 0 < C_Nkl_rho N (m : ℝ) l K D Φ R ρ b ^ (n - (m : ℝ)) /
        C_Nkl_rho N 0 l K D Φ R ρ b ^ n :=
      div_pos (Real.rpow_pos_of_pos hCm _) (Real.rpow_pos_of_pos hC0 _)
    have hprod : C_Nkl_rho N ((m : ℝ) + 1) l K D Φ R ρ b ^ (n - ((m : ℝ) + 1)) /
          C_Nkl_rho N 0 l K D Φ R ρ b ^ n =
        (C_Nkl_rho N (m : ℝ) l K D Φ R ρ b ^ (n - (m : ℝ)) / C_Nkl_rho N 0 l K D Φ R ρ b ^ n) *
          (1 - b * (C_Nkl_rho N m l K D Φ R ρ b)⁻¹ * deriv (C_Nkl_rho N m l K D Φ R ρ) b) := by
      rw [hratio]; field_simp [(Real.rpow_pos_of_pos hCm _).ne', (Real.rpow_pos_of_pos hC0 _).ne']
    rw [hcast_m1, Finset.sum_range_succ, ← ih hm', f_Nl_def, f_Nl_def,
      ← Real.log_mul hnum_pos.ne' hstep_pos.ne', ← hprod]

private lemma f_Nl_neg_nat_eq_sum {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {N l m : ℕ} (hN : 1 ≤ N) {K D ρ b : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ : 0 < ρ) (hb : 0 < b)
    {R : Set Space3} (hR_pos : 0 < volume.real R) (hC0 : 0 < C_Nkl_rho N 0 l K D Φ R ρ b) :
    f_Nl N l K D Φ R ρ b (-(m : ℝ)) = -∑ i ∈ Finset.range m,
      Real.log (1 - b * (C_Nkl_rho N (-(i + 1 : ℝ)) l K D Φ R ρ b)⁻¹ *
        deriv (C_Nkl_rho N (-(i + 1 : ℝ)) l K D Φ R ρ) b) := by
  let n : ℝ := 3 * (N : ℝ) / 2
  let ε : ℝ := (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ)
  have hε : 0 < ε := eps_rho_pos hN hD hρ hR_pos
  have hn_pos : 0 < n := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; dsimp only [n]; linarith
  have hC0' : 0 < C_Nkl N 0 l K ε Φ R b := by rwa [← C_Nkl_rho_def]
  induction m with
  | zero => simp [f_Nl_def]
  | succ m ih =>
    have hkn : -(m + 1 : ℝ) < n := by linarith
    have hkn' : -(m : ℝ) < n := by linarith
    have hpi : 1 < n - -(m + 1 : ℝ) := by
      have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      dsimp only [n]; linarith
    have hCm : 0 < C_Nkl_rho N (-(m : ℝ)) l K D Φ R ρ b := by
      rw [C_Nkl_rho_def]; exact c_nkl_pos_of_zero_pos hΦ hN hkn' hK hε hb.le hR_pos hC0'
    have hCm1 : 0 < C_Nkl_rho N (-(m + 1 : ℝ)) l K D Φ R ρ b := by
      rw [C_Nkl_rho_def]; exact c_nkl_pos_of_zero_pos hΦ hN hkn hK hε hb.le hR_pos hC0'
    have hstep := b_mul_inv_C_Nkl_deriv_eq hΦ hN hpi hK hε hb hR_pos (by rwa [← C_Nkl_rho_def])
    have hfn_eq : C_Nkl_rho N (-(m + 1 : ℝ)) l K D Φ R ρ =
        C_Nkl N (-(m + 1 : ℝ)) l K ε Φ R := funext fun _ ↦ C_Nkl_rho_def ..
    have hstep' : 1 - b * (C_Nkl_rho N (-(m + 1 : ℝ)) l K D Φ R ρ b)⁻¹ *
        deriv (C_Nkl_rho N (-(m + 1 : ℝ)) l K D Φ R ρ) b =
        C_Nkl_rho N (-(m + 1 : ℝ)) l K D Φ R ρ b ^ (-(n - -(m + 1 : ℝ))) *
          C_Nkl_pow N (-(m : ℝ)) l K ε Φ R b := by
      rw [hfn_eq, hstep, show (-(m + 1 : ℝ)) + 1 = -(m : ℝ) by ring]
      dsimp only [n]; ring
    have hstep_eq : 1 - b * (C_Nkl_rho N (-(m + 1 : ℝ)) l K D Φ R ρ b)⁻¹ *
          deriv (C_Nkl_rho N (-(m + 1 : ℝ)) l K D Φ R ρ) b =
        C_Nkl_rho N (-(m : ℝ)) l K D Φ R ρ b ^ (n - -(m : ℝ)) /
          C_Nkl_rho N (-(m + 1 : ℝ)) l K D Φ R ρ b ^ (n - -(m + 1 : ℝ)) := by
      rw [hstep']
      have h1 := C_Nkl_rho_rpow_eq_pow hkn' (l := l) (K := K) (D := D) (ρ := ρ) (Φ := Φ)
        (R := R) (b := b)
      dsimp only [ε, n] at h1 ⊢
      rw [← h1, Real.rpow_neg hCm1.le, div_eq_mul_inv]; ring
    have hstep_pos : 0 < 1 - b * (C_Nkl_rho N (-(m + 1 : ℝ)) l K D Φ R ρ b)⁻¹ *
        deriv (C_Nkl_rho N (-(m + 1 : ℝ)) l K D Φ R ρ) b := by
      rw [hstep_eq]
      exact div_pos (Real.rpow_pos_of_pos hCm _) (Real.rpow_pos_of_pos hCm1 _)
    have hnum_pos : 0 < C_Nkl_rho N (-(m : ℝ)) l K D Φ R ρ b ^ (n - -(m : ℝ)) /
        C_Nkl_rho N 0 l K D Φ R ρ b ^ n :=
      div_pos (Real.rpow_pos_of_pos hCm _) (Real.rpow_pos_of_pos hC0 _)
    have hquot : C_Nkl_rho N (-(m + 1 : ℝ)) l K D Φ R ρ b ^ (n - -(m + 1 : ℝ)) /
          C_Nkl_rho N 0 l K D Φ R ρ b ^ n =
        (C_Nkl_rho N (-(m : ℝ)) l K D Φ R ρ b ^ (n - -(m : ℝ)) / C_Nkl_rho N 0 l K D Φ R ρ b ^ n) /
          (1 - b * (C_Nkl_rho N (-(m + 1 : ℝ)) l K D Φ R ρ b)⁻¹ *
            deriv (C_Nkl_rho N (-(m + 1 : ℝ)) l K D Φ R ρ) b) := by
      rw [hstep_eq]
      field_simp [(Real.rpow_pos_of_pos hCm _).ne', (Real.rpow_pos_of_pos hCm1 _).ne',
        (Real.rpow_pos_of_pos hC0 _).ne']
    have hstep_f : f_Nl N l K D Φ R ρ b (-((m + 1 : ℕ) : ℝ)) =
        f_Nl N l K D Φ R ρ b (-(m : ℝ)) -
          Real.log (1 - b * (C_Nkl_rho N (-(m + 1 : ℝ)) l K D Φ R ρ b)⁻¹ *
            deriv (C_Nkl_rho N (-(m + 1 : ℝ)) l K D Φ R ρ) b) := by
      rw [show -((m + 1 : ℕ) : ℝ) = -(m + 1 : ℝ) by push_cast; ring, f_Nl_def, f_Nl_def, hquot,
        Real.log_div hnum_pos.ne' hstep_pos.ne']
    rw [Finset.sum_range_succ]
    linarith [hstep_f, ih]

/-! ### 2. Convergence `(6.29)` and `(6.22)` via Convexity Squeeze -/

private lemma tendsto_range_sum_real {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 (g i))) (n : ℕ) :
    Tendsto (fun m ↦ ∑ i ∈ Finset.range n, f i m) atTop (𝓝 (∑ i ∈ Finset.range n, g i)) := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [Finset.sum_range_succ] using ih.add (hf n)

private lemma f_Nl_tendsto_at_int {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {K D ρ₀ b₀ C_b : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (hb₀ : 0 < b₀)
    {R : Set Space3} (hR_pos : 0 < volume.real R) {l : ℕ} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (hC_pos : 0 < C ρ₀ b₀) (hCb : HasDerivAt (C ρ₀) C_b b₀)
    (hA_pos : 0 < 1 - (b₀ / C ρ₀ b₀) * C_b) (z : ℤ) :
    Tendsto (fun m ↦ f_Nl (φ m) l K D Φ R ρ₀ b₀ z) atTop
      (𝓝 ((z : ℝ) * Real.log (1 - (b₀ / C ρ₀ b₀) * C_b))) := by
  let a : ℝ := b₀ / 2
  let d : ℝ := b₀ + 1
  have hb0_mem : b₀ ∈ Ioo a d := ⟨by dsimp [a]; linarith, by dsimp [d]; linarith⟩
  have hK_Icc : ({ρ₀} : Set ℝ) ×ˢ Icc a d ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 := fun p hp ↦
    ⟨by rw [mem_singleton_iff.mp hp.1]; exact hρ₀,
      Set.mem_Ici.mpr ((half_pos hb₀).le.trans hp.2.1)⟩
  have hK_unif := hlim ({ρ₀} ×ˢ Icc a d) hK_Icc (isCompact_singleton.prod isCompact_Icc)
  have hterm : ∀ k' : ℝ, Tendsto (fun m ↦
      Real.log (1 - b₀ * (C_Nkl_rho (φ m) k' l K D Φ R ρ₀ b₀)⁻¹ *
        deriv (C_Nkl_rho (φ m) k' l K D Φ R ρ₀) b₀))
      atTop (𝓝 (Real.log (1 - (b₀ / C ρ₀ b₀) * C_b))) := fun k' ↦ by
    have hshift := tendstoUniformlyOn_C_Nkl_rho_of_zero hΦ k' l hK hD hR_pos hφ hlim
      ({ρ₀} ×ˢ Icc a d) hK_Icc (isCompact_singleton.prod isCompact_Icc)
    have hC_lim : Tendsto (fun m ↦ C_Nkl_rho (φ m) k' l K D Φ R ρ₀ b₀) atTop (𝓝 (C ρ₀ b₀)) :=
      hshift.tendsto_at (x := (ρ₀, b₀)) ⟨mem_singleton ρ₀, Ioo_subset_Icc_self hb0_mem⟩
    have hconv_ev : ∀ᶠ m in atTop, ConvexOn ℝ (Icc a d) (C_Nkl_rho (φ m) k' l K D Φ R ρ₀) := by
      filter_upwards [hφ.eventually_ge_atTop 1,
        (tendsto_natCast_atTop_atTop.comp hφ).eventually_gt_atTop ((2 / 3 : ℝ) * (k' + 1))]
        with m hm1 hm2
      dsimp only [Function.comp_apply] at hm2
      exact (convexOn_C_Nkl_rho hΦ hm1 (by linarith) hK hD hρ₀ hR_pos).subset
        (fun b hb ↦ Set.mem_Ici.mpr ((half_pos hb₀).le.trans hb.1)) (convex_Icc a d)
    have hunif_Icc : TendstoUniformlyOn (fun m b ↦ C_Nkl_rho (φ m) k' l K D Φ R ρ₀ b)
        (C ρ₀) atTop (Icc a d) := by
      rw [Metric.tendstoUniformlyOn_iff] at hshift ⊢
      intro ε hε
      filter_upwards [hshift ε hε] with m hm b hb using hm (ρ₀, b) ⟨mem_singleton ρ₀, hb⟩
    have hd_lim : Tendsto (fun m ↦ deriv (C_Nkl_rho (φ m) k' l K D Φ R ρ₀) b₀) atTop (𝓝 C_b) := by
      refine convexOn_tendsto_deriv_of_tendstoUniformlyOn hconv_ev hunif_Icc hb0_mem hCb ?_
      filter_upwards [hφ.eventually_ge_atTop 1,
        (tendsto_natCast_atTop_atTop.comp hφ).eventually_gt_atTop ((2 / 3 : ℝ) * (k' + 1)),
        hC_lim.eventually (lt_mem_nhds hC_pos)] with m hm1 hm2 hCm_pos
      dsimp only [Function.comp_apply] at hm2
      have hfn : C_Nkl_rho (φ m) k' l K D Φ R ρ₀ =
          C_Nkl (φ m) k' l K ((ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)) Φ R :=
        funext fun _ ↦ C_Nkl_rho_def ..
      rw [hfn]
      exact (hasDerivAt_C_Nkl hΦ hm1 (by linarith) hK
        (eps_rho_pos hm1 hD hρ₀ hR_pos) hb₀ hR_pos
        (by rwa [← C_Nkl_rho_def])).differentiableAt.hasDerivAt
    have hlim_arg : Tendsto (fun m ↦ 1 - b₀ * (C_Nkl_rho (φ m) k' l K D Φ R ρ₀ b₀)⁻¹ *
          deriv (C_Nkl_rho (φ m) k' l K D Φ R ρ₀) b₀) atTop
        (𝓝 (1 - (b₀ / C ρ₀ b₀) * C_b)) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds.sub
        ((tendsto_const_nhds.mul (hC_lim.inv₀ hC_pos.ne')).mul hd_lim))
    exact hlim_arg.log hA_pos.ne'
  have hC0_pos : ∀ᶠ m in atTop, 0 < C_Nkl_rho (φ m) 0 l K D Φ R ρ₀ b₀ :=
    (hK_unif.tendsto_at (x := (ρ₀, b₀)) ⟨mem_singleton ρ₀, Ioo_subset_Icc_self hb0_mem⟩).eventually
      (lt_mem_nhds hC_pos)
  cases z with
  | ofNat n =>
    have hev : ∀ᶠ m in atTop, f_Nl (φ m) l K D Φ R ρ₀ b₀ (n : ℕ) =
        ∑ i ∈ Finset.range n, Real.log (1 - b₀ * (C_Nkl_rho (φ m) i l K D Φ R ρ₀ b₀)⁻¹ *
          deriv (C_Nkl_rho (φ m) i l K D Φ R ρ₀) b₀) := by
      filter_upwards [hφ.eventually_ge_atTop 1,
        (tendsto_natCast_atTop_atTop.comp hφ).eventually_gt_atTop ((2 / 3 : ℝ) * n), hC0_pos]
        with m hm1 hm2 hmC
      dsimp only [Function.comp_apply] at hm2
      exact f_Nl_nat_eq_sum hΦ hm1 (by linarith) hK hD hρ₀ hb₀ hR_pos hmC
    have hsum := tendsto_range_sum_real (fun i ↦ hterm i) n
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Int.ofNat_eq_natCast,
      Int.cast_natCast] at hsum ⊢
    exact hsum.congr' (hev.mono fun _ h ↦ h.symm)
  | negSucc n =>
    have hev : ∀ᶠ m in atTop, f_Nl (φ m) l K D Φ R ρ₀ b₀ (-(n + 1 : ℕ)) =
        -∑ i ∈ Finset.range (n + 1),
          Real.log (1 - b₀ * (C_Nkl_rho (φ m) (-(i + 1 : ℝ)) l K D Φ R ρ₀ b₀)⁻¹ *
            deriv (C_Nkl_rho (φ m) (-(i + 1 : ℝ)) l K D Φ R ρ₀) b₀) := by
      filter_upwards [hφ.eventually_ge_atTop 1, hC0_pos] with m hm1 hmC
      simpa using f_Nl_neg_nat_eq_sum hΦ hm1 hK hD hρ₀ hb₀ hR_pos hmC (m := n + 1)
    have hsum := (tendsto_range_sum_real (fun i ↦ hterm (-(i + 1 : ℝ))) (n + 1)).neg
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Int.cast_negSucc, Nat.cast_add,
      Nat.cast_one, neg_mul] at hsum ⊢
    exact hsum.congr' (hev.mono fun _ h ↦ by simpa using h.symm)

private lemma convex_squeeze_at_real {f : ℕ → ℝ → ℝ} {c k : ℝ} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hconv : ∀ᶠ m in atTop, ConvexOn ℝ (Iio (3 * (φ m : ℝ) / 2)) (f m))
    (hint : ∀ z : ℤ, Tendsto (fun m ↦ f m z) atTop (𝓝 ((z : ℝ) * c))) :
    Tendsto (fun m ↦ f m k) atTop (𝓝 (k * c)) := by
  let z₀ : ℤ := ⌊k⌋
  have hz0_le : (z₀ : ℝ) ≤ k := Int.floor_le k
  have hk_lt_z1 : k < ((z₀ + 1 : ℤ) : ℝ) := by push_cast; exact Int.lt_floor_add_one k
  rcases hz0_le.eq_or_lt with hzk | hzk
  · simpa [← hzk] using hint z₀
  have hm_ev : ∀ᶠ m in atTop, (z₀ - 1 : ℝ) < 3 * (φ m : ℝ) / 2 ∧
      ((z₀ + 1 : ℤ) : ℝ) < 3 * (φ m : ℝ) / 2 := by
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hφ).eventually_gt_atTop
      ((2 / 3 : ℝ) * (|(z₀ : ℝ)| + 2))] with m hm
    dsimp only [Function.comp_apply] at hm
    have hle1 : (z₀ : ℝ) - 1 ≤ |(z₀ : ℝ)| + 2 := by linarith [le_abs_self (z₀ : ℝ)]
    have hle2 : ((z₀ + 1 : ℤ) : ℝ) ≤ |(z₀ : ℝ)| + 2 := by push_cast; linarith [le_abs_self (z₀ : ℝ)]
    exact ⟨by linarith, by linarith⟩
  have hlow : ∀ᶠ m in atTop, f m z₀ + (k - z₀) * (f m z₀ - f m (z₀ - 1 : ℤ)) ≤ f m k := by
    filter_upwards [hconv, hm_ev] with m hc hm
    have hzm1 : ((z₀ - 1 : ℤ) : ℝ) ∈ Iio (3 * (φ m : ℝ) / 2) := by push_cast; exact hm.1
    have hzp1 : k ∈ Iio (3 * (φ m : ℝ) / 2) := hk_lt_z1.trans hm.2
    have hslope := hc.slope_mono_adjacent hzm1 hzp1
      (by push_cast; linarith) hzk
    have hk_sub : 0 < k - (z₀ : ℝ) := sub_pos.mpr hzk
    have hden : (z₀ : ℝ) - ((z₀ - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
    rw [hden, div_one] at hslope
    linarith [(le_div_iff₀ hk_sub).mp hslope]
  have hup : ∀ᶠ m in atTop,
      f m k ≤ (1 - (k - z₀)) * f m z₀ + (k - z₀) * f m (z₀ + 1 : ℤ) := by
    filter_upwards [hconv, hm_ev] with m hc hm
    let t : ℝ := k - z₀
    have ht0 : 0 ≤ t := sub_nonneg.mpr hz0_le
    have ht1 : 0 ≤ 1 - t := by dsimp [t]; push_cast at hk_lt_z1; linarith
    have hz0_mem : (z₀ : ℝ) ∈ Iio (3 * (φ m : ℝ) / 2) := hzk.trans (hk_lt_z1.trans hm.2)
    have hz1_mem : ((z₀ + 1 : ℤ) : ℝ) ∈ Iio (3 * (φ m : ℝ) / 2) := hm.2
    have hcomb : (1 - t) • (z₀ : ℝ) + t • ((z₀ + 1 : ℤ) : ℝ) = k := by
      change (1 - t) * (z₀ : ℝ) + t * ((z₀ + 1 : ℤ) : ℝ) = k; dsimp [t]; push_cast; ring
    have hc_le := hc.2 hz0_mem hz1_mem ht1 ht0 (by ring)
    rw [smul_eq_mul, smul_eq_mul] at hcomb hc_le
    rw [hcomb] at hc_le; exact hc_le
  have hlow_lim : Tendsto (fun m ↦ f m z₀ + (k - z₀) * (f m z₀ - f m (z₀ - 1 : ℤ))) atTop
      (𝓝 (k * c)) := by
    have h1 := (hint z₀).add
      ((tendsto_const_nhds (x := k - (z₀ : ℝ))).mul ((hint z₀).sub (hint (z₀ - 1))))
    convert h1 using 1; push_cast; ring
  have hup_lim : Tendsto (fun m ↦ (1 - (k - z₀)) * f m z₀ + (k - z₀) * f m (z₀ + 1 : ℤ)) atTop
      (𝓝 (k * c)) := by
    have h1 := ((tendsto_const_nhds (x := 1 - (k - (z₀ : ℝ)))).mul (hint z₀)).add
      ((tendsto_const_nhds (x := k - (z₀ : ℝ))).mul (hint (z₀ + 1)))
    convert h1 using 1; push_cast; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim hlow hup

/-- Limit `(6.29)` of `f_{N,l}(k; ρ₀, b₀)` for every real `k : ℝ`. -/
theorem tendsto_f_Nl {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    (k : ℝ) {K D ρ₀ b₀ C_b : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (hb₀ : 0 < b₀)
    {R : Set Space3} (hR_pos : 0 < volume.real R) {l : ℕ} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (hC_pos : 0 < C ρ₀ b₀) (hCb : HasDerivAt (C ρ₀) C_b b₀)
    (hA_pos : 0 < 1 - (b₀ / C ρ₀ b₀) * C_b) :
    Tendsto (fun m ↦ f_Nl (φ m) l K D Φ R ρ₀ b₀ k) atTop
      (𝓝 (k * Real.log (1 - (b₀ / C ρ₀ b₀) * C_b))) := by
  have hC0_pos : ∀ᶠ m in atTop, 0 < C_Nkl_rho (φ m) 0 l K D Φ R ρ₀ b₀ :=
    ((hlim ({ρ₀} ×ˢ {b₀}) (fun p hp ↦
      ⟨by rw [mem_singleton_iff.mp hp.1]; exact hρ₀,
        by rw [mem_singleton_iff.mp hp.2]; exact hb₀.le⟩)
      (isCompact_singleton.prod isCompact_singleton)).tendsto_at (x := (ρ₀, b₀))
      ⟨mem_singleton ρ₀, mem_singleton b₀⟩).eventually (lt_mem_nhds hC_pos)
  refine convex_squeeze_at_real hφ ?_
    (f_Nl_tendsto_at_int hΦ hK hD hρ₀ hb₀ hR_pos hφ hlim hC_pos hCb hA_pos)
  filter_upwards [hφ.eventually_ge_atTop 1, hC0_pos] with m hm1 hmC
  exact convexOn_f_Nl hΦ hm1 hK hD hρ₀ hb₀.le hR_pos hmC

/-- Limiting `k`-shift power ratio `(6.22)` of Lemma 6.4 for all real exponents `k : ℝ`. -/
theorem tendsto_C_Nkl_pow_div_C_N0l_pow {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (k : ℝ) {K D ρ₀ b₀ C_b : ℝ} (hK : 0 ≤ K)
    (hD : 0 < D) (hρ₀ : 0 < ρ₀) (hb₀ : 0 < b₀) {R : Set Space3} (hR_pos : 0 < volume.real R)
    {l : ℕ} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (hC_pos : 0 < C ρ₀ b₀) (hCb : HasDerivAt (C ρ₀) C_b b₀)
    (hA_pos : 0 < 1 - (b₀ / C ρ₀ b₀) * C_b) :
    Tendsto (fun m ↦ C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ ^ (3 * (φ m : ℝ) / 2 - k) /
        C_Nkl_rho (φ m) 0 l K D Φ R ρ₀ b₀ ^ (3 * (φ m : ℝ) / 2))
      atTop (𝓝 ((1 - (b₀ / C ρ₀ b₀) * C_b) ^ k)) := by
  have hlog_lim := Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_f_Nl hΦ k hK hD hρ₀ hb₀ hR_pos hφ hlim hC_pos hCb hA_pos)
  rw [mul_comm, Real.exp_mul, Real.exp_log hA_pos] at hlog_lim
  have hC0_pos : ∀ᶠ m in atTop, 0 < C_Nkl_rho (φ m) 0 l K D Φ R ρ₀ b₀ :=
    ((hlim ({ρ₀} ×ˢ {b₀}) (fun p hp ↦
      ⟨by rw [mem_singleton_iff.mp hp.1]; exact hρ₀,
        by rw [mem_singleton_iff.mp hp.2]; exact hb₀.le⟩)
      (isCompact_singleton.prod isCompact_singleton)).tendsto_at (x := (ρ₀, b₀))
      ⟨mem_singleton ρ₀, mem_singleton b₀⟩).eventually (lt_mem_nhds hC_pos)
  refine hlog_lim.congr' ?_
  filter_upwards [hφ.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop.comp hφ).eventually_gt_atTop ((2 / 3 : ℝ) * (k + 1)), hC0_pos]
    with m hm1 hm2 hmC
  have hCk_pos : 0 < C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ := by
    dsimp only [Function.comp_apply] at hm2
    rw [C_Nkl_rho_def]
    exact c_nkl_pos_of_zero_pos hΦ hm1 (by linarith) hK (eps_rho_pos hm1 hD hρ₀ hR_pos) hb₀.le
      hR_pos (by rwa [← C_Nkl_rho_def])
  dsimp only [f_Nl]
  exact Real.exp_log (div_pos (Real.rpow_pos_of_pos hCk_pos _) (Real.rpow_pos_of_pos hmC _))

/-! ### 3. Parameter-Uniform Shifted-Temperature Ratio `(6.23)` and `3 / 2` Erratum -/

private lemma abs_log_one_add_sub_self_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ u ^ 2 := by
  have hu' : ‖(u : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs] using hu.trans_lt (by norm_num)
  have h := Complex.norm_log_one_add_sub_self_le hu'
  have h1 : (Complex.log (1 + (u : ℂ)) - u).re = Real.log (1 + u) - u := by
    have hre : 0 < (1 + (u : ℂ)).re := by simp; linarith [(abs_le.mp hu).1]
    rw [Complex.sub_re, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_log (by linarith [(abs_le.mp hu).1]), Complex.ofReal_re, Complex.ofReal_re]
  have hle : |Real.log (1 + u) - u| ≤ ‖Complex.log (1 + (u : ℂ)) - u‖ := by
    rw [← h1]; exact Complex.abs_re_le_norm _
  calc |Real.log (1 + u) - u|
      ≤ ‖(u : ℂ)‖ ^ 2 * (1 - ‖(u : ℂ)‖)⁻¹ / 2 := hle.trans h
    _ = u ^ 2 * (1 - |u|)⁻¹ / 2 := by simp [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ u ^ 2 * 2 / 2 := by
        gcongr; rw [inv_le_iff_one_le_mul₀ (by linarith [hu])]; linarith [hu]
    _ = u ^ 2 := by ring

private lemma tendsto_convex_increment_bound {l_filt : Filter ℕ} {a d x₀ g' : ℝ}
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ m in l_filt, ConvexOn ℝ (Icc a d) (f m))
    (hfg : ∀ x ∈ Icc a d, Tendsto (fun m ↦ f m x) l_filt (𝓝 (g x)))
    (hx₀ : x₀ ∈ Ioo a d) (hg' : HasDerivAt g g' x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ m in l_filt, ∀ t : ℝ, |t| < δ →
      x₀ + t ∈ Icc a d ∧ |f m (x₀ + t) - f m x₀ - g' * t| ≤ ε * |t| := by
  have hslope_lim : Tendsto (slope g x₀) (𝓝[≠] x₀) (𝓝 g') := hasDerivAt_iff_tendsto_slope.mp hg'
  obtain ⟨r₁, hr₁, hr₁_bd⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hslope_lim (ε / 2) (half_pos hε)))
  let δ : ℝ := min (min (x₀ - a) (d - x₀)) (r₁ / 2)
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)) (half_pos hr₁)
  have hδ_lt_r1 : δ < r₁ := (min_le_right _ _).trans_lt (by linarith : r₁ / 2 < r₁)
  have hδ_le_l : δ ≤ x₀ - a := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_r : δ ≤ d - x₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hxl : x₀ - δ ∈ Icc a d := ⟨by linarith, by linarith⟩
  have hxr : x₀ + δ ∈ Icc a d := ⟨by linarith, by linarith⟩
  have hgR_lt : (g (x₀ + δ) - g x₀) / δ < g' + ε / 2 := by
    have hd : dist (x₀ + δ) x₀ < r₁ := by rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    have h1 := hr₁_bd hd (fun h : x₀ + δ = x₀ ↦ hδ.ne' (by linarith))
    rw [Real.dist_eq, slope_def_field, add_sub_cancel_left] at h1
    linarith [(abs_lt.mp h1).2]
  have hgL_gt : g' - ε / 2 < (g x₀ - g (x₀ - δ)) / δ := by
    have hd : dist (x₀ - δ) x₀ < r₁ := by
      rwa [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
    have h1 := hr₁_bd hd (fun h : x₀ - δ = x₀ ↦ hδ.ne' (by linarith))
    rw [Real.dist_eq, slope_comm, slope_def_field, sub_sub_cancel] at h1
    linarith [(abs_lt.mp h1).1]
  have hevR : ∀ᶠ m in l_filt, (f m (x₀ + δ) - f m x₀) / δ < g' + ε :=
    ((hfg (x₀ + δ) hxr).sub (hfg x₀ (Ioo_subset_Icc_self hx₀))).div_const δ |>.eventually
      (gt_mem_nhds (by linarith))
  have hevL : ∀ᶠ m in l_filt, g' - ε < (f m x₀ - f m (x₀ - δ)) / δ :=
    ((hfg x₀ (Ioo_subset_Icc_self hx₀)).sub (hfg (x₀ - δ) hxl)).div_const δ |>.eventually
      (lt_mem_nhds (by linarith))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hf, hevL, hevR] with m hconv hL hR t ht
  have hxt : x₀ + t ∈ Icc a d :=
    ⟨by linarith [(abs_lt.mp ht).1, hxl.1], by linarith [(abs_lt.mp ht).2, hxr.2]⟩
  refine ⟨hxt, ?_⟩
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have h1 := hconv.secant_mono (Ioo_subset_Icc_self hx₀) hxl hxt (by linarith) (by linarith)
      (by linarith [(abs_lt.mp ht).1])
    have h2 := hconv.slope_mono_adjacent hxt hxr (by linarith : x₀ + t < x₀) (by linarith)
    rw [show x₀ - δ - x₀ = -δ by ring, add_sub_cancel_left, ← neg_sub (f m x₀),
      neg_div_neg_eq] at h1
    rw [show x₀ - (x₀ + t) = -t by ring, ← neg_sub (f m (x₀ + t)), neg_div_neg_eq,
      add_sub_cancel_left] at h2
    have h3 : g' - ε ≤ (f m (x₀ + t) - f m x₀) / t := hL.le.trans h1
    have h4 : (f m (x₀ + t) - f m x₀) / t ≤ g' + ε := h2.trans hR.le
    have h5 : |(f m (x₀ + t) - f m x₀) / t - g'| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |f m (x₀ + t) - f m x₀ - g' * t|
        = |((f m (x₀ + t) - f m x₀) / t - g') * t| := by congr 1; field_simp [ht_neg.ne]
      _ = |(f m (x₀ + t) - f m x₀) / t - g'| * |t| := abs_mul _ _
      _ ≤ ε * |t| := mul_le_mul_of_nonneg_right h5 (abs_nonneg t)
  · simp
  · have h1 := hconv.slope_mono_adjacent hxl hxt (by linarith) (by linarith : x₀ < x₀ + t)
    have h2 := hconv.secant_mono (Ioo_subset_Icc_self hx₀) hxt hxr (by linarith) (by linarith)
      (by linarith [(abs_lt.mp ht).2])
    have h1' : (f m x₀ - f m (x₀ - δ)) / δ ≤ (f m (x₀ + t) - f m x₀) / t := by
      simpa [sub_sub_cancel, add_sub_cancel_left] using h1
    have h2' : (f m (x₀ + t) - f m x₀) / t ≤ (f m (x₀ + δ) - f m x₀) / δ := by
      simpa [add_sub_cancel_left] using h2
    have h5 : |(f m (x₀ + t) - f m x₀) / t - g'| ≤ ε :=
      abs_le.mpr ⟨by linarith [hL, h1'], by linarith [h2', hR]⟩
    calc |f m (x₀ + t) - f m x₀ - g' * t|
        = |((f m (x₀ + t) - f m x₀) / t - g') * t| := by congr 1; field_simp [ht_pos.ne']
      _ = |(f m (x₀ + t) - f m x₀) / t - g'| * |t| := abs_mul _ _
      _ ≤ ε * |t| := mul_le_mul_of_nonneg_right h5 (abs_nonneg t)

/-- Parameter-uniform shifted-temperature ratio limit `(6.23)` of Lemma 6.4 along `n = 3 N / 2`:
if `n_m (b'_m(z) - b₀) → β(z)` uniformly on `Z` with `β` bounded on `Z`, then
`(C_{Nkl}(ρ₀, b'_m(z)) / C_{Nkl}(ρ₀, b₀))^(n_m - k) → exp (β(z) / C(ρ₀, b₀) * ∂_b C(ρ₀, b₀))`
uniformly on `Z`. -/
theorem tendstoUniformlyOn_C_Nkl_ratio_pow_of_n_sub {α : Type*} {Z : Set α}
    {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ) (k : ℝ) (l : ℕ)
    {K D ρ₀ b₀ C_b : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (hb₀ : 0 < b₀)
    {R : Set Space3} (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (hC_pos : 0 < C ρ₀ b₀) (hCb : HasDerivAt (C ρ₀) C_b b₀)
    {b' : ℕ → α → ℝ} {β_fn : α → ℝ} {M_β : ℝ} (hM_β : ∀ z ∈ Z, |β_fn z| ≤ M_β)
    (hb'_lim : TendstoUniformlyOn (fun m z ↦ (3 * (φ m : ℝ) / 2) * (b' m z - b₀))
      β_fn atTop Z) :
    TendstoUniformlyOn
      (fun m z ↦ (C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) /
        C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) ^ (3 * (φ m : ℝ) / 2 - k))
      (fun z ↦ Real.exp (β_fn z / C ρ₀ b₀ * C_b)) atTop Z := by
  let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
  rcases eq_empty_or_nonempty Z with rfl | hZ_ne
  · exact tendstoUniformlyOn_empty
  have hM_nn : 0 ≤ M_β := by
    obtain ⟨z₀, hz₀⟩ := hZ_ne; exact (abs_nonneg _).trans (hM_β z₀ hz₀)
  let a : ℝ := b₀ / 2
  let d : ℝ := b₀ + 1
  have hb0_mem : b₀ ∈ Ioo a d := ⟨by dsimp [a]; linarith, by dsimp [d]; linarith⟩
  have hK_Icc : ({ρ₀} : Set ℝ) ×ˢ Icc a d ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 := fun p hp ↦
    ⟨by rw [mem_singleton_iff.mp hp.1]; exact hρ₀,
      Set.mem_Ici.mpr ((half_pos hb₀).le.trans hp.2.1)⟩
  have hshift := tendstoUniformlyOn_C_Nkl_rho_of_zero hΦ k l hK hD hR_pos hφ hlim
    ({ρ₀} ×ˢ Icc a d) hK_Icc (isCompact_singleton.prod isCompact_Icc)
  have hC_lim : Tendsto (fun m ↦ C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) atTop (𝓝 (C ρ₀ b₀)) :=
    hshift.tendsto_at (x := (ρ₀, b₀)) ⟨mem_singleton ρ₀, Ioo_subset_Icc_self hb0_mem⟩
  have hn_lim : Tendsto n atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)).atTop_div_const
      (by norm_num)
  have hinv_n : Tendsto (fun m ↦ (n m)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hn_lim
  have hh_unif : TendstoUniformlyOn (fun m z ↦ b' m z - b₀) 0 atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff] at hb'_lim ⊢
    intro ε hε
    filter_upwards [hb'_lim 1 zero_lt_one, hn_lim.eventually_gt_atTop
      (max 1 ((M_β + 1) / ε))] with m hm hn z hz
    have hnb : |n m * (b' m z - b₀)| ≤ M_β + 1 := by
      have h1 : |n m * (b' m z - b₀) - β_fn z| < 1 := by
        simpa [Real.dist_eq, abs_sub_comm] using hm z hz
      have h2 := abs_sub_le (n m * (b' m z - b₀)) (β_fn z) 0
      simp only [sub_zero] at h2
      linarith [abs_lt.mp h1, hM_β z hz]
    have hn_pos : 0 < n m := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hn.le)
    have hgt : (M_β + 1) / ε < n m := lt_of_le_of_lt (le_max_right _ _) hn
    rw [abs_mul, abs_of_pos hn_pos] at hnb
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
    calc |b' m z - b₀| ≤ (M_β + 1) / n m := (le_div_iff₀' hn_pos).mpr hnb
      _ < (M_β + 1) / ((M_β + 1) / ε) := by gcongr
      _ = ε := by field_simp [(by positivity : M_β + 1 ≠ 0)]
  have hconv_ev : ∀ᶠ m in atTop, ConvexOn ℝ (Icc a d) (C_Nkl_rho (φ m) k l K D Φ R ρ₀) := by
    filter_upwards [hφ.eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop.comp hφ).eventually_gt_atTop ((2 / 3 : ℝ) * (k + 1))]
      with m hm1 hm2
    dsimp only [Function.comp_apply] at hm2
    exact (convexOn_C_Nkl_rho hΦ hm1 (by linarith) hK hD hρ₀ hR_pos).subset
      (fun b hb ↦ Set.mem_Ici.mpr ((half_pos hb₀).le.trans hb.1)) (convex_Icc a d)
  have hu_bound : ∀ c : ℝ, 0 < c → ∀ᶠ m in atTop, ∀ z ∈ Z,
      |(C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) - C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) /
        C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀| ≤ c := by
    intro c hc
    obtain ⟨δ₁, hδ₁, hinc_ev⟩ := tendsto_convex_increment_bound hconv_ev
      (fun b hb ↦ hshift.tendsto_at (x := (ρ₀, b)) ⟨mem_singleton ρ₀, hb⟩) hb0_mem hCb zero_lt_one
    filter_upwards [hinc_ev, Metric.tendstoUniformlyOn_iff.mp hh_unif
        (min δ₁ (c * (C ρ₀ b₀ / 2) / (|C_b| + 1))) (by positivity),
      hC_lim.eventually (lt_mem_nhds (half_lt_self hC_pos))]
      with m hm_inc hm_h hmC z hz
    have hh_bd : |b' m z - b₀| < min δ₁ (c * (C ρ₀ b₀ / 2) / (|C_b| + 1)) := by
      have hm_z := hm_h z hz
      rwa [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at hm_z
    have h_inc := (hm_inc (b' m z - b₀) (hh_bd.trans_le (min_le_left _ _))).2
    have hC_m_pos : C ρ₀ b₀ / 2 < C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ := hmC
    have hCm0 : 0 < C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ := by linarith
    have hdiff_bd : |C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) -
          C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀| ≤ (|C_b| + 1) * |b' m z - b₀| := by
      rw [show b₀ + (b' m z - b₀) = b' m z by ring, one_mul] at h_inc
      have h1 : |C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) - C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀| ≤
          |C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) - C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ -
            C_b * (b' m z - b₀)| + |C_b * (b' m z - b₀)| := by
        calc |C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) - C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀|
            = |(C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) - C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ -
                C_b * (b' m z - b₀)) + C_b * (b' m z - b₀)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      rw [abs_mul] at h1
      linarith
    rw [abs_div, abs_of_pos hCm0]
    calc |C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) - C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀| /
          C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀
        ≤ ((|C_b| + 1) * |b' m z - b₀|) / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ :=
          div_le_div_of_nonneg_right hdiff_bd hCm0.le
      _ ≤ ((|C_b| + 1) * |b' m z - b₀|) / (C ρ₀ b₀ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hC_m_pos.le
      _ ≤ ((|C_b| + 1) * (c * (C ρ₀ b₀ / 2) / (|C_b| + 1))) / (C ρ₀ b₀ / 2) := by
          gcongr; exact (hh_bd.trans_le (min_le_right _ _)).le
      _ = c := by field_simp [hC_pos.ne']
  have hlog_unif : TendstoUniformlyOn
      (fun m z ↦ (n m - k) * Real.log (C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) /
        C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀))
      (fun z ↦ β_fn z / C ρ₀ b₀ * C_b) atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    let L₀ : ℝ := M_β + 1
    have hL0 : 0 < L₀ := by positivity
    let η : ℝ := min 1 ((ε * C ρ₀ b₀) / (8 * L₀))
    have hη : 0 < η := lt_min zero_lt_one (by positivity)
    obtain ⟨δ₁, hδ₁, hinc_ev⟩ := tendsto_convex_increment_bound hconv_ev
      (fun b hb ↦ hshift.tendsto_at (x := (ρ₀, b)) ⟨mem_singleton ρ₀, hb⟩) hb0_mem hCb hη
    let c_u : ℝ := (ε / (8 * L₀ * (|C_b| + 1))) * (C ρ₀ b₀ / 2)
    have hcu : 0 < min (1 / 2) c_u := lt_min (by norm_num) (by positivity)
    have hu_small := hu_bound (min (1 / 2) c_u) hcu
    have hnk_unif : TendstoUniformlyOn (fun m z ↦ (n m - k) * (b' m z - b₀)) β_fn atTop Z := by
      have h0 : TendstoUniformlyOn (fun m z ↦ (-k) * (b' m z - b₀)) 0 atTop Z := by
        rw [Metric.tendstoUniformlyOn_iff] at hh_unif ⊢
        intro ε' hε'
        filter_upwards [hh_unif (ε' / (|k| + 1)) (by positivity)] with m hm z hz
        rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_mul, abs_neg]
        have hm_z := hm z hz
        rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at hm_z
        calc |k| * |b' m z - b₀| ≤ (|k| + 1) * |b' m z - b₀| := by gcongr; linarith
          _ < (|k| + 1) * (ε' / (|k| + 1)) := by gcongr
          _ = ε' := by field_simp
      rw [Metric.tendstoUniformlyOn_iff] at hb'_lim h0 ⊢
      intro ε' hε'
      filter_upwards [hb'_lim (ε' / 2) (half_pos hε'), h0 (ε' / 2) (half_pos hε')]
        with m hm1 hm2 z hz
      have hd1 := hm1 z hz
      have hd2 := hm2 z hz
      rw [Real.dist_eq] at hd1
      rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at hd2
      rw [Real.dist_eq]
      have heq : β_fn z - (n m - k) * (b' m z - b₀) =
          (β_fn z - n m * (b' m z - b₀)) - (-k) * (b' m z - b₀) := by dsimp [n]; ring
      rw [heq]
      exact (abs_sub _ _).trans_lt (by simpa [n] using add_lt_add hd1 hd2)
    have hinvC_lim : Tendsto (fun m ↦ C_b / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) atTop
        (𝓝 (C_b / C ρ₀ b₀)) := tendsto_const_nhds.div hC_lim hC_pos.ne'
    filter_upwards [hinc_ev, Metric.tendstoUniformlyOn_iff.mp hh_unif δ₁ hδ₁,
      hu_small,
      Metric.tendstoUniformlyOn_iff.mp hnk_unif (min 1 (ε / (4 * (|C_b / C ρ₀ b₀| + 1))))
        (by positivity),
      hC_lim.eventually (lt_mem_nhds (half_lt_self hC_pos)),
      Metric.tendsto_nhds.mp hinvC_lim (ε / (4 * L₀)) (by positivity)]
      with m hm_inc hm_h hm_u hm_nk hmC hm_inv z hz
    have hh_lt : |b' m z - b₀| < δ₁ := by
      have hm_z := hm_h z hz
      rwa [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at hm_z
    have hinc := hm_inc (b' m z - b₀) hh_lt
    have hCm_pos : C ρ₀ b₀ / 2 < C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ := hmC
    have hCm_pos0 : 0 < C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ := by linarith
    let u : ℝ := (C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) -
      C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀
    have hu_bd : |u| ≤ min (1 / 2) c_u := hm_u z hz
    have hlog_eq : Real.log (C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) /
        C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) = Real.log (1 + u) := by
      congr 1; dsimp [u]; field_simp [hCm_pos0.ne']; ring
    have hnk_bd : |(n m - k) * (b' m z - b₀)| ≤ L₀ := by
      have h1 : |β_fn z - (n m - k) * (b' m z - b₀)| < 1 := by
        simpa [Real.dist_eq] using (hm_nk z hz).trans_le (min_le_left _ _)
      calc |(n m - k) * (b' m z - b₀)|
          = |β_fn z - (β_fn z - (n m - k) * (b' m z - b₀))| := by ring_nf
        _ ≤ |β_fn z| + |β_fn z - (n m - k) * (b' m z - b₀)| := abs_sub _ _
        _ ≤ M_β + 1 := add_le_add (hM_β z hz) h1.le
    have ht1 : |(n m - k) * Real.log (1 + u) - (n m - k) * u| ≤ ε / 4 := by
      rw [← mul_sub, abs_mul]
      have hlog_le := abs_log_one_add_sub_self_le (hu_bd.trans (min_le_left _ _))
      have hinc2 : |u| ≤ (|C_b| + 1) * |b' m z - b₀| / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ := by
        dsimp [u]; rw [abs_div, abs_of_pos hCm_pos0]
        refine div_le_div_of_nonneg_right ?_ hCm_pos0.le
        have h' := hinc.2; rw [show b₀ + (b' m z - b₀) = b' m z by ring] at h'
        have hη1 : η ≤ 1 := min_le_left _ _
        have htri : |C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) -
              C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀| ≤
            |C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) -
              C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ - C_b * (b' m z - b₀)| +
            |C_b * (b' m z - b₀)| := by
          calc |C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) -
                C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀|
              = |(C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) -
                  C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ - C_b * (b' m z - b₀)) +
                  C_b * (b' m z - b₀)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        rw [abs_mul] at htri
        nlinarith [abs_nonneg (b' m z - b₀)]
      have hnu_bd : |n m - k| * |u| ≤ (|C_b| + 1) * L₀ / (C ρ₀ b₀ / 2) := by
        have hmul : |n m - k| * ((|C_b| + 1) * |b' m z - b₀| / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) =
            (|C_b| + 1) * |(n m - k) * (b' m z - b₀)| / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ := by
          rw [abs_mul]; ring
        calc |n m - k| * |u| ≤ |n m - k| * ((|C_b| + 1) * |b' m z - b₀| /
              C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) := mul_le_mul_of_nonneg_left hinc2 (abs_nonneg _)
          _ = (|C_b| + 1) * |(n m - k) * (b' m z - b₀)| / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ := hmul
          _ ≤ (|C_b| + 1) * L₀ / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ := by gcongr
          _ ≤ (|C_b| + 1) * L₀ / (C ρ₀ b₀ / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hCm_pos.le
      calc |n m - k| * |Real.log (1 + u) - u|
          ≤ |n m - k| * (u ^ 2) := mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)
        _ = (|n m - k| * |u|) * |u| := by rw [← sq_abs u, sq]; ring
        _ ≤ ((|C_b| + 1) * L₀ / (C ρ₀ b₀ / 2)) * c_u :=
            mul_le_mul hnu_bd (hu_bd.trans (min_le_right _ _)) (abs_nonneg _) (by positivity)
        _ = ε / 8 := by dsimp [c_u]; field_simp [hC_pos.ne', hL0.ne']
        _ ≤ ε / 4 := by linarith
    have ht2 : |(n m - k) * u - (n m - k) * (b' m z - b₀) *
          (C_b / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀)| ≤ ε / 4 := by
      have hinc' : |C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) -
          C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ - C_b * (b' m z - b₀)| ≤ η * |b' m z - b₀| := by
        have h' := hinc.2; rwa [show b₀ + (b' m z - b₀) = b' m z by ring] at h'
      have heq3 : (n m - k) * u - (n m - k) * (b' m z - b₀) *
            (C_b / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) =
          (C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀)⁻¹ *
            ((n m - k) * (C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) -
              C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ - C_b * (b' m z - b₀))) := by
        dsimp [u]; field_simp [hCm_pos0.ne']
      rw [heq3, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hCm_pos0)]
      calc (C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀)⁻¹ *
            (|n m - k| * |C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) -
              C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ - C_b * (b' m z - b₀)|)
          ≤ (C ρ₀ b₀ / 2)⁻¹ * (|n m - k| * (η * |b' m z - b₀|)) := by gcongr
        _ = (C ρ₀ b₀ / 2)⁻¹ * η * |(n m - k) * (b' m z - b₀)| := by rw [abs_mul]; ring
        _ ≤ (C ρ₀ b₀ / 2)⁻¹ * ((ε * C ρ₀ b₀) / (8 * L₀)) * L₀ := by
            gcongr; exact min_le_right _ _
        _ = ε / 4 := by field_simp [hC_pos.ne', hL0.ne']; norm_num
    have ht3 : |(n m - k) * (b' m z - b₀) * (C_b / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) -
          β_fn z * (C_b / C ρ₀ b₀)| < ε / 2 := by
      have heq : (n m - k) * (b' m z - b₀) * (C_b / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) -
            β_fn z * (C_b / C ρ₀ b₀) =
          ((n m - k) * (b' m z - b₀)) *
            (C_b / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ - C_b / C ρ₀ b₀) +
          ((n m - k) * (b' m z - b₀) - β_fn z) * (C_b / C ρ₀ b₀) := by ring
      rw [heq]
      have ha1 : |((n m - k) * (b' m z - b₀)) *
          (C_b / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ - C_b / C ρ₀ b₀)| < ε / 4 := by
        rw [abs_mul]
        have hinv' : |C_b / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ - C_b / C ρ₀ b₀| < ε / (4 * L₀) := by
          simpa [Real.dist_eq] using hm_inv
        calc |(n m - k) * (b' m z - b₀)| *
              |C_b / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ - C_b / C ρ₀ b₀|
            ≤ L₀ * |C_b / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ - C_b / C ρ₀ b₀| := by gcongr
          _ < L₀ * (ε / (4 * L₀)) := mul_lt_mul_of_pos_left hinv' hL0
          _ = ε / 4 := by field_simp [hL0.ne']
      have ha2 : |((n m - k) * (b' m z - b₀) - β_fn z) * (C_b / C ρ₀ b₀)| < ε / 4 := by
        rw [abs_mul]
        have hnk' : |(n m - k) * (b' m z - b₀) - β_fn z| < ε / (4 * (|C_b / C ρ₀ b₀| + 1)) := by
          simpa [Real.dist_eq, abs_sub_comm] using (hm_nk z hz).trans_le (min_le_right _ _)
        calc |(n m - k) * (b' m z - b₀) - β_fn z| * |C_b / C ρ₀ b₀|
            ≤ |(n m - k) * (b' m z - b₀) - β_fn z| * (|C_b / C ρ₀ b₀| + 1) := by
              gcongr; linarith
          _ < (ε / (4 * (|C_b / C ρ₀ b₀| + 1))) * (|C_b / C ρ₀ b₀| + 1) :=
              mul_lt_mul_of_pos_right hnk' (by positivity)
          _ = ε / 4 := by field_simp
      exact (abs_add_le _ _).trans_lt (by linarith)
    rw [Real.dist_eq, hlog_eq]
    have hsplit : (n m - k) * Real.log (1 + u) - β_fn z / C ρ₀ b₀ * C_b =
        ((n m - k) * Real.log (1 + u) - (n m - k) * u) +
        ((n m - k) * u - (n m - k) * (b' m z - b₀) * (C_b / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀)) +
        ((n m - k) * (b' m z - b₀) * (C_b / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) -
          β_fn z * (C_b / C ρ₀ b₀)) := by ring
    rw [abs_sub_comm, hsplit]
    have hbd12 : |((n m - k) * Real.log (1 + u) - (n m - k) * u) +
        ((n m - k) * u - (n m - k) * (b' m z - b₀) *
          (C_b / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀))| ≤ ε / 4 + ε / 4 :=
      (abs_add_le _ _).trans (add_le_add ht1 ht2)
    have hbd123 := (abs_add_le _ _).trans_lt (add_lt_add_of_le_of_lt hbd12 ht3)
    linarith
  have hbound_lim : ∃ B_lim : ℝ, ∀ z ∈ Z, |β_fn z / C ρ₀ b₀ * C_b| ≤ B_lim :=
    ⟨M_β * |C_b / C ρ₀ b₀|, fun z hz ↦ by
      rw [show β_fn z / C ρ₀ b₀ * C_b = β_fn z * (C_b / C ρ₀ b₀) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM_β z hz) (abs_nonneg _)⟩
  obtain ⟨B_lim, hB_lim⟩ := hbound_lim
  have hexp_unif : TendstoUniformlyOn
      (fun m z ↦ Real.exp ((n m - k) * Real.log (C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) /
        C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀)))
      (fun z ↦ Real.exp (β_fn z / C ρ₀ b₀ * C_b)) atTop Z := by
    let R_u : ℝ := |B_lim| + 1
    have hunif_exp := (isCompact_Icc (a := -R_u) (b := R_u)).uniformContinuousOn_of_continuous
      Real.continuous_exp.continuousOn
    rw [Metric.tendstoUniformlyOn_iff] at hlog_unif ⊢
    intro ε hε
    obtain ⟨δ_e, hδ_e, hδ_eb⟩ := Metric.uniformContinuousOn_iff.mp hunif_exp ε hε
    filter_upwards [hlog_unif (min 1 δ_e) (lt_min zero_lt_one hδ_e)] with m hm z hz
    have h1 := hm z hz
    rw [Real.dist_eq] at h1 ⊢
    have hm1 : ((n m - k) * Real.log (C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) /
          C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀)) ∈ Icc (-R_u) R_u := by
      have h_le : |β_fn z / C ρ₀ b₀ * C_b| ≤ |B_lim| := (hB_lim z hz).trans (le_abs_self _)
      have hlt := abs_lt.mp (h1.trans_le (min_le_left _ _))
      exact ⟨by linarith [(abs_le.mp h_le).1], by linarith [(abs_le.mp h_le).2]⟩
    have hm2 : β_fn z / C ρ₀ b₀ * C_b ∈ Icc (-R_u) R_u := by
      have h_le : |β_fn z / C ρ₀ b₀ * C_b| ≤ |B_lim| := (hB_lim z hz).trans (le_abs_self _)
      exact ⟨by linarith [(abs_le.mp h_le).1], by linarith [(abs_le.mp h_le).2]⟩
    exact hδ_eb _ hm2 _ hm1 (h1.trans_le (min_le_right _ _))
  rw [Metric.tendstoUniformlyOn_iff] at hexp_unif ⊢
  intro ε hε
  filter_upwards [hexp_unif ε hε, hu_bound (1 / 2) (by norm_num),
    hC_lim.eventually (lt_mem_nhds (half_lt_self hC_pos))] with m hm hm_u hmC z hz
  have hC0_pos : 0 < C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ := by linarith
  have hu_le : |(C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) -
      C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀| ≤ 1 / 2 :=
    hm_u z hz
  have hratio_pos : 0 < C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) /
      C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ := by
    have h1 : -(1 / 2 : ℝ) ≤ (C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) -
        C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ :=
      (abs_le.mp hu_le).1
    have h2 : (C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) -
        C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ =
        C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) / C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀ - 1 := by
      field_simp [hC0_pos.ne']
    linarith
  have heq : (C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) /
        C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) ^ (n m - k) =
      Real.exp ((n m - k) * Real.log (C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m z) /
        C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀)) := by
    rw [Real.rpow_def_of_pos hratio_pos, mul_comm]
  simpa [n, ← heq] using hm z hz

/-- Pointwise shifted-temperature ratio limit `(6.23)` (repaired scaling `n (b'_m - b₀) → β`). -/
theorem tendsto_C_Nkl_ratio_pow_of_n_sub {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (k : ℝ) (l : ℕ) {K D ρ₀ b₀ C_b β : ℝ}
    (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (hb₀ : 0 < b₀) {R : Set Space3}
    (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (hC_pos : 0 < C ρ₀ b₀) (hCb : HasDerivAt (C ρ₀) C_b b₀) {b' : ℕ → ℝ}
    (hb'_lim : Tendsto (fun m ↦ (3 * (φ m : ℝ) / 2) * (b' m - b₀)) atTop (𝓝 β)) :
    Tendsto (fun m ↦ (C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m) /
        C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) ^ (3 * (φ m : ℝ) / 2 - k))
      atTop (𝓝 (Real.exp (β / C ρ₀ b₀ * C_b))) := by
  have hunif := tendstoUniformlyOn_C_Nkl_ratio_pow_of_n_sub (α := Unit) (Z := Set.univ)
    hΦ k l hK hD hρ₀ hb₀ hR_pos hφ hlim hC_pos hCb (b' := fun m _ ↦ b' m) (β_fn := fun _ ↦ β)
    (M_β := |β|) (fun _ _ ↦ le_rfl) (by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hb'_lim ε hε] with m hm _ _
      rwa [dist_comm])
  exact hunif.tendsto_at (Set.mem_univ ())

/-- Shifted-temperature ratio limit `(6.23)` under the paper's stated scaling `N (b'_m - b₀) → β`,
which adds a `3 / 2` factor in the exponent because `n = 3 N / 2`. -/
theorem tendsto_C_Nkl_ratio_pow_of_N_sub {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (k : ℝ) (l : ℕ) {K D ρ₀ b₀ C_b β : ℝ}
    (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (hb₀ : 0 < b₀) {R : Set Space3}
    (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (hC_pos : 0 < C ρ₀ b₀) (hCb : HasDerivAt (C ρ₀) C_b b₀) {b' : ℕ → ℝ}
    (hb'_lim : Tendsto (fun m ↦ (φ m : ℝ) * (b' m - b₀)) atTop (𝓝 β)) :
    Tendsto (fun m ↦ (C_Nkl_rho (φ m) k l K D Φ R ρ₀ (b' m) /
        C_Nkl_rho (φ m) k l K D Φ R ρ₀ b₀) ^ (3 * (φ m : ℝ) / 2 - k))
      atTop (𝓝 (Real.exp (((3 / 2 : ℝ) * β) / C ρ₀ b₀ * C_b))) := by
  refine tendsto_C_Nkl_ratio_pow_of_n_sub hΦ k l hK hD hρ₀ hb₀ hR_pos hφ hlim hC_pos hCb ?_
  have hmul : (fun m ↦ (3 * (φ m : ℝ) / 2) * (b' m - b₀)) =
      fun m ↦ (3 / 2 : ℝ) * ((φ m : ℝ) * (b' m - b₀)) := by ext m; ring
  rw [hmul]; exact tendsto_const_nhds.mul hb'_lim

/-- Erratum witness for `(6.23)` (lines 2172–2187): whenever `β ≠ 0`, `C(ρ₀, b₀) > 0`, and
`∂_b C(ρ₀, b₀) ≠ 0`, the limit under `N (b'_N - b₀) → β` differs from the printed expression
`exp (β / C * ∂_b C)` by the `3 / 2` factor in `n = 3 N / 2`. -/
theorem errata_6_23_factor_discrepancy :
    (∀ (β C₀ C_b : ℝ), β ≠ 0 → 0 < C₀ → C_b ≠ 0 →
      Real.exp (((3 / 2 : ℝ) * β) / C₀ * C_b) ≠ Real.exp (β / C₀ * C_b)) ∧
    Real.exp (((3 / 2 : ℝ) * 1) / 1 * (-1 : ℝ)) ≠ Real.exp ((1 : ℝ) / 1 * (-1 : ℝ)) := by
  refine ⟨fun β C₀ C_b hβ hC₀ hCb heq ↦ ?_, by
    intro h; have h1 := Real.exp_injective h; norm_num at h1⟩
  have h1 := Real.exp_injective heq
  have h3 : (1 / 2 : ℝ) * β * C_b / C₀ = 0 := by linear_combination h1
  have h4 : (1 / 2 : ℝ) * β * C_b = 0 := (div_eq_zero_iff.mp h3).resolve_right hC₀.ne'
  rcases mul_eq_zero.mp h4 with h5 | hCb0
  · exact hβ (by linarith)
  · exact hCb hCb0

end Papers.arxiv_2608_10612
