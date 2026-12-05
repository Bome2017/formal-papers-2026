module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sucheol Lee, Donghwan Kim, "Accelerated
   Algorithms for Stochastic Monotone Inclusions with Fixed Queries", arXiv:2609.35631,
   https://arxiv.org/abs/2609.35631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35631.VRAFStream

/-!
# VRAF Optimal Variance-Dependent Convergence Rate and Oracle Complexity

This module proves in Lean with standard axioms the residual extraction bound, one-step potential
contraction, step-1 initialization bound, uniform potential bound, expected squared residual
convergence rate, and stochastic oracle complexity for the VRAF algorithm of Lee and Kim
(`arXiv:2609.35631`, Section 4 and Appendix B.1–B.3). All VRAF algorithm definitions, sample
stream assumptions, adaptedness, $L^2$ stability, and ambient-free residual measurability are
re-exported from `Papers.«arxiv-2609.35631».VRAFStream`.

## Main declarations

- `Papers.«arxiv-2609.35631».integral_residual_sq_vrafZ_le`: residual extraction bound
  $\mathbb{E}[\mathcal{R}(z_k)^2] \le 4 V_k / T_{k-1}^2$ for $k \ge 1$.
- `Papers.«arxiv-2609.35631».vrafPotential_succ_le`: one-step potential contraction for $k \ge 1$.
- `Papers.«arxiv-2609.35631».vrafPotential_one_le`: initialization bound at $k = 1$.
- `Papers.«arxiv-2609.35631».vrafPotential_le`: uniform potential bound for $k \ge 1$.
- `Papers.«arxiv-2609.35631».vraf_inclusion_rate`,
  `Papers.«arxiv-2609.35631».vraf_inclusion_rate_expanded`: expected squared residual rate
  $\mathbb{E}[\mathcal{R}(z_N)^2] \le 35 \frac{\overline{L}^2 D^2 + \sigma^2}{N + 2}$ for
  $N \ge 1$.
- `Papers.«arxiv-2609.35631».vraf_oracle_complexity`: $O((\overline{L}^2 D^2 + \sigma^2) /
  \varepsilon)$ stochastic oracle complexity corollary.

## Source correspondence

- `main.tex` (Section 4, lines 461–582):
  - `\label{thm:inclusion}`: `vraf_inclusion_rate`, `vraf_inclusion_rate_expanded`.
  - Oracle complexity bound (lines 520–524): `vraf_oracle_complexity`.
- `appendices/vraf_full_proof.tex` (Appendix B.1–B.3):
  - `\label{vh:eq:residual-extraction}`: `integral_residual_sq_vrafZ_le`.
  - `\label{vh:prop:one-step}` (`\label{vh:eq:regular-drift}`): `vrafPotential_succ_le`.
  - `\label{vh:eq:init-bound}`: `vrafPotential_one_le`.
  - `\label{vh:eq:potential-target}`: `vrafPotential_le`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_35631

section ConvergenceProof

private lemma step_pointwise_qhat_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {t αk L LΔ barL : ℝ} (ht4 : 4 ≤ t)
    (hbar_sq : barL ^ 2 = L ^ 2 + LΔ ^ 2)
    (hα_env : barL ^ 2 * αk ^ 2 ≤ 1 / t) (uk s g w pk1 d : H)
    (hmono1 : 0 ≤ ⟪w, s⟫_ℝ + (1 - (2 * t - 1) / (2 * t)) * ⟪pk1, s⟫_ℝ -
      ‖s‖ ^ 2 - ⟪g, s⟫_ℝ)
    (hmono2 : 0 ≤ ⟪pk1, d - uk - pk1 + g + (1 - 3 / t) • s⟫_ℝ)
    (hlip : 0 ≤ αk ^ 2 * L ^ 2 * ‖s‖ ^ 2 - ‖g‖ ^ 2) :
    let q := (2 * t - 1) / (2 * t)
    let ρ := 1 - 2 / (5 * t)
    (1 / 2 : ℝ) * ‖(1 - 3 / t) • s + (q - 1) • uk + g‖ ^ 2 - (ρ / 2) * ‖w‖ ^ 2 +
        ((q ^ 2 - ρ) / 2) * ‖uk‖ ^ 2 + (29 / 20 : ℝ) * q ^ 2 * αk ^ 2 * LΔ ^ 2 * ‖s‖ ^ 2 ≤
      (2 / 5 : ℝ) * (2 / (5 * t)) * ‖d‖ ^ 2 - (3 / (10 * t)) * ⟪uk, d⟫_ℝ := by
  intro q ρ
  have ht_pos : 0 < t := by linarith
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hc1 : 0 ≤ 1 - 8 / (5 * t) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hc2 : 0 ≤ 1 / (5 * t) := by positivity
  have hc3 : 0 ≤ (29 / 20 : ℝ) * q ^ 2 := by positivity
  have hα_scaled : (29 / 20 : ℝ) * q ^ 2 * αk ^ 2 * barL ^ 2 ≤ 29 * q ^ 2 / (20 * t) := by
    have h1 := mul_le_mul_of_nonneg_right hα_env hc3
    have hL1 : (29 / 20 : ℝ) * q ^ 2 * αk ^ 2 * barL ^ 2 =
        barL ^ 2 * αk ^ 2 * ((29 / 20 : ℝ) * q ^ 2) := by ring
    have hR1 : (1 / t) * ((29 / 20 : ℝ) * q ^ 2) = 29 * q ^ 2 / (20 * t) := by
      field_simp [ht_pos.ne']
    linarith only [h1, hL1, hR1]
  have hsq_w : -(ρ / 2) * ‖w‖ ^ 2 + (1 - 8 / (5 * t)) * ⟪w, s⟫_ℝ ≤
      ((1 - 8 / (5 * t)) ^ 2 / (2 * ρ)) * ‖s‖ ^ 2 := by
    have hc := neg_mul_norm_sq_add_inner_le (div_pos hρ_pos two_pos) w ((1 - 8 / (5 * t)) • s)
    rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hc
    refine hc.trans_eq ?_
    field_simp [hρ_pos.ne']; ring
  have hsq_p : -(1 / (5 * t)) * ‖pk1‖ ^ 2 +
      (1 / (5 * t)) * ⟪pk1, d - uk + g + (7 * (t - 2) / (2 * t)) • s⟫_ℝ ≤
      (1 / (20 * t)) * ‖d - uk + g + (7 * (t - 2) / (2 * t)) • s‖ ^ 2 := by
    have hc := neg_mul_norm_sq_add_inner_le (by positivity : 0 < 1 / (5 * t)) pk1
      ((1 / (5 * t)) • (d - uk + g + (7 * (t - 2) / (2 * t)) • s))
    rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hc
    refine hc.trans_eq ?_
    field_simp [ht_pos.ne']; ring
  have hinner_p : (1 - 8 / (5 * t)) * ((1 - q) * ⟪pk1, s⟫_ℝ) +
      (1 / (5 * t)) * ⟪pk1, d - uk - pk1 + g + (1 - 3 / t) • s⟫_ℝ =
      -(1 / (5 * t)) * ‖pk1‖ ^ 2 +
        (1 / (5 * t)) * ⟪pk1, d - uk + g + (7 * (t - 2) / (2 * t)) • s⟫_ℝ := by
    have hcoeff : (1 - 8 / (5 * t)) * (1 - q) + (1 - 3 / t) * (1 / (5 * t)) =
        (1 / (5 * t)) * (7 * (t - 2) / (2 * t)) := by
      dsimp only [q]; field_simp [ht_pos.ne']; ring
    have hdec1 : d - uk - pk1 + g + (1 - 3 / t) • s =
        (d - uk + g) - pk1 + (1 - 3 / t) • s := by module
    have hdec2 : d - uk + g + (7 * (t - 2) / (2 * t)) • s =
        (d - uk + g) + (7 * (t - 2) / (2 * t)) • s := by module
    rw [hdec1, hdec2]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    calc (1 - 8 / (5 * t)) * ((1 - q) * ⟪pk1, s⟫_ℝ) +
          1 / (5 * t) * (⟪pk1, d⟫_ℝ - ⟪pk1, uk⟫_ℝ + ⟪pk1, g⟫_ℝ - ‖pk1‖ ^ 2 +
            (1 - 3 / t) * ⟪pk1, s⟫_ℝ)
        = -(1 / (5 * t)) * ‖pk1‖ ^ 2 +
            (1 / (5 * t)) * (⟪pk1, d⟫_ℝ - ⟪pk1, uk⟫_ℝ + ⟪pk1, g⟫_ℝ) +
            ((1 - 8 / (5 * t)) * (1 - q) + (1 - 3 / t) * (1 / (5 * t))) * ⟪pk1, s⟫_ℝ := by ring
      _ = -(1 / (5 * t)) * ‖pk1‖ ^ 2 +
            (1 / (5 * t)) * (⟪pk1, d⟫_ℝ - ⟪pk1, uk⟫_ℝ + ⟪pk1, g⟫_ℝ) +
            (1 / (5 * t)) * (7 * (t - 2) / (2 * t)) * ⟪pk1, s⟫_ℝ := by rw [hcoeff]
      _ = -(1 / (5 * t)) * ‖pk1‖ ^ 2 +
            1 / (5 * t) * (⟪pk1, d⟫_ℝ - ⟪pk1, uk⟫_ℝ + ⟪pk1, g⟫_ℝ +
              7 * (t - 2) / (2 * t) * ⟪pk1, s⟫_ℝ) := by ring
  have hs_coeff : (29 / 20 : ℝ) * q ^ 2 * αk ^ 2 * LΔ ^ 2 +
      ((29 / 20 : ℝ) * q ^ 2) * (αk ^ 2 * L ^ 2) ≤ 29 * q ^ 2 / (20 * t) := by
    calc (29 / 20 : ℝ) * q ^ 2 * αk ^ 2 * LΔ ^ 2 + ((29 / 20 : ℝ) * q ^ 2) * (αk ^ 2 * L ^ 2)
        = (29 / 20 : ℝ) * q ^ 2 * αk ^ 2 * (L ^ 2 + LΔ ^ 2) := by ring
      _ = (29 / 20 : ℝ) * q ^ 2 * αk ^ 2 * barL ^ 2 := by rw [hbar_sq]
      _ ≤ 29 * q ^ 2 / (20 * t) := hα_scaled
  have hs_term : ((29 / 20 : ℝ) * q ^ 2 * αk ^ 2 * LΔ ^ 2 +
      ((29 / 20 : ℝ) * q ^ 2) * (αk ^ 2 * L ^ 2)) * ‖s‖ ^ 2 ≤
      (29 * q ^ 2 / (20 * t)) * ‖s‖ ^ 2 := mul_le_mul_of_nonneg_right hs_coeff (sq_nonneg _)
  have hqhat_bound : (1 / 2 : ℝ) * ‖(1 - 3 / t) • s + (q - 1) • uk + g‖ ^ 2 +
      ((1 - 8 / (5 * t)) ^ 2 / (2 * ρ) - 1 + 8 / (5 * t) + 29 * q ^ 2 / (20 * t)) * ‖s‖ ^ 2 -
      (1 - 8 / (5 * t)) * ⟪g, s⟫_ℝ +
      (1 / (20 * t)) * ‖d - uk + g + (7 * (t - 2) / (2 * t)) • s‖ ^ 2 -
      (29 / 20 : ℝ) * q ^ 2 * ‖g‖ ^ 2 + ((q ^ 2 - ρ) / 2) * ‖uk‖ ^ 2 ≤
      (2 / 5 : ℝ) * (2 / (5 * t)) * ‖d‖ ^ 2 - (3 / (10 * t)) * ⟪uk, d⟫_ℝ := by
    have hqhat := vrafQHat_le ht4 uk s g d
    rwa [vrafQHat_def] at hqhat
  have h1 := mul_nonneg hc1 hmono1
  have h2 := mul_nonneg hc2 hmono2
  have h3 := mul_nonneg hc3 hlip
  linarith only [h1, h2, h3, hsq_w, hinner_p, hsq_p, hs_term, hqhat_bound]

/-- Residual extraction bound: for every $k \ge 1$,
$\mathbb{E}[\mathcal{R}(z_k)^2] \le \frac{4 V_k}{T_{k-1}^2}$. -/
theorem integral_residual_sq_vrafZ_le {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {barL : ℝ} (hbarL : 0 < barL)
    {ξ : ℕ → Ω → Ξ} (hsamp : IsVRAFSampleSeq P Pξ ξ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, residual F A
        (vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) k) ^ 2 ∂P ≤
      4 * vrafPotential P F A Fξ barL z₀ zStar ξ k / vrafScale barL (k - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hA := hprob.2.2.2.2.1
  have hTm_pos : 0 < vrafScale barL m := vrafScale_pos hbarL m
  have hm1_pos : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hres_int := integrable_residual_sq_vrafZ hprob hor hbarL hsamp hm1_pos
  have hzm1_lp := memLp_vrafZ hprob hor (vrafAlpha barL) vrafBeta vrafGamma
    (vrafAlpha_pos hbarL) hsamp (m + 1)
  have hum1_lp := memLp_vrafU hprob hor hbarL hsamp (m + 1)
  have hpm1_lp := memLp_vrafP hprob hor hbarL hsamp (m + 1)
  have hw_lp := ((hzm1_lp.sub (memLp_const z₀)).add hum1_lp).add hpm1_lp
  have hud_lp := hum1_lp.sub (memLp_const (z₀ - zStar))
  have hw_sq_int : Integrable (fun ω ↦
      ‖vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) (m + 1) - z₀ +
          vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) (m + 1) +
          vrafP F A Fξ barL z₀ (fun j ↦ ξ j ω) (m + 1)‖ ^ 2) P :=
    integrable_norm_sq_of_memLp hw_lp
  have hud_sq_int : Integrable (fun ω ↦
      ‖vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) (m + 1) - (z₀ - zStar)‖ ^ 2) P :=
    integrable_norm_sq_of_memLp hud_lp
  have hsum_int : Integrable (fun ω ↦
      ‖vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) (m + 1) - z₀ +
          vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) (m + 1) +
          vrafP F A Fξ barL z₀ (fun j ↦ ξ j ω) (m + 1)‖ ^ 2 +
        ‖vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) (m + 1) - (z₀ - zStar)‖ ^ 2) P :=
    hw_sq_int.add hud_sq_int
  have hrhs_int := hsum_int.const_mul (2 / vrafScale barL m ^ 2)
  have hpw : ∀ ω, residual F A
      (vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) (m + 1)) ^ 2 ≤
      (2 / vrafScale barL m ^ 2) *
        (‖vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) (m + 1) - z₀ +
            vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) (m + 1) +
            vrafP F A Fξ barL z₀ (fun j ↦ ξ j ω) (m + 1)‖ ^ 2 +
          ‖vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) (m + 1) - (z₀ - zStar)‖ ^ 2) := fun ω ↦ by
    set zk1 := vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) (m + 1)
    set hk1 := vrafH A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) (m + 1)
    set uk1 := vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) (m + 1)
    set pk1 := vrafP F A Fξ barL z₀ (fun j ↦ ξ j ω) (m + 1)
    have hmem : hk1 ∈ A zk1 :=
      vrafH_succ_mem hA Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω)
        (vrafAlpha_pos hbarL m)
    have hres_le : residual F A zk1 ^ 2 ≤ ‖F zk1 + hk1‖ ^ 2 :=
      residual_sq_le_norm_add_sq_of_mem (F := F) hmem
    have hpk1_eq : pk1 = vrafScale barL m • (F zk1 + hk1) := vrafP_succ F A Fξ barL z₀ _ m
    have hFh_norm : ‖F zk1 + hk1‖ ^ 2 = (1 / vrafScale barL m ^ 2) * ‖pk1‖ ^ 2 := by
      rw [hpk1_eq, norm_smul, Real.norm_of_nonneg hTm_pos.le, mul_pow]
      field_simp [hTm_pos.ne']
    have hmono : 0 ≤ ⟪pk1, zk1 - zStar⟫_ℝ := by
      rw [hpk1_eq, real_inner_smul_left]
      exact mul_nonneg hTm_pos.le (inner_add_sub_zeroSet_nonneg hprob.2.2.1 hA.isSetMonotone
        hprob.2.2.2.2.2.1 hmem)
    have hp_sq : ‖pk1‖ ^ 2 ≤ ‖(zk1 - zStar) + pk1‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_comm]
      nlinarith [norm_nonneg (zk1 - zStar), hmono]
    have hsplit : (zk1 - zStar) + pk1 =
        (zk1 - z₀ + uk1 + pk1) - (uk1 - (z₀ - zStar)) := by abel
    have hsub_sq : ‖(zk1 - z₀ + uk1 + pk1) - (uk1 - (z₀ - zStar))‖ ^ 2 ≤
        2 * (‖zk1 - z₀ + uk1 + pk1‖ ^ 2 + ‖uk1 - (z₀ - zStar)‖ ^ 2) := by
      have h0 : 0 ≤ ‖(zk1 - z₀ + uk1 + pk1) + (uk1 - (z₀ - zStar))‖ ^ 2 := sq_nonneg _
      rw [norm_add_sq_real] at h0
      rw [norm_sub_sq_real]
      linarith only [h0]
    have hcomb : ‖pk1‖ ^ 2 ≤ 2 * (‖zk1 - z₀ + uk1 + pk1‖ ^ 2 + ‖uk1 - (z₀ - zStar)‖ ^ 2) :=
      hp_sq.trans (hsplit ▸ hsub_sq)
    calc residual F A zk1 ^ 2 ≤ (1 / vrafScale barL m ^ 2) * ‖pk1‖ ^ 2 := hFh_norm ▸ hres_le
      _ ≤ (1 / vrafScale barL m ^ 2) *
          (2 * (‖zk1 - z₀ + uk1 + pk1‖ ^ 2 + ‖uk1 - (z₀ - zStar)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = (2 / vrafScale barL m ^ 2) *
          (‖zk1 - z₀ + uk1 + pk1‖ ^ 2 + ‖uk1 - (z₀ - zStar)‖ ^ 2) := by ring
  refine (integral_mono hres_int hrhs_int hpw).trans_eq ?_
  rw [integral_const_mul, integral_add hw_sq_int hud_sq_int, vrafPotential_def]
  ring

/-- One-step potential contraction for $k \ge 1$:
$V_{k+1} \le \bigl(1 - \frac{2}{5(k+3)}\bigr) V_k + \frac{2}{5(k+3)} \frac{9}{10}
\bigl(D^2 + \frac{\sigma^2}{\overline{L}^2}\bigr)$. -/
theorem vrafPotential_succ_le {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ LΔ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (hlip : IsMeanSquareLipschitzNoise Pξ F Fξ LΔ)
    {ξ : ℕ → Ω → Ξ} (hsamp : IsVRAFSampleSeq P Pξ ξ) {k : ℕ} (hk : 1 ≤ k) :
    let barL := effectiveLip L LΔ
    vrafPotential P F A Fξ barL z₀ zStar ξ (k + 1) ≤
      (1 - 2 / (5 * (k + 3 : ℝ))) * vrafPotential P F A Fξ barL z₀ zStar ξ k +
        (2 / (5 * (k + 3 : ℝ))) * (9 / 10 : ℝ) * (D ^ 2 + σ ^ 2 / barL ^ 2) := by
  intro barL
  have hbarL : 0 < barL := effectiveLip_pos_of_pos_left hprob.1 LΔ
  obtain ⟨hξ_meas, hξ_law, hξ_indep⟩ := isVRAFSampleSeq_iff.mp hsamp
  have hF := hprob.continuous_F
  have hA := hprob.2.2.2.2.1
  let ℱ := prefixFiltration ξ hξ_meas
  let t : ℝ := (k : ℝ) + 3
  have ht4 : 4 ≤ t := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [t]; linarith only [hk1]
  let q : ℝ := (2 * t - 1) / (2 * t)
  let ρ : ℝ := 1 - 2 / (5 * t)
  have hq_pos : 0 < q := by dsimp only [q]; exact div_pos (by linarith only [ht4]) (by positivity)
  let Tk : ℝ := vrafScale barL k
  let Tk1 : ℝ := vrafScale barL (k + 1)
  have hTk_pos : 0 < Tk := vrafScale_pos hbarL k
  have hβk_pos : 0 < vrafBeta k := vrafBeta_pos k
  have hβk_eq : vrafBeta k = 3 / t := vrafBeta_def k
  have hTkm1_eq : vrafScale barL (k - 1) = q * Tk := by
    have hr := vrafScale_pred_div_vrafScale hbarL hk
    exact (div_eq_iff hTk_pos.ne').mp hr
  let d : H := z₀ - zStar
  let z : ℕ → Ω → H := fun n ω ↦ vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
    (fun j ↦ ξ j ω) n
  let h : ℕ → Ω → H := fun n ω ↦ vrafH A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
    (fun j ↦ ξ j ω) n
  let u : ℕ → Ω → H := fun n ω ↦ vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) n
  let p : ℕ → Ω → H := fun n ω ↦ vrafP F A Fξ barL z₀ (fun j ↦ ξ j ω) n
  let s : Ω → H := fun ω ↦ (vrafBeta k)⁻¹ • (z k ω - z (k + 1) ω)
  let g : Ω → H := fun ω ↦ Tk • (F (z (k + 1) ω) - F (z k ω))
  let w : Ω → H := fun ω ↦ z k ω - z₀ + u k ω + p k ω
  let a₁ : Ω → H := fun ω ↦ (1 - vrafBeta k) • s ω + (q - 1) • u k ω + g ω
  let a₂ : Ω → H := fun ω ↦ q • u k ω - d
  let ωk1 : Ω → H := fun ω ↦
    (q * Tk) • (oracleNoise F Fξ (ξ (k + 1) ω) (z (k + 1) ω) -
        oracleNoise F Fξ (ξ (k + 1) ω) (z k ω)) +
      (Tk1 - q * Tk) • oracleNoise F Fξ (ξ (k + 1) ω) (z (k + 1) ω)
  -- Adaptedness and L^2 at filtration level m = ℱ (k + 1)
  have hm_le := ℱ.le (k + 1)
  have hzk_sm : StronglyMeasurable[ℱ (k + 1)] (z k) :=
    stronglyMeasurable_vrafZ hA hor.2.1 (vrafAlpha barL) vrafBeta vrafGamma
      (vrafAlpha_pos hbarL) z₀ hξ_meas k
  have hzk1_sm : StronglyMeasurable[ℱ (k + 1)] (z (k + 1)) :=
    stronglyMeasurable_vrafZ_succ hA hor.2.1 (vrafAlpha barL) vrafBeta vrafGamma
      (vrafAlpha_pos hbarL) z₀ hξ_meas k
  have huk_sm : StronglyMeasurable[ℱ (k + 1)] (u k) :=
    stronglyMeasurable_vrafU hF hA hor.2.1 hbarL z₀ hξ_meas k
  have hpk_sm : StronglyMeasurable[ℱ (k + 1)] (p k) := by
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le' hk
    have hpm := (stronglyMeasurable_vrafP_succ hF hA hor.2.1 hbarL z₀ hξ_meas m).mono
      (ℱ.mono (by omega : m + 1 ≤ k + 1))
    simpa only [← hm_eq] using hpm
  have hs_sm : StronglyMeasurable[ℱ (k + 1)] s := (hzk_sm.sub hzk1_sm).const_smul _
  have hg_sm : StronglyMeasurable[ℱ (k + 1)] g :=
    ((hF.comp_stronglyMeasurable hzk1_sm).sub (hF.comp_stronglyMeasurable hzk_sm)).const_smul Tk
  have ha₁_sm : StronglyMeasurable[ℱ (k + 1)] a₁ :=
    ((hs_sm.const_smul _).add (huk_sm.const_smul _)).add hg_sm
  have ha₂_sm : StronglyMeasurable[ℱ (k + 1)] a₂ :=
    (huk_sm.const_smul q).sub stronglyMeasurable_const
  have hzk_lp : MemLp (z k) 2 P :=
    memLp_vrafZ hprob hor (vrafAlpha barL) vrafBeta vrafGamma (vrafAlpha_pos hbarL) hsamp k
  have hzk1_lp : MemLp (z (k + 1)) 2 P :=
    memLp_vrafZ hprob hor (vrafAlpha barL) vrafBeta vrafGamma (vrafAlpha_pos hbarL) hsamp (k + 1)
  have huk_lp : MemLp (u k) 2 P := memLp_vrafU hprob hor hbarL hsamp k
  have hpk_lp : MemLp (p k) 2 P := memLp_vrafP hprob hor hbarL hsamp k
  have hs_lp : MemLp s 2 P := (hzk_lp.sub hzk1_lp).const_smul (vrafBeta k)⁻¹
  have hFzk_lp : MemLp (fun ω ↦ F (z k ω)) 2 P :=
    memLp_comp_lipschitz hF hprob.norm_sub_le (hzk_sm.mono hm_le) hzk_lp
  have hFzk1_lp : MemLp (fun ω ↦ F (z (k + 1) ω)) 2 P :=
    memLp_comp_lipschitz hF hprob.norm_sub_le (hzk1_sm.mono hm_le) hzk1_lp
  have hg_lp : MemLp g 2 P := (hFzk1_lp.sub hFzk_lp).const_smul Tk
  have hw_lp : MemLp w 2 P := ((hzk_lp.sub (memLp_const z₀)).add huk_lp).add hpk_lp
  have ha₁_lp : MemLp a₁ 2 P := ((hs_lp.const_smul _).add (huk_lp.const_smul _)).add hg_lp
  have ha₂_lp : MemLp a₂ 2 P := (huk_lp.const_smul q).sub (memLp_const d)
  have hind := hξ_indep.indep_prefixFiltration hξ_meas (k + 1)
  have hδ0_lp := memLp_oracleNoise_comp hm_le hF hor (hξ_meas (k + 1)) (hξ_law (k + 1)) hind
    hzk_sm
  have hδ1_lp := memLp_oracleNoise_comp hm_le hF hor (hξ_meas (k + 1)) (hξ_law (k + 1)) hind
    hzk1_sm
  have hω_lp : MemLp ωk1 2 P :=
    ((hδ1_lp.sub hδ0_lp).const_smul (q * Tk)).add (hδ1_lp.const_smul (Tk1 - q * Tk))
  have hω_ce := condExp_noiseStep_ae_eq_zero hm_le hF hor (hξ_meas (k + 1)) (hξ_law (k + 1)) hind
    hzk_sm hzk1_sm (q * Tk) (Tk1 - q * Tk)
  -- Pathwise algebraic identities
  have hz_diff : ∀ ω, z k ω - z (k + 1) ω = vrafBeta k • s ω := fun ω ↦ by
    dsimp only [s]; rw [smul_inv_smul₀ hβk_pos.ne']
  have hs_id : ∀ ω, s ω = z k ω - z₀ + u k ω + p (k + 1) ω - g ω := fun ω ↦ by
    have hres := vrafZ_add_smul_vrafH_eq A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
      (fun j ↦ ξ j ω) (vrafAlpha_ne_zero hbarL k)
    have hαk_eq : vrafAlpha barL k = Tk * vrafBeta k := by
      dsimp only [Tk]; rw [vrafScale_def, div_mul_cancel₀ _ hβk_pos.ne']
    have hsub : vrafBeta k • (z k ω - z₀) +
        (Tk * vrafBeta k) • (vrafV A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
          (fun j ↦ ξ j ω) k + h (k + 1) ω) = vrafBeta k • s ω := by
      rw [← hαk_eq, ← hz_diff ω]
      have hsub' : z k ω - z (k + 1) ω =
          ((1 - vrafBeta k) • z k ω + vrafBeta k • z₀ -
            vrafAlpha barL k • vrafV A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
              (fun j ↦ ξ j ω) k) - z (k + 1) ω +
            vrafBeta k • (z k ω - z₀) +
            vrafAlpha barL k • vrafV A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
              (fun j ↦ ξ j ω) k := by module
      rw [← hres] at hsub'
      calc vrafBeta k • (z k ω - z₀) + vrafAlpha barL k •
            (vrafV A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) k +
              h (k + 1) ω)
          = z (k + 1) ω + vrafAlpha barL k • h (k + 1) ω - z (k + 1) ω +
              vrafBeta k • (z k ω - z₀) +
              vrafAlpha barL k • vrafV A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
                (fun j ↦ ξ j ω) k := by module
        _ = z k ω - z (k + 1) ω := by rw [hsub']
    have hsum_eq : z k ω - z₀ + u k ω + p (k + 1) ω - g ω =
        (z k ω - z₀) + Tk • (vrafV A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
          (fun j ↦ ξ j ω) k + h (k + 1) ω) := by
      dsimp only [u, p, g]; rw [vrafU_apply, vrafP_succ]; module
    rw [hsum_eq]
    refine smul_right_injective H hβk_pos.ne' ?_
    change vrafBeta k • s ω = vrafBeta k • ((z k ω - z₀) + Tk • (vrafV A Fξ (vrafAlpha barL)
      vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) k + h (k + 1) ω))
    rw [smul_add, show vrafBeta k • Tk • (vrafV A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
      (fun j ↦ ξ j ω) k + h (k + 1) ω) = (Tk * vrafBeta k) • (vrafV A Fξ (vrafAlpha barL)
      vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) k + h (k + 1) ω) by rw [smul_smul, mul_comm]]
    exact hsub.symm
  have hw1_id : ∀ ω, z (k + 1) ω - z₀ + u (k + 1) ω + p (k + 1) ω = a₁ ω + ωk1 ω := fun ω ↦ by
    have hu1 : u (k + 1) ω = q • u k ω + ωk1 ω := by
      dsimp only [u, ωk1, z, q, Tk, Tk1]
      exact vrafU_succ_eq F A Fξ barL z₀ ξ k ω
    have hzk1_sub : z (k + 1) ω = z k ω - vrafBeta k • s ω := by rw [← hz_diff ω]; abel
    have hzk_sub : z k ω - z₀ + p (k + 1) ω = s ω - u k ω + g ω := by
      have hs' := hs_id ω; rw [hs']; module
    dsimp only [a₁]
    calc z (k + 1) ω - z₀ + u (k + 1) ω + p (k + 1) ω
        = (z k ω - z₀ + p (k + 1) ω) - vrafBeta k • s ω + (q • u k ω + ωk1 ω) := by
          rw [hzk1_sub, hu1]; module
      _ = (s ω - u k ω + g ω) - vrafBeta k • s ω + (q • u k ω + ωk1 ω) := by rw [hzk_sub]
      _ = ((1 - vrafBeta k) • s ω + (q - 1) • u k ω + g ω) + ωk1 ω := by module
  have hu1_id : ∀ ω, u (k + 1) ω - d = a₂ ω + ωk1 ω := fun ω ↦ by
    have hu1 : u (k + 1) ω = q • u k ω + ωk1 ω := by
      dsimp only [u, ωk1, z, q, Tk, Tk1]
      exact vrafU_succ_eq F A Fξ barL z₀ ξ k ω
    dsimp only [a₂]; rw [hu1]; module
  -- Potential difference identity
  have horth1 := integral_norm_add_sq_of_condExp_eq_zero hm_le ha₁_sm ha₁_lp hω_lp hω_ce
  have horth2 := integral_norm_add_sq_of_condExp_eq_zero hm_le ha₂_sm ha₂_lp hω_lp hω_ce
  have hud_cross : ∫ ω, ⟪u k ω, d⟫_ℝ ∂P = 0 :=
    integral_inner_vrafU_eq_zero hprob hor hbarL hsamp k d
  have hu2_exp : ∫ ω, ‖a₂ ω‖ ^ 2 ∂P = q ^ 2 * ∫ ω, ‖u k ω‖ ^ 2 ∂P + ‖d‖ ^ 2 := by
    have hexp : (fun ω ↦ ‖a₂ ω‖ ^ 2) =
        fun ω ↦ (q ^ 2 * ‖u k ω‖ ^ 2 - 2 * q * ⟪u k ω, d⟫_ℝ) + ‖d‖ ^ 2 := funext fun ω ↦ by
      dsimp only [a₂]
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have h1 : Integrable (fun ω ↦ q ^ 2 * ‖u k ω‖ ^ 2) P :=
      (integrable_norm_sq_of_memLp huk_lp).const_mul (q ^ 2)
    have h2 : Integrable (fun ω ↦ 2 * q * ⟪u k ω, d⟫_ℝ) P :=
      (integrable_inner_of_memLp huk_lp (memLp_const d)).const_mul (2 * q)
    have h12 : Integrable (fun ω ↦ q ^ 2 * ‖u k ω‖ ^ 2 - 2 * q * ⟪u k ω, d⟫_ℝ) P := h1.sub h2
    rw [hexp, integral_add h12 (integrable_const _), integral_sub h1 h2,
      integral_const_mul, integral_const_mul, hud_cross, mul_zero, sub_zero, integral_const,
      probReal_univ, one_smul]
  have hud0_exp : ∫ ω, ‖u k ω - d‖ ^ 2 ∂P = ∫ ω, ‖u k ω‖ ^ 2 ∂P + ‖d‖ ^ 2 := by
    have hexp : (fun ω ↦ ‖u k ω - d‖ ^ 2) =
        fun ω ↦ (‖u k ω‖ ^ 2 - 2 * ⟪u k ω, d⟫_ℝ) + ‖d‖ ^ 2 := funext fun ω ↦ by
      rw [norm_sub_sq_real]
    have h1 : Integrable (fun ω ↦ ‖u k ω‖ ^ 2) P := integrable_norm_sq_of_memLp huk_lp
    have h2 : Integrable (fun ω ↦ 2 * ⟪u k ω, d⟫_ℝ) P :=
      (integrable_inner_of_memLp huk_lp (memLp_const d)).const_mul 2
    have h12 : Integrable (fun ω ↦ ‖u k ω‖ ^ 2 - 2 * ⟪u k ω, d⟫_ℝ) P := h1.sub h2
    rw [hexp, integral_add h12 (integrable_const _), integral_sub h1 h2,
      integral_const_mul, hud_cross, mul_zero, sub_zero, integral_const, probReal_univ, one_smul]
  have hpot_diff : vrafPotential P F A Fξ barL z₀ zStar ξ (k + 1) -
      ρ * vrafPotential P F A Fξ barL z₀ zStar ξ k =
      ((1 / 2 : ℝ) * ∫ ω, ‖a₁ ω‖ ^ 2 ∂P - (ρ / 2) * ∫ ω, ‖w ω‖ ^ 2 ∂P +
        ((q ^ 2 - ρ) / 2) * ∫ ω, ‖u k ω‖ ^ 2 ∂P) +
      ((1 - ρ) / 2) * ‖d‖ ^ 2 + ∫ ω, ‖ωk1 ω‖ ^ 2 ∂P := by
    rw [vrafPotential_def, vrafPotential_def]
    change (1 / 2 : ℝ) * ∫ ω, ‖z (k + 1) ω - z₀ + u (k + 1) ω + p (k + 1) ω‖ ^ 2 ∂P +
        (1 / 2 : ℝ) * ∫ ω, ‖u (k + 1) ω - d‖ ^ 2 ∂P -
        ρ * ((1 / 2 : ℝ) * ∫ ω, ‖w ω‖ ^ 2 ∂P + (1 / 2 : ℝ) * ∫ ω, ‖u k ω - d‖ ^ 2 ∂P) = _
    have hInt1 : ∫ ω, ‖z (k + 1) ω - z₀ + u (k + 1) ω + p (k + 1) ω‖ ^ 2 ∂P =
        ∫ ω, ‖a₁ ω‖ ^ 2 ∂P + ∫ ω, ‖ωk1 ω‖ ^ 2 ∂P := by
      simp_rw [hw1_id]; exact horth1
    have hInt2 : ∫ ω, ‖u (k + 1) ω - d‖ ^ 2 ∂P =
        q ^ 2 * ∫ ω, ‖u k ω‖ ^ 2 ∂P + ‖d‖ ^ 2 + ∫ ω, ‖ωk1 ω‖ ^ 2 ∂P := by
      simp_rw [hu1_id, horth2, hu2_exp]
    rw [hInt1, hInt2, hud0_exp]
    ring
  -- Noise bound
  have hnoise_le : ∫ ω, ‖ωk1 ω‖ ^ 2 ∂P ≤
      (29 / 20 : ℝ) * q ^ 2 * vrafAlpha barL k ^ 2 * LΔ ^ 2 * ∫ ω, ‖s ω‖ ^ 2 ∂P +
        (29 / 9 : ℝ) * (Tk1 - q * Tk) ^ 2 * σ ^ 2 := by
    have hzz_lp : MemLp (fun ω ↦ z (k + 1) ω - z k ω) 2 P := hzk1_lp.sub hzk_lp
    have hns := integral_noiseStep_norm_sq_le hm_le hF hor hlip (hξ_meas (k + 1)) (hξ_law (k + 1))
      hind hzk_sm hzk1_sm hzz_lp (by norm_num) (by norm_num)
      norm_add_sq_le_twentyNine_twenty (q * Tk) (Tk1 - q * Tk)
    have hs_eq : ∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂P =
        vrafBeta k ^ 2 * ∫ ω, ‖s ω‖ ^ 2 ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have hsub : z (k + 1) ω - z k ω = -(vrafBeta k • s ω) := by rw [← hz_diff ω]; abel
      dsimp only
      rw [hsub, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hα_sq : Tk ^ 2 * vrafBeta k ^ 2 = vrafAlpha barL k ^ 2 := by
      dsimp only [Tk]; rw [vrafScale_def, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hβk_pos.ne')]
    refine hns.trans_eq ?_
    rw [hs_eq]
    calc (29 / 20 : ℝ) * (q * Tk) ^ 2 * LΔ ^ 2 * (vrafBeta k ^ 2 * ∫ ω, ‖s ω‖ ^ 2 ∂P) +
          (29 / 9 : ℝ) * (Tk1 - q * Tk) ^ 2 * σ ^ 2
        = (29 / 20 : ℝ) * q ^ 2 * (Tk ^ 2 * vrafBeta k ^ 2) * LΔ ^ 2 * ∫ ω, ‖s ω‖ ^ 2 ∂P +
            (29 / 9 : ℝ) * (Tk1 - q * Tk) ^ 2 * σ ^ 2 := by ring
      _ = _ := by rw [hα_sq]
  -- Pointwise QHat reduction and integration
  have hqhat_pw : ∀ ω, (1 / 2 : ℝ) * ‖a₁ ω‖ ^ 2 - (ρ / 2) * ‖w ω‖ ^ 2 +
      ((q ^ 2 - ρ) / 2) * ‖u k ω‖ ^ 2 +
      (29 / 20 : ℝ) * q ^ 2 * vrafAlpha barL k ^ 2 * LΔ ^ 2 * ‖s ω‖ ^ 2 ≤
      (2 / 5 : ℝ) * (2 / (5 * t)) * ‖d‖ ^ 2 - (3 / (10 * t)) * ⟪u k ω, d⟫_ℝ := fun ω ↦ by
    have hhk_mem : h k ω ∈ A (z k ω) :=
      vrafH_mem_of_pos hA Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) hk
        (vrafAlpha_pos hbarL (k - 1))
    have hhk1_mem : h (k + 1) ω ∈ A (z (k + 1) ω) :=
      vrafH_succ_mem hA Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω)
        (vrafAlpha_pos hbarL k)
    have hmono1_raw : 0 ≤ ⟪(F (z k ω) + h k ω) - (F (z (k + 1) ω) + h (k + 1) ω),
        z k ω - z (k + 1) ω⟫_ℝ := by
      have hF_m := hprob.2.2.1 (z k ω) (z (k + 1) ω)
      have hA_m := hA.isSetMonotone hhk_mem hhk1_mem
      rw [real_inner_comm] at hA_m
      have heq : (F (z k ω) + h k ω) - (F (z (k + 1) ω) + h (k + 1) ω) =
          (F (z k ω) - F (z (k + 1) ω)) + (h k ω - h (k + 1) ω) := by abel
      rw [heq, inner_add_left]
      exact add_nonneg hF_m hA_m
    have hmono1 : 0 ≤ ⟪w ω, s ω⟫_ℝ + (1 - q) * ⟪p (k + 1) ω, s ω⟫_ℝ -
        ‖s ω‖ ^ 2 - ⟪g ω, s ω⟫_ℝ := by
      have hpos : 0 < vrafBeta k / (q * Tk) := by positivity
      have hFh_diff : (F (z k ω) + h k ω) - (F (z (k + 1) ω) + h (k + 1) ω) =
          (q * Tk)⁻¹ • (p k ω - q • p (k + 1) ω) := by
        obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le' hk
        have hpk_eq : p k ω = vrafScale barL (k - 1) • (F (z k ω) + h k ω) := by
          have hk_sub : k - 1 = m := by omega
          conv_lhs => rw [hm_eq]
          dsimp only [p]; rw [vrafP_succ, hk_sub, ← hm_eq]
        have hpk1_eq : p (k + 1) ω = Tk • (F (z (k + 1) ω) + h (k + 1) ω) :=
          vrafP_succ F A Fξ barL z₀ _ k
        have h1 : F (z k ω) + h k ω = (q * Tk)⁻¹ • p k ω := by
          rw [hpk_eq, hTkm1_eq, smul_smul, inv_mul_cancel₀ (mul_pos hq_pos hTk_pos).ne', one_smul]
        have h2 : F (z (k + 1) ω) + h (k + 1) ω = (q * Tk)⁻¹ • (q • p (k + 1) ω) := by
          rw [hpk1_eq, smul_smul, smul_smul]
          conv_lhs => rw [← one_smul ℝ (F (z (k + 1) ω) + h (k + 1) ω)]
          congr 1; field_simp [hq_pos.ne', hTk_pos.ne']
        rw [h1, h2, smul_sub]
      rw [hFh_diff, hz_diff ω, real_inner_smul_left, real_inner_smul_right] at hmono1_raw
      have hscaled : 0 ≤ (vrafBeta k / (q * Tk)) * ⟪p k ω - q • p (k + 1) ω, s ω⟫_ℝ := by
        simpa only [div_eq_inv_mul, mul_assoc, mul_comm (vrafBeta k)] using hmono1_raw
      have hinner := nonneg_of_mul_nonneg_right hscaled hpos
      have hpk_sub : p k ω - q • p (k + 1) ω = w ω - s ω - g ω + (1 - q) • p (k + 1) ω := by
        have hs' := hs_id ω; rw [hs']; dsimp only [w]; module
      rw [hpk_sub] at hinner
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at hinner
      linarith only [hinner]
    have hmono2 : 0 ≤ ⟪p (k + 1) ω, d - u k ω - p (k + 1) ω + g ω +
        (1 - 3 / t) • s ω⟫_ℝ := by
      have h0 : 0 ≤ ⟪F (z (k + 1) ω) + h (k + 1) ω, z (k + 1) ω - zStar⟫_ℝ :=
        inner_add_sub_zeroSet_nonneg hprob.2.2.1 hA.isSetMonotone hprob.2.2.2.2.2.1 hhk1_mem
      have hz_eq : z (k + 1) ω - zStar = d - u k ω - p (k + 1) ω + g ω + (1 - 3 / t) • s ω := by
        have hzk1_sub : z (k + 1) ω = z k ω - vrafBeta k • s ω := by rw [← hz_diff ω]; abel
        have hs' := hs_id ω
        calc z (k + 1) ω - zStar = (z₀ - zStar) + (z k ω - z₀) - vrafBeta k • s ω := by
              rw [hzk1_sub]; abel
          _ = d + (s ω - u k ω + g ω - p (k + 1) ω) - (3 / t) • s ω := by
              rw [hs', hβk_eq]; dsimp only [d]; module
          _ = _ := by module
      have hT := mul_nonneg hTk_pos.le h0
      rw [← real_inner_smul_left, ← vrafP_succ F A Fξ barL z₀ _ k, hz_eq] at hT
      exact hT
    have hlip_pw : 0 ≤ vrafAlpha barL k ^ 2 * L ^ 2 * ‖s ω‖ ^ 2 - ‖g ω‖ ^ 2 := by
      have h1 := hprob.norm_sub_le (z (k + 1) ω) (z k ω)
      have hz_norm : ‖z (k + 1) ω - z k ω‖ = vrafBeta k * ‖s ω‖ := by
        have hsub : z (k + 1) ω - z k ω = -(vrafBeta k • s ω) := by rw [← hz_diff ω]; abel
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hβk_pos.le]
      have hg_norm : ‖g ω‖ ≤ vrafAlpha barL k * L * ‖s ω‖ := by
        dsimp only [g]
        rw [norm_smul, Real.norm_of_nonneg hTk_pos.le]
        have hαk_eq : Tk * vrafBeta k = vrafAlpha barL k := by
          dsimp only [Tk]; rw [vrafScale_def, div_mul_cancel₀ _ hβk_pos.ne']
        calc Tk * ‖F (z (k + 1) ω) - F (z k ω)‖ ≤ Tk * (L * ‖z (k + 1) ω - z k ω‖) :=
              mul_le_mul_of_nonneg_left h1 hTk_pos.le
          _ = (Tk * vrafBeta k) * L * ‖s ω‖ := by rw [hz_norm]; ring
          _ = vrafAlpha barL k * L * ‖s ω‖ := by rw [hαk_eq]
      nlinarith [norm_nonneg (g ω), norm_nonneg (s ω), vrafAlpha_pos hbarL k, hprob.1]
    have hbar_sq : barL ^ 2 = L ^ 2 + LΔ ^ 2 := effectiveLip_sq L LΔ
    have hα_env := sq_mul_vrafAlpha_sq_le hbarL hk
    have ha₁_eq : a₁ ω = (1 - 3 / t) • s ω + (q - 1) • u k ω + g ω := by
      dsimp only [a₁]; rw [hβk_eq]
    rw [ha₁_eq]
    exact step_pointwise_qhat_bound ht4 hbar_sq hα_env
      (u k ω) (s ω) (g ω) (w ω) (p (k + 1) ω) d hmono1 hmono2 hlip_pw
  have hL1 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖a₁ ω‖ ^ 2) P :=
    (integrable_norm_sq_of_memLp ha₁_lp).const_mul _
  have hL2 : Integrable (fun ω ↦ (ρ / 2) * ‖w ω‖ ^ 2) P :=
    (integrable_norm_sq_of_memLp hw_lp).const_mul _
  have hL3 : Integrable (fun ω ↦ ((q ^ 2 - ρ) / 2) * ‖u k ω‖ ^ 2) P :=
    (integrable_norm_sq_of_memLp huk_lp).const_mul _
  have hL4 : Integrable (fun ω ↦
      (29 / 20 : ℝ) * q ^ 2 * vrafAlpha barL k ^ 2 * LΔ ^ 2 * ‖s ω‖ ^ 2) P :=
    (integrable_norm_sq_of_memLp hs_lp).const_mul _
  have hL12 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖a₁ ω‖ ^ 2 - (ρ / 2) * ‖w ω‖ ^ 2) P :=
    hL1.sub hL2
  have hL123 : Integrable (fun ω ↦
      (1 / 2 : ℝ) * ‖a₁ ω‖ ^ 2 - (ρ / 2) * ‖w ω‖ ^ 2 + ((q ^ 2 - ρ) / 2) * ‖u k ω‖ ^ 2) P :=
    hL12.add hL3
  have hlhs_int : Integrable (fun ω ↦
      (1 / 2 : ℝ) * ‖a₁ ω‖ ^ 2 - (ρ / 2) * ‖w ω‖ ^ 2 + ((q ^ 2 - ρ) / 2) * ‖u k ω‖ ^ 2 +
        (29 / 20 : ℝ) * q ^ 2 * vrafAlpha barL k ^ 2 * LΔ ^ 2 * ‖s ω‖ ^ 2) P :=
    hL123.add hL4
  have hR1 : Integrable (fun _ : Ω ↦ (2 / 5 : ℝ) * (2 / (5 * t)) * ‖d‖ ^ 2) P :=
    integrable_const _
  have hR2 : Integrable (fun ω ↦ (3 / (10 * t)) * ⟪u k ω, d⟫_ℝ) P :=
    (integrable_inner_of_memLp huk_lp (memLp_const d)).const_mul _
  have hrhs_int : Integrable (fun ω ↦
      (2 / 5 : ℝ) * (2 / (5 * t)) * ‖d‖ ^ 2 - (3 / (10 * t)) * ⟪u k ω, d⟫_ℝ) P := hR1.sub hR2
  have hmain_int := integral_mono hlhs_int hrhs_int hqhat_pw
  rw [integral_add hL123 hL4, integral_add hL12 hL3, integral_sub hL1 hL2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub hR1 hR2, integral_const, probReal_univ, one_smul, integral_const_mul,
    hud_cross, mul_zero, sub_zero] at hmain_int
  have hd_sq : ‖d‖ ^ 2 ≤ D ^ 2 := by
    have hdz : ‖d‖ ≤ D := hprob.2.2.2.2.2.2
    nlinarith [norm_nonneg d, hprob.2.1]
  have hstep_noise := step_noise_coeff_le (σ := σ) hbarL hk
  have h1ρ : 1 - ρ = 2 / (5 * t) := by dsimp only [ρ]; ring
  have hD1 : (9 / 10 : ℝ) * (2 / (5 * t)) * ‖d‖ ^ 2 ≤ (9 / 10 : ℝ) * (2 / (5 * t)) * D ^ 2 :=
    mul_le_mul_of_nonneg_left hd_sq (by positivity)
  have hρ_alg : ρ = 1 - 2 / (5 * (k + 3 : ℝ)) := rfl
  have hT_alg : (9 / 10 : ℝ) * (1 - ρ) * (σ ^ 2 / barL ^ 2) +
      (9 / 10 : ℝ) * (2 / (5 * t)) * D ^ 2 =
      (2 / (5 * (k + 3 : ℝ))) * (9 / 10 : ℝ) * (D ^ 2 + σ ^ 2 / barL ^ 2) := by
    rw [h1ρ]; dsimp only [t]; ring
  have hstep_noise' : (29 / 9 : ℝ) * (Tk1 - q * Tk) ^ 2 * σ ^ 2 ≤
      (9 / 10 : ℝ) * (1 - ρ) * (σ ^ 2 / barL ^ 2) := hstep_noise
  linarith only [hpot_diff, hnoise_le, hmain_int, hstep_noise', h1ρ, hD1, hρ_alg, hT_alg]

/-- Initialization bound at $k = 1$:
$V_1 \le \frac{9}{10}\bigl(D^2 + \frac{\sigma^2}{\overline{L}^2}\bigr)$. -/
theorem vrafPotential_one_le {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ LΔ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (hlip : IsMeanSquareLipschitzNoise Pξ F Fξ LΔ)
    {ξ : ℕ → Ω → Ξ} (hsamp : IsVRAFSampleSeq P Pξ ξ) :
    let barL := effectiveLip L LΔ
    vrafPotential P F A Fξ barL z₀ zStar ξ 1 ≤ (9 / 10 : ℝ) * (D ^ 2 + σ ^ 2 / barL ^ 2) := by
  intro barL
  have hbarL : 0 < barL := effectiveLip_pos_of_pos_left hprob.1 LΔ
  obtain ⟨hξ_meas, hξ_law, hξ_indep⟩ := isVRAFSampleSeq_iff.mp hsamp
  have hF := hprob.continuous_F
  have hA := hprob.2.2.2.2.1
  let ℱ := prefixFiltration ξ hξ_meas
  let d : H := z₀ - zStar
  let z₁ : Ω → H := fun ω ↦ vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
    (fun j ↦ ξ j ω) 1
  let h₁ : Ω → H := fun ω ↦ vrafH A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
    (fun j ↦ ξ j ω) 1
  let u₀ : Ω → H := fun ω ↦ vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) 0
  let u₁ : Ω → H := fun ω ↦ vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) 1
  let p₁ : Ω → H := fun ω ↦ vrafP F A Fξ barL z₀ (fun j ↦ ξ j ω) 1
  let s₀ : Ω → H := fun ω ↦ z₀ - z₁ ω
  let g₀ : Ω → H := fun ω ↦ (7 / (12 * barL)) • (F (z₁ ω) - F z₀)
  let c₁ : ℝ := 35 / (72 * barL)
  let c₂ : ℝ := 13 / (72 * barL)
  let ω₁ : Ω → H := fun ω ↦
    c₁ • (oracleNoise F Fξ (ξ 1 ω) (z₁ ω) - oracleNoise F Fξ (ξ 1 ω) z₀) +
      c₂ • oracleNoise F Fξ (ξ 1 ω) (z₁ ω)
  have hz₀_sm : StronglyMeasurable[ℱ 1] (fun _ : Ω ↦ z₀) := stronglyMeasurable_const
  have hz₁_sm : StronglyMeasurable[ℱ 1] z₁ :=
    stronglyMeasurable_vrafZ_succ hA hor.2.1 (vrafAlpha barL) vrafBeta vrafGamma
      (vrafAlpha_pos hbarL) z₀ hξ_meas 0
  have hu₀_sm : StronglyMeasurable[ℱ 1] u₀ :=
    stronglyMeasurable_vrafU hF hA hor.2.1 hbarL z₀ hξ_meas 0
  have hu₀_lp : MemLp u₀ 2 P := memLp_vrafU hprob hor hbarL hsamp 0
  have hz₁_lp : MemLp z₁ 2 P :=
    memLp_vrafZ hprob hor (vrafAlpha barL) vrafBeta vrafGamma (vrafAlpha_pos hbarL) hsamp 1
  have hs₀_lp : MemLp s₀ 2 P := (memLp_const z₀).sub hz₁_lp
  have hm₁ := ℱ.le 1
  have hFz₁_lp : MemLp (fun ω ↦ F (z₁ ω)) 2 P :=
    memLp_comp_lipschitz hF hprob.norm_sub_le (hz₁_sm.mono hm₁) hz₁_lp
  have hg₀_lp : MemLp g₀ 2 P := (hFz₁_lp.sub (memLp_const (F z₀))).const_smul _
  let a₁ : Ω → H := fun ω ↦ g₀ ω - (1 / 6 : ℝ) • u₀ ω
  let a₂ : Ω → H := fun ω ↦ (5 / 6 : ℝ) • u₀ ω - d
  have ha₁_sm : StronglyMeasurable[ℱ 1] a₁ :=
    (((hF.comp_stronglyMeasurable hz₁_sm).sub stronglyMeasurable_const).const_smul _).sub
      (hu₀_sm.const_smul _)
  have ha₂_sm : StronglyMeasurable[ℱ 1] a₂ :=
    (hu₀_sm.const_smul _).sub stronglyMeasurable_const
  have ha₁_lp : MemLp a₁ 2 P := hg₀_lp.sub (hu₀_lp.const_smul _)
  have ha₂_lp : MemLp a₂ 2 P := (hu₀_lp.const_smul _).sub (memLp_const d)
  have hind₁ := hξ_indep.indep_prefixFiltration hξ_meas 1
  have hδ0_lp := memLp_oracleNoise_comp hm₁ hF hor (hξ_meas 1) (hξ_law 1) hind₁ hz₀_sm
  have hδ1_lp := memLp_oracleNoise_comp hm₁ hF hor (hξ_meas 1) (hξ_law 1) hind₁ hz₁_sm
  have hω₁_lp : MemLp ω₁ 2 P := ((hδ1_lp.sub hδ0_lp).const_smul c₁).add (hδ1_lp.const_smul c₂)
  have hω₁_ce := condExp_noiseStep_ae_eq_zero hm₁ hF hor (hξ_meas 1) (hξ_law 1) hind₁
    hz₀_sm hz₁_sm c₁ c₂
  -- Pathwise identities at k = 0
  have hp₁_id : ∀ ω, p₁ ω = s₀ ω - u₀ ω + g₀ ω := fun ω ↦ by
    have hres_simp : z₁ ω + (7 / (12 * barL)) • h₁ ω =
        z₀ - (7 / (12 * barL)) • vrafV A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
          (fun j ↦ ξ j ω) 0 := by
      have hres := vrafZ_add_smul_vrafH_eq A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
        (fun j ↦ ξ j ω) (vrafAlpha_ne_zero hbarL 0)
      simp only [vrafZ_zero, vrafBeta_zero, sub_self, zero_smul, one_smul, zero_add,
        vrafAlpha_zero] at hres
      exact hres
    have hT0 : vrafScale barL 0 = 7 / (12 * barL) := vrafScale_zero barL
    have hp_eq : p₁ ω = (7 / (12 * barL)) • (F (z₁ ω) + h₁ ω) := by
      dsimp only [p₁, z₁, h₁]; rw [vrafP_succ, hT0]
    have hu_eq : u₀ ω = (7 / (12 * barL)) •
        (vrafV A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) 0 - F z₀) := by
      dsimp only [u₀]; rw [vrafU_apply, hT0, vrafZ_zero]
    have hs_eq : s₀ ω = (7 / (12 * barL)) •
        (vrafV A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) 0 + h₁ ω) := by
      dsimp only [s₀]
      calc z₀ - z₁ ω
          = (z₀ - (7 / (12 * barL)) • vrafV A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
              (fun j ↦ ξ j ω) 0) - z₁ ω +
              (7 / (12 * barL)) • vrafV A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
                (fun j ↦ ξ j ω) 0 := by module
        _ = (z₁ ω + (7 / (12 * barL)) • h₁ ω) - z₁ ω +
              (7 / (12 * barL)) • vrafV A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
                (fun j ↦ ξ j ω) 0 := by rw [← hres_simp]
        _ = _ := by module
    rw [hp_eq, hs_eq, hu_eq]; dsimp only [g₀]; module
  have hu₁_id : ∀ ω, u₁ ω = (5 / 6 : ℝ) • u₀ ω + ω₁ ω := fun ω ↦ by
    have hu_raw := vrafU_succ_eq F A Fξ barL z₀ ξ 0 ω
    simp only [Nat.cast_zero, zero_add] at hu_raw
    have hq0 : ((2 * 3 - 1 : ℝ) / (2 * 3)) = 5 / 6 := by norm_num
    have hT0 : vrafScale barL 0 = 7 / (12 * barL) := vrafScale_zero barL
    have hT1 : vrafScale barL 1 = 2 / (3 * barL) := vrafScale_one barL
    have h1 : ((2 * 3 - 1 : ℝ) / (2 * 3)) * vrafScale barL 0 = c₁ := by
      rw [hq0, hT0]; dsimp only [c₁]; ring
    have h2 : vrafScale barL 1 - ((2 * 3 - 1 : ℝ) / (2 * 3)) * vrafScale barL 0 = c₂ := by
      rw [hq0, hT0, hT1]; dsimp only [c₂]; ring
    dsimp only [u₁, u₀, ω₁, z₁]
    rw [hu_raw, h2, h1, hq0, vrafZ_zero]
  have hw₁_id : ∀ ω, z₁ ω - z₀ + u₁ ω + p₁ ω = a₁ ω + ω₁ ω := fun ω ↦ by
    rw [hu₁_id ω, hp₁_id ω]; dsimp only [a₁, s₀]; module
  -- Orthogonality in V₁
  have horth1 := integral_norm_add_sq_of_condExp_eq_zero hm₁ ha₁_sm ha₁_lp hω₁_lp hω₁_ce
  have horth2 := integral_norm_add_sq_of_condExp_eq_zero hm₁ ha₂_sm ha₂_lp hω₁_lp hω₁_ce
  have hV1_eq : vrafPotential P F A Fξ barL z₀ zStar ξ 1 =
      (1 / 2 : ℝ) * ∫ ω, ‖a₁ ω‖ ^ 2 ∂P + (1 / 2 : ℝ) * ∫ ω, ‖a₂ ω‖ ^ 2 ∂P +
        ∫ ω, ‖ω₁ ω‖ ^ 2 ∂P := by
    rw [vrafPotential_def]
    change (1 / 2 : ℝ) * ∫ ω, ‖z₁ ω - z₀ + u₁ ω + p₁ ω‖ ^ 2 ∂P +
        (1 / 2 : ℝ) * ∫ ω, ‖u₁ ω - d‖ ^ 2 ∂P = _
    simp_rw [hw₁_id, hu₁_id, show ∀ ω, ((5 / 6 : ℝ) • u₀ ω + ω₁ ω) - d = a₂ ω + ω₁ ω by
      intro ω; dsimp only [a₂]; module, horth1, horth2]
    ring
  -- Noise bound at step 1
  let ℓ : ℝ := L ^ 2 / barL ^ 2
  have hℓ_le : ℓ ≤ 1 := by
    dsimp only [ℓ, barL]
    rw [div_le_one (by positivity), effectiveLip_sq]
    linarith [sq_nonneg LΔ]
  have h1ℓ_eq : 1 - ℓ = LΔ ^ 2 / barL ^ 2 := by
    dsimp only [ℓ]
    have hsq : barL ^ 2 = L ^ 2 + LΔ ^ 2 := effectiveLip_sq L LΔ
    field_simp [hbarL.ne']
    linarith only [hsq]
  have hnoise₁_le : ∫ ω, ‖ω₁ ω‖ ^ 2 ∂P ≤
      (3185 / 10368 : ℝ) * (1 - ℓ) * ∫ ω, ‖s₀ ω‖ ^ 2 ∂P +
        (2197 / 15552 : ℝ) * (σ ^ 2 / barL ^ 2) := by
    have hzz_lp : MemLp (fun ω ↦ z₁ ω - z₀) 2 P := hz₁_lp.sub (memLp_const z₀)
    have hns := integral_noiseStep_norm_sq_le hm₁ hF hor hlip (hξ_meas 1) (hξ_law 1) hind₁
      hz₀_sm hz₁_sm hzz_lp (by norm_num) (by norm_num) norm_add_sq_le_thirteen_ten c₁ c₂
    have hs_eq : ∫ ω, ‖z₁ ω - z₀‖ ^ 2 ∂P = ∫ ω, ‖s₀ ω‖ ^ 2 ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have hsub : z₁ ω - z₀ = -s₀ ω := by dsimp only [s₀]; abel
      dsimp only
      rw [hsub, norm_neg]
    refine hns.trans_eq ?_
    rw [hs_eq, h1ℓ_eq]
    dsimp only [c₁, c₂]
    field_simp [hbarL.ne']; ring
  -- Initialization quadratic bound
  have hud₀_cross : ∫ ω, ⟪u₀ ω, d⟫_ℝ ∂P = 0 :=
    integral_inner_vrafU_eq_zero hprob hor hbarL hsamp 0 d
  have hquad_pw : ∀ ω, (1 / 2 : ℝ) * ‖a₁ ω‖ ^ 2 + (1 / 2 : ℝ) * ‖a₂ ω‖ ^ 2 +
      (3185 / 10368 : ℝ) * (1 - ℓ) * ‖s₀ ω‖ ^ 2 ≤
      (9 / 10 : ℝ) * ‖d‖ ^ 2 + (21 / 10 : ℝ) * ‖u₀ ω‖ ^ 2 - (4 / 5 : ℝ) * ⟪u₀ ω, d⟫_ℝ := fun ω ↦ by
    have hmem : h₁ ω ∈ A (z₁ ω) :=
      vrafH_succ_mem hA Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω)
        (vrafAlpha_pos hbarL 0)
    have hmono : 0 ≤ ⟪s₀ ω - u₀ ω + g₀ ω, d - s₀ ω⟫_ℝ := by
      have hp_eq : s₀ ω - u₀ ω + g₀ ω = p₁ ω := (hp₁_id ω).symm
      have hd_eq : d - s₀ ω = z₁ ω - zStar := by dsimp only [d, s₀]; abel
      have hp1_eq : p₁ ω = (7 / (12 * barL)) • (F (z₁ ω) + h₁ ω) := by
        dsimp only [p₁, z₁, h₁]; rw [vrafP_succ, vrafScale_zero]
      rw [hp_eq, hd_eq, hp1_eq, real_inner_smul_left]
      exact mul_nonneg (by positivity)
        (inner_add_sub_zeroSet_nonneg hprob.2.2.1 hA.isSetMonotone hprob.2.2.2.2.2.1 hmem)
    have hlip0 : 0 ≤ (49 * ℓ / 144) * ‖s₀ ω‖ ^ 2 - ‖g₀ ω‖ ^ 2 := by
      have h1 := hprob.norm_sub_le (z₁ ω) z₀
      have hg_norm : ‖g₀ ω‖ ≤ (7 * L / (12 * barL)) * ‖s₀ ω‖ := by
        dsimp only [g₀]
        rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 7 / (12 * barL))]
        calc (7 / (12 * barL)) * ‖F (z₁ ω) - F z₀‖
            ≤ (7 / (12 * barL)) * (L * ‖z₁ ω - z₀‖) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (7 * L / (12 * barL)) * ‖s₀ ω‖ := by
              dsimp only [s₀]
              rw [show ‖z₁ ω - z₀‖ = ‖z₀ - z₁ ω‖ by rw [← norm_neg, neg_sub]]
              ring
      have hsq : ‖g₀ ω‖ ^ 2 ≤ (7 * L / (12 * barL)) ^ 2 * ‖s₀ ω‖ ^ 2 := by
        nlinarith [norm_nonneg (g₀ ω), norm_nonneg (s₀ ω), hprob.1]
      have hcoeff : (7 * L / (12 * barL)) ^ 2 = 49 * ℓ / 144 := by
        dsimp only [ℓ]; field_simp [hbarL.ne']; ring
      rw [hcoeff] at hsq
      linarith only [hsq]
    exact vraf_init_quadratic_bound hℓ_le hmono hlip0
  have hL1 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖a₁ ω‖ ^ 2) P :=
    (integrable_norm_sq_of_memLp ha₁_lp).const_mul _
  have hL2 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖a₂ ω‖ ^ 2) P :=
    (integrable_norm_sq_of_memLp ha₂_lp).const_mul _
  have hL3 : Integrable (fun ω ↦ (3185 / 10368 : ℝ) * (1 - ℓ) * ‖s₀ ω‖ ^ 2) P :=
    (integrable_norm_sq_of_memLp hs₀_lp).const_mul _
  have hL12 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖a₁ ω‖ ^ 2 + (1 / 2 : ℝ) * ‖a₂ ω‖ ^ 2) P :=
    hL1.add hL2
  have hlhs_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖a₁ ω‖ ^ 2 + (1 / 2 : ℝ) * ‖a₂ ω‖ ^ 2 +
      (3185 / 10368 : ℝ) * (1 - ℓ) * ‖s₀ ω‖ ^ 2) P := hL12.add hL3
  have hR1 : Integrable (fun _ : Ω ↦ (9 / 10 : ℝ) * ‖d‖ ^ 2) P := integrable_const _
  have hR2 : Integrable (fun ω ↦ (21 / 10 : ℝ) * ‖u₀ ω‖ ^ 2) P :=
    (integrable_norm_sq_of_memLp hu₀_lp).const_mul _
  have hR3 : Integrable (fun ω ↦ (4 / 5 : ℝ) * ⟪u₀ ω, d⟫_ℝ) P :=
    (integrable_inner_of_memLp hu₀_lp (memLp_const d)).const_mul _
  have hR12 : Integrable (fun ω ↦ (9 / 10 : ℝ) * ‖d‖ ^ 2 + (21 / 10 : ℝ) * ‖u₀ ω‖ ^ 2) P :=
    hR1.add hR2
  have hrhs_int : Integrable (fun ω ↦
      (9 / 10 : ℝ) * ‖d‖ ^ 2 + (21 / 10 : ℝ) * ‖u₀ ω‖ ^ 2 - (4 / 5 : ℝ) * ⟪u₀ ω, d⟫_ℝ) P :=
    hR12.sub hR3
  have hquad_int := integral_mono hlhs_int hrhs_int hquad_pw
  rw [integral_add hL12 hL3, integral_add hL1 hL2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sub hR12 hR3, integral_add hR1 hR2, integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_const_mul, hud₀_cross, mul_zero, sub_zero] at hquad_int
  have hu₀_sq : ∫ ω, ‖u₀ ω‖ ^ 2 ∂P ≤ (49 / 144 : ℝ) * (σ ^ 2 / barL ^ 2) := by
    have heq : (fun ω ↦ ‖u₀ ω‖ ^ 2) =
        fun ω ↦ (7 / (12 * barL)) ^ 2 * ‖oracleNoise F Fξ (ξ 0 ω) z₀‖ ^ 2 := funext fun ω ↦ by
      dsimp only [u₀]
      rw [vrafU_apply, vrafScale_zero, vrafZ_zero, vrafV_zero, oracleNoise_apply, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ 7 / (12 * barL)), mul_pow]
    have hind0 : Indep ⊥ (MeasurableSpace.comap (ξ 0) inferInstance) P := by
      simpa only [prefixFiltration_zero] using hξ_indep.indep_prefixFiltration hξ_meas 0
    have hcomp := integral_norm_oracleNoise_comp_sq_le bot_le hF hor (hξ_meas 0) (hξ_law 0) hind0
      (stronglyMeasurable_const : StronglyMeasurable[⊥] (fun _ : Ω ↦ z₀))
    rw [heq, integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left hcomp (by positivity : 0 ≤ (7 / (12 * barL)) ^ 2)
    refine hmul.trans_eq ?_
    field_simp [hbarL.ne']; ring
  have hd_sq : ‖d‖ ^ 2 ≤ D ^ 2 := by
    have hdz : ‖d‖ ≤ D := hprob.2.2.2.2.2.2
    nlinarith [norm_nonneg d, hprob.2.1]
  have hσ_nonneg : 0 ≤ σ ^ 2 / barL ^ 2 := by positivity
  linarith only [hV1_eq, hnoise₁_le, hquad_int, hu₀_sq, hd_sq, hσ_nonneg]

/-- Uniform potential bound: $V_k \le \frac{9}{10}\bigl(D^2 + \frac{\sigma^2}{\overline{L}^2}\bigr)$
for every $k \ge 1$. -/
theorem vrafPotential_le {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ LΔ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (hlip : IsMeanSquareLipschitzNoise Pξ F Fξ LΔ)
    {ξ : ℕ → Ω → Ξ} (hsamp : IsVRAFSampleSeq P Pξ ξ) {k : ℕ} (hk : 1 ≤ k) :
    let barL := effectiveLip L LΔ
    vrafPotential P F A Fξ barL z₀ zStar ξ k ≤ (9 / 10 : ℝ) * (D ^ 2 + σ ^ 2 / barL ^ 2) := by
  intro barL
  induction k, hk using Nat.le_induction with
  | base => exact vrafPotential_one_le hprob hor hlip hsamp
  | succ k hk ih =>
    have hstep := vrafPotential_succ_le hprob hor hlip hsamp hk
    have hcoeff : 0 ≤ 1 - 2 / (5 * (k + 3 : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have h1 := mul_le_mul_of_nonneg_left ih hcoeff
    linarith only [hstep, h1]

/-- Expected squared residual convergence rate of VRAF (with $\overline{L} =
\sqrt{L^2 + L_\Delta^2}$): for every $N \ge 1$,
$\mathbb{E}[\mathcal{R}(z_N)^2] \le 35 \frac{\overline{L}^2 D^2 + \sigma^2}{N + 2}$. -/
theorem vraf_inclusion_rate {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ LΔ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (hlip : IsMeanSquareLipschitzNoise Pξ F Fξ LΔ)
    {ξ : ℕ → Ω → Ξ} (hsamp : IsVRAFSampleSeq P Pξ ξ) {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, residual F A (vrafZ A Fξ (vrafAlpha (effectiveLip L LΔ)) vrafBeta vrafGamma z₀
        (fun j ↦ ξ j ω) N) ^ 2 ∂P ≤
      35 * ((effectiveLip L LΔ ^ 2 * D ^ 2 + σ ^ 2) / (N + 2 : ℝ)) := by
  set barL := effectiveLip L LΔ
  have hbarL : 0 < barL := effectiveLip_pos_of_pos_left hprob.1 LΔ
  have hext := integral_residual_sq_vrafZ_le hprob hor hbarL hsamp hN
  have hpot := vrafPotential_le hprob hor hlip hsamp hN
  have hinv : 1 / vrafScale barL (N - 1) ^ 2 ≤ 175 * barL ^ 2 / (18 * (N + 2 : ℝ)) := by
    have h1 := vrafBeta_div_vrafAlpha_sq_le hbarL (N - 1)
    have hcast : ((N - 1 : ℕ) : ℝ) + 3 = (N : ℝ) + 2 := by
      have hle : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [Nat.cast_sub hN, Nat.cast_one]; ring
    rw [hcast] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [vrafScale_def, div_pow, one_div, inv_div, ← div_pow]
  have hmul1 : 4 * vrafPotential P F A Fξ barL z₀ zStar ξ N / vrafScale barL (N - 1) ^ 2 ≤
      4 * ((9 / 10 : ℝ) * (D ^ 2 + σ ^ 2 / barL ^ 2)) * (1 / vrafScale barL (N - 1) ^ 2) := by
    have h4 : 4 * vrafPotential P F A Fξ barL z₀ zStar ξ N / vrafScale barL (N - 1) ^ 2 =
        4 * vrafPotential P F A Fξ barL z₀ zStar ξ N * (1 / vrafScale barL (N - 1) ^ 2) := by
      ring
    rw [h4]
    exact mul_le_mul_of_nonneg_right (by linarith only [hpot]) (by positivity)
  have hmul2 : 4 * ((9 / 10 : ℝ) * (D ^ 2 + σ ^ 2 / barL ^ 2)) *
        (1 / vrafScale barL (N - 1) ^ 2) ≤
      4 * ((9 / 10 : ℝ) * (D ^ 2 + σ ^ 2 / barL ^ 2)) *
        (175 * barL ^ 2 / (18 * (N + 2 : ℝ))) :=
    mul_le_mul_of_nonneg_left hinv (by positivity)
  refine (hext.trans (hmul1.trans hmul2)).trans_eq ?_
  field_simp [hbarL.ne', show (N : ℝ) + 2 ≠ 0 by positivity]
  ring

/-- Expanded expected squared residual convergence rate of VRAF with $\overline{L}^2 =
L^2 + L_\Delta^2$: for every $N \ge 1$,
$\mathbb{E}[\mathcal{R}(z_N)^2] \le 35 \frac{(L^2 + L_\Delta^2) D^2 + \sigma^2}{N + 2}$. -/
theorem vraf_inclusion_rate_expanded {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ LΔ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (hlip : IsMeanSquareLipschitzNoise Pξ F Fξ LΔ)
    {ξ : ℕ → Ω → Ξ} (hsamp : IsVRAFSampleSeq P Pξ ξ) {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, residual F A (vrafZ A Fξ (vrafAlpha (effectiveLip L LΔ)) vrafBeta vrafGamma z₀
        (fun j ↦ ξ j ω) N) ^ 2 ∂P ≤
      35 * (((L ^ 2 + LΔ ^ 2) * D ^ 2 + σ ^ 2) / (N + 2 : ℝ)) := by
  simpa only [effectiveLip_sq] using vraf_inclusion_rate hprob hor hlip hsamp hN

/-- Oracle complexity corollary: for every target accuracy $\varepsilon > 0$, choosing
$N = \max\bigl(1, \lceil 35(\overline{L}^2 D^2 + \sigma^2) / \varepsilon \rceil\bigr)$
guarantees $\mathbb{E}[\mathcal{R}(z_N)^2] \le \varepsilon$ using
$2 N + 1 = O((\overline{L}^2 D^2 + \sigma^2) / \varepsilon)$ total stochastic oracle queries. -/
theorem vraf_oracle_complexity {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ LΔ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (hlip : IsMeanSquareLipschitzNoise Pξ F Fξ LΔ)
    {ξ : ℕ → Ω → Ξ} (hsamp : IsVRAFSampleSeq P Pξ ξ) {ε : ℝ} (hε : 0 < ε) :
    let barL := effectiveLip L LΔ
    let N := max 1 ⌈35 * (barL ^ 2 * D ^ 2 + σ ^ 2) / ε⌉₊
    1 ≤ N ∧
      ∫ ω, residual F A (vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
          (fun j ↦ ξ j ω) N) ^ 2 ∂P ≤ ε ∧
      vrafQueryCount N = 2 * N + 1 ∧
      (vrafQueryCount N : ℝ) ≤ 70 * ((barL ^ 2 * D ^ 2 + σ ^ 2) / ε) + 3 := by
  intro barL N
  have hbarL : 0 < barL := effectiveLip_pos_of_pos_left hprob.1 LΔ
  have hC_pos : 0 < 35 * (barL ^ 2 * D ^ 2 + σ ^ 2) := by
    have hD : 0 < D := hprob.2.1
    have hσ : 0 ≤ σ := hor.1
    positivity
  have hratio_pos : 0 < 35 * (barL ^ 2 * D ^ 2 + σ ^ 2) / ε := div_pos hC_pos hε
  have hN1 : 1 ≤ N := le_max_left 1 _
  have hceil_pos : 1 ≤ ⌈35 * (barL ^ 2 * D ^ 2 + σ ^ 2) / ε⌉₊ := Nat.ceil_pos.mpr hratio_pos
  have hN_eq : N = ⌈35 * (barL ^ 2 * D ^ 2 + σ ^ 2) / ε⌉₊ := max_eq_right hceil_pos
  have hrate := vraf_inclusion_rate hprob hor hlip hsamp hN1
  have hN_ge : 35 * (barL ^ 2 * D ^ 2 + σ ^ 2) / ε ≤ (N : ℝ) := by
    rw [hN_eq]; exact Nat.le_ceil _
  have hN2_ge : 35 * (barL ^ 2 * D ^ 2 + σ ^ 2) / ε ≤ (N + 2 : ℝ) := by linarith only [hN_ge]
  have hε_le : 35 * ((barL ^ 2 * D ^ 2 + σ ^ 2) / (N + 2 : ℝ)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < (N + 2 : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left hN2_ge hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at hmul
  have hceil_lt : (N : ℝ) < 35 * (barL ^ 2 * D ^ 2 + σ ^ 2) / ε + 1 := by
    rw [hN_eq]; exact Nat.ceil_lt_add_one hratio_pos.le
  have hmul_alg : 2 * (35 * (barL ^ 2 * D ^ 2 + σ ^ 2) / ε) =
      70 * ((barL ^ 2 * D ^ 2 + σ ^ 2) / ε) := by ring
  have hq_le : (vrafQueryCount N : ℝ) ≤ 70 * ((barL ^ 2 * D ^ 2 + σ ^ 2) / ε) + 3 := by
    rw [vrafQueryCount_eq N]; push_cast; linarith only [hceil_lt, hmul_alg]
  exact ⟨hN1, hrate.trans hε_le, vrafQueryCount_eq N, hq_le⟩

end ConvergenceProof

end Papers.arxiv_2609_35631
