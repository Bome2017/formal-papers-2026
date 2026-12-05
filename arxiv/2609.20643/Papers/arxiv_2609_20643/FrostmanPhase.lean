module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.MultiscaleConcentration

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Angular Frostman Regime: Sublevel Geometry, Phase Transition, and Restriction

This module formalizes the upper-bound half of Section 5.2 (`50_multiscale_frostman_RGM-EN.tex`,
lines 272--485 and 588--613) and the corresponding Frostman results from Section 1
(`10_intro_RGM-EN.tex:222-246`) of `arXiv:2609.20643`:

- `frostmanRho0`, `frostmanRho1`, `sublevelParam`, `sublevelDiam`: endpoint cutoffs
  $\rho_0 = R^{-(k - 1) / k}$ and $\rho_1 = \tau_R(1) \asymp_k R^{-1 / 2}$, exact sublevel arc
  identification $\Omega_R(r) = \mathcal{N}_k([0, t_R(r)])$, and sublevel diameter asymptotics
  `sublevelDiam_asymp` (`eq:active-angular-length`) and `sublevelDiam_le`
  (`eq:active-angular-upper`).
- `one_le_frostman_const` and `frostman_pairMass_le` (Equation `eq:frostman-P-bound`):
  $1 \le F_s$ and $P_R(r; \nu) \le 4 F_s \nu(\Omega_k)^2 r^s \min\{1, F_s L_R(r)^s\}$.
- `frostman_phase` (Theorem `thm:frostman-phase`): sharp four-regime phase-transition upper bound
  $\frac{\mathcal{I}_R(\nu)}{\nu(\Omega_k)^2} \lesssim_{k, s} F_s^2 \Phi_{k, s}(R)$ with threshold
  $s_c(k) = \frac{k - 2}{3 k - 4}$, together with `frostman_nondegenerate_integral` and
  `frostman_consistency_checks`.
- `frostman_restriction` (Corollary `cor:frostman-restriction`): weighted $L^4$ extension estimate
  under an angular Frostman condition on $\nu_f$.

Sharpness on curve-realized $s$-Ahlfors regular models (`prop:frostman-sharpness`) is proved in
`FrostmanSharpness.lean`. All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-! ### 1. Geometry of the Sublevel Sets (`eq:active-angular-length`, `eq:active-angular-upper`) -/

/-- Minimal terminal cutoff $\rho_0(k, R) = R^{-(k - 1) / k} = \rho_R(\mathcal{N}_k(0))$. -/
noncomputable def frostmanRho0 (k R : ℝ) : ℝ :=
  R ^ (-((k - 1) / k))

lemma frostmanRho0_def (k R : ℝ) :
    frostmanRho0 k R = R ^ (-((k - 1) / k)) := by rfl

/-- Maximal terminal cutoff $\rho_1(k, R) = \tau_R(1) = \rho_R(\mathcal{N}_k(1))$. -/
noncomputable def frostmanRho1 (k R : ℝ) : ℝ :=
  monomialTau k R 1

lemma frostmanRho1_def (k R : ℝ) :
    frostmanRho1 k R = monomialTau k R 1 := by rfl

/-- Parameter $t_R(r) = R^{-1 / k} ((r / \rho_0)^{2 / (k - 2)} - 1)$ solving $\tau_R(t) = r$. -/
noncomputable def sublevelParam (k R r : ℝ) : ℝ :=
  R ^ (-(1 / k)) * ((r / frostmanRho0 k R) ^ (2 / (k - 2)) - 1)

lemma sublevelParam_def (k R r : ℝ) :
    sublevelParam k R r =
      R ^ (-(1 / k)) * ((r / frostmanRho0 k R) ^ (2 / (k - 2)) - 1) := by rfl

/-- Euclidean diameter $L_R(r) = \mathrm{diam}\,\Omega_R(r)$ of the sublevel set. -/
noncomputable def sublevelDiam (k R r : ℝ) : ℝ :=
  Metric.diam (sublevelArc k R r)

lemma sublevelDiam_def (k R r : ℝ) :
    sublevelDiam k R r = Metric.diam (sublevelArc k R r) := by rfl

lemma frostmanRho_bounds {k R : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R) :
    0 < frostmanRho0 k R ∧
      frostmanRho0 k R ≤ R ^ (-(1 / 2 : ℝ)) ∧
      R ^ (-(1 / 2 : ℝ)) ≤ frostmanRho1 k R ∧
      frostmanRho1 k R ≤ (2 : ℝ) ^ ((k - 2) / 2) * R ^ (-(1 / 2 : ℝ)) ∧
      frostmanRho1 k R ≤ (2 : ℝ) ^ ((k - 2) / 2) := by
  have hRpos : 0 < R := by linarith
  have h0_pos : 0 < frostmanRho0 k R := by
    rw [frostmanRho0_def]; exact Real.rpow_pos_of_pos hRpos _
  have h0_le_half : frostmanRho0 k R ≤ R ^ (-(1 / 2 : ℝ)) := by
    rw [frostmanRho0_def]
    refine Real.rpow_le_rpow_of_exponent_le hR ?_
    have : (1 / 2 : ℝ) ≤ (k - 1) / k := by
      rw [div_le_div_iff₀ two_pos (by linarith)]; linarith
    linarith
  have hhalf_le_1 : R ^ (-(1 / 2 : ℝ)) ≤ frostmanRho1 k R := by
    rw [frostmanRho1_def, monomialTau_def]
    have ha_pos : 0 < R ^ (-(1 / k)) := Real.rpow_pos_of_pos hRpos _
    have hpow_ge1 : 1 ≤ (1 + R ^ (-(1 / k))) ^ ((k - 2) / 2) :=
      Real.one_le_rpow (by linarith) (by linarith)
    exact le_mul_of_one_le_right (Real.rpow_nonneg hRpos.le _) hpow_ge1
  have h1_le : frostmanRho1 k R ≤ (2 : ℝ) ^ ((k - 2) / 2) * R ^ (-(1 / 2 : ℝ)) := by
    have hmem : monomialNormal k 0 ∈ normalArc k := by
      rw [normalArc_def]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    rw [frostmanRho1_def]
    exact (normalCutoff_bounds hk hR hmem).2.2
  have hR_half_le1 : R ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
  exact ⟨h0_pos, h0_le_half, hhalf_le_1, h1_le,
    h1_le.trans (mul_le_of_le_one_right (Real.rpow_nonneg two_pos.le _) hR_half_le1)⟩

/-- Factorization $\tau_R(t) = \rho_0 (1 + t R^{1 / k})^{(k - 2) / 2}$ for $t \ge 0$. -/
lemma monomialTau_eq_rho0_mul {k R t : ℝ} (hk : 3 ≤ k) (hR : 0 < R) (ht : 0 ≤ t) :
    monomialTau k R t =
      frostmanRho0 k R * (1 + t * R ^ (1 / k)) ^ ((k - 2) / 2) := by
  have ha_pos : 0 < R ^ (-(1 / k)) := Real.rpow_pos_of_pos hR _
  have h1t_nn : 0 ≤ 1 + t * R ^ (1 / k) :=
    add_nonneg zero_le_one (mul_nonneg ht (Real.rpow_nonneg hR.le _))
  have hfac : t + R ^ (-(1 / k)) = R ^ (-(1 / k)) * (1 + t * R ^ (1 / k)) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (R ^ (-(1 / k))) t, mul_assoc,
      ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero, mul_one, add_comm]
  have hrho : R ^ (-(1 / 2 : ℝ)) * (R ^ (-(1 / k))) ^ ((k - 2) / 2) = frostmanRho0 k R := by
    rw [frostmanRho0_def, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
    congr 1
    have hk_ne : k ≠ 0 := by linarith
    field_simp; ring
  rw [monomialTau_def, hfac, Real.mul_rpow ha_pos.le h1t_nn, ← mul_assoc, hrho]

lemma sublevelArc_eq_empty_of_lt {k R r : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R)
    (hr : r < frostmanRho0 k R) :
    sublevelArc k R r = ∅ := by
  ext ω
  simp only [mem_sublevelArc_iff, mem_empty_iff_false, iff_false, not_and]
  intro hω hle
  have hlo := (normalCutoff_bounds hk hR hω).1
  rw [← frostmanRho0_def] at hlo
  linarith

lemma sublevelArc_eq_normalArc_of_ge {k R r : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R)
    (hr : frostmanRho1 k R ≤ r) :
    sublevelArc k R r = normalArc k := by
  ext ω
  rw [mem_sublevelArc_iff]
  refine ⟨fun h ↦ h.1, fun hω ↦ ⟨hω, ?_⟩⟩
  exact (normalCutoff_bounds hk hR hω).2.1.trans hr

/-- Exact parameterization $\Omega_R(r) = \mathcal{N}_k([0, t_R(r)])$ for $\rho_0 \le r \le \rho_1$
(`50_multiscale_frostman_RGM-EN.tex:296-314`). -/
theorem sublevelArc_eq_image {k R r : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R)
    (hr₀ : frostmanRho0 k R ≤ r) (hr₁ : r ≤ frostmanRho1 k R) :
    sublevelParam k R r ∈ Set.Icc 0 1 ∧
      monomialTau k R (sublevelParam k R r) = r ∧
      sublevelArc k R r = monomialNormal k '' Set.Icc 0 (sublevelParam k R r) := by
  have hRpos : 0 < R := by linarith
  have hρ₀_pos : 0 < frostmanRho0 k R := (frostmanRho_bounds hk hR).1
  have hk2_pos : 0 < k - 2 := by linarith
  set q := (r / frostmanRho0 k R) ^ (2 / (k - 2))
  have hrat_ge1 : 1 ≤ r / frostmanRho0 k R := (one_le_div hρ₀_pos).mpr hr₀
  have hq_ge1 : 1 ≤ q := Real.one_le_rpow hrat_ge1 (by positivity)
  have hrat_le : r / frostmanRho0 k R ≤ (1 + R ^ (1 / k)) ^ ((k - 2) / 2) := by
    have h1 := monomialTau_eq_rho0_mul hk hRpos zero_le_one
    rw [one_mul, ← frostmanRho1_def] at h1
    exact (div_le_iff₀ hρ₀_pos).mpr (by linarith)
  have hq_le : q ≤ 1 + R ^ (1 / k) := by
    have h1 := Real.rpow_le_rpow (by linarith) hrat_le (div_nonneg two_pos.le hk2_pos.le)
    have hexp1 : (k - 2) / 2 * (2 / (k - 2)) = 1 := by
      rw [← mul_div_assoc, div_mul_cancel₀ _ two_pos.ne', div_self hk2_pos.ne']
    rwa [← Real.rpow_mul (by positivity : 0 ≤ 1 + R ^ (1 / k)), hexp1, Real.rpow_one] at h1
  set tR := sublevelParam k R r
  have htR_nn : 0 ≤ tR := by
    rw [show tR = sublevelParam k R r from rfl, sublevelParam_def]
    exact mul_nonneg (Real.rpow_nonneg hRpos.le _) (sub_nonneg.mpr hq_ge1)
  have htR_mul : 1 + tR * R ^ (1 / k) = q := by
    rw [show tR = sublevelParam k R r from rfl, sublevelParam_def, mul_assoc,
      mul_comm ((r / frostmanRho0 k R) ^ (2 / (k - 2)) - 1), ← mul_assoc,
      ← Real.rpow_add hRpos, neg_add_cancel, Real.rpow_zero, one_mul]
    ring
  have htR_le1 : tR ≤ 1 := by
    have hRk_pos : 0 < R ^ (1 / k) := Real.rpow_pos_of_pos hRpos _
    have : tR * R ^ (1 / k) ≤ 1 * R ^ (1 / k) := by linarith [htR_mul, hq_le]
    exact le_of_mul_le_mul_right this hRk_pos
  have htau_eq : monomialTau k R tR = r := by
    have hexp2 : 2 / (k - 2) * ((k - 2) / 2) = 1 := by
      rw [← mul_div_assoc, div_mul_cancel₀ _ hk2_pos.ne', div_self two_pos.ne']
    rw [monomialTau_eq_rho0_mul hk hRpos htR_nn, htR_mul]
    dsimp [q]
    rw [← Real.rpow_mul (by positivity), hexp2, Real.rpow_one, mul_div_cancel₀ _ hρ₀_pos.ne']
  refine ⟨⟨htR_nn, htR_le1⟩, htau_eq, ?_⟩
  ext ω
  rw [mem_sublevelArc_iff]
  constructor
  · rintro ⟨hω, hle⟩
    rw [normalArc_def] at hω
    rcases hω with ⟨t, ht, rfl⟩
    rw [normalCutoff_monomialNormal (by linarith) ht, ← htau_eq] at hle
    refine ⟨t, ⟨ht.1, ?_⟩, rfl⟩
    by_contra hgt
    push Not at hgt
    have hlt : monomialTau k R tR < monomialTau k R t := by
      rw [monomialTau_eq_rho0_mul hk hRpos htR_nn, monomialTau_eq_rho0_mul hk hRpos ht.1]
      refine mul_lt_mul_of_pos_left ?_ hρ₀_pos
      refine Real.rpow_lt_rpow (by positivity) ?_ (by positivity)
      nlinarith [Real.rpow_pos_of_pos hRpos (1 / k)]
    linarith
  · rintro ⟨t, ht, rfl⟩
    have ht_Icc : t ∈ Set.Icc 0 1 := ⟨ht.1, ht.2.trans htR_le1⟩
    refine ⟨by rw [normalArc_def]; exact ⟨t, ht_Icc, rfl⟩, ?_⟩
    rw [normalCutoff_monomialNormal (by linarith) ht_Icc, ← htau_eq]
    exact monomialTau_mono (by linarith) hRpos ht.1 ht.2

/-- Diameter comparability $\mathrm{diam}(\mathcal{N}_k([0, T])) \asymp_k T^{k - 1}$ for
$T \in [0, 1]$. -/
lemma diam_monomialNormal_Icc {k T : ℝ} (hk : 3 ≤ k) (hT : T ∈ Set.Icc 0 1) :
    (2 * k) / (Real.pi * (1 + k ^ 2)) * T ^ (k - 1) ≤
        Metric.diam (monomialNormal k '' Set.Icc 0 T) ∧
      Metric.diam (monomialNormal k '' Set.Icc 0 T) ≤ k * T ^ (k - 1) := by
  set S := monomialNormal k '' Set.Icc 0 T
  have hsub : S ⊆ normalArc k := by
    rw [normalArc_def]
    exact Set.image_mono (Set.Icc_subset_Icc_right hT.2)
  have hbdd : Bornology.IsBounded S := (isCompact_normalArc hk).isBounded.subset hsub
  constructor
  · have h0 : monomialNormal k 0 ∈ S := ⟨0, ⟨le_rfl, hT.1⟩, rfl⟩
    have h1 : monomialNormal k T ∈ S := ⟨T, ⟨hT.1, le_rfl⟩, rfl⟩
    have hnp := (normal_param_monomial hk ⟨le_rfl, zero_le_one⟩ hT).1
    rw [Real.zero_rpow (by linarith), zero_sub, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg hT.1 _), ← dist_eq_norm, dist_comm] at hnp
    exact hnp.trans (Metric.dist_le_diam_of_mem hbdd h1 h0)
  · refine Metric.diam_le_of_forall_dist_le
      (mul_nonneg (by linarith) (Real.rpow_nonneg hT.1 _)) ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [dist_eq_norm]
    have hnp := (normal_param_monomial hk ⟨hu.1, hu.2.trans hT.2⟩ ⟨hv.1, hv.2.trans hT.2⟩).2
    have hu_pow : 0 ≤ u ^ (k - 1) ∧ u ^ (k - 1) ≤ T ^ (k - 1) :=
      ⟨Real.rpow_nonneg hu.1 _, Real.rpow_le_rpow hu.1 hu.2 (by linarith)⟩
    have hv_pow : 0 ≤ v ^ (k - 1) ∧ v ^ (k - 1) ≤ T ^ (k - 1) :=
      ⟨Real.rpow_nonneg hv.1 _, Real.rpow_le_rpow hv.1 hv.2 (by linarith)⟩
    have habs : |u ^ (k - 1) - v ^ (k - 1)| ≤ T ^ (k - 1) := by
      rw [abs_le]; constructor <;> linarith
    exact hnp.trans (mul_le_mul_of_nonneg_left habs (by linarith))

/-- Equation `eq:active-angular-length` (`50_multiscale_frostman_RGM-EN.tex:325-334`):
for $\rho_0 \le r \le \rho_1$,
$L_R(r) \asymp_k \rho_0 \bigl((r / \rho_0)^{2 / (k - 2)} - 1\bigr)^{k - 1}$. -/
theorem sublevelDiam_asymp {k R r : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R)
    (hr₀ : frostmanRho0 k R ≤ r) (hr₁ : r ≤ frostmanRho1 k R) :
    let X := frostmanRho0 k R * ((r / frostmanRho0 k R) ^ (2 / (k - 2)) - 1) ^ (k - 1)
    (2 * k) / (Real.pi * (1 + k ^ 2)) * X ≤ sublevelDiam k R r ∧
      sublevelDiam k R r ≤ k * X := by
  dsimp only
  have hRpos : 0 < R := by linarith
  have hρ₀_pos : 0 < frostmanRho0 k R := (frostmanRho_bounds hk hR).1
  obtain ⟨htR, _, himg⟩ := sublevelArc_eq_image hk hR hr₀ hr₁
  have hd := diam_monomialNormal_Icc hk htR
  rw [sublevelDiam_def, himg]
  have hrat_ge1 : 1 ≤ r / frostmanRho0 k R := (one_le_div hρ₀_pos).mpr hr₀
  have hq_ge1 : 1 ≤ (r / frostmanRho0 k R) ^ (2 / (k - 2)) :=
    Real.one_le_rpow hrat_ge1 (div_nonneg two_pos.le (by linarith))
  have ht_pow : (sublevelParam k R r) ^ (k - 1) =
      frostmanRho0 k R * ((r / frostmanRho0 k R) ^ (2 / (k - 2)) - 1) ^ (k - 1) := by
    rw [sublevelParam_def, Real.mul_rpow (Real.rpow_nonneg hRpos.le _) (sub_nonneg.mpr hq_ge1),
      ← Real.rpow_mul hRpos.le, show -(1 / k) * (k - 1) = -((k - 1) / k) by ring,
      ← frostmanRho0_def]
  rwa [ht_pow] at hd

/-- Equation `eq:active-angular-upper` (`50_multiscale_frostman_RGM-EN.tex:336-342`):
for $\rho_0 \le r \le \rho_1$, $L_R(r) \le k \rho_0 (r / \rho_0)^{a_k}$ with
$a_k = \frac{2 (k - 1)}{k - 2}$. -/
theorem sublevelDiam_le {k R r : ℝ} (hk : 3 ≤ k) (hR : 1 ≤ R)
    (hr₀ : frostmanRho0 k R ≤ r) (hr₁ : r ≤ frostmanRho1 k R) :
    sublevelDiam k R r ≤
      k * frostmanRho0 k R * (r / frostmanRho0 k R) ^ (2 * (k - 1) / (k - 2)) := by
  have hρ₀_pos : 0 < frostmanRho0 k R := (frostmanRho_bounds hk hR).1
  have hrat_ge1 : 1 ≤ r / frostmanRho0 k R := (one_le_div hρ₀_pos).mpr hr₀
  have hq_ge1 : 1 ≤ (r / frostmanRho0 k R) ^ (2 / (k - 2)) :=
    Real.one_le_rpow hrat_ge1 (div_nonneg two_pos.le (by linarith))
  have hup := (sublevelDiam_asymp hk hR hr₀ hr₁).2
  have hpow_le : ((r / frostmanRho0 k R) ^ (2 / (k - 2)) - 1) ^ (k - 1) ≤
      (r / frostmanRho0 k R) ^ (2 * (k - 1) / (k - 2)) := by
    calc ((r / frostmanRho0 k R) ^ (2 / (k - 2)) - 1) ^ (k - 1)
        ≤ ((r / frostmanRho0 k R) ^ (2 / (k - 2))) ^ (k - 1) :=
          Real.rpow_le_rpow (sub_nonneg.mpr hq_ge1) (by linarith) (by linarith)
      _ = (r / frostmanRho0 k R) ^ (2 * (k - 1) / (k - 2)) := by
          rw [← Real.rpow_mul (by positivity)]
          congr 1; ring
  calc sublevelDiam k R r
      ≤ k * (frostmanRho0 k R * ((r / frostmanRho0 k R) ^ (2 / (k - 2)) - 1) ^ (k - 1)) := hup
    _ ≤ k * (frostmanRho0 k R * (r / frostmanRho0 k R) ^ (2 * (k - 1) / (k - 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hρ₀_pos.le) (by linarith)
    _ = k * frostmanRho0 k R * (r / frostmanRho0 k R) ^ (2 * (k - 1) / (k - 2)) := by ring

/-! ### 2. Frostman Constant Lower Bound and Pair-Mass Bound (`eq:frostman-P-bound`) -/

/-- Universal Frostman constant lower bound $1 \le F_s$ (`50_multiscale_frostman_RGM-EN.tex:282`):
$\Omega_k$ is contained in a single open ball of radius $1$ centered at the normal with angle
$\pi / 4$ on $\Omega_k$, forcing $1 \le F_s$. -/
theorem one_le_frostman_const {k s Fs : ℝ} (hk : 3 ≤ k)
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} (hF : IsAngularFrostman k s Fs ν) :
    1 ≤ Fs := by
  rw [isAngularFrostman_iff] at hF
  rcases hF with ⟨hFs_pos, _, hν_pos, hν_fin, hball⟩
  set t_mid := (1 / k) ^ (1 / (k - 1))
  have hk_pos : 0 < k := by linarith
  have ht_mid_mem : t_mid ∈ Set.Icc 0 1 :=
    ⟨Real.rpow_nonneg (by positivity) _,
      Real.rpow_le_one (by positivity) (div_le_one_of_le₀ (by linarith) hk_pos.le)
        (div_nonneg zero_le_one (by linarith))⟩
  have hω_mid_mem : monomialNormal k t_mid ∈ normalArc k := by
    rw [normalArc_def]; exact ⟨t_mid, ht_mid_mem, rfl⟩
  have ht_mid_pow : k * t_mid ^ (k - 1) = 1 := by
    dsimp only [t_mid]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : k - 1 ≠ 0),
      Real.rpow_one, mul_one_div_cancel hk_pos.ne']
  have hsub : normalArc k ⊆ Metric.ball (monomialNormal k t_mid) 1 := by
    rw [normalArc_def]
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, monomialNormal_eq_normalVec ht.1,
      monomialNormal_eq_normalVec ht_mid_mem.1, ht_mid_pow, Real.arctan_one]
    set θ := Real.arctan (k * t ^ (k - 1))
    have hθ_nn : 0 ≤ θ := Real.arctan_nonneg.mpr (mul_nonneg hk_pos.le (Real.rpow_nonneg ht.1 _))
    have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have habs_le : |θ - Real.pi / 4| ≤ Real.pi / 4 := by
      rw [abs_le]; constructor <;> linarith [Real.pi_pos]
    have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (θ - Real.pi / 4) := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_four]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs_le.trans (by linarith [Real.pi_pos])⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ habs_le
    have hsq_eq : ‖normalVec θ - normalVec (Real.pi / 4)‖ ^ 2 =
        2 - 2 * Real.cos (θ - Real.pi / 4) := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp only [normalVec_def, planeVec_def, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have h1 := Real.sin_sq_add_cos_sq θ
      have h2 := Real.sin_sq_add_cos_sq (Real.pi / 4)
      rw [Real.cos_sub]
      linarith
    have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hsq_lt1 : ‖normalVec θ - normalVec (Real.pi / 4)‖ ^ 2 < 1 ^ 2 := by
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq_lt1
  have hmeas_le : ν (normalArc k) ≤ ENNReal.ofReal Fs * ν (normalArc k) := by
    calc ν (normalArc k) ≤ ν (Metric.ball (monomialNormal k t_mid) 1) := measure_mono hsub
      _ ≤ ENNReal.ofReal (Fs * (1 : ℝ) ^ s) * ν (normalArc k) :=
          hball _ hω_mid_mem 1 zero_lt_one le_rfl
      _ = ENNReal.ofReal Fs * ν (normalArc k) := by rw [Real.one_rpow, mul_one]
  have htr := (ENNReal.toReal_le_toReal hν_fin
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν_fin)).mpr hmeas_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hFs_pos.le] at htr
  have hM_pos : 0 < (ν (normalArc k)).toReal := ENNReal.toReal_pos hν_pos.ne' hν_fin
  nlinarith

private lemma frostman_closedBall_le {k s Fs : ℝ} (hk : 3 ≤ k) (hs0 : 0 < s) (hs1 : s ≤ 1)
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} (hF : IsAngularFrostman k s Fs ν)
    {ω : EuclideanSpace ℝ (Fin 2)} (hω : ω ∈ normalArc k) {r : ℝ} (hr0 : 0 < r) (_hr1 : r ≤ 1) :
    ν (Metric.closedBall ω r) ≤ ENNReal.ofReal (2 * Fs * r ^ s) * ν (normalArc k) := by
  have h1Fs : 1 ≤ Fs := one_le_frostman_const hk hF
  rw [isAngularFrostman_iff] at hF
  rcases hF with ⟨hFs_pos, hcompl, _, _, hball⟩
  rcases lt_or_ge r (1 / 2) with hlt | hge
  · have hsub : Metric.closedBall ω r ⊆ Metric.ball ω (2 * r) := fun x hx ↦
      Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith))
    have h2s : (2 * r) ^ s ≤ 2 * r ^ s := by
      rw [Real.mul_rpow two_pos.le hr0.le]
      have h2 : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
      rw [Real.rpow_one] at h2
      exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hr0.le _)
    calc ν (Metric.closedBall ω r) ≤ ν (Metric.ball ω (2 * r)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (Fs * (2 * r) ^ s) * ν (normalArc k) :=
          hball ω hω (2 * r) (by linarith) (by linarith)
      _ ≤ ENNReal.ofReal (2 * Fs * r ^ s) * ν (normalArc k) := by
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
          nlinarith
  · have huniv : ν (Metric.closedBall ω r) ≤ ν (normalArc k) := by
      calc ν (Metric.closedBall ω r)
          ≤ ν (Metric.closedBall ω r ∩ normalArc k) +
              ν (Metric.closedBall ω r \ normalArc k) := measure_le_inter_add_sdiff _ _ _
        _ ≤ ν (normalArc k) + ν (normalArc k)ᶜ :=
            add_le_add (measure_mono Set.inter_subset_right)
              (measure_mono fun _ (h : _ ∈ Metric.closedBall ω r \ normalArc k) ↦ h.2)
        _ = ν (normalArc k) := by rw [hcompl, add_zero]
    have hrs : (1 / 2 : ℝ) ≤ r ^ s := by
      calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2 : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hs1
        _ ≤ r ^ s := Real.rpow_le_rpow (by positivity) hge hs0.le
    have hge1 : 1 ≤ 2 * Fs * r ^ s := by nlinarith
    calc ν (Metric.closedBall ω r) ≤ 1 * ν (normalArc k) := by rw [one_mul]; exact huniv
      _ ≤ ENNReal.ofReal (2 * Fs * r ^ s) * ν (normalArc k) :=
          mul_le_mul_of_nonneg_right
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hge1) bot_le

private lemma frostman_sublevelArc_le {k s Fs R r : ℝ} (hk : 3 ≤ k) (hs0 : 0 < s) (hs1 : s ≤ 1)
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} (hF : IsAngularFrostman k s Fs ν) :
    ν (sublevelArc k R r) ≤
      ENNReal.ofReal (2 * min 1 (Fs * (sublevelDiam k R r) ^ s)) * ν (normalArc k) := by
  have h1Fs : 1 ≤ Fs := one_le_frostman_const hk hF
  have hsub_arc := sublevelArc_subset_normalArc k R r
  have hle_tot : ν (sublevelArc k R r) ≤ ENNReal.ofReal 2 * ν (normalArc k) := by
    calc ν (sublevelArc k R r) ≤ 1 * ν (normalArc k) := by
          rw [one_mul]; exact measure_mono hsub_arc
      _ ≤ ENNReal.ofReal 2 * ν (normalArc k) :=
          mul_le_mul_of_nonneg_right
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)) bot_le
  set L := sublevelDiam k R r
  have hL_nn : 0 ≤ L := by
    rw [show L = sublevelDiam k R r from rfl, sublevelDiam_def]; exact Metric.diam_nonneg
  have hle_L : ν (sublevelArc k R r) ≤ ENNReal.ofReal (2 * (Fs * L ^ s)) * ν (normalArc k) := by
    rcases (sublevelArc k R r).eq_empty_or_nonempty with hemp | ⟨ω₀, hω₀⟩
    · rw [hemp, measure_empty]; exact bot_le
    · have hω₀_arc : ω₀ ∈ normalArc k := hsub_arc hω₀
      have hbdd : Bornology.IsBounded (sublevelArc k R r) :=
        (isCompact_normalArc hk).isBounded.subset hsub_arc
      have hsub_cb : sublevelArc k R r ⊆ Metric.closedBall ω₀ L := fun ω hω ↦
        Metric.mem_closedBall.mpr (Metric.dist_le_diam_of_mem hbdd hω hω₀)
      rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
      · rw [← hL0, Real.zero_rpow hs0.ne', mul_zero, mul_zero, ENNReal.ofReal_zero, zero_mul]
        rw [isAngularFrostman_iff] at hF
        rcases hF with ⟨hFs_pos, _, hν_pos, hν_fin, hball⟩
        by_contra hne0
        have hpos_sub : 0 < ν (sublevelArc k R r) := not_le.mp hne0
        have hfin_sub : ν (sublevelArc k R r) ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono hsub_arc) (lt_top_iff_ne_top.mpr hν_fin)).ne
        set δ := (ν (sublevelArc k R r)).toReal
        have hδ_pos : 0 < δ := ENNReal.toReal_pos hpos_sub.ne' hfin_sub
        set M := (ν (normalArc k)).toReal
        have hM_pos : 0 < M := ENNReal.toReal_pos hν_pos.ne' hν_fin
        set ε := min 1 ((δ / (2 * Fs * M)) ^ (1 / s))
        have hε_pos : 0 < ε := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
        have hε_le1 : ε ≤ 1 := min_le_left _ _
        have hsub_ε : sublevelArc k R r ⊆ Metric.ball ω₀ ε := fun ω hω ↦ by
          have hd : dist ω ω₀ ≤ 0 := hL0 ▸ Metric.mem_closedBall.mp (hsub_cb hω)
          exact Metric.mem_ball.mpr (lt_of_le_of_lt hd hε_pos)
        have hm_le : ν (sublevelArc k R r) ≤ ENNReal.ofReal (Fs * ε ^ s) * ν (normalArc k) :=
          (measure_mono hsub_ε).trans (hball ω₀ hω₀_arc ε hε_pos hε_le1)
        have htr := (ENNReal.toReal_le_toReal hfin_sub
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν_fin)).mpr hm_le
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
        have hεs_le : ε ^ s ≤ δ / (2 * Fs * M) := by
          calc ε ^ s ≤ ((δ / (2 * Fs * M)) ^ (1 / s)) ^ s :=
                Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hs0.le
            _ = δ / (2 * Fs * M) := by
                rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one]
        have hprod_le : Fs * ε ^ s * M ≤ δ / 2 := by
          calc Fs * ε ^ s * M ≤ Fs * (δ / (2 * Fs * M)) * M :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεs_le hFs_pos.le) hM_pos.le
            _ = δ / 2 := by field_simp
        dsimp [δ, M] at hprod_le
        linarith
      · rcases le_or_gt L 1 with hL_le1 | hL_gt1
        · exact (measure_mono hsub_cb).trans
            (by rw [show 2 * (Fs * L ^ s) = 2 * Fs * L ^ s by ring]
                exact frostman_closedBall_le hk hs0 hs1 hF hω₀_arc hL_pos hL_le1)
        · have hLs_ge1 : 1 ≤ L ^ s := Real.one_le_rpow hL_gt1.le hs0.le
          have hge2 : 2 ≤ 2 * (Fs * L ^ s) := by nlinarith
          exact hle_tot.trans
            (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hge2) bot_le)
  rcases le_total 1 (Fs * L ^ s) with h1 | h2
  · rw [min_eq_left h1, mul_one]; exact hle_tot
  · rw [min_eq_right h2]; exact hle_L

/-- Equation `eq:frostman-P-bound` (`50_multiscale_frostman_RGM-EN.tex:365-369`):
for $k \ge 3$, $0 < s \le 1$, $R > 0$, $0 < r \le 1$, and `IsAngularFrostman k s Fs ν`,
$P_R(r; \nu) \le 4 F_s \nu(\Omega_k)^2 r^s \min\{1, F_s L_R(r)^s\}$. -/
theorem frostman_pairMass_le {k s Fs R r : ℝ} (hk : 3 ≤ k) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hR : 0 < R) (hr0 : 0 < r) (hr1 : r ≤ 1)
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} (hF : IsAngularFrostman k s Fs ν) :
    pairMass k R r ν ≤
      ENNReal.ofReal
        (4 * Fs * (ν (normalArc k)).toReal ^ 2 * r ^ s *
          min 1 (Fs * (sublevelDiam k R r) ^ s)) := by
  have hF_raw := hF
  rw [isAngularFrostman_iff] at hF_raw
  rcases hF_raw with ⟨hFs_pos, _, _, hν_fin, _⟩
  rw [pairMass_eq_setLIntegral hk hR hν_fin]
  have hpw : ∀ ω ∈ sublevelArc k R r,
      ν (Metric.closedBall ω r ∩ sublevelArc k R r) ≤
        ENNReal.ofReal (2 * Fs * r ^ s) * ν (normalArc k) := fun ω hω ↦
    (measure_mono Set.inter_subset_left).trans
      (frostman_closedBall_le hk hs0 hs1 hF (sublevelArc_subset_normalArc k R r hω) hr0 hr1)
  have hsub_bd := frostman_sublevelArc_le (R := R) (r := r) hk hs0 hs1 hF
  have hmin_nn : 0 ≤ min 1 (Fs * (sublevelDiam k R r) ^ s) :=
    le_min zero_le_one (mul_nonneg hFs_pos.le (Real.rpow_nonneg Metric.diam_nonneg _))
  calc ∫⁻ ω in sublevelArc k R r, ν (Metric.closedBall ω r ∩ sublevelArc k R r) ∂ν
      ≤ ∫⁻ _ω in sublevelArc k R r,
          (ENNReal.ofReal (2 * Fs * r ^ s) * ν (normalArc k)) ∂ν :=
        setLIntegral_mono' (measurableSet_sublevelArc hk hR) hpw
    _ = (ENNReal.ofReal (2 * Fs * r ^ s) * ν (normalArc k)) * ν (sublevelArc k R r) :=
        setLIntegral_const _ _
    _ ≤ (ENNReal.ofReal (2 * Fs * r ^ s) * ν (normalArc k)) *
          (ENNReal.ofReal (2 * min 1 (Fs * (sublevelDiam k R r) ^ s)) * ν (normalArc k)) :=
        mul_le_mul_of_nonneg_left hsub_bd bot_le
    _ = ENNReal.ofReal
          (4 * Fs * (ν (normalArc k)).toReal ^ 2 * r ^ s *
            min 1 (Fs * (sublevelDiam k R r) ^ s)) := by
        set M := (ν (normalArc k)).toReal
        have hν_of : ν (normalArc k) = ENNReal.ofReal M := (ENNReal.ofReal_toReal hν_fin).symm
        rw [hν_of, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (mul_nonneg two_pos.le hmin_nn),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-! ### 3. Phase-Transition Upper Bound (`thm:frostman-phase`) -/

private lemma geom_sum_le_inv_one_sub {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, θ ^ i ≤ (1 - θ)⁻¹ := by
  have htel : (1 - θ) * ∑ i ∈ Finset.range n, θ ^ i = 1 - θ ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hpos : 0 < 1 - θ := sub_pos.mpr h1
  have hle1 : (1 - θ) * ∑ i ∈ Finset.range n, θ ^ i ≤ 1 := by
    rw [htel]; linarith [pow_nonneg h0 n]
  calc ∑ i ∈ Finset.range n, θ ^ i
      = ((1 - θ) * ∑ i ∈ Finset.range n, θ ^ i) * (1 - θ)⁻¹ := by field_simp
    _ ≤ 1 * (1 - θ)⁻¹ := mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr hpos.le)
    _ = (1 - θ)⁻¹ := one_mul _

private lemma sum_le_geom_of_le_max {S : Finset ℕ} {g : ℕ → ℝ} {A θ : ℝ} {j_max : ℕ}
    (hA : 0 ≤ A) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hle_max : ∀ j ∈ S, j ≤ j_max)
    (hg : ∀ j ∈ S, g j ≤ A * θ ^ (j_max - j)) :
    ∑ j ∈ S, g j ≤ A * (1 - θ)⁻¹ := by
  have hsub : S ⊆ Finset.range (j_max + 1) := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_max j hj))
  calc ∑ j ∈ S, g j
      ≤ ∑ j ∈ S, A * θ ^ (j_max - j) := Finset.sum_le_sum hg
    _ ≤ ∑ j ∈ Finset.range (j_max + 1), A * θ ^ (j_max - j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ mul_nonneg hA (pow_nonneg hθ0 _)
    _ = A * ∑ m ∈ Finset.range (j_max + 1), θ ^ m := by
        rw [← Finset.mul_sum, ← Finset.sum_range_reflect (fun m ↦ θ ^ m) (j_max + 1)]
        congr 1
    _ ≤ A * (1 - θ)⁻¹ := mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hθ0 hθ1 _) hA

private lemma sum_le_geom_of_min_le {S : Finset ℕ} {g : ℕ → ℝ} {A θ : ℝ} {j_min J : ℕ}
    (hA : 0 ≤ A) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hmin_le : ∀ j ∈ S, j_min ≤ j ∧ j ≤ J)
    (hg : ∀ j ∈ S, g j ≤ A * θ ^ (j - j_min)) :
    ∑ j ∈ S, g j ≤ A * (1 - θ)⁻¹ := by
  have hinj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ - j_min = j₂ - j_min → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := (hmin_le j₁ hj₁).1
    have h2 := (hmin_le j₂ hj₂).1
    omega
  have himg_sub : S.image (fun j ↦ j - j_min) ⊆ Finset.range (J + 1) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le_of_le_add
      ((hmin_le j hj).2.trans (Nat.le_add_right J j_min))))
  calc ∑ j ∈ S, g j
      ≤ ∑ j ∈ S, A * θ ^ (j - j_min) := Finset.sum_le_sum hg
    _ = A * ∑ j ∈ S, θ ^ (j - j_min) := (Finset.mul_sum _ _ _).symm
    _ = A * ∑ m ∈ S.image (fun j ↦ j - j_min), θ ^ m := by
        rw [Finset.sum_image hinj]
    _ ≤ A * ∑ m ∈ Finset.range (J + 1), θ ^ m :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ pow_nonneg hθ0 _) hA
    _ ≤ A * (1 - θ)⁻¹ := mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hθ0 hθ1 _) hA

/-- Theorem `thm:frostman-phase` (`50_multiscale_frostman_RGM-EN.tex:401-415`, Frostman energy
bounds): for real $k \ge 3$ and $0 < s \le 1$, there exists $C_{k, s} > 0$ depending only on
$(k, s)$ such that for all $R \ge 1$, $F_s > 0$, and `IsAngularFrostman k s Fs ν`,
$\frac{\mathcal{I}_R(\nu)}{\nu(\Omega_k)^2} \le C_{k, s} F_s^2 \Phi_{k, s}(R)$. -/
theorem frostman_phase {k s : ℝ} (hk : 3 ≤ k) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ C_phase > 0, ∀ {R Fs : ℝ}, 1 ≤ R →
      ∀ {ν : Measure (EuclideanSpace ℝ (Fin 2))}, IsAngularFrostman k s Fs ν →
      (intrinsicEnergy k R ν).toReal / (ν (normalArc k)).toReal ^ 2 ≤
        C_phase * Fs ^ 2 * frostmanGrowth k s R := by
  obtain ⟨_, c₂, _, hc₂, hprof⟩ := intrinsicEnergy_dyadic_profile hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K_sc := 3 + (Real.log 2)⁻¹
  have hK_sc_pos : 0 < K_sc := by positivity
  set a_k := 2 * (k - 1) / (k - 2)
  have hk2_pos : 0 < k - 2 := by linarith
  have ha_k_pos : 0 < a_k := div_pos (by linarith) hk2_pos
  have h1a_eq : 1 + a_k = (3 * k - 4) / (k - 2) := by
    dsimp [a_k]; rw [one_add_div hk2_pos.ne']; congr 1; ring
  have hsc_pos : 0 < criticalFrostmanExp k := by
    rw [criticalFrostmanExp_def]; exact div_pos hk2_pos (by linarith)
  have hsc_lt1 : criticalFrostmanExp k < 1 := by
    rw [criticalFrostmanExp_def, div_lt_one (by linarith)]; linarith
  set α := s * (1 + a_k) - 1
  have hα_iff_lt : s < criticalFrostmanExp k ↔ α < 0 := by
    dsimp [α]; rw [h1a_eq, criticalFrostmanExp_def]
    constructor <;> intro h
    · have := (lt_div_iff₀ (by linarith : 0 < 3 * k - 4)).mp h
      have h2 := (div_lt_one hk2_pos).mpr (by linarith : s * (3 * k - 4) < k - 2)
      linarith [show s * ((3 * k - 4) / (k - 2)) = s * (3 * k - 4) / (k - 2) by ring]
    · rw [lt_div_iff₀ (by linarith : 0 < 3 * k - 4)]
      have h2 : s * (3 * k - 4) / (k - 2) < 1 := by
        linarith [show s * ((3 * k - 4) / (k - 2)) = s * (3 * k - 4) / (k - 2) by ring]
      exact (div_lt_one hk2_pos).mp h2
  have hα_iff_eq : s = criticalFrostmanExp k ↔ α = 0 := by
    dsimp [α]; rw [h1a_eq, criticalFrostmanExp_def]
    have h3k_ne : 3 * k - 4 ≠ 0 := by linarith
    constructor <;> intro h
    · rw [h, ← mul_div_assoc, div_mul_cancel₀ _ h3k_ne, div_self hk2_pos.ne', sub_self]
    · have h1 : s * (3 * k - 4) / (k - 2) = 1 := by
        linarith [show s * ((3 * k - 4) / (k - 2)) = s * (3 * k - 4) / (k - 2) by ring]
      have h2 : s * (3 * k - 4) = k - 2 := (div_eq_one_iff_eq hk2_pos.ne').mp h1
      exact eq_div_of_mul_eq h3k_ne h2
  -- Split into `s = 1` vs `s < 1`
  rcases eq_or_lt_of_le hs1 with rfl | hs_lt1
  · -- Endpoint `s = 1`
    refine ⟨c₂ * (1 + 4 * K_sc), by positivity, fun {R Fs} hR {ν} hF ↦ ?_⟩
    have hRpos : 0 < R := by linarith
    have h1Fs : 1 ≤ Fs := one_le_frostman_const hk hF
    have hFs_sq_ge1 : 1 ≤ Fs ^ 2 := one_le_pow₀ h1Fs
    have hF_raw := hF
    rw [isAngularFrostman_iff] at hF_raw
    rcases hF_raw with ⟨hFs_pos, _, hν_pos, hν_fin, _⟩
    set M := (ν (normalArc k)).toReal
    have hM_pos : 0 < M := ENNReal.toReal_pos hν_pos.ne' hν_fin
    have hqj_le : ∀ j ∈ Finset.range (dyadicScaleMax k R + 1),
        normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν ≤ 4 * Fs ^ 2 := by
      intro j _
      set rj := (2 : ℝ) ^ (-(j : ℝ))
      have hrj_pos : 0 < rj := Real.rpow_pos_of_pos two_pos _
      have hrj_le1 : rj ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (neg_nonpos.mpr (Nat.cast_nonneg _))
      have hp := frostman_pairMass_le hk zero_lt_one le_rfl hRpos hrj_pos hrj_le1 hF
      have hp_fin : pairMass k R rj ν ≠ ⊤ :=
        (lt_of_le_of_lt (pairMass_le_sq hk hRpos hν_fin)
          (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr hν_fin))).ne
      have htr := (ENNReal.toReal_le_toReal hp_fin ENNReal.ofReal_ne_top).mpr hp
      have hmin_le1 : min 1 (Fs * (sublevelDiam k R rj) ^ (1 : ℝ)) ≤ 1 := min_le_left _ _
      have hmin_nn : 0 ≤ min 1 (Fs * (sublevelDiam k R rj) ^ (1 : ℝ)) :=
        le_min zero_le_one (mul_nonneg hFs_pos.le (Real.rpow_nonneg Metric.diam_nonneg _))
      rw [ENNReal.toReal_ofReal (by positivity), Real.rpow_one] at htr
      rw [normPairMass_def]
      refine (div_le_iff₀ (mul_pos (sq_pos_of_pos hM_pos) hrj_pos)).mpr ?_
      have h1 : 4 * Fs * M ^ 2 * rj * min 1 (Fs * (sublevelDiam k R rj) ^ (1 : ℝ)) ≤
          4 * Fs * M ^ 2 * rj :=
        mul_le_of_le_one_right (by positivity) hmin_le1
      have hFs_le_sq : Fs ≤ Fs ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hFs_pos.le h1Fs
      have h2 : 4 * Fs * M ^ 2 * rj ≤ 4 * Fs ^ 2 * (M ^ 2 * rj) := by
        calc 4 * Fs * M ^ 2 * rj = (4 * M ^ 2 * rj) * Fs := by ring
          _ ≤ (4 * M ^ 2 * rj) * Fs ^ 2 := mul_le_mul_of_nonneg_left hFs_le_sq (by positivity)
          _ = 4 * Fs ^ 2 * (M ^ 2 * rj) := by ring
      dsimp [M] at h1 h2
      linarith
    have hsum_le : (∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
        normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) ≤
        4 * K_sc * Fs ^ 2 * (1 + Real.log R) := by
      calc ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
              normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν
          ≤ ∑ _j ∈ Finset.range (dyadicScaleMax k R + 1), (4 * Fs ^ 2) :=
            Finset.sum_le_sum hqj_le
        _ = ((dyadicScaleMax k R : ℝ) + 1) * (4 * Fs ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        _ ≤ (K_sc * (1 + Real.log R)) * (4 * Fs ^ 2) :=
            mul_le_mul_of_nonneg_right (dyadicScaleMax_bounds hk hR).2.2 (by positivity)
        _ = 4 * K_sc * Fs ^ 2 * (1 + Real.log R) := by ring
    have hfg : frostmanGrowth k 1 R = 1 + Real.log R := by
      simp only [frostmanGrowth_def, not_lt_of_ge hsc_lt1.le, hsc_lt1.ne', lt_irrefl, ↓reduceIte]
    have hlog_ge1 : 1 ≤ 1 + Real.log R := by linarith [Real.log_nonneg hR]
    have h1_le : 1 ≤ Fs ^ 2 * (1 + Real.log R) := one_le_mul_of_one_le_of_one_le hFs_sq_ge1 hlog_ge1
    rw [hfg]
    calc (intrinsicEnergy k R ν).toReal / M ^ 2
        ≤ c₂ * (1 + ∑ j ∈ Finset.range (dyadicScaleMax k R + 1),
            normPairMass k R ((2 : ℝ) ^ (-(j : ℝ))) ν) := (hprof hR hν_pos hν_fin).2
      _ ≤ c₂ * (Fs ^ 2 * (1 + Real.log R) + 4 * K_sc * Fs ^ 2 * (1 + Real.log R)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1_le hsum_le) hc₂.le
      _ = c₂ * (1 + 4 * K_sc) * Fs ^ 2 * (1 + Real.log R) := by ring
  · -- Sub-one exponent `0 < s < 1`
    set θ_nd := (2 : ℝ) ^ (s - 1)
    have hθ_nd_0 : 0 ≤ θ_nd := Real.rpow_nonneg two_pos.le _
    have hθ_nd_1 : θ_nd < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    set C_nd := 4 * (1 - θ_nd)⁻¹
    have hC_nd_pos : 0 < C_nd := mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr hθ_nd_1))
    set C_flat : ℝ :=
      if s < criticalFrostmanExp k then 4 * k * (1 - (2 : ℝ) ^ α)⁻¹
      else if s = criticalFrostmanExp k then 4 * k * K_sc
      else 4 * k * (2 : ℝ) ^ (k - 1) * (1 - (2 : ℝ) ^ (-α))⁻¹
    have hC_flat_pos : 0 < C_flat := by
      dsimp only [C_flat]
      split_ifs with hlt heq
      · have hα_neg : α < 0 := hα_iff_lt.mp hlt
        have h2α : (2 : ℝ) ^ α < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hα_neg
        exact mul_pos (by linarith) (inv_pos.mpr (sub_pos.mpr h2α))
      · exact mul_pos (by linarith) hK_sc_pos
      · have hα_pos : 0 < α := by
          rcases lt_trichotomy α 0 with h1 | h2 | h3
          · exact absurd (hα_iff_lt.mpr h1) hlt
          · exact absurd (hα_iff_eq.mpr h2) heq
          · exact h3
        have h2α : (2 : ℝ) ^ (-α) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
        exact mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos two_pos _))
          (inv_pos.mpr (sub_pos.mpr h2α))
    refine ⟨c₂ * (1 + C_nd + C_flat), by positivity, fun {R Fs} hR {ν} hF ↦ ?_⟩
    have hRpos : 0 < R := by linarith
    have h1Fs : 1 ≤ Fs := one_le_frostman_const hk hF
    have hFs_sq_ge1 : 1 ≤ Fs ^ 2 := one_le_pow₀ h1Fs
    have hFs_le_sq : Fs ≤ Fs ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left (lt_of_lt_of_le zero_lt_one h1Fs).le h1Fs
    have hF_raw := hF
    rw [isAngularFrostman_iff] at hF_raw
    rcases hF_raw with ⟨hFs_pos, _, hν_pos, hν_fin, _⟩
    set M := (ν (normalArc k)).toReal
    have hM_pos : 0 < M := ENNReal.toReal_pos hν_pos.ne' hν_fin
    set J := dyadicScaleMax k R
    set ρ₀ := frostmanRho0 k R
    set ρ₁ := frostmanRho1 k R
    have hρ := frostmanRho_bounds hk hR
    have hρ₀_pos : 0 < ρ₀ := hρ.1
    -- Split `Finset.range (J + 1)` into below `ρ₀`, flat `[ρ₀, ρ₁]`, and nondegenerate `> ρ₁`
    let r_fn : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-(j : ℝ))
    let S_all := Finset.range (J + 1)
    let S_lo := S_all.filter (fun j ↦ r_fn j < ρ₀)
    let S_flat := S_all.filter (fun j ↦ ρ₀ ≤ r_fn j ∧ r_fn j ≤ ρ₁)
    let S_nd := S_all.filter (fun j ↦ ρ₁ < r_fn j)
    have hS_lo_zero : ∑ j ∈ S_lo, normPairMass k R (r_fn j) ν = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hlt : r_fn j < ρ₀ := (Finset.mem_filter.mp hj).2
      have hemp : sublevelArc k R (r_fn j) = ∅ := sublevelArc_eq_empty_of_lt hk hR hlt
      rw [normPairMass_def, pairMass_eq_setLIntegral hk hRpos hν_fin, hemp,
        Measure.restrict_empty, lintegral_zero_measure, ENNReal.toReal_zero, zero_div]
    have hsplit_sum : (∑ j ∈ S_all, normPairMass k R (r_fn j) ν) ≤
        (∑ j ∈ S_flat, normPairMass k R (r_fn j) ν) +
          (∑ j ∈ S_nd, normPairMass k R (r_fn j) ν) := by
      have hcov : S_all ⊆ S_lo ∪ (S_flat ∪ S_nd) := fun j hj ↦ by
        simp only [Finset.mem_union, Finset.mem_filter, S_lo, S_flat, S_nd]
        rcases lt_or_ge (r_fn j) ρ₀ with h1 | h1
        · exact Or.inl ⟨hj, h1⟩
        · rcases le_or_gt (r_fn j) ρ₁ with h2 | h2
          · exact Or.inr (Or.inl ⟨hj, h1, h2⟩)
          · exact Or.inr (Or.inr ⟨hj, h2⟩)
      have hdisj_fn : Disjoint S_flat S_nd := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2]
      have hdisj_lo : Disjoint S_lo (S_flat ∪ S_nd) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        have hj_lo := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h2 with hfl | hnd
        · linarith [(Finset.mem_filter.mp hfl).2.1]
        · linarith [(Finset.mem_filter.mp hnd).2, hρ.2.1, hρ.2.2.1]
      calc ∑ j ∈ S_all, normPairMass k R (r_fn j) ν
          ≤ ∑ j ∈ S_lo ∪ (S_flat ∪ S_nd), normPairMass k R (r_fn j) ν :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov
              fun _ _ _ ↦ normPairMass_nonneg (Real.rpow_pos_of_pos two_pos _) ν
        _ = (∑ j ∈ S_lo, normPairMass k R (r_fn j) ν) +
              ((∑ j ∈ S_flat, normPairMass k R (r_fn j) ν) +
                (∑ j ∈ S_nd, normPairMass k R (r_fn j) ν)) := by
            rw [Finset.sum_union hdisj_lo, Finset.sum_union hdisj_fn]
        _ = (∑ j ∈ S_flat, normPairMass k R (r_fn j) ν) +
              (∑ j ∈ S_nd, normPairMass k R (r_fn j) ν) := by rw [hS_lo_zero, zero_add]
    -- Nondegenerate sum bound: `≤ C_nd * Fs ^ 2 * R ^ ((1 - s) / 2)`
    have hnd_bd : (∑ j ∈ S_nd, normPairMass k R (r_fn j) ν) ≤
        C_nd * Fs ^ 2 * R ^ ((1 - s) / 2) := by
      rcases S_nd.eq_empty_or_nonempty with hemp | hne
      · rw [hemp, Finset.sum_empty]; positivity
      · set j_max := S_nd.max' hne
        have hj_max_mem : j_max ∈ S_nd := S_nd.max'_mem hne
        have hr_max_gt : R ^ (-(1 / 2 : ℝ)) ≤ r_fn j_max :=
          hρ.2.2.1.trans (Finset.mem_filter.mp hj_max_mem).2.le
        have hpw_nd : ∀ j ∈ S_nd, normPairMass k R (r_fn j) ν ≤
            (4 * Fs ^ 2 * R ^ ((1 - s) / 2)) * θ_nd ^ (j_max - j) := by
          intro j hj
          have hj_le : j ≤ j_max := S_nd.le_max' j hj
          have hrj_pos : 0 < r_fn j := Real.rpow_pos_of_pos two_pos _
          have hrj_le1 : r_fn j ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
            (neg_nonpos.mpr (Nat.cast_nonneg _))
          have hp := frostman_pairMass_le hk hs0 hs1 hRpos hrj_pos hrj_le1 hF
          have hp_fin : pairMass k R (r_fn j) ν ≠ ⊤ :=
            (lt_of_le_of_lt (pairMass_le_sq hk hRpos hν_fin)
              (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr hν_fin))).ne
          have htr := (ENNReal.toReal_le_toReal hp_fin ENNReal.ofReal_ne_top).mpr hp
          have hmin_nn : 0 ≤ min 1 (Fs * (sublevelDiam k R (r_fn j)) ^ s) :=
            le_min zero_le_one (mul_nonneg hFs_pos.le (Real.rpow_nonneg Metric.diam_nonneg _))
          rw [ENNReal.toReal_ofReal (by positivity)] at htr
          have hq1 : normPairMass k R (r_fn j) ν ≤ 4 * Fs ^ 2 * (r_fn j) ^ (s - 1) := by
            rw [normPairMass_def, div_le_iff₀ (mul_pos (sq_pos_of_pos hM_pos) hrj_pos)]
            have hm1 : 4 * Fs * M ^ 2 * (r_fn j) ^ s *
                min 1 (Fs * (sublevelDiam k R (r_fn j)) ^ s) ≤
                4 * Fs ^ 2 * (r_fn j) ^ s * M ^ 2 := by
              have hle_min : min 1 (Fs * (sublevelDiam k R (r_fn j)) ^ s) ≤ 1 := min_le_left _ _
              have hstep1 : 4 * Fs * M ^ 2 * (r_fn j) ^ s *
                  min 1 (Fs * (sublevelDiam k R (r_fn j)) ^ s) ≤
                  4 * Fs * M ^ 2 * (r_fn j) ^ s :=
                mul_le_of_le_one_right (by positivity) hle_min
              have hstep2 : 4 * Fs * M ^ 2 * (r_fn j) ^ s ≤
                  4 * Fs ^ 2 * (r_fn j) ^ s * M ^ 2 := by
                calc 4 * Fs * M ^ 2 * (r_fn j) ^ s =
                      (4 * M ^ 2 * (r_fn j) ^ s) * Fs := by ring
                  _ ≤ (4 * M ^ 2 * (r_fn j) ^ s) * Fs ^ 2 :=
                      mul_le_mul_of_nonneg_left hFs_le_sq (by positivity)
                  _ = 4 * Fs ^ 2 * (r_fn j) ^ s * M ^ 2 := by ring
              exact hstep1.trans hstep2
            have hrpow_split : (r_fn j) ^ s = (r_fn j) ^ (s - 1) * r_fn j := by
              rw [← Real.rpow_add_one hrj_pos.ne', sub_add_cancel]
            dsimp [M] at hm1
            calc (pairMass k R (r_fn j) ν).toReal ≤ 4 * Fs ^ 2 * (r_fn j) ^ s * M ^ 2 :=
                  htr.trans hm1
              _ = 4 * Fs ^ 2 * (r_fn j) ^ (s - 1) * (M ^ 2 * r_fn j) := by
                  rw [hrpow_split]; ring
          have hr_rel : r_fn j = r_fn j_max * (2 : ℝ) ^ ((j_max - j : ℕ) : ℝ) := by
            dsimp [r_fn]
            rw [← Real.rpow_add two_pos, Nat.cast_sub hj_le]
            congr 1; ring
          have hr_pow_le : (r_fn j) ^ (s - 1) ≤ R ^ ((1 - s) / 2) * θ_nd ^ (j_max - j) := by
            have hrm_pos : 0 < r_fn j_max := Real.rpow_pos_of_pos two_pos _
            have h1 : (r_fn j_max) ^ (s - 1) ≤ R ^ ((1 - s) / 2) := by
              calc (r_fn j_max) ^ (s - 1)
                  ≤ (R ^ (-(1 / 2 : ℝ))) ^ (s - 1) :=
                    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hRpos _)
                      hr_max_gt (by linarith)
                _ = R ^ ((1 - s) / 2) := by
                    rw [← Real.rpow_mul hRpos.le]; congr 1; ring
            have h2 : ((2 : ℝ) ^ ((j_max - j : ℕ) : ℝ)) ^ (s - 1) = θ_nd ^ (j_max - j) := by
              dsimp [θ_nd]
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (s - 1)), ← Real.rpow_mul two_pos.le,
                ← Real.rpow_mul two_pos.le, mul_comm]
            rw [hr_rel, Real.mul_rpow hrm_pos.le (Real.rpow_nonneg two_pos.le _), h2]
            exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hθ_nd_0 _)
          calc normPairMass k R (r_fn j) ν ≤ 4 * Fs ^ 2 * (r_fn j) ^ (s - 1) := hq1
            _ ≤ 4 * Fs ^ 2 * (R ^ ((1 - s) / 2) * θ_nd ^ (j_max - j)) :=
                mul_le_mul_of_nonneg_left hr_pow_le (by positivity)
            _ = (4 * Fs ^ 2 * R ^ ((1 - s) / 2)) * θ_nd ^ (j_max - j) := by ring
        calc ∑ j ∈ S_nd, normPairMass k R (r_fn j) ν
            ≤ (4 * Fs ^ 2 * R ^ ((1 - s) / 2)) * (1 - θ_nd)⁻¹ :=
              sum_le_geom_of_le_max (by positivity) hθ_nd_0 hθ_nd_1
                (fun j hj ↦ S_nd.le_max' j hj) hpw_nd
          _ = C_nd * Fs ^ 2 * R ^ ((1 - s) / 2) := by dsimp [C_nd]; ring
    -- Pointwise flat bound on `S_flat`: `q_j ≤ 4 * k * Fs ^ 2 * ρ₀ ^ (2 * s - 1) * (r_j / ρ₀) ^ α`
    have hpw_flat : ∀ j ∈ S_flat, normPairMass k R (r_fn j) ν ≤
        4 * k * Fs ^ 2 * ρ₀ ^ (2 * s - 1) * (r_fn j / ρ₀) ^ α := by
      intro j hj
      have hj_flt := (Finset.mem_filter.mp hj).2
      have hrj_pos : 0 < r_fn j := Real.rpow_pos_of_pos two_pos _
      have hrj_le1 : r_fn j ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (neg_nonpos.mpr (Nat.cast_nonneg _))
      have hp := frostman_pairMass_le hk hs0 hs1 hRpos hrj_pos hrj_le1 hF
      have hp_fin : pairMass k R (r_fn j) ν ≠ ⊤ :=
        (lt_of_le_of_lt (pairMass_le_sq hk hRpos hν_fin)
          (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr hν_fin))).ne
      have htr := (ENNReal.toReal_le_toReal hp_fin ENNReal.ofReal_ne_top).mpr hp
      have hmin_nn : 0 ≤ min 1 (Fs * (sublevelDiam k R (r_fn j)) ^ s) :=
        le_min zero_le_one (mul_nonneg hFs_pos.le (Real.rpow_nonneg Metric.diam_nonneg _))
      rw [ENNReal.toReal_ofReal (by positivity)] at htr
      have hd_le := sublevelDiam_le hk hR hj_flt.1 hj_flt.2
      have hks_le : k ^ s ≤ k := by
        calc k ^ s ≤ k ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hs1
          _ = k := Real.rpow_one k
      have hLs_le : (sublevelDiam k R (r_fn j)) ^ s ≤
          k * ρ₀ ^ s * (r_fn j / ρ₀) ^ (s * a_k) := by
        have hrat_pos : 0 < r_fn j / ρ₀ := div_pos hrj_pos hρ₀_pos
        calc (sublevelDiam k R (r_fn j)) ^ s
            ≤ (k * ρ₀ * (r_fn j / ρ₀) ^ a_k) ^ s :=
              Real.rpow_le_rpow Metric.diam_nonneg hd_le hs0.le
          _ = k ^ s * ρ₀ ^ s * (r_fn j / ρ₀) ^ (s * a_k) := by
              rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hrat_pos.le _),
                Real.mul_rpow (by linarith) hρ₀_pos.le,
                ← Real.rpow_mul hrat_pos.le, mul_comm a_k s]
          _ ≤ k * ρ₀ ^ s * (r_fn j / ρ₀) ^ (s * a_k) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hks_le (Real.rpow_nonneg hρ₀_pos.le _))
                (Real.rpow_nonneg hrat_pos.le _)
      have hq1 : normPairMass k R (r_fn j) ν ≤
          4 * Fs ^ 2 * (r_fn j) ^ (s - 1) * (sublevelDiam k R (r_fn j)) ^ s := by
        rw [normPairMass_def, div_le_iff₀ (mul_pos (sq_pos_of_pos hM_pos) hrj_pos)]
        have hle_min : min 1 (Fs * (sublevelDiam k R (r_fn j)) ^ s) ≤
            Fs * (sublevelDiam k R (r_fn j)) ^ s := min_le_right _ _
        have hm1 : 4 * Fs * M ^ 2 * (r_fn j) ^ s *
            min 1 (Fs * (sublevelDiam k R (r_fn j)) ^ s) ≤
            4 * Fs ^ 2 * (r_fn j) ^ s * (sublevelDiam k R (r_fn j)) ^ s * M ^ 2 := by
          have := mul_le_mul_of_nonneg_left hle_min
            (by positivity : 0 ≤ 4 * Fs * M ^ 2 * (r_fn j) ^ s)
          linarith [show 4 * Fs * M ^ 2 * (r_fn j) ^ s *
              (Fs * (sublevelDiam k R (r_fn j)) ^ s) =
            4 * Fs ^ 2 * (r_fn j) ^ s * (sublevelDiam k R (r_fn j)) ^ s * M ^ 2 by ring]
        have hrpow_split : (r_fn j) ^ s = (r_fn j) ^ (s - 1) * r_fn j := by
          rw [← Real.rpow_add_one hrj_pos.ne', sub_add_cancel]
        dsimp [M] at hm1
        calc (pairMass k R (r_fn j) ν).toReal
            ≤ 4 * Fs ^ 2 * (r_fn j) ^ s * (sublevelDiam k R (r_fn j)) ^ s * M ^ 2 :=
              htr.trans hm1
          _ = 4 * Fs ^ 2 * (r_fn j) ^ (s - 1) * (sublevelDiam k R (r_fn j)) ^ s *
                (M ^ 2 * r_fn j) := by rw [hrpow_split]; ring
      have hrat_pos : 0 < r_fn j / ρ₀ := div_pos hrj_pos hρ₀_pos
      have hrj_fac : (r_fn j) ^ (s - 1) = ρ₀ ^ (s - 1) * (r_fn j / ρ₀) ^ (s - 1) := by
        rw [← Real.mul_rpow hρ₀_pos.le hrat_pos.le, mul_div_cancel₀ _ hρ₀_pos.ne']
      calc normPairMass k R (r_fn j) ν
          ≤ 4 * Fs ^ 2 * (r_fn j) ^ (s - 1) * (k * ρ₀ ^ s * (r_fn j / ρ₀) ^ (s * a_k)) :=
            hq1.trans (mul_le_mul_of_nonneg_left hLs_le (by positivity))
        _ = 4 * k * Fs ^ 2 * (ρ₀ ^ (s - 1) * ρ₀ ^ s) *
              ((r_fn j / ρ₀) ^ (s - 1) * (r_fn j / ρ₀) ^ (s * a_k)) := by
            rw [hrj_fac]; ring
        _ = 4 * k * Fs ^ 2 * ρ₀ ^ (2 * s - 1) * (r_fn j / ρ₀) ^ α := by
            rw [← Real.rpow_add hρ₀_pos, ← Real.rpow_add hrat_pos,
              show s - 1 + s = 2 * s - 1 by ring,
              show s - 1 + s * a_k = α by dsimp [α]; ring]
    have hρ₀_pow : ρ₀ ^ (2 * s - 1) = R ^ ((k - 1) / k * (1 - 2 * s)) := by
      dsimp [ρ₀]; rw [frostmanRho0_def, ← Real.rpow_mul hRpos.le]; congr 1; ring
    -- Combine flat + nondegenerate + macroscopic in the three sub-regimes of `0 < s < 1`
    have hfg_ge1 : 1 ≤ frostmanGrowth k s R := by
      rw [frostmanGrowth_def]
      split_ifs with hlt heq
      · have hexp_nn : 0 ≤ (k - 1) / k * (1 - 2 * s) := by
          have hs_lt_half : s < 1 / 2 := lt_trans hlt (by
            rw [criticalFrostmanExp_def, div_lt_div_iff₀ (by linarith) two_pos]; linarith)
          exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
        exact Real.one_le_rpow hR hexp_nn
      · exact one_le_mul_of_one_le_of_one_le
          (Real.one_le_rpow hR (div_nonneg (by linarith) (by linarith)))
          (by linarith [Real.log_nonneg hR])
      · exact Real.one_le_rpow hR (div_nonneg (by linarith) two_pos.le)
    have hnd_le_fg : R ^ ((1 - s) / 2) ≤ frostmanGrowth k s R := by
      have hexp_sub : s < criticalFrostmanExp k →
          (1 - s) / 2 ≤ (k - 1) / k * (1 - 2 * s) := by
        intro hlt
        rw [criticalFrostmanExp_def, lt_div_iff₀ (by linarith : 0 < 3 * k - 4)] at hlt
        have hk_pos : 0 < k := by linarith
        rw [div_le_iff₀ two_pos,
          show (k - 1) / k * (1 - 2 * s) * 2 = (2 * (k - 1) * (1 - 2 * s)) / k by ring,
          le_div_iff₀ hk_pos]
        have hlin : (3 * k - 4) * s < k - 2 := by linarith
        have hdiff : 2 * (k - 1) * (1 - 2 * s) - (1 - s) * k =
            (k - 2) - (3 * k - 4) * s := by ring
        linarith
      rw [frostmanGrowth_def]
      split_ifs with hlt heq
      · exact Real.rpow_le_rpow_of_exponent_le hR (hexp_sub hlt)
      · rw [heq]
        have hexp_eq : (1 - criticalFrostmanExp k) / 2 = (k - 1) / (3 * k - 4) := by
          rw [criticalFrostmanExp_def, sub_div' (by linarith : 3 * k - 4 ≠ 0), div_div]
          exact (div_eq_div_iff (by linarith) (by linarith)).mpr (by ring)
        rw [hexp_eq]
        exact le_mul_of_one_le_right (Real.rpow_nonneg hRpos.le _)
          (by linarith [Real.log_nonneg hR])
      · exact le_rfl
    have hflat_bd : (∑ j ∈ S_flat, normPairMass k R (r_fn j) ν) ≤
        C_flat * Fs ^ 2 * frostmanGrowth k s R := by
      rw [frostmanGrowth_def]
      dsimp only [C_flat]
      split_ifs with hlt heq
      · -- `0 < s < s_c(k)`: `α < 0`
        have hα_neg : α < 0 := hα_iff_lt.mp hlt
        set θ_f := (2 : ℝ) ^ α
        have hθ_f_0 : 0 ≤ θ_f := Real.rpow_nonneg two_pos.le _
        have hθ_f_1 : θ_f < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hα_neg
        rcases S_flat.eq_empty_or_nonempty with hemp | hne
        · rw [hemp, Finset.sum_empty]
          exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
            (inv_nonneg.mpr (sub_nonneg.mpr hθ_f_1.le))) (sq_nonneg _))
            (Real.rpow_nonneg hRpos.le _)
        · set j_max := S_flat.max' hne
          have hr_max_ge : ρ₀ ≤ r_fn j_max := (Finset.mem_filter.mp (S_flat.max'_mem hne)).2.1
          have hpw_f : ∀ j ∈ S_flat, normPairMass k R (r_fn j) ν ≤
              (4 * k * Fs ^ 2 * R ^ ((k - 1) / k * (1 - 2 * s))) * θ_f ^ (j_max - j) := by
            intro j hj
            have hj_le : j ≤ j_max := S_flat.le_max' j hj
            have hr_rel : r_fn j / ρ₀ =
                (r_fn j_max / ρ₀) * (2 : ℝ) ^ ((j_max - j : ℕ) : ℝ) := by
              dsimp [r_fn]
              rw [div_mul_eq_mul_div, ← Real.rpow_add two_pos, Nat.cast_sub hj_le]
              congr 2; ring
            have hrat_ge : (2 : ℝ) ^ ((j_max - j : ℕ) : ℝ) ≤ r_fn j / ρ₀ := by
              rw [hr_rel]
              exact le_mul_of_one_le_left (Real.rpow_nonneg two_pos.le _)
                ((one_le_div hρ₀_pos).mpr hr_max_ge)
            have hpow_le : (r_fn j / ρ₀) ^ α ≤ θ_f ^ (j_max - j) := by
              calc (r_fn j / ρ₀) ^ α
                  ≤ ((2 : ℝ) ^ ((j_max - j : ℕ) : ℝ)) ^ α :=
                    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos two_pos _) hrat_ge hα_neg.le
                _ = θ_f ^ (j_max - j) := by
                    dsimp [θ_f]
                    rw [← Real.rpow_natCast ((2 : ℝ) ^ α), ← Real.rpow_mul two_pos.le,
                      ← Real.rpow_mul two_pos.le, mul_comm]
            calc normPairMass k R (r_fn j) ν
                ≤ 4 * k * Fs ^ 2 * ρ₀ ^ (2 * s - 1) * (r_fn j / ρ₀) ^ α := hpw_flat j hj
              _ ≤ 4 * k * Fs ^ 2 * ρ₀ ^ (2 * s - 1) * θ_f ^ (j_max - j) :=
                  mul_le_mul_of_nonneg_left hpow_le (by positivity)
              _ = (4 * k * Fs ^ 2 * R ^ ((k - 1) / k * (1 - 2 * s))) * θ_f ^ (j_max - j) := by
                  rw [hρ₀_pow]
          calc ∑ j ∈ S_flat, normPairMass k R (r_fn j) ν
              ≤ (4 * k * Fs ^ 2 * R ^ ((k - 1) / k * (1 - 2 * s))) * (1 - θ_f)⁻¹ :=
                sum_le_geom_of_le_max (by positivity) hθ_f_0 hθ_f_1
                  (fun j hj ↦ S_flat.le_max' j hj) hpw_f
            _ = 4 * k * (1 - θ_f)⁻¹ * Fs ^ 2 * R ^ ((k - 1) / k * (1 - 2 * s)) := by ring
      · -- `s = s_c(k)`: `α = 0`
        have hα0 : α = 0 := hα_iff_eq.mp heq
        have hexp_eq : (k - 1) / k * (1 - 2 * s) = (k - 1) / (3 * k - 4) := by
          have hsub_eq : 1 - 2 * ((k - 2) / (3 * k - 4)) = k / (3 * k - 4) := by
            rw [mul_div_assoc', sub_div' (by linarith : 3 * k - 4 ≠ 0)]; congr 1; ring
          rw [heq, criticalFrostmanExp_def, hsub_eq, div_mul_div_cancel₀ (by linarith : k ≠ 0)]
        have hcard_le : (S_flat.card : ℝ) ≤ K_sc * (1 + Real.log R) := by
          have h1 : (S_flat.card : ℝ) ≤ (J : ℝ) + 1 := by
            have hle_c : S_flat.card ≤ S_all.card := Finset.card_filter_le _ _
            rw [Finset.card_range] at hle_c
            exact_mod_cast hle_c
          exact h1.trans (dyadicScaleMax_bounds hk hR).2.2
        calc ∑ j ∈ S_flat, normPairMass k R (r_fn j) ν
            ≤ ∑ _j ∈ S_flat, (4 * k * Fs ^ 2 * R ^ ((k - 1) / (3 * k - 4))) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hp := hpw_flat j hj
              rwa [hα0, Real.rpow_zero, mul_one, hρ₀_pow, hexp_eq] at hp
          _ = (S_flat.card : ℝ) * (4 * k * Fs ^ 2 * R ^ ((k - 1) / (3 * k - 4))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K_sc * (1 + Real.log R)) * (4 * k * Fs ^ 2 * R ^ ((k - 1) / (3 * k - 4))) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = 4 * k * K_sc * Fs ^ 2 * (R ^ ((k - 1) / (3 * k - 4)) * (1 + Real.log R)) := by ring
      · -- `s_c(k) < s < 1`: `α > 0`
        have hα_pos : 0 < α := by
          rcases lt_trichotomy α 0 with h1 | h2 | h3
          · exact absurd (hα_iff_lt.mpr h1) hlt
          · exact absurd (hα_iff_eq.mpr h2) heq
          · exact h3
        set θ_f := (2 : ℝ) ^ (-α)
        have hθ_f_0 : 0 ≤ θ_f := Real.rpow_nonneg two_pos.le _
        have hθ_f_1 : θ_f < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
        rcases S_flat.eq_empty_or_nonempty with hemp | hne
        · rw [hemp, Finset.sum_empty]
          exact mul_nonneg (mul_nonneg (mul_nonneg
            (mul_nonneg (by linarith) (Real.rpow_nonneg two_pos.le _))
            (inv_nonneg.mpr (sub_nonneg.mpr hθ_f_1.le))) (sq_nonneg _))
            (Real.rpow_nonneg hRpos.le _)
        · set j_min := S_flat.min' hne
          have hr_min_le : r_fn j_min ≤ ρ₁ := (Finset.mem_filter.mp (S_flat.min'_mem hne)).2.2
          have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le (Real.rpow_pos_of_pos hRpos _) hρ.2.2.1
          have htop_prod : ρ₀ ^ (2 * s - 1) * (ρ₁ / ρ₀) ^ α ≤
              (2 : ℝ) ^ (k - 1) * R ^ ((1 - s) / 2) := by
            have hrat₁_pos : 0 < ρ₁ / ρ₀ := div_pos hρ₁_pos hρ₀_pos
            have hrew : ρ₀ ^ (2 * s - 1) * (ρ₁ / ρ₀) ^ α =
                ρ₁ ^ (s - 1) * (ρ₀ * (ρ₁ / ρ₀) ^ a_k) ^ s := by
              have hρ₁_fac : ρ₁ ^ (s - 1) = ρ₀ ^ (s - 1) * (ρ₁ / ρ₀) ^ (s - 1) := by
                rw [← Real.mul_rpow hρ₀_pos.le hrat₁_pos.le, mul_div_cancel₀ _ hρ₀_pos.ne']
              rw [hρ₁_fac, Real.mul_rpow hρ₀_pos.le (Real.rpow_nonneg hrat₁_pos.le _),
                ← Real.rpow_mul hrat₁_pos.le, mul_comm a_k s,
                show ρ₀ ^ (s - 1) * (ρ₁ / ρ₀) ^ (s - 1) * (ρ₀ ^ s * (ρ₁ / ρ₀) ^ (s * a_k)) =
                  (ρ₀ ^ (s - 1) * ρ₀ ^ s) * ((ρ₁ / ρ₀) ^ (s - 1) * (ρ₁ / ρ₀) ^ (s * a_k)) by ring,
                ← Real.rpow_add hρ₀_pos, ← Real.rpow_add hrat₁_pos,
                show s - 1 + s = 2 * s - 1 by ring,
                show s - 1 + s * a_k = α by dsimp [α]; ring]
            have hρ₁_s1 : ρ₁ ^ (s - 1) ≤ R ^ ((1 - s) / 2) := by
              calc ρ₁ ^ (s - 1) ≤ (R ^ (-(1 / 2 : ℝ))) ^ (s - 1) :=
                    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hRpos _)
                      hρ.2.2.1 (by linarith)
                _ = R ^ ((1 - s) / 2) := by rw [← Real.rpow_mul hRpos.le]; congr 1; ring
            have hL1_le : ρ₀ * (ρ₁ / ρ₀) ^ a_k ≤ (2 : ℝ) ^ (k - 1) := by
              have hrat_ub : ρ₁ / ρ₀ ≤ (2 : ℝ) ^ ((k - 2) / 2) * R ^ ((k - 2) / (2 * k)) := by
                rw [div_le_iff₀ hρ₀_pos]
                calc ρ₁ ≤ (2 : ℝ) ^ ((k - 2) / 2) * R ^ (-(1 / 2 : ℝ)) := hρ.2.2.2.1
                  _ = (2 : ℝ) ^ ((k - 2) / 2) * R ^ ((k - 2) / (2 * k)) * ρ₀ := by
                      dsimp [ρ₀]; rw [frostmanRho0_def, mul_assoc, ← Real.rpow_add hRpos]
                      congr 2
                      have hk_ne : k ≠ 0 := by linarith
                      rw [← sub_eq_add_neg, div_sub_div _ _ (mul_ne_zero two_pos.ne' hk_ne) hk_ne,
                        show -(1 / 2 : ℝ) = (-1) / 2 by norm_num]
                      exact (div_eq_div_iff two_pos.ne'
                        (mul_ne_zero (mul_ne_zero two_pos.ne' hk_ne) hk_ne)).mpr (by ring)
              calc ρ₀ * (ρ₁ / ρ₀) ^ a_k
                  ≤ ρ₀ * ((2 : ℝ) ^ ((k - 2) / 2) * R ^ ((k - 2) / (2 * k))) ^ a_k :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow hrat₁_pos.le hrat_ub ha_k_pos.le) hρ₀_pos.le
                _ = (2 : ℝ) ^ (k - 1) := by
                    dsimp [ρ₀, a_k]
                    rw [frostmanRho0_def,
                      Real.mul_rpow (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg hRpos.le _),
                      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul hRpos.le,
                      show (k - 2) / 2 * (2 * (k - 1) / (k - 2)) = k - 1 by
                        rw [div_mul_div_comm, div_eq_iff (mul_ne_zero two_pos.ne' hk2_pos.ne')]
                        ring,
                      show (k - 2) / (2 * k) * (2 * (k - 1) / (k - 2)) = (k - 1) / k by
                        have hk_ne : k ≠ 0 := by linarith
                        rw [div_mul_div_comm]
                        exact (div_eq_div_iff (mul_ne_zero (mul_ne_zero two_pos.ne' hk_ne)
                          hk2_pos.ne') hk_ne).mpr (by ring),
                      mul_comm ((2 : ℝ) ^ (k - 1)), ← mul_assoc, ← Real.rpow_add hRpos,
                      neg_add_cancel, Real.rpow_zero, one_mul]
            have hL1_s : (ρ₀ * (ρ₁ / ρ₀) ^ a_k) ^ s ≤ (2 : ℝ) ^ (k - 1) := by
              calc (ρ₀ * (ρ₁ / ρ₀) ^ a_k) ^ s ≤ ((2 : ℝ) ^ (k - 1)) ^ s :=
                    Real.rpow_le_rpow (by positivity) hL1_le hs0.le
                _ ≤ ((2 : ℝ) ^ (k - 1)) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le
                      (Real.one_le_rpow (by norm_num) (by linarith)) hs1
                _ = (2 : ℝ) ^ (k - 1) := Real.rpow_one _
            rw [hrew, mul_comm]
            exact mul_le_mul hL1_s hρ₁_s1 (Real.rpow_nonneg hρ₁_pos.le _)
              (Real.rpow_nonneg two_pos.le _)
          have hpw_f : ∀ j ∈ S_flat, normPairMass k R (r_fn j) ν ≤
              (4 * k * (2 : ℝ) ^ (k - 1) * Fs ^ 2 * R ^ ((1 - s) / 2)) * θ_f ^ (j - j_min) := by
            intro j hj
            have hj_ge : j_min ≤ j := S_flat.min'_le j hj
            have hr_rel : r_fn j = r_fn j_min * (2 : ℝ) ^ (-((j - j_min : ℕ) : ℝ)) := by
              dsimp [r_fn]
              rw [← Real.rpow_add two_pos, Nat.cast_sub hj_ge]
              congr 1; ring
            have hr_le : r_fn j / ρ₀ ≤ (ρ₁ / ρ₀) * (2 : ℝ) ^ (-((j - j_min : ℕ) : ℝ)) := by
              rw [hr_rel, mul_div_right_comm]
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hr_min_le hρ₀_pos.le) (Real.rpow_nonneg two_pos.le _)
            have hpow_le : (r_fn j / ρ₀) ^ α ≤ (ρ₁ / ρ₀) ^ α * θ_f ^ (j - j_min) := by
              have h1 := Real.rpow_le_rpow
                (div_nonneg (Real.rpow_nonneg two_pos.le _) hρ₀_pos.le) hr_le hα_pos.le
              rw [Real.mul_rpow (div_nonneg hρ₁_pos.le hρ₀_pos.le)
                (Real.rpow_nonneg two_pos.le _)] at h1
              have h2 : ((2 : ℝ) ^ (-((j - j_min : ℕ) : ℝ))) ^ α = θ_f ^ (j - j_min) := by
                dsimp [θ_f]
                rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)), ← Real.rpow_mul two_pos.le,
                  ← Real.rpow_mul two_pos.le]
                congr 1; ring
              rwa [h2] at h1
            calc normPairMass k R (r_fn j) ν
                ≤ 4 * k * Fs ^ 2 * ρ₀ ^ (2 * s - 1) * (r_fn j / ρ₀) ^ α := hpw_flat j hj
              _ ≤ 4 * k * Fs ^ 2 * ρ₀ ^ (2 * s - 1) * ((ρ₁ / ρ₀) ^ α * θ_f ^ (j - j_min)) :=
                  mul_le_mul_of_nonneg_left hpow_le (by positivity)
              _ = 4 * k * Fs ^ 2 * (ρ₀ ^ (2 * s - 1) * (ρ₁ / ρ₀) ^ α) * θ_f ^ (j - j_min) := by
                  ring
              _ ≤ 4 * k * Fs ^ 2 * ((2 : ℝ) ^ (k - 1) * R ^ ((1 - s) / 2)) *
                    θ_f ^ (j - j_min) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left htop_prod (by positivity))
                    (pow_nonneg hθ_f_0 _)
              _ = (4 * k * (2 : ℝ) ^ (k - 1) * Fs ^ 2 * R ^ ((1 - s) / 2)) *
                    θ_f ^ (j - j_min) := by ring
          calc ∑ j ∈ S_flat, normPairMass k R (r_fn j) ν
              ≤ (4 * k * (2 : ℝ) ^ (k - 1) * Fs ^ 2 * R ^ ((1 - s) / 2)) * (1 - θ_f)⁻¹ :=
                sum_le_geom_of_min_le (by positivity) hθ_f_0 hθ_f_1
                  (fun j hj ↦ ⟨S_flat.min'_le j hj,
                    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)⟩) hpw_f
            _ = 4 * k * (2 : ℝ) ^ (k - 1) * (1 - θ_f)⁻¹ * Fs ^ 2 * R ^ ((1 - s) / 2) := by ring
    have h1_le : 1 ≤ Fs ^ 2 * frostmanGrowth k s R :=
      one_le_mul_of_one_le_of_one_le hFs_sq_ge1 hfg_ge1
    have hnd_le : C_nd * Fs ^ 2 * R ^ ((1 - s) / 2) ≤
        C_nd * Fs ^ 2 * frostmanGrowth k s R :=
      mul_le_mul_of_nonneg_left hnd_le_fg (by positivity)
    calc (intrinsicEnergy k R ν).toReal / M ^ 2
        ≤ c₂ * (1 + ∑ j ∈ S_all, normPairMass k R (r_fn j) ν) := (hprof hR hν_pos hν_fin).2
      _ ≤ c₂ * (1 + ((∑ j ∈ S_flat, normPairMass k R (r_fn j) ν) +
            (∑ j ∈ S_nd, normPairMass k R (r_fn j) ν))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hsplit_sum) hc₂.le
      _ ≤ c₂ * (Fs ^ 2 * frostmanGrowth k s R +
            (C_flat * Fs ^ 2 * frostmanGrowth k s R +
              C_nd * Fs ^ 2 * frostmanGrowth k s R)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1_le (add_le_add hflat_bd
            (hnd_bd.trans hnd_le))) hc₂.le
      _ = c₂ * (1 + C_nd + C_flat) * Fs ^ 2 * frostmanGrowth k s R := by ring

/-! ### 4. Uniform Nondegenerate Integral, Consistency Checks, and `cor:frostman-restriction` -/

/-- Exact uniform nondegenerate integral formula (`50_multiscale_frostman_RGM-EN.tex:414, 454-460`):
for $s \ne 1$ and $R \ge 1$,
$\int_{R^{-1 / 2}}^1 r^{s - 2} \, dr = \frac{R^{(1 - s) / 2} - 1}{1 - s}$. -/
theorem frostman_nondegenerate_integral {s R : ℝ} (hs1 : s ≠ 1) (hR : 1 ≤ R) :
    ∫ r in Set.Icc (R ^ (-(1 / 2 : ℝ))) 1, r ^ (s - 2) =
      (R ^ ((1 - s) / 2) - 1) / (1 - s) := by
  have hRpos : 0 < R := by linarith
  set a := R ^ (-(1 / 2 : ℝ))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hRpos _
  have ha_le1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (s - 2)) (Set.Icc a 1) :=
    continuousOn_id.rpow_const fun r hr ↦ Or.inl (lt_of_lt_of_le ha_pos hr.1).ne'
  have hint : IntervalIntegrable (fun r : ℝ ↦ r ^ (s - 2)) volume a 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha_le1).mpr
      (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hd : ∀ r ∈ Set.uIcc a 1,
      HasDerivAt (fun x : ℝ ↦ x ^ (s - 1)) ((s - 1) * r ^ (s - 2)) r := by
    intro r hr
    rw [Set.uIcc_of_le ha_le1] at hr
    have hr_pos : 0 < r := lt_of_lt_of_le ha_pos hr.1
    have h := Real.hasDerivAt_rpow_const (x := r) (p := s - 1) (Or.inl hr_pos.ne')
    rwa [show s - 1 - 1 = s - 2 by ring] at h
  have hmul_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint.const_mul (s - 1))
  rw [intervalIntegral.integral_const_mul, Real.one_rpow] at hmul_int
  have ha_pow : a ^ (s - 1) = R ^ ((1 - s) / 2) := by
    dsimp [a]; rw [← Real.rpow_mul hRpos.le]; congr 1; ring
  rw [ha_pow] at hmul_int
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha_le1]
  have hs_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  rw [eq_div_iff hs_ne]
  linarith

/-- Limiting consistency checks from the Remark following Theorem `thm:frostman-phase`
(`50_multiscale_frostman_RGM-EN.tex:463-484`):
1. $s_c(2) = 0$;
2. $\lim_{s \downarrow 0} \frac{k - 1}{k}(1 - 2 s) = \frac{k - 1}{k}$;
3. at $s = s_c(k)$, $\frac{k - 1}{k}(1 - 2 s_c(k)) = \frac{k - 1}{3 k - 4} =
   \frac{1 - s_c(k)}{2}$;
4. $\lim_{s \to 1^-} \frac{R^{(1 - s) / 2} - 1}{1 - s} = \frac{1}{2} \log R$ for $R > 0$. -/
theorem frostman_consistency_checks {k R : ℝ} (hk : 3 ≤ k) (hR : 0 < R) :
    criticalFrostmanExp 2 = 0 ∧
      Tendsto (fun s : ℝ ↦ (k - 1) / k * (1 - 2 * s)) (𝓝[>] 0) (𝓝 ((k - 1) / k)) ∧
      ((k - 1) / k * (1 - 2 * criticalFrostmanExp k) = (k - 1) / (3 * k - 4) ∧
        (1 - criticalFrostmanExp k) / 2 = (k - 1) / (3 * k - 4)) ∧
      Tendsto (fun s : ℝ ↦ (R ^ ((1 - s) / 2) - 1) / (1 - s)) (𝓝[<] 1)
        (𝓝 ((1 / 2) * Real.log R)) := by
  refine ⟨by rw [criticalFrostmanExp_def]; norm_num, ?_, ?_, ?_⟩
  · have hc : Continuous (fun s : ℝ ↦ (k - 1) / k * (1 - 2 * s)) :=
      continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · rw [criticalFrostmanExp_def]
    have hk_ne : k ≠ 0 := by linarith
    have h3k_ne : 3 * k - 4 ≠ 0 := by linarith
    refine ⟨?_, ?_⟩
    · have hsub_eq : 1 - 2 * ((k - 2) / (3 * k - 4)) = k / (3 * k - 4) := by
        rw [mul_div_assoc', sub_div' h3k_ne]; congr 1; ring
      rw [hsub_eq, div_mul_div_cancel₀ hk_ne]
    · rw [sub_div' h3k_ne, div_div]
      exact (div_eq_div_iff (mul_ne_zero h3k_ne two_pos.ne') h3k_ne).mpr (by ring)
  · by_cases hR1 : R = 1
    · subst hR1
      simp only [Real.one_rpow, sub_self, zero_div, Real.log_one, mul_zero]
      exact tendsto_const_nhds
    · set c := (1 / 2 : ℝ) * Real.log R
      have hc_ne : c ≠ 0 := mul_ne_zero (by norm_num) (Real.log_ne_zero_of_pos_of_ne_one hR hR1)
      have hexp_slope : Tendsto (fun u : ℝ ↦ u⁻¹ * (Real.exp u - 1)) (𝓝[≠] 0) (𝓝 1) := by
        simpa [Real.exp_zero] using hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)
      let g : ℝ → ℝ := fun s ↦ c * (1 - s)
      have hg_tend : Tendsto g (𝓝[<] 1) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g ?_ ?_
        · have hcont : Continuous g := continuous_const.mul (continuous_const.sub continuous_id)
          simpa [g] using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
          exact mul_ne_zero hc_ne (sub_ne_zero.mpr hs.ne')
      have hcomp := (hexp_slope.comp hg_tend).const_mul c
      rw [mul_one] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
      have hs_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs.ne'
      dsimp only [Function.comp_def, g]
      have hrpow_eq : R ^ ((1 - s) / 2) = Real.exp (c * (1 - s)) := by
        rw [Real.rpow_def_of_pos hR]; dsimp [c]; congr 1; ring
      rw [hrpow_eq]
      field_simp

/-- Corollary `cor:frostman-restriction` (`50_multiscale_frostman_RGM-EN.tex:590-613`,
`10_intro_RGM-EN.tex:222-246`, Restriction under a Frostman condition): for real $k \ge 3$,
$0 < s \le 1$, and $\iota > \frac{k - 1}{k}$, there exists $C > 0$ depending only on
$(k, s, \iota)$ such that for all $R \ge 1$, $x_0 \in \mathbb{R}^2$, $F_s > 0$, and
$\sigma$-measurable $f : \mathbb{R} \to \mathbb{C}$ whose normal pushforward
$\nu_f = (\mathcal{N}_k)_\#(|f|^2 \, d\sigma)$ satisfies `IsAngularFrostman k s Fs ν_f`,
$\int_{\mathbb{R}^2} |E_{\gamma_k} f(x)|^4 (1 + |x - x_0| / R)^{-\iota} \, dx \le
C F_s^2 \|f\|_2^4 \, \Phi_{k, s}(R)$. -/
theorem frostman_restriction {k s ι : ℝ} (hk : 3 ≤ k) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hι : (k - 1) / k < ι) :
    ∃ C_res > 0, ∀ {R Fs : ℝ}, 1 ≤ R → ∀ (x₀ : EuclideanSpace ℝ (Fin 2))
      {f : ℝ → ℂ}, AEStronglyMeasurable f (monomialSigma k) →
      IsAngularFrostman k s Fs (monomialPushforward k f) →
      ∫⁻ x, ENNReal.ofReal (‖monomialExtensionOp k f x‖ ^ 4) *
          ENNReal.ofReal ((1 + ‖x - x₀‖ / R) ^ (-ι)) ≤
        ENNReal.ofReal (C_res * Fs ^ 2 * frostmanGrowth k s R) *
          (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k) ^ 2 := by
  obtain ⟨C_wt, hC_wt, hwt⟩ := weighted_direct_monomial hk hι
  obtain ⟨C_ph, hC_ph, hph⟩ := frostman_phase hk hs0 hs1
  set C_res := C_wt * (2 : ℝ) ^ ((k - 2) / 2) * C_ph
  refine ⟨C_res, by positivity, fun {R Fs} hR x₀ {f} hf hF ↦ ?_⟩
  set ν := monomialPushforward k f
  have hF_raw := hF
  rw [isAngularFrostman_iff] at hF_raw
  rcases hF_raw with ⟨hFs_pos, _, hν_pos, hν_fin, _⟩
  have hν_eq : ν (normalArc k) = ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k :=
    monomialPushforward_normalArc_eq hk f
  have hI_fin : intrinsicEnergy k R ν ≠ ⊤ :=
    ((layercake_intrinsicEnergy hk (by linarith : 0 < R) hν_fin).2 hν_pos).1
  have hM2_pos : 0 < (ν (normalArc k)).toReal ^ 2 :=
    sq_pos_of_pos (ENNReal.toReal_pos hν_pos.ne' hν_fin)
  have hph_real := (div_le_iff₀ hM2_pos).mp (hph hR hF)
  have hfg_nn : 0 ≤ frostmanGrowth k s R := by
    have htr_nn : 0 ≤ (intrinsicEnergy k R ν).toReal := ENNReal.toReal_nonneg
    have hpos_fac : 0 < C_ph * Fs ^ 2 := mul_pos hC_ph (sq_pos_of_pos hFs_pos)
    nlinarith [hph hR hF, div_nonneg htr_nn hM2_pos.le]
  have hI_enn : intrinsicEnergy k R ν ≤
      ENNReal.ofReal (C_ph * Fs ^ 2 * frostmanGrowth k s R) * (ν (normalArc k)) ^ 2 := by
    rw [← ENNReal.ofReal_toReal hI_fin, ← ENNReal.ofReal_toReal hν_fin,
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hph_real
  have hEI := (monomialEnergy_asymp_intrinsicEnergy hk hR hf).2
  calc ∫⁻ x, ENNReal.ofReal (‖monomialExtensionOp k f x‖ ^ 4) *
          ENNReal.ofReal ((1 + ‖x - x₀‖ / R) ^ (-ι))
      ≤ ENNReal.ofReal C_wt * monomialEnergy k R f := hwt hR x₀ hf
    _ ≤ ENNReal.ofReal C_wt *
          (ENNReal.ofReal ((2 : ℝ) ^ ((k - 2) / 2)) * intrinsicEnergy k R ν) :=
        mul_le_mul_of_nonneg_left hEI bot_le
    _ ≤ ENNReal.ofReal C_wt *
          (ENNReal.ofReal ((2 : ℝ) ^ ((k - 2) / 2)) *
            (ENNReal.ofReal (C_ph * Fs ^ 2 * frostmanGrowth k s R) *
              (ν (normalArc k)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI_enn bot_le) bot_le
    _ = ENNReal.ofReal (C_res * Fs ^ 2 * frostmanGrowth k s R) *
          (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂monomialSigma k) ^ 2 := by
        rw [← hν_eq, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul hC_wt.le,
          ← ENNReal.ofReal_mul (mul_nonneg hC_wt.le (Real.rpow_nonneg two_pos.le _))]
        congr 2; dsimp [C_res]; ring

end Papers.arxiv_2609_20643
