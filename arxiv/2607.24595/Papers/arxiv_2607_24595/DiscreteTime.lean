module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang-Kang Zhang, Emilia Fridman, Pengfei
   Wang, "Fixed-time stabilization of systems with nilpotent matrices in the presence of large
   unknown delays", arXiv:2607.24595 (v3), https://arxiv.org/abs/2607.24595. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24595.DiscreteBounds

import PaperLib.Analysis.ODE.DelayContraction

/-!
# Discrete-Time Fixed-Time Stabilization and Fast-Varying Scalar Delay

Formalization of Section 3 (`\label{sec3}`: Definition 3 `\label{def_discrete_ftiss}`,
Theorem 3 `\label{the6}`, and Proposition 2 `\label{corl2}`) of `arXiv:2607.24595v3` (
*Fixed-time stabilization of systems with nilpotent matrices in the presence of large unknown
delays*), building on `DiscreteDefs` and `DiscreteBounds` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* **Theorem 3 (`\label{the6}`, `paper.tex:1419-1460, 1940-2115`)**:
  `theorem3_almost_fixed_time_iss` (settling horizon `3 * (qd + 1) * h`, single contraction
  condition `dtRho ... qd < 1`, locally bounded disturbance suprema),
  `theorem3_almost_fixed_time_iss_of_bounds`,
  `theorem3_almost_fixed_time_iss_of_small_pert`,
  `theorem3_fixed_time_iss_unperturbed_three_qd`,
  `theorem3_fixed_time_iss_unperturbed` (moving-window `[k - 3 * (qd + 1) * h, k]` bound),
  `theorem3_fixed_time_iss_unperturbed_of_bounds`,
  `theorem3_isDtFixedTimeISS_unperturbed` (Definition 3 `IsDtFixedTimeISS`),
  `theorem3_fixed_time_convergence_noise_free_three_qd`, and
  `theorem3_fixed_time_convergence_noise_free`.
* **Proposition 2 (`\label{corl2}`, `paper.tex:1462-1488`)**:
  `isControllable_finOne_iff`, `dtNominalAssump_one_iff`, `dtGainBlock_one_finOne`,
  `dtScalarControl`, `dtScalarControl_def`, `dtScalarControl_eq_dtControl`,
  `proposition2_fastVarying_delay` (horizon `6 * h = 3 * (1 + 1) * h`, single `dtRho ... 1 < 1`),
  `proposition2_fastVarying_delay_of_bounds`,
  `proposition2_fastVarying_delay_unperturbed`,
  `proposition2_isDtFixedTimeISS_unperturbed`,
  `proposition2_fastVarying_delay_noise_free`,
  `proposition2_fastVarying_delay_scalar`,
  `proposition2_fastVarying_delay_scalar_unperturbed`,
  `proposition2_isDtFixedTimeISS_scalar_unperturbed`, and
  `proposition2_fastVarying_delay_scalar_noise_free`.
-/

public section

namespace Papers.arxiv_2607_24595

open scoped Matrix Matrix.Norms.L2Operator

private lemma dtMeasConst_eq_dtMeasVarying {n : ℕ} (d₀ : ℕ)
    (x wd₂ : ℕ → EuclideanSpace ℝ (Fin n)) :
    dtMeasConst d₀ x wd₂ = dtMeasVarying (fun _ ↦ d₀) x wd₂ := by
  ext k; rw [dtMeasConst_def, dtMeasVarying_def]

private lemma dtControl_eq_zero_of_tail_zero {n m : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ : Matrix (Fin n) (Fin m) ℝ} {x wd₂ : ℕ → EuclideanSpace ℝ (Fin n)}
    {d : ℕ → ℕ} {n₀ h k : ℕ} (hh : 1 ≤ h) (hd : ∀ j : ℕ, d j ≤ h)
    (hx : ∀ j : ℕ, 3 * n₀ * h ≤ j → x j = 0) (hwd₂ : ∀ j : ℕ, ‖wd₂ j‖ ≤ 0)
    (hk : 3 * n₀ * h ≤ k) :
    dtControl Ad Bd₀ h (dtMeasVarying d x wd₂) k = 0 := by
  by_cases hmod : k % (3 * h) < 2 * h
  · rw [dtControl_def, dtSwitch_eq_zero_of_mod_lt hmod, neg_zero, zero_smul]
  · by_cases hkh : k < h
    · exact dtControl_eq_zero_of_lt Ad Bd₀ _ hkh
    · have hl_ge : n₀ ≤ k / (3 * h) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < 3 * h)).mpr (by nlinarith)
      have hk_eq : k = 3 * h * (k / (3 * h)) + k % (3 * h) := (Nat.div_add_mod k (3 * h)).symm
      have hmul_ge : 3 * n₀ * h ≤ 3 * h * (k / (3 * h)) := by nlinarith
      have hdkh : d (k - h) ≤ h := hd (k - h)
      rw [dtControl_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hkh,
        dtMeasVarying_of_le x wd₂ (by omega : d (k - h) ≤ k - h),
        hx (k - h - d (k - h)) (by omega), norm_le_zero_iff.mp (hwd₂ (k - h)),
        add_zero, matMulVec_zero, smul_zero]

private lemma dtDelayBootstrap_iss {n : ℕ} {x wd₁ wd₂ : ℕ → EuclideanSpace ℝ (Fin n)}
    {W : ℕ} {ρ δ : ℝ} (hW : 1 ≤ W) (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) (hδ_nn : 0 ≤ δ)
    (hwin : ∀ m : ℕ, W ≤ m →
      ‖x m‖ ≤ ρ * dtIntervalSup x (m - W) m +
        δ * (dtIntervalSup wd₁ (m - W) m + dtIntervalSup wd₂ (m - W) m))
    {k : ℕ} (hk : W ≤ k) :
    ‖x k‖ ≤
      dtIntervalSup x 0 W * Real.exp (Real.log ρ / (W : ℝ) * ((k - W : ℕ) : ℝ)) +
        δ * (dtIntervalSup wd₁ 0 k + dtIntervalSup wd₂ 0 k) / (1 - ρ) ^ 2 := by
  rcases eq_or_lt_of_le hρ_nn with rfl | hρ_pos
  · have hk_win := hwin k hk
    have hw1 : dtIntervalSup wd₁ (k - W) k ≤ dtIntervalSup wd₁ 0 k :=
      dtIntervalSup_mono wd₁ (Nat.sub_le k W) (Finset.Icc_subset_Icc (Nat.zero_le _) le_rfl)
    have hw2 : dtIntervalSup wd₂ (k - W) k ≤ dtIntervalSup wd₂ 0 k :=
      dtIntervalSup_mono wd₂ (Nat.sub_le k W) (Finset.Icc_subset_Icc (Nat.zero_le _) le_rfl)
    have hM₀_nn : 0 ≤ dtIntervalSup x 0 W := dtIntervalSup_nonneg x 0 W
    have h_le : ‖x k‖ ≤ δ * (dtIntervalSup wd₁ 0 k + dtIntervalSup wd₂ 0 k) := by
      rw [zero_mul, zero_add] at hk_win
      exact hk_win.trans (mul_le_mul_of_nonneg_left (add_le_add hw1 hw2) hδ_nn)
    simp only [Real.log_zero, zero_div, zero_mul, Real.exp_zero, mul_one, sub_zero, one_pow,
      div_one]
    linarith
  · let V : ℤ → ℝ := fun j ↦ ‖x (j + (W : ℤ)).toNat‖
    let M₀ : ℝ := dtIntervalSup x 0 W
    let D : ℝ := δ * (dtIntervalSup wd₁ 0 k + dtIntervalSup wd₂ 0 k)
    have hM₀_nn : 0 ≤ M₀ := dtIntervalSup_nonneg x 0 W
    have hD_nn : 0 ≤ D :=
      mul_nonneg hδ_nn (add_nonneg (dtIntervalSup_nonneg wd₁ 0 k) (dtIntervalSup_nonneg wd₂ 0 k))
    have hinit : ∀ j ∈ Finset.Icc (-(W : ℤ)) 0, V j ≤ M₀ := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact norm_le_dtIntervalSup x (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    have hineq : ∀ m : ℕ, m ≤ k - W →
        V (m : ℤ) ≤ ρ * PaperLib.ODE.discreteWindowSup V W (m : ℤ) + D := by
      intro m hm
      have hm_win := hwin (m + W) (Nat.le_add_left W m)
      rw [Nat.add_sub_cancel] at hm_win
      have hV_eq : V (m : ℤ) = ‖x (m + W)‖ := by
        dsimp only [V]; rw [show ((m : ℤ) + (W : ℤ)).toNat = m + W by omega]
      have hx_sup :
          dtIntervalSup x m (m + W) ≤ PaperLib.ODE.discreteWindowSup V W (m : ℤ) := by
        refine dtIntervalSup_le x (Nat.le_add_right m W) fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        have hj_mem : (i : ℤ) - (W : ℤ) ∈ Finset.Icc ((m : ℤ) - (W : ℤ)) (m : ℤ) := by
          rw [Finset.mem_Icc]; omega
        have hi_eq : ((i : ℤ) - (W : ℤ) + (W : ℤ)).toNat = i := by omega
        simpa only [V, hi_eq] using
          PaperLib.ODE.le_discreteWindowSup (V := V) (r := W) (k := (m : ℤ)) hj_mem
      have hw1 : dtIntervalSup wd₁ m (m + W) ≤ dtIntervalSup wd₁ 0 k :=
        dtIntervalSup_mono wd₁ (Nat.le_add_right m W)
          (Finset.Icc_subset_Icc (Nat.zero_le m) (by omega))
      have hw2 : dtIntervalSup wd₂ m (m + W) ≤ dtIntervalSup wd₂ 0 k :=
        dtIntervalSup_mono wd₂ (Nat.le_add_right m W)
          (Finset.Icc_subset_Icc (Nat.zero_le m) (by omega))
      rw [hV_eq]
      exact hm_win.trans (add_le_add (mul_le_mul_of_nonneg_left hx_sup hρ_pos.le)
        (mul_le_mul_of_nonneg_left (add_le_add hw1 hw2) hδ_nn))
    have hdisc :=
      PaperLib.ODE.discreteDelayContraction_Icc hW hρ_pos hρ_lt hD_nn hM₀_nn hinit hineq
        (k - W) le_rfl
    have hVk : V ((k - W : ℕ) : ℤ) = ‖x k‖ := by dsimp only [V]; congr 2; omega
    simpa only [hVk] using hdisc

private lemma isClassK_two_mul {δ : ℝ} (hδ : 0 < δ) : ODE.IsClassK (fun r ↦ (2 * δ) * r) := by
  rw [ODE.isClassK_iff]
  exact ⟨by fun_prop, by ring, fun _ _ _ _ hab ↦ mul_lt_mul_of_pos_left hab (by positivity)⟩

private lemma norm_le_two_mul_dtIntervalSup_pair {D₁ D₂ E : Type*} [NormedAddCommGroup D₁]
    [NormedAddCommGroup D₂] [NormedAddCommGroup E] {x : ℕ → E} {vd : ℕ → D₁ × D₂}
    {δ : ℝ} (hδ : 0 ≤ δ) {W k : ℕ}
    (hbound : ‖x k‖ ≤
      δ * (dtIntervalSup (fun j ↦ (vd j).1) (k - W) k +
        dtIntervalSup (fun j ↦ (vd j).2) (k - W) k)) :
    ‖x k‖ ≤ (2 * δ) * dtIntervalSup vd (k - W) k := by
  have hw1 : dtIntervalSup (fun j ↦ (vd j).1) (k - W) k ≤ dtIntervalSup vd (k - W) k :=
    dtIntervalSup_le _ (Nat.sub_le k W) fun j hj ↦
      (norm_fst_le (vd j)).trans (norm_le_dtIntervalSup vd hj)
  have hw2 : dtIntervalSup (fun j ↦ (vd j).2) (k - W) k ≤ dtIntervalSup vd (k - W) k :=
    dtIntervalSup_le _ (Nat.sub_le k W) fun j hj ↦
      (norm_snd_le (vd j)).trans (norm_le_dtIntervalSup vd hj)
  calc ‖x k‖
      ≤ δ * (dtIntervalSup (fun j ↦ (vd j).1) (k - W) k +
          dtIntervalSup (fun j ↦ (vd j).2) (k - W) k) := hbound
    _ ≤ δ * (dtIntervalSup vd (k - W) k + dtIntervalSup vd (k - W) k) :=
        mul_le_mul_of_nonneg_left (add_le_add hw1 hw2) hδ
    _ = (2 * δ) * dtIntervalSup vd (k - W) k := by ring

section Theorem3Main
variable {n m : ℕ}

/-- **Theorem 3 (`\label{the6}`, `paper.tex:1427-1460, 2083-2114`)**:
Under Assumption 3 (`DtNominalAssump qd Ad Bd₀`), `h ≥ max DM n`, `d₀ ≤ DM`, and the single
contraction condition `dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd < 1`, every closed-loop
trajectory satisfies the almost fixed-time ISS estimate with locally bounded disturbance suprema
for all `k ≥ 3 * (qd + 1) * h`. -/
theorem theorem3_almost_fixed_time_iss {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {DM h d₀ : ℕ} {fd₀ : ℝ}
    (hass : DtNominalAssump qd Ad Bd₀) (hd₀ : d₀ ≤ DM) (hh : max DM n ≤ h)
    (hfd₀ : 0 ≤ fd₀)
    (hρ : dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd < 1)
    (hfd : ∀ k : ℕ, ‖fd k (x k)‖ ≤ fd₀ * ‖x k‖)
    (hx : IsDtSol Ad (Bd₀ + dBd) (dtControl Ad Bd₀ h (dtMeasConst d₀ x wd₂)) fd wd₁ x)
    {k : ℕ} (hk : 3 * (qd + 1) * h ≤ k) :
    ‖x k‖ ≤
      dtIntervalSup x 0 (3 * (qd + 1) * h) *
          Real.exp (Real.log (dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd) /
            ((3 * (qd + 1) * h : ℕ) : ℝ) * ((k - 3 * (qd + 1) * h : ℕ) : ℝ)) +
        dtDeltaGain Ad Bd₀ (Bd₀ + dBd) dBd h d₀ *
            (dtIntervalSup wd₁ 0 k + dtIntervalSup wd₂ 0 k) /
          (1 - dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd) ^ 2 := by
  obtain ⟨hqd, hn⟩ := hass.pos_index
  obtain ⟨hctrl, _, hAqd, _⟩ := (dtNominalAssump_iff qd Ad Bd₀).mp hass
  have hnh : n ≤ h := le_trans (le_max_right DM n) hh
  have hh1 : 1 ≤ h := hn.trans hnh
  have hd₀h : d₀ ≤ h := hd₀.trans (le_trans (le_max_left DM n) hh)
  have hρ_nn : 0 ≤ dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd :=
    dtRho_nonneg Ad Bd₀ (Bd₀ + dBd) dBd hfd₀ h d₀ qd
  have hbdd := dtFd_bddAbove_of_dtRho_le hn hh1 hqd hAqd hfd₀ hρ_nn hρ le_rfl
  refine dtDelayBootstrap_iss (by nlinarith : 1 ≤ 3 * (qd + 1) * h) hρ_nn hρ
    (dtDeltaGain_nonneg Ad Bd₀ (Bd₀ + dBd) dBd h d₀) (fun j hj ↦ ?_) hk
  exact norm_dtSol_delay_contraction_window_shift hqd hn hnh hd₀h hAqd hctrl hbdd
    hfd₀ (by nlinarith : 3 * qd * h ≤ j) (fun i _ ↦ hfd i) hx

/-- **Theorem 3 (constant-bound disturbance corollary)**: specialization of
`theorem3_almost_fixed_time_iss` under uniform disturbance bounds `wd₁Max` and `wd₂Max`. -/
theorem theorem3_almost_fixed_time_iss_of_bounds {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ dBd : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {DM h d₀ : ℕ} {fd₀ wd₁Max wd₂Max : ℝ}
    (hass : DtNominalAssump qd Ad Bd₀) (hd₀ : d₀ ≤ DM) (hh : max DM n ≤ h)
    (hfd₀ : 0 ≤ fd₀)
    (hρ : dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd < 1)
    (hfd : ∀ k : ℕ, ‖fd k (x k)‖ ≤ fd₀ * ‖x k‖)
    (hwd₁ : ∀ k : ℕ, ‖wd₁ k‖ ≤ wd₁Max) (hwd₂ : ∀ k : ℕ, ‖wd₂ k‖ ≤ wd₂Max)
    (hx : IsDtSol Ad (Bd₀ + dBd) (dtControl Ad Bd₀ h (dtMeasConst d₀ x wd₂)) fd wd₁ x)
    {k : ℕ} (hk : 3 * (qd + 1) * h ≤ k) :
    ‖x k‖ ≤
      dtIntervalSup x 0 (3 * (qd + 1) * h) *
          Real.exp (Real.log (dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd) /
            ((3 * (qd + 1) * h : ℕ) : ℝ) * ((k - 3 * (qd + 1) * h : ℕ) : ℝ)) +
        dtDeltaGain Ad Bd₀ (Bd₀ + dBd) dBd h d₀ * (wd₁Max + wd₂Max) /
          (1 - dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd) ^ 2 := by
  have hmain := theorem3_almost_fixed_time_iss hass hd₀ hh hfd₀ hρ hfd hx hk
  have hw1 : dtIntervalSup wd₁ 0 k ≤ wd₁Max :=
    dtIntervalSup_le wd₁ (Nat.zero_le k) fun j _ ↦ hwd₁ j
  have hw2 : dtIntervalSup wd₂ 0 k ≤ wd₂Max :=
    dtIntervalSup_le wd₂ (Nat.zero_le k) fun j _ ↦ hwd₂ j
  have hδ : 0 ≤ dtDeltaGain Ad Bd₀ (Bd₀ + dBd) dBd h d₀ :=
    dtDeltaGain_nonneg Ad Bd₀ (Bd₀ + dBd) dBd h d₀
  have hden : 0 < (1 - dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr hρ)
  have hdiv : dtDeltaGain Ad Bd₀ (Bd₀ + dBd) dBd h d₀ *
        (dtIntervalSup wd₁ 0 k + dtIntervalSup wd₂ 0 k) /
        (1 - dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd) ^ 2 ≤
      dtDeltaGain Ad Bd₀ (Bd₀ + dBd) dBd h d₀ * (wd₁Max + wd₂Max) /
        (1 - dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd) ^ 2 := by
    gcongr
  exact hmain.trans (add_le_add le_rfl hdiv)

/-- **Theorem 3 (`paper.tex:1419-1424, 1443-1454`, almost fixed-time ISS rate divergence)**:
for any target exponential convergence rate `R : ℝ`, sufficiently small positive uncertainty bounds
`εd₀ > 0` and `fd₀_max > 0` guarantee for all `‖dBd‖ ≤ εd₀` and `0 < fd₀ ≤ fd₀_max` that
`0 < dtRho ... qd < 1`, the decay rate in `(\ref{x_k_1})` is at least `R`, and the almost
fixed-time ISS estimate holds for every closed-loop trajectory. -/
theorem theorem3_almost_fixed_time_iss_of_small_pert {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    (Bd₀ : Matrix (Fin n) (Fin m) ℝ) {DM h d₀ : ℕ}
    (hass : DtNominalAssump qd Ad Bd₀) (hd₀ : d₀ ≤ DM) (hh : max DM n ≤ h) (R : ℝ) :
    ∃ εd₀ > 0, ∃ fd₀_max > 0,
      ∀ (dBd : Matrix (Fin n) (Fin m) ℝ) (fd₀ : ℝ),
        ‖dBd‖ ≤ εd₀ → 0 < fd₀ → fd₀ ≤ fd₀_max →
          0 < dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd ∧
          dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd < 1 ∧
          R ≤ -Real.log (dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd) /
            ((3 * (qd + 1) * h : ℕ) : ℝ) ∧
          ∀ {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
            {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)},
            (∀ k : ℕ, ‖fd k (x k)‖ ≤ fd₀ * ‖x k‖) →
            IsDtSol Ad (Bd₀ + dBd) (dtControl Ad Bd₀ h (dtMeasConst d₀ x wd₂)) fd wd₁ x →
            ∀ {k : ℕ}, 3 * (qd + 1) * h ≤ k →
              ‖x k‖ ≤
                dtIntervalSup x 0 (3 * (qd + 1) * h) *
                    Real.exp (Real.log (dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd) /
                      ((3 * (qd + 1) * h : ℕ) : ℝ) * ((k - 3 * (qd + 1) * h : ℕ) : ℝ)) +
                  dtDeltaGain Ad Bd₀ (Bd₀ + dBd) dBd h d₀ *
                      (dtIntervalSup wd₁ 0 k + dtIntervalSup wd₂ 0 k) /
                    (1 - dtRho Ad Bd₀ (Bd₀ + dBd) dBd fd₀ h d₀ qd) ^ 2 := by
  obtain ⟨εd₀, hε, fd₀_max, hfd_max, hrate⟩ :=
    remark8_decay_rate_tendsto_atTop Bd₀ hass hd₀ hh R
  refine ⟨εd₀, hε, fd₀_max, hfd_max, fun dBd fd₀ hdBd hfd₀_pos hfd₀_le ↦ ?_⟩
  obtain ⟨hρ_pos, hρ_lt, hR⟩ := hrate dBd fd₀ hdBd hfd₀_pos hfd₀_le
  exact ⟨hρ_pos, hρ_lt, hR, fun hfd hx ↦
    theorem3_almost_fixed_time_iss hass hd₀ hh hfd₀_pos.le hρ_lt hfd hx⟩

/-- **Theorem 3 / Appendix A2 (unperturbed `3 * qd * h` moving-window bound)**: when `dBd = 0`
and `fd₀ = 0`, the shifted-window contraction identity yields the moving-window disturbance bound on
`[k - 3 * (qd + 1) * h, k]` already for all `k ≥ 3 * qd * h`. -/
theorem theorem3_fixed_time_iss_unperturbed_three_qd {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {DM h d₀ : ℕ}
    (hass : DtNominalAssump qd Ad Bd₀) (hd₀ : d₀ ≤ DM) (hh : max DM n ≤ h)
    (hfd : ∀ k : ℕ, ‖fd k (x k)‖ ≤ 0 * ‖x k‖)
    (hx : IsDtSol Ad Bd₀ (dtControl Ad Bd₀ h (dtMeasConst d₀ x wd₂)) fd wd₁ x)
    {k : ℕ} (hk : 3 * qd * h ≤ k) :
    ‖x k‖ ≤
      dtDeltaGain Ad Bd₀ Bd₀ 0 h d₀ *
        (dtIntervalSup wd₁ (k - 3 * (qd + 1) * h) k +
          dtIntervalSup wd₂ (k - 3 * (qd + 1) * h) k) := by
  obtain ⟨hqd, hn⟩ := hass.pos_index
  obtain ⟨hctrl, _, hAqd, _⟩ := (dtNominalAssump_iff qd Ad Bd₀).mp hass
  have hnh : n ≤ h := le_trans (le_max_right DM n) hh
  have hd₀h : d₀ ≤ h := hd₀.trans (le_trans (le_max_left DM n) hh)
  have hbdd := dtFd_bddAbove_of_pow_eq_zero hn hqd
    (dtFd_zero_dBd_pow_eq_zero Bd₀ (h := h) (d₀ := d₀) hAqd le_rfl)
  have hx' : IsDtSol Ad (Bd₀ + 0) (dtControl Ad Bd₀ h (dtMeasConst d₀ x wd₂)) fd wd₁ x := by
    rwa [add_zero]
  have hwin := norm_dtSol_delay_contraction_window_shift hqd hn hnh hd₀h hAqd hctrl hbdd
    le_rfl hk (fun j _ ↦ hfd j) hx'
  rw [dtRho_eq_zero_of_zero_pert Bd₀ (Bd₀ + 0) rfl rfl hAqd le_rfl, zero_mul, zero_add, add_zero]
    at hwin
  exact hwin

/-- **Theorem 3 (unperturbed moving-window fixed-time ISS, `paper.tex:1454-1457`)**: when
`dBd = 0` and `fd₀ = 0`,
`‖x k‖ ≤ δ_d (|w_{d1}|_{[k - 3(q_d+1)h, k]} + |w_{d2}|_{[k - 3(q_d+1)h, k]})`
for all `k ≥ 3 * (qd + 1) * h`. -/
theorem theorem3_fixed_time_iss_unperturbed {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {DM h d₀ : ℕ}
    (hass : DtNominalAssump qd Ad Bd₀) (hd₀ : d₀ ≤ DM) (hh : max DM n ≤ h)
    (hfd : ∀ k : ℕ, ‖fd k (x k)‖ ≤ 0 * ‖x k‖)
    (hx : IsDtSol Ad Bd₀ (dtControl Ad Bd₀ h (dtMeasConst d₀ x wd₂)) fd wd₁ x)
    {k : ℕ} (hk : 3 * (qd + 1) * h ≤ k) :
    ‖x k‖ ≤
      dtDeltaGain Ad Bd₀ Bd₀ 0 h d₀ *
        (dtIntervalSup wd₁ (k - 3 * (qd + 1) * h) k +
          dtIntervalSup wd₂ (k - 3 * (qd + 1) * h) k) :=
  theorem3_fixed_time_iss_unperturbed_three_qd hass hd₀ hh hfd hx (by nlinarith)

/-- **Theorem 3 (unperturbed constant-bound corollary)**: specialization of
`theorem3_fixed_time_iss_unperturbed` under uniform disturbance bounds `wd₁Max` and `wd₂Max`. -/
theorem theorem3_fixed_time_iss_unperturbed_of_bounds {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {DM h d₀ : ℕ} {wd₁Max wd₂Max : ℝ}
    (hass : DtNominalAssump qd Ad Bd₀) (hd₀ : d₀ ≤ DM) (hh : max DM n ≤ h)
    (hfd : ∀ k : ℕ, ‖fd k (x k)‖ ≤ 0 * ‖x k‖)
    (hwd₁ : ∀ k : ℕ, ‖wd₁ k‖ ≤ wd₁Max) (hwd₂ : ∀ k : ℕ, ‖wd₂ k‖ ≤ wd₂Max)
    (hx : IsDtSol Ad Bd₀ (dtControl Ad Bd₀ h (dtMeasConst d₀ x wd₂)) fd wd₁ x)
    {k : ℕ} (hk : 3 * (qd + 1) * h ≤ k) :
    ‖x k‖ ≤ dtDeltaGain Ad Bd₀ Bd₀ 0 h d₀ * (wd₁Max + wd₂Max) := by
  have hmain := theorem3_fixed_time_iss_unperturbed hass hd₀ hh hfd hx hk
  have hw1 : dtIntervalSup wd₁ (k - 3 * (qd + 1) * h) k ≤ wd₁Max :=
    dtIntervalSup_le wd₁ (Nat.sub_le _ _) fun j _ ↦ hwd₁ j
  have hw2 : dtIntervalSup wd₂ (k - 3 * (qd + 1) * h) k ≤ wd₂Max :=
    dtIntervalSup_le wd₂ (Nat.sub_le _ _) fun j _ ↦ hwd₂ j
  have hδ := dtDeltaGain_nonneg Ad Bd₀ Bd₀ 0 h d₀
  exact hmain.trans (mul_le_mul_of_nonneg_left (add_le_add hw1 hw2) hδ)

/-- **Theorem 3 / Definition 3 (`\label{def_discrete_ftiss}`,
`paper.tex:932-953, 1454-1457`)**: in the unperturbed case (`dBd = 0`, `fd₀ = 0`), the closed-loop
system is discrete-time fixed-time ISS (`IsDtFixedTimeISS`) with settling horizon
`T₁ = T₂ = 3 * (qd + 1) * h`. -/
theorem theorem3_isDtFixedTimeISS_unperturbed {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {DM h d₀ : ℕ}
    (hass : DtNominalAssump qd Ad Bd₀) (hd₀ : d₀ ≤ DM) (hh : max DM n ≤ h)
    (hfd : ∀ k : ℕ, ∀ v : EuclideanSpace ℝ (Fin n), ‖fd k v‖ ≤ 0 * ‖v‖) :
    IsDtFixedTimeISS (D := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (E := EuclideanSpace ℝ (Fin n)) (fun _ ↦ True) (fun _ ↦ True)
      (fun _ vd x ↦ IsDtSol Ad Bd₀
        (dtControl Ad Bd₀ h (dtMeasConst d₀ x (fun k ↦ (vd k).2)))
        fd (fun k ↦ (vd k).1) x) := by
  obtain ⟨hqd, hn⟩ := hass.pos_index
  have hh1 : 1 ≤ h := hn.trans (le_trans (le_max_right DM n) hh)
  let W : ℕ := 3 * (qd + 1) * h
  let δ : ℝ := dtDeltaGain Ad Bd₀ Bd₀ 0 h d₀
  have hδ_pos : 0 < δ := dtDeltaGain_pos Ad Bd₀ Bd₀ 0 hn hh1
  rw [isDtFixedTimeISS_iff]
  refine ⟨fun r ↦ (2 * δ) * r, W, W, isClassK_two_mul hδ_pos, le_rfl,
    fun x₀ _ vd _ ↦ ⟨?_, fun x _ hx k hk ↦ ?_⟩⟩
  · let xSol := dtClosedLoopTraj Ad Bd₀ Bd₀ h (fun _ ↦ d₀) fd (fun k ↦ (vd k).1)
      (fun k ↦ (vd k).2) x₀
    refine ⟨xSol, ⟨dtClosedLoopTraj_zero _ _ _ _ _ _ _ _ _,
      isDtSol_dtClosedLoopTraj_const _ _ _ _ _ _ _ _ _⟩, fun y ⟨hy0, hy⟩ ↦ ?_⟩
    exact dtClosedLoopTraj_unique_const hy0 hy
  · exact norm_le_two_mul_dtIntervalSup_pair hδ_pos.le
      (theorem3_fixed_time_iss_unperturbed hass hd₀ hh (fun j ↦ hfd j (x j)) hx hk)

/-- **Theorem 3 / Appendix A2 (noise-free `3 * qd * h` stabilization)**: when `dBd = 0`,
`fd₀ = 0`, `wd₁ = 0`, and `wd₂ = 0`, both `x k` and `dtControl ... k` vanish for all
`k ≥ 3 * qd * h`. -/
theorem theorem3_fixed_time_convergence_noise_free_three_qd {qd : ℕ}
    {Ad : Matrix (Fin n) (Fin n) ℝ} {Bd₀ : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {DM h d₀ : ℕ}
    (hass : DtNominalAssump qd Ad Bd₀) (hd₀ : d₀ ≤ DM) (hh : max DM n ≤ h)
    (hfd : ∀ k : ℕ, ‖fd k (x k)‖ ≤ 0 * ‖x k‖)
    (hwd₁ : ∀ k : ℕ, ‖wd₁ k‖ ≤ 0) (hwd₂ : ∀ k : ℕ, ‖wd₂ k‖ ≤ 0)
    (hx : IsDtSol Ad Bd₀ (dtControl Ad Bd₀ h (dtMeasConst d₀ x wd₂)) fd wd₁ x)
    {k : ℕ} (hk : 3 * qd * h ≤ k) :
    x k = 0 ∧ dtControl Ad Bd₀ h (dtMeasConst d₀ x wd₂) k = 0 := by
  obtain ⟨_, hn⟩ := hass.pos_index
  have hh1 : 1 ≤ h := hn.trans (le_trans (le_max_right DM n) hh)
  have hd₀h : d₀ ≤ h := hd₀.trans (le_trans (le_max_left DM n) hh)
  have hx_zero : ∀ j : ℕ, 3 * qd * h ≤ j → x j = 0 := fun j hj ↦ by
    have hnorm := theorem3_fixed_time_iss_unperturbed_three_qd hass hd₀ hh hfd hx hj
    have hw1 : dtIntervalSup wd₁ (j - 3 * (qd + 1) * h) j ≤ 0 :=
      dtIntervalSup_le wd₁ (Nat.sub_le _ _) fun i _ ↦ hwd₁ i
    have hw2 : dtIntervalSup wd₂ (j - 3 * (qd + 1) * h) j ≤ 0 :=
      dtIntervalSup_le wd₂ (Nat.sub_le _ _) fun i _ ↦ hwd₂ i
    have hδ := dtDeltaGain_nonneg Ad Bd₀ Bd₀ 0 h d₀
    have hle : ‖x j‖ ≤ 0 :=
      hnorm.trans (mul_nonpos_of_nonneg_of_nonpos hδ (add_nonpos hw1 hw2))
    exact norm_le_zero_iff.mp hle
  rw [dtMeasConst_eq_dtMeasVarying]
  exact ⟨hx_zero k hk, dtControl_eq_zero_of_tail_zero hh1 (fun _ ↦ hd₀h) hx_zero hwd₂ hk⟩

/-- **Theorem 3 (noise-free fixed-time stabilization, `paper.tex:1454-1457`)**: when `dBd = 0`,
`fd₀ = 0`, `wd₁ = 0`, and `wd₂ = 0`, both the state `x k` and control `dtControl ... k` vanish
identically for all `k ≥ 3 * (qd + 1) * h`. -/
theorem theorem3_fixed_time_convergence_noise_free {qd : ℕ} {Ad : Matrix (Fin n) (Fin n) ℝ}
    {Bd₀ : Matrix (Fin n) (Fin m) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin n)} {DM h d₀ : ℕ}
    (hass : DtNominalAssump qd Ad Bd₀) (hd₀ : d₀ ≤ DM) (hh : max DM n ≤ h)
    (hfd : ∀ k : ℕ, ‖fd k (x k)‖ ≤ 0 * ‖x k‖)
    (hwd₁ : ∀ k : ℕ, ‖wd₁ k‖ ≤ 0) (hwd₂ : ∀ k : ℕ, ‖wd₂ k‖ ≤ 0)
    (hx : IsDtSol Ad Bd₀ (dtControl Ad Bd₀ h (dtMeasConst d₀ x wd₂)) fd wd₁ x)
    {k : ℕ} (hk : 3 * (qd + 1) * h ≤ k) :
    x k = 0 ∧ dtControl Ad Bd₀ h (dtMeasConst d₀ x wd₂) k = 0 :=
  theorem3_fixed_time_convergence_noise_free_three_qd hass hd₀ hh hfd hwd₁ hwd₂ hx (by nlinarith)

end Theorem3Main

section Proposition2FastVaryingScalarDelay

/-- Controllability of `(1, Bd₀)` in dimension `1` holds iff `Bd₀ 0 0 ≠ 0`. -/
theorem isControllable_finOne_iff (Bd₀ : Matrix (Fin 1) (Fin 1) ℝ) :
    Matrix.IsControllable (1 : Matrix (Fin 1) (Fin 1) ℝ) Bd₀ ↔ Bd₀ 0 0 ≠ 0 := by
  rw [Matrix.isControllable_iff_forall_exists_control_zero]
  constructor
  · intro hctrl h0
    obtain ⟨N, u, hu⟩ := hctrl (fun _ : Fin 1 ↦ (1 : ℝ))
    have hB0 : Bd₀ = 0 := by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; exact h0
    subst hB0
    have hzero : ∀ k : ℕ, Matrix.controlTrajectory (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 u k =
      0 := by
      intro k; induction k with
      | zero => simp [Matrix.controlTrajectory_zero]
      | succ k ih => simp [Matrix.controlTrajectory_succ, ih]
    have h1 := congr_fun (hu ▸ hzero N) 0
    simp at h1
  · intro hne x
    refine ⟨1, (fun _ _ ↦ x 0 / Bd₀ 0 0), ?_⟩
    ext i; rw [Fin.eq_zero i]
    simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, Matrix.mulVec, dotProduct,
      mul_div_cancel₀ _ hne]

/-- For `n = 1` and `Ad = 1`, Assumption 3 (`DtNominalAssump 1 1 Bd₀`) is equivalent to
controllability of `(1, Bd₀)`. -/
theorem dtNominalAssump_one_iff (Bd₀ : Matrix (Fin 1) (Fin 1) ℝ) :
    DtNominalAssump 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Bd₀ ↔
      Matrix.IsControllable (1 : Matrix (Fin 1) (Fin 1) ℝ) Bd₀ := by
  rw [dtNominalAssump_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_rfl, by simp, ?_⟩⟩
  intro h0
  have hentry := congr_fun (congr_fun h0 0) 0
  simp at hentry

/-- Explicit scalar formula for the periodic feedback gain block `dtGainBlock 1 [[Bd₀]] h r =
[[1 / (h * Bd₀)]]` when `Bd₀ ≠ 0` and `1 ≤ h`. -/
theorem dtGainBlock_one_finOne {Bd₀ : ℝ} (hBd₀ : Bd₀ ≠ 0) {h : ℕ} (hh : 1 ≤ h) (r : ℕ) :
    dtGainBlock (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of (fun _ _ : Fin 1 ↦ Bd₀)) h r =
      Matrix.of (fun _ _ : Fin 1 ↦ 1 / ((h : ℝ) * Bd₀)) := by
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ : Fin 1 ↦ Bd₀)
  have hgram : dtGramian (1 : Matrix (Fin 1) (Fin 1) ℝ) B h =
      Matrix.of (fun _ _ : Fin 1 ↦ (h : ℝ) * Bd₀ ^ 2) := by
    rw [dtGramian_eq_sum_mul_transpose_pow]
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.sum_apply]
    simp [B, Matrix.mul_apply, sq]
  have hinv : (dtGramian (1 : Matrix (Fin 1) (Fin 1) ℝ) B h)⁻¹ =
      Matrix.of (fun _ _ : Fin 1 ↦ 1 / ((h : ℝ) * Bd₀ ^ 2)) := by
    rw [hgram]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.of_apply, Matrix.one_apply_eq]
    field_simp [hh0, hBd₀]
  rw [dtGainBlock_def]
  change Bᵀ * (1 ^ (3 * h - r - 1))ᵀ * (dtGramian 1 B h)⁻¹ * 1 ^ (5 * h - r) = _
  simp only [one_pow, Matrix.transpose_one, Matrix.mul_one, hinv]
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.transpose_apply, Matrix.of_apply, B]
  field_simp [hh0, hBd₀]

/-- Scalar controller `(d_uu)` for the discrete-time single integrator (`Ad = 1`) with unknown
fast-varying measurement delay `d(k)`. -/
noncomputable def dtScalarControl (Bd₀ : ℝ) (h : ℕ) (d : ℕ → ℕ) (x wd₂ : ℕ → ℝ)
    (k : ℕ) : ℝ :=
  -(dtSwitch h k) / ((h : ℝ) * Bd₀) *
    (if k < h ∨ k - h < d (k - h) then 0 else x (k - h - d (k - h)) + wd₂ (k - h))

/-- Defining equation for `dtScalarControl`. -/
theorem dtScalarControl_def (Bd₀ : ℝ) (h : ℕ) (d : ℕ → ℕ) (x wd₂ : ℕ → ℝ) (k : ℕ) :
    dtScalarControl Bd₀ h d x wd₂ k =
      -(dtSwitch h k) / ((h : ℝ) * Bd₀) *
        (if k < h ∨ k - h < d (k - h) then 0 else x (k - h - d (k - h)) + wd₂ (k - h)) := by rfl

/-- Exact agreement between `dtScalarControl` and the scalar coordinate of `dtControl 1 [[Bd₀]]`
when `Bd₀ ≠ 0` and `1 ≤ h`. -/
theorem dtScalarControl_eq_dtControl {Bd₀ : ℝ} (hBd₀ : Bd₀ ≠ 0) {h : ℕ} (hh : 1 ≤ h)
    (d : ℕ → ℕ) (x wd₂ : ℕ → ℝ) (k : ℕ) :
    dtScalarControl Bd₀ h d x wd₂ k =
      (dtControl (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of (fun _ _ : Fin 1 ↦ Bd₀)) h
        (dtMeasVarying d (fun j ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x j))
          (fun j ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ wd₂ j))) k).ofLp 0 := by
  rw [dtScalarControl_def, dtControl_def, dtGain_def, dtGainBlock_one_finOne hBd₀ hh]
  by_cases hkh : k < h
  · simp [hkh, matMulVec_zero, smul_zero]
  · simp only [hkh, false_or, ↓reduceIte, dtMeasVarying_def]
    by_cases hkd : k - h < d (k - h)
    · simp [hkd, matMulVec_zero, smul_zero]
    · simp only [hkd, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ofLp_matMulVec,
        Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.of_apply, WithLp.ofLp_add, Pi.add_apply]
      ring

private lemma dtScalarControl_congr {Bd₀ : ℝ} {h : ℕ} {d : ℕ → ℕ}
    {x₁ x₂ wd₂ : ℕ → ℝ} {k : ℕ} (hx : ∀ j ≤ k, x₁ j = x₂ j) :
    dtScalarControl Bd₀ h d x₁ wd₂ k = dtScalarControl Bd₀ h d x₂ wd₂ k := by
  rw [dtScalarControl_def, dtScalarControl_def]
  split_ifs with hcond
  · rfl
  · rw [hx _ (by omega)]

private lemma norm_dtSol_varying_window {Bd₀ dBd : Matrix (Fin 1) (Fin 1) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin 1)} {d : ℕ → ℕ} {h : ℕ} {fd₀ : ℝ}
    (hh : 1 ≤ h) (hd : ∀ j : ℕ, d j ≤ h)
    (hctrl : Matrix.IsControllable (1 : Matrix (Fin 1) (Fin 1) ℝ) Bd₀)
    (hbdd : BddAbove
      ((fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖dtFd 1 Bd₀ dBd h 0 ^ i‖) '' Set.univ))
    (hfd₀ : 0 ≤ fd₀)
    (hfd : ∀ k : ℕ, ‖fd k (x k)‖ ≤ fd₀ * ‖x k‖)
    (hx : IsDtSol 1 (Bd₀ + dBd) (dtControl 1 Bd₀ h (dtMeasVarying d x wd₂)) fd wd₁ x)
    {k : ℕ} (hk : 3 * h ≤ k) :
    ‖x k‖ ≤
      dtRho 1 Bd₀ (Bd₀ + dBd) dBd fd₀ h 0 1 * dtIntervalSup x (k - 6 * h) k +
        dtDeltaGain 1 Bd₀ (Bd₀ + dBd) dBd h 0 *
          (dtIntervalSup wd₁ (k - 6 * h) k + dtIntervalSup wd₂ (k - 6 * h) k) := by
  have hwin := norm_dtSol_delay_contraction_window_shift_general (n := 1) (m := 1) (qd := 1)
    le_rfl le_rfl hh (Nat.zero_le h) (by simp) hctrl hd (fun _ _ _ ↦ by simp)
    (fun j m _ ↦ by
      have hdj := hd j
      simp only [one_pow, l2_opNorm_one_eq_one le_rfl, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
      exact_mod_cast (by omega : m - h - d j ≤ m - 0 - h))
    hbdd hfd₀ (by simpa only [mul_one] using hk) (fun j _ ↦ hfd j) hx
  simpa only [show 3 * (1 + 1) * h = 6 * h by ring] using hwin

/-- **Proposition 2 (`\label{corl2}`, `paper.tex:1462-1488`)**: For the
discrete-time single integrator (`n = 1`, `m = 1`, `Ad = 1`) with unknown fast-varying measurement
delay `d k ≤ DM`, `h ≥ max DM 1`, controllable `(1, Bd₀)`, and single contraction condition
`dtRho 1 Bd₀ (Bd₀ + dBd) dBd fd₀ h 0 1 < 1`, every closed-loop trajectory satisfies the `v3`
almost fixed-time ISS bound (`(\ref{x_k_1})` with `qd = 1`, horizon `6 * h = 3 * (1 + 1) * h`) for
all `k ≥ 6 * h`. -/
theorem proposition2_fastVarying_delay {Bd₀ dBd : Matrix (Fin 1) (Fin 1) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin 1)} {d : ℕ → ℕ} {DM h : ℕ} {fd₀ : ℝ}
    (hctrl : Matrix.IsControllable (1 : Matrix (Fin 1) (Fin 1) ℝ) Bd₀)
    (hd : ∀ k : ℕ, d k ≤ DM) (hh : max DM 1 ≤ h) (hfd₀ : 0 ≤ fd₀)
    (hρ : dtRho 1 Bd₀ (Bd₀ + dBd) dBd fd₀ h 0 1 < 1)
    (hfd : ∀ k : ℕ, ‖fd k (x k)‖ ≤ fd₀ * ‖x k‖)
    (hx : IsDtSol 1 (Bd₀ + dBd) (dtControl 1 Bd₀ h (dtMeasVarying d x wd₂)) fd wd₁ x)
    {k : ℕ} (hk : 6 * h ≤ k) :
    ‖x k‖ ≤
      dtIntervalSup x 0 (6 * h) *
          Real.exp (Real.log (dtRho 1 Bd₀ (Bd₀ + dBd) dBd fd₀ h 0 1) /
            ((6 * h : ℕ) : ℝ) * ((k - 6 * h : ℕ) : ℝ)) +
        dtDeltaGain 1 Bd₀ (Bd₀ + dBd) dBd h 0 *
            (dtIntervalSup wd₁ 0 k + dtIntervalSup wd₂ 0 k) /
          (1 - dtRho 1 Bd₀ (Bd₀ + dBd) dBd fd₀ h 0 1) ^ 2 := by
  have hh1 : 1 ≤ h := le_trans (le_max_right DM 1) hh
  have hdh : ∀ j : ℕ, d j ≤ h := fun j ↦ (hd j).trans (le_trans (le_max_left DM 1) hh)
  have hρ_nn : 0 ≤ dtRho 1 Bd₀ (Bd₀ + dBd) dBd fd₀ h 0 1 :=
    dtRho_nonneg 1 Bd₀ (Bd₀ + dBd) dBd hfd₀ h 0 1
  have hbdd := dtFd_bddAbove_of_dtRho_le (n := 1) (m := 1) le_rfl hh1 le_rfl (by simp)
    hfd₀ hρ_nn hρ le_rfl
  refine dtDelayBootstrap_iss (by omega : 1 ≤ 6 * h) hρ_nn hρ
    (dtDeltaGain_nonneg 1 Bd₀ (Bd₀ + dBd) dBd h 0) (fun j hj ↦ ?_) hk
  exact norm_dtSol_varying_window hh1 hdh hctrl hbdd hfd₀ hfd hx (by omega)

/-- **Proposition 2 (constant-bound disturbance corollary)**: specialization of
`proposition2_fastVarying_delay` under uniform disturbance bounds `wd₁Max` and `wd₂Max`. -/
theorem proposition2_fastVarying_delay_of_bounds {Bd₀ dBd : Matrix (Fin 1) (Fin 1) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin 1)} {d : ℕ → ℕ} {DM h : ℕ}
    {fd₀ wd₁Max wd₂Max : ℝ}
    (hctrl : Matrix.IsControllable (1 : Matrix (Fin 1) (Fin 1) ℝ) Bd₀)
    (hd : ∀ k : ℕ, d k ≤ DM) (hh : max DM 1 ≤ h)
    (hfd₀ : 0 ≤ fd₀)
    (hρ : dtRho 1 Bd₀ (Bd₀ + dBd) dBd fd₀ h 0 1 < 1)
    (hfd : ∀ k : ℕ, ‖fd k (x k)‖ ≤ fd₀ * ‖x k‖)
    (hwd₁ : ∀ k : ℕ, ‖wd₁ k‖ ≤ wd₁Max) (hwd₂ : ∀ k : ℕ, ‖wd₂ k‖ ≤ wd₂Max)
    (hx : IsDtSol 1 (Bd₀ + dBd) (dtControl 1 Bd₀ h (dtMeasVarying d x wd₂)) fd wd₁ x)
    {k : ℕ} (hk : 6 * h ≤ k) :
    ‖x k‖ ≤
      dtIntervalSup x 0 (6 * h) *
          Real.exp (Real.log (dtRho 1 Bd₀ (Bd₀ + dBd) dBd fd₀ h 0 1) /
            ((6 * h : ℕ) : ℝ) * ((k - 6 * h : ℕ) : ℝ)) +
        dtDeltaGain 1 Bd₀ (Bd₀ + dBd) dBd h 0 * (wd₁Max + wd₂Max) /
          (1 - dtRho 1 Bd₀ (Bd₀ + dBd) dBd fd₀ h 0 1) ^ 2 := by
  have hmain := proposition2_fastVarying_delay hctrl hd hh hfd₀ hρ hfd hx hk
  have hw1 : dtIntervalSup wd₁ 0 k ≤ wd₁Max :=
    dtIntervalSup_le wd₁ (Nat.zero_le k) fun j _ ↦ hwd₁ j
  have hw2 : dtIntervalSup wd₂ 0 k ≤ wd₂Max :=
    dtIntervalSup_le wd₂ (Nat.zero_le k) fun j _ ↦ hwd₂ j
  have hδ := dtDeltaGain_nonneg 1 Bd₀ (Bd₀ + dBd) dBd h 0
  have hden : 0 < (1 - dtRho 1 Bd₀ (Bd₀ + dBd) dBd fd₀ h 0 1) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr hρ)
  have hdiv : dtDeltaGain 1 Bd₀ (Bd₀ + dBd) dBd h 0 *
        (dtIntervalSup wd₁ 0 k + dtIntervalSup wd₂ 0 k) /
        (1 - dtRho 1 Bd₀ (Bd₀ + dBd) dBd fd₀ h 0 1) ^ 2 ≤
      dtDeltaGain 1 Bd₀ (Bd₀ + dBd) dBd h 0 * (wd₁Max + wd₂Max) /
        (1 - dtRho 1 Bd₀ (Bd₀ + dBd) dBd fd₀ h 0 1) ^ 2 := by
    gcongr
  exact hmain.trans (add_le_add le_rfl hdiv)

/-- **Proposition 2 (unperturbed moving-window fixed-time ISS)**: when `dBd = 0` and `fd₀ = 0`,
`‖x k‖ ≤ dtDeltaGain 1 Bd₀ Bd₀ 0 h 0 * (dtIntervalSup wd₁ (k - 6 * h) k +
dtIntervalSup wd₂ (k - 6 * h) k)` for all `k ≥ 6 * h` (and in fact for all `k ≥ 3 * h`). -/
theorem proposition2_fastVarying_delay_unperturbed {Bd₀ : Matrix (Fin 1) (Fin 1) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin 1)} {d : ℕ → ℕ} {DM h : ℕ}
    (hctrl : Matrix.IsControllable (1 : Matrix (Fin 1) (Fin 1) ℝ) Bd₀)
    (hd : ∀ k : ℕ, d k ≤ DM) (hh : max DM 1 ≤ h)
    (hfd : ∀ k : ℕ, ‖fd k (x k)‖ ≤ 0 * ‖x k‖)
    (hx : IsDtSol 1 Bd₀ (dtControl 1 Bd₀ h (dtMeasVarying d x wd₂)) fd wd₁ x)
    {k : ℕ} (hk : 6 * h ≤ k) :
    ‖x k‖ ≤
      dtDeltaGain 1 Bd₀ Bd₀ 0 h 0 *
        (dtIntervalSup wd₁ (k - 6 * h) k + dtIntervalSup wd₂ (k - 6 * h) k) := by
  have hh1 : 1 ≤ h := le_trans (le_max_right DM 1) hh
  have hdh : ∀ j : ℕ, d j ≤ h := fun j ↦ (hd j).trans (le_trans (le_max_left DM 1) hh)
  have hbdd := dtFd_bddAbove_of_pow_eq_zero (n := 1) (m := 1) le_rfl le_rfl
    (dtFd_zero_dBd_pow_eq_zero (Ad := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Bd₀ (h := h) (d₀ := 0)
      (qd := 1) (by simp) le_rfl)
  have hx' : IsDtSol 1 (Bd₀ + 0) (dtControl 1 Bd₀ h (dtMeasVarying d x wd₂)) fd wd₁ x := by
    rwa [add_zero]
  have hwin := norm_dtSol_varying_window (h := h) (k := k) hh1 hdh hctrl hbdd le_rfl hfd hx'
    (by omega)
  rw [dtRho_eq_zero_of_zero_pert Bd₀ (Bd₀ + 0) rfl rfl
    (Ad := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (h := h) (d₀ := 0) (qd := 1) (by simp) le_rfl,
    zero_mul, zero_add, add_zero] at hwin
  exact hwin

/-- **Proposition 2 / Definition 3**: in the
unperturbed single-integrator case with unknown fast-varying delay, the closed-loop system satisfies
`IsDtFixedTimeISS` with settling horizon `T₁ = T₂ = 6 * h`. -/
theorem proposition2_isDtFixedTimeISS_unperturbed {Bd₀ : Matrix (Fin 1) (Fin 1) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {d : ℕ → ℕ} {DM h : ℕ}
    (hctrl : Matrix.IsControllable (1 : Matrix (Fin 1) (Fin 1) ℝ) Bd₀)
    (hd : ∀ k : ℕ, d k ≤ DM) (hh : max DM 1 ≤ h)
    (hfd : ∀ k : ℕ, ∀ v : EuclideanSpace ℝ (Fin 1), ‖fd k v‖ ≤ 0 * ‖v‖) :
    IsDtFixedTimeISS (D := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (E := EuclideanSpace ℝ (Fin 1)) (fun _ ↦ True) (fun _ ↦ True)
      (fun _ vd x ↦ IsDtSol 1 Bd₀
        (dtControl 1 Bd₀ h (dtMeasVarying d x (fun k ↦ (vd k).2)))
        fd (fun k ↦ (vd k).1) x) := by
  have hh1 : 1 ≤ h := le_trans (le_max_right DM 1) hh
  let δ : ℝ := dtDeltaGain 1 Bd₀ Bd₀ 0 h 0
  have hδ_pos : 0 < δ := dtDeltaGain_pos 1 Bd₀ Bd₀ 0 le_rfl hh1
  rw [isDtFixedTimeISS_iff]
  refine ⟨fun r ↦ (2 * δ) * r, 6 * h, 6 * h, isClassK_two_mul hδ_pos, le_rfl,
    fun x₀ _ vd _ ↦ ⟨?_, fun x _ hx k hk ↦ ?_⟩⟩
  · let xSol := dtClosedLoopTraj 1 Bd₀ Bd₀ h d fd (fun k ↦ (vd k).1) (fun k ↦ (vd k).2) x₀
    refine ⟨xSol, ⟨dtClosedLoopTraj_zero _ _ _ _ _ _ _ _ _,
      isDtSol_dtClosedLoopTraj _ _ _ _ _ _ _ _ _⟩, fun y ⟨hy0, hy⟩ ↦ ?_⟩
    exact dtClosedLoopTraj_unique hy0 hy
  · exact norm_le_two_mul_dtIntervalSup_pair hδ_pos.le
      (proposition2_fastVarying_delay_unperturbed hctrl hd hh (fun j ↦ hfd j (x j)) hx hk)

/-- **Proposition 2 (noise-free specialization)**: when `dBd = 0`, `fd₀ = 0`, `wd₁ = 0`, and
`wd₂ = 0`, both the state `x k` and control `dtControl ... k` vanish for all `k ≥ 6 * h`. -/
theorem proposition2_fastVarying_delay_noise_free {Bd₀ : Matrix (Fin 1) (Fin 1) ℝ}
    {fd : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {wd₁ wd₂ x : ℕ → EuclideanSpace ℝ (Fin 1)} {d : ℕ → ℕ} {DM h : ℕ}
    (hctrl : Matrix.IsControllable (1 : Matrix (Fin 1) (Fin 1) ℝ) Bd₀)
    (hd : ∀ k : ℕ, d k ≤ DM) (hh : max DM 1 ≤ h)
    (hfd : ∀ k : ℕ, ‖fd k (x k)‖ ≤ 0 * ‖x k‖)
    (hwd₁ : ∀ k : ℕ, ‖wd₁ k‖ ≤ 0) (hwd₂ : ∀ k : ℕ, ‖wd₂ k‖ ≤ 0)
    (hx : IsDtSol 1 Bd₀ (dtControl 1 Bd₀ h (dtMeasVarying d x wd₂)) fd wd₁ x)
    {k : ℕ} (hk : 6 * h ≤ k) :
    x k = 0 ∧ dtControl 1 Bd₀ h (dtMeasVarying d x wd₂) k = 0 := by
  have hh1 : 1 ≤ h := le_trans (le_max_right DM 1) hh
  have hdh : ∀ j : ℕ, d j ≤ h := fun j ↦ (hd j).trans (le_trans (le_max_left DM 1) hh)
  have hx_zero : ∀ j : ℕ, 6 * h ≤ j → x j = 0 := fun j hj ↦ by
    have hnorm := proposition2_fastVarying_delay_unperturbed hctrl hd hh hfd hx hj
    have hw1 : dtIntervalSup wd₁ (j - 6 * h) j ≤ 0 :=
      dtIntervalSup_le wd₁ (Nat.sub_le _ _) fun i _ ↦ hwd₁ i
    have hw2 : dtIntervalSup wd₂ (j - 6 * h) j ≤ 0 :=
      dtIntervalSup_le wd₂ (Nat.sub_le _ _) fun i _ ↦ hwd₂ i
    have hδ := dtDeltaGain_nonneg 1 Bd₀ Bd₀ 0 h 0
    exact norm_le_zero_iff.mp (hnorm.trans (mul_nonpos_of_nonneg_of_nonpos hδ (add_nonpos hw1 hw2)))
  refine ⟨hx_zero k hk, dtControl_eq_zero_of_tail_zero (n₀ := 2) hh1 hdh
    (fun j hj ↦ hx_zero j (by omega)) hwd₂ (by omega)⟩

/-- **Proposition 2 (`\label{corl2}`, `paper.tex:1464-1488`, scalar `ℕ → ℝ`
formulation)**: Native `ℕ → ℝ` state-space formulation of Proposition 2 with `x, wd₁, wd₂ : ℕ → ℝ`,
`Bd₀ ≠ 0`, `h ≥ max DM 1`, single contraction `dtRho ... 1 < 1`, locally bounded disturbance
suprema, and `v3` settling horizon `6 * h`. -/
theorem proposition2_fastVarying_delay_scalar {Bd₀ dBd : ℝ}
    {fd : ℕ → ℝ → ℝ} {wd₁ wd₂ x : ℕ → ℝ} {d : ℕ → ℕ} {DM h : ℕ} {fd₀ : ℝ}
    (hBd₀ : Bd₀ ≠ 0) (hd : ∀ k : ℕ, d k ≤ DM) (hh : max DM 1 ≤ h) (hfd₀ : 0 ≤ fd₀)
    (hρ : dtRho 1 (Matrix.of (fun _ _ : Fin 1 ↦ Bd₀))
      (Matrix.of (fun _ _ : Fin 1 ↦ Bd₀) + Matrix.of (fun _ _ : Fin 1 ↦ dBd))
      (Matrix.of (fun _ _ : Fin 1 ↦ dBd)) fd₀ h 0 1 < 1)
    (hfd : ∀ k : ℕ, |fd k (x k)| ≤ fd₀ * |x k|)
    (hx : ∀ k : ℕ, x (k + 1) = x k + (Bd₀ + dBd) * dtScalarControl Bd₀ h d x wd₂ k +
      fd k (x k) + wd₁ k)
    {k : ℕ} (hk : 6 * h ≤ k) :
    |x k| ≤
      dtIntervalSup x 0 (6 * h) *
          Real.exp (Real.log (dtRho 1 (Matrix.of (fun _ _ : Fin 1 ↦ Bd₀))
              (Matrix.of (fun _ _ : Fin 1 ↦ Bd₀) + Matrix.of (fun _ _ : Fin 1 ↦ dBd))
              (Matrix.of (fun _ _ : Fin 1 ↦ dBd)) fd₀ h 0 1) /
            ((6 * h : ℕ) : ℝ) * ((k - 6 * h : ℕ) : ℝ)) +
        dtDeltaGain 1 (Matrix.of (fun _ _ : Fin 1 ↦ Bd₀))
            (Matrix.of (fun _ _ : Fin 1 ↦ Bd₀) + Matrix.of (fun _ _ : Fin 1 ↦ dBd))
            (Matrix.of (fun _ _ : Fin 1 ↦ dBd)) h 0 *
            (dtIntervalSup wd₁ 0 k + dtIntervalSup wd₂ 0 k) /
          (1 - dtRho 1 (Matrix.of (fun _ _ : Fin 1 ↦ Bd₀))
            (Matrix.of (fun _ _ : Fin 1 ↦ Bd₀) + Matrix.of (fun _ _ : Fin 1 ↦ dBd))
            (Matrix.of (fun _ _ : Fin 1 ↦ dBd)) fd₀ h 0 1) ^ 2 := by
  have hh1 : 1 ≤ h := le_trans (le_max_right DM 1) hh
  let xE : ℕ → EuclideanSpace ℝ (Fin 1) := fun j ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x j)
  let wd₁E : ℕ → EuclideanSpace ℝ (Fin 1) := fun j ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ wd₁ j)
  let wd₂E : ℕ → EuclideanSpace ℝ (Fin 1) := fun j ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ wd₂ j)
  let fdE : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun j v ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ fd j (v.ofLp 0))
  let Bd₀M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ : Fin 1 ↦ Bd₀)
  let dBdM : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ : Fin 1 ↦ dBd)
  have hctrl : Matrix.IsControllable (1 : Matrix (Fin 1) (Fin 1) ℝ) Bd₀M :=
    (isControllable_finOne_iff Bd₀M).mpr hBd₀
  have hsolE : IsDtSol 1 (Bd₀M + dBdM) (dtControl 1 Bd₀M h (dtMeasVarying d xE wd₂E))
      fdE wd₁E xE := by
    rw [isDtSol_iff]; intro j; ext i; rw [Fin.eq_zero i]
    have hmul : (matMulVec (Bd₀M + dBdM)
        (dtControl 1 Bd₀M h (dtMeasVarying d xE wd₂E) j)).ofLp 0 =
        (Bd₀ + dBd) * dtScalarControl Bd₀ h d x wd₂ j := by
      have hsc := dtScalarControl_eq_dtControl hBd₀ hh1 d x wd₂ j
      dsimp only [Bd₀M, dBdM, xE, wd₂E]
      simp only [ofLp_matMulVec, Matrix.mulVec, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.add_apply, Matrix.of_apply]
      rw [← hsc]
    have hone : (matMulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) (xE j)).ofLp 0 = x j := by
      rw [one_matMulVec]
    change (xE (j + 1)).ofLp 0 =
      (matMulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) (xE j) +
        matMulVec (Bd₀M + dBdM) (dtControl 1 Bd₀M h (dtMeasVarying d xE wd₂E) j) +
        fdE j (xE j) + wd₁E j).ofLp 0
    rw [WithLp.ofLp_add, WithLp.ofLp_add, WithLp.ofLp_add, Pi.add_apply, Pi.add_apply,
      Pi.add_apply, hone, hmul]
    exact hx j
  have hsup_eq : ∀ (f : ℕ → ℝ) (a b : ℕ),
      dtIntervalSup (fun j ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f j)) a b =
        dtIntervalSup f a b := fun f a b ↦ by
    by_cases hab : a ≤ b
    · rw [dtIntervalSup_of_le _ hab, dtIntervalSup_of_le _ hab]
      congr 1; ext j; rw [norm_finOne_toLp, Real.norm_eq_abs]
    · rw [dtIntervalSup_def, dite_eq_right hab, dtIntervalSup_def, dite_eq_right hab]
  have hmain := proposition2_fastVarying_delay (Bd₀ := Bd₀M) (dBd := dBdM)
    (fd := fdE) (wd₁ := wd₁E) (wd₂ := wd₂E) (x := xE) hctrl hd hh hfd₀ hρ
    (fun j ↦ by rw [show ‖fdE j (xE j)‖ = |fd j (x j)| from norm_finOne_toLp _,
      norm_finOne_toLp]; exact hfd j) hsolE hk
  rwa [norm_finOne_toLp, hsup_eq x 0 (6 * h), hsup_eq wd₁ 0 k, hsup_eq wd₂ 0 k] at hmain

/-- **Proposition 2 (unperturbed scalar `ℕ → ℝ` moving-window bound)**: when `dBd = 0` and
`fd₀ = 0`, `|x k| ≤ dtDeltaGain 1 [[Bd₀]] [[Bd₀]] 0 h 0 * (dtIntervalSup wd₁ (k - 6 * h) k +
dtIntervalSup wd₂ (k - 6 * h) k)` for all `k ≥ 6 * h`. -/
theorem proposition2_fastVarying_delay_scalar_unperturbed {Bd₀ : ℝ}
    {fd : ℕ → ℝ → ℝ} {wd₁ wd₂ x : ℕ → ℝ} {d : ℕ → ℕ} {DM h : ℕ}
    (hBd₀ : Bd₀ ≠ 0) (hd : ∀ k : ℕ, d k ≤ DM) (hh : max DM 1 ≤ h)
    (hfd : ∀ k : ℕ, |fd k (x k)| ≤ 0 * |x k|)
    (hx : ∀ k : ℕ, x (k + 1) = x k + Bd₀ * dtScalarControl Bd₀ h d x wd₂ k +
      fd k (x k) + wd₁ k)
    {k : ℕ} (hk : 6 * h ≤ k) :
    |x k| ≤
      dtDeltaGain 1 (Matrix.of (fun _ _ : Fin 1 ↦ Bd₀))
        (Matrix.of (fun _ _ : Fin 1 ↦ Bd₀)) 0 h 0 *
        (dtIntervalSup wd₁ (k - 6 * h) k + dtIntervalSup wd₂ (k - 6 * h) k) := by
  have hh1 : 1 ≤ h := le_trans (le_max_right DM 1) hh
  let xE : ℕ → EuclideanSpace ℝ (Fin 1) := fun j ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x j)
  let wd₁E : ℕ → EuclideanSpace ℝ (Fin 1) := fun j ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ wd₁ j)
  let wd₂E : ℕ → EuclideanSpace ℝ (Fin 1) := fun j ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ wd₂ j)
  let fdE : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun j v ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ fd j (v.ofLp 0))
  let Bd₀M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ : Fin 1 ↦ Bd₀)
  have hctrl : Matrix.IsControllable (1 : Matrix (Fin 1) (Fin 1) ℝ) Bd₀M :=
    (isControllable_finOne_iff Bd₀M).mpr hBd₀
  have hsolE : IsDtSol 1 Bd₀M (dtControl 1 Bd₀M h (dtMeasVarying d xE wd₂E)) fdE wd₁E xE := by
    rw [isDtSol_iff]; intro j; ext i; rw [Fin.eq_zero i]
    have hmul : (matMulVec Bd₀M
        (dtControl 1 Bd₀M h (dtMeasVarying d xE wd₂E) j)).ofLp 0 =
        Bd₀ * dtScalarControl Bd₀ h d x wd₂ j := by
      have hsc := dtScalarControl_eq_dtControl hBd₀ hh1 d x wd₂ j
      dsimp only [Bd₀M, xE, wd₂E]
      simp only [ofLp_matMulVec, Matrix.mulVec, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply]
      rw [← hsc]
    have hone : (matMulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) (xE j)).ofLp 0 = x j := by
      rw [one_matMulVec]
    change (xE (j + 1)).ofLp 0 =
      (matMulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) (xE j) +
        matMulVec Bd₀M (dtControl 1 Bd₀M h (dtMeasVarying d xE wd₂E) j) +
        fdE j (xE j) + wd₁E j).ofLp 0
    rw [WithLp.ofLp_add, WithLp.ofLp_add, WithLp.ofLp_add, Pi.add_apply, Pi.add_apply,
      Pi.add_apply, hone, hmul]
    exact hx j
  have hsup_eq : ∀ (f : ℕ → ℝ) (a b : ℕ),
      dtIntervalSup (fun j ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f j)) a b =
        dtIntervalSup f a b := fun f a b ↦ by
    by_cases hab : a ≤ b
    · rw [dtIntervalSup_of_le _ hab, dtIntervalSup_of_le _ hab]
      congr 1; ext j; rw [norm_finOne_toLp, Real.norm_eq_abs]
    · rw [dtIntervalSup_def, dite_eq_right hab, dtIntervalSup_def, dite_eq_right hab]
  have hmain := proposition2_fastVarying_delay_unperturbed hctrl hd hh
    (fun j ↦ by rw [show ‖fdE j (xE j)‖ = |fd j (x j)| from norm_finOne_toLp _,
      norm_finOne_toLp]; exact hfd j) hsolE hk
  rwa [norm_finOne_toLp, hsup_eq wd₁ (k - 6 * h) k, hsup_eq wd₂ (k - 6 * h) k] at hmain

/-- **Proposition 2 / Definition 3 (scalar `ℕ → ℝ` `IsDtFixedTimeISS`)**: in the unperturbed
scalar setting, the closed-loop system is discrete-time fixed-time ISS (`IsDtFixedTimeISS` on `ℝ`)
with settling horizon `T₁ = T₂ = 6 * h`. -/
theorem proposition2_isDtFixedTimeISS_scalar_unperturbed {Bd₀ : ℝ}
    {fd : ℕ → ℝ → ℝ} {d : ℕ → ℕ} {DM h : ℕ}
    (hBd₀ : Bd₀ ≠ 0) (hd : ∀ k : ℕ, d k ≤ DM) (hh : max DM 1 ≤ h)
    (hfd : ∀ k : ℕ, ∀ v : ℝ, |fd k v| ≤ 0 * |v|) :
    IsDtFixedTimeISS (D := ℝ × ℝ) (E := ℝ) (fun _ ↦ True) (fun _ ↦ True)
      (fun _ vd x ↦ ∀ k : ℕ, x (k + 1) =
        x k + Bd₀ * dtScalarControl Bd₀ h d x (fun j ↦ (vd j).2) k + fd k (x k) + (vd k).1) := by
  have hh1 : 1 ≤ h := le_trans (le_max_right DM 1) hh
  let Bd₀M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ : Fin 1 ↦ Bd₀)
  let δ : ℝ := dtDeltaGain 1 Bd₀M Bd₀M 0 h 0
  have hδ_pos : 0 < δ := dtDeltaGain_pos 1 Bd₀M Bd₀M 0 le_rfl hh1
  rw [isDtFixedTimeISS_iff]
  refine ⟨fun r ↦ (2 * δ) * r, 6 * h, 6 * h, isClassK_two_mul hδ_pos, le_rfl,
    fun x₀ _ vd _ ↦ ⟨?_, fun x _ hx k hk ↦ ?_⟩⟩
  · let fdE : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun j v ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ fd j (v.ofLp 0))
    let wd₁E : ℕ → EuclideanSpace ℝ (Fin 1) := fun j ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (vd j).1)
    let wd₂E : ℕ → EuclideanSpace ℝ (Fin 1) := fun j ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (vd j).2)
    let xE := dtClosedLoopTraj 1 Bd₀M Bd₀M h d fdE wd₁E wd₂E (WithLp.toLp 2 (fun _ : Fin 1 ↦ x₀))
    let xSol : ℕ → ℝ := fun j ↦ (xE j).ofLp 0
    have hxSol_0 : xSol 0 = x₀ := by dsimp only [xSol, xE]; rw [dtClosedLoopTraj_zero]
    have hxSol_step : ∀ j : ℕ, xSol (j + 1) =
        xSol j + Bd₀ * dtScalarControl Bd₀ h d xSol (fun i ↦ (vd i).2) j +
          fd j (xSol j) + (vd j).1 := by
      intro j
      have hsucc := dtClosedLoopTraj_succ 1 Bd₀M Bd₀M h d fdE wd₁E wd₂E
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ x₀)) j
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hsucc
      have hxE_eq : xE = fun i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ xSol i) := by
        ext i r; rw [Fin.eq_zero r]
      have hmul : (matMulVec Bd₀M
          (dtControl 1 Bd₀M h (dtMeasVarying d xE wd₂E) j)).ofLp 0 =
          Bd₀ * dtScalarControl Bd₀ h d xSol (fun i ↦ (vd i).2) j := by
        have hsc := dtScalarControl_eq_dtControl hBd₀ hh1 d xSol (fun i ↦ (vd i).2) j
        rw [hxE_eq]
        dsimp only [Bd₀M, wd₂E]
        simp only [ofLp_matMulVec, Matrix.mulVec, dotProduct, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply]
        rw [← hsc]
      have hone : (matMulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) (xE j)).ofLp 0 = xSol j := by
        rw [one_matMulVec]
      change xSol (j + 1) = (matMulVec 1 (xE j) +
        matMulVec Bd₀M (dtControl 1 Bd₀M h (dtMeasVarying d xE wd₂E) j) +
        fdE j (xE j) + wd₁E j).ofLp 0 at hcoord
      rw [WithLp.ofLp_add, WithLp.ofLp_add, WithLp.ofLp_add, Pi.add_apply, Pi.add_apply,
        Pi.add_apply, hone, hmul] at hcoord
      exact hcoord
    refine ⟨xSol, ⟨hxSol_0, hxSol_step⟩, fun y ⟨hy0, hy⟩ ↦ ?_⟩
    funext j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      cases j with
      | zero => rw [hy0, hxSol_0]
      | succ m =>
        rw [hy m, hxSol_step m, ih m (Nat.lt_succ_self m),
          dtScalarControl_congr fun i hi ↦ ih i (by omega)]
  · exact norm_le_two_mul_dtIntervalSup_pair hδ_pos.le (by
      rw [Real.norm_eq_abs]
      exact proposition2_fastVarying_delay_scalar_unperturbed hBd₀ hd hh
        (fun j ↦ hfd j (x j)) hx hk)

/-- **Proposition 2 (noise-free scalar `ℕ → ℝ` specialization)**: when `dBd = 0`, `fd₀ = 0`,
`wd₁ = 0`, and `wd₂ = 0`, both the scalar state `x k` and control `dtScalarControl ... k` vanish
for all `k ≥ 6 * h`. -/
theorem proposition2_fastVarying_delay_scalar_noise_free {Bd₀ : ℝ}
    {fd : ℕ → ℝ → ℝ} {wd₁ wd₂ x : ℕ → ℝ} {d : ℕ → ℕ} {DM h : ℕ}
    (hBd₀ : Bd₀ ≠ 0) (hd : ∀ k : ℕ, d k ≤ DM) (hh : max DM 1 ≤ h)
    (hfd : ∀ k : ℕ, |fd k (x k)| ≤ 0 * |x k|)
    (hwd₁ : ∀ k : ℕ, |wd₁ k| ≤ 0) (hwd₂ : ∀ k : ℕ, |wd₂ k| ≤ 0)
    (hx : ∀ k : ℕ, x (k + 1) = x k + Bd₀ * dtScalarControl Bd₀ h d x wd₂ k +
      fd k (x k) + wd₁ k)
    {k : ℕ} (hk : 6 * h ≤ k) :
    x k = 0 ∧ dtScalarControl Bd₀ h d x wd₂ k = 0 := by
  have hh1 : 1 ≤ h := le_trans (le_max_right DM 1) hh
  have hdh : ∀ j : ℕ, d j ≤ h := fun j ↦ (hd j).trans (le_trans (le_max_left DM 1) hh)
  have hx_zero : ∀ j : ℕ, 6 * h ≤ j → x j = 0 := fun j hj ↦ by
    have hnorm := proposition2_fastVarying_delay_scalar_unperturbed hBd₀ hd hh hfd hx hj
    have hw1 : dtIntervalSup wd₁ (j - 6 * h) j ≤ 0 :=
      dtIntervalSup_le wd₁ (Nat.sub_le _ _) fun i _ ↦ by simpa only [Real.norm_eq_abs] using hwd₁ i
    have hw2 : dtIntervalSup wd₂ (j - 6 * h) j ≤ 0 :=
      dtIntervalSup_le wd₂ (Nat.sub_le _ _) fun i _ ↦ by simpa only [Real.norm_eq_abs] using hwd₂ i
    have hδ := dtDeltaGain_nonneg 1 (Matrix.of (fun _ _ : Fin 1 ↦ Bd₀))
      (Matrix.of (fun _ _ : Fin 1 ↦ Bd₀)) 0 h 0
    exact abs_nonpos_iff.mp (hnorm.trans (mul_nonpos_of_nonneg_of_nonpos hδ (add_nonpos hw1 hw2)))
  refine ⟨hx_zero k hk, ?_⟩
  rw [dtScalarControl_def]
  by_cases hmod : k % (3 * h) < 2 * h
  · rw [dtSwitch_eq_zero_of_mod_lt hmod, neg_zero, zero_div, zero_mul]
  · have hkh : ¬ (k < h) := by omega
    have hl_ge : 2 ≤ k / (3 * h) := (Nat.le_div_iff_mul_le (by omega : 0 < 3 * h)).mpr (by omega)
    have hk_eq : k = 3 * h * (k / (3 * h)) + k % (3 * h) := (Nat.div_add_mod k (3 * h)).symm
    have hmul_ge : 6 * h ≤ 3 * h * (k / (3 * h)) := by nlinarith
    have hdkh : d (k - h) ≤ h := hdh (k - h)
    have hkd : ¬ (k - h < d (k - h)) := by omega
    rw [ite_eq_right_iff.mpr (fun hcond ↦ absurd hcond (not_or.mpr ⟨hkh, hkd⟩)),
      hx_zero (k - h - d (k - h)) (by omega), abs_nonpos_iff.mp (hwd₂ (k - h)), add_zero,
      mul_zero]

end Proposition2FastVaryingScalarDelay

end Papers.arxiv_2607_24595
