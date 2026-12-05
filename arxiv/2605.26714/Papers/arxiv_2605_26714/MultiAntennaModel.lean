module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Askin Altinoklu, Leila Musavian,
   "Amplitude-Tunable Pinching Antenna Systems: Single-Mode Phase-Mismatch Radiation and
   Multiuser Beamforming", arXiv:2605.26714 (v1), https://arxiv.org/abs/2605.26714v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2605_26714.CoupledMode

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Function.OfArity

/-!
# Multi-Antenna Cascaded Signal Model, AT-PASS, and Equal-Power Radiation

This module formalizes Section II-B (Multi-Antenna Signal Model with Phase-Mismatch-Induced
Amplitude Control, Equations (7)–(13)), Lemma 1 (`AT-PASS`), Lemma 2 (`EPA-PASS`), and Appendix A
(Proof of Lemma 2, Equations (26)–(28)) of *Amplitude-Tunable Pinching Antenna Systems: Single-Mode
Phase-Mismatch Radiation and Multiuser Beamforming* (`arXiv:2605.26714v1`) in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2605_26714.waveguideProp`,
  `Papers.arxiv_2605_26714.cascadedCoeff`,
  `Papers.arxiv_2605_26714.radiatedSignal`,
  `Papers.arxiv_2605_26714.radiatedPower`: in-waveguide propagation factor
  $g_n = e^{-(\alpha_g + j\beta_g)z_n}$, cascaded transmission coefficient
  $a_n = (\prod_{i < n} T_{11}^{(i)}) T_{21}^{(n)}$, radiated signal $x_n = a_n g_n$, and
  radiated power $P_n = |a_n|^2 e^{-2\alpha_g z_n}$.
* `Papers.arxiv_2605_26714.atPass_norm_transmissionCoeff₂₁`,
  `Papers.arxiv_2605_26714.atPass_polar_transmissionCoeff₂₁`,
  `Papers.arxiv_2605_26714.atPass_arg_transmissionCoeff₂₁`,
  `Papers.arxiv_2605_26714.atPass_multiAntenna_controllability`: formalization of Lemma 1
  (`AT-PASS`) characterizing elementwise amplitude, phase, and full dynamic-range controllability
  over $\mathcal{B} = [0, \pi\sqrt{3}/L_0]$.
* `Papers.arxiv_2605_26714.invNormSinc`,
  `Papers.arxiv_2605_26714.equalPowerPhaseMismatch`,
  `Papers.arxiv_2605_26714.epaPass_lossless_equal_power`,
  `Papers.arxiv_2605_26714.epaPass_lossy_equal_power`: formalization of Lemma 2 (`EPA-PASS`)
  and Appendix A for both lossless ($\alpha_g = 0$) and general lossy ($\alpha_g \ge 0$)
  waveguides.

## Formalization Notes

* In Lemma 2 (Equation (12)), inactive elements ($n \notin \mathcal{M}$) are assigned
  $\Delta\beta_n = 0$, whereas $\Delta\beta_n = 0$ corresponds to phase-matched full radiation
  $\mathcal{T}(0) = 1$ rather than suppression $\mathcal{T}(\pi\sqrt{3}/L_0) = 0$.
* In the display following Equation (13), $\delta_m$ is written with $e^{-\alpha_g z_m}$ instead of
  $e^{-2\alpha_g z_m}$, and in Appendix Equation (27) the cascaded denominator
  $e^{-2\alpha_g z_m} - (m-1)P^{\mathrm{equal}}$ neglects inter-element attenuation
  $e^{-2\alpha_g(z_m - z_i)}$ when $\alpha_g > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2605_26714

open scoped BigOperators Real

/-! ### In-Waveguide Propagation and Cascaded Transmission Coefficients -/

/-- Unperturbed in-waveguide propagation factor $g_n = e^{-(\alpha_g + j\beta_g) z_n}$ sampled at
longitudinal coordinate $z_n$. -/
noncomputable def waveguideProp (αg βg z : ℝ) : ℂ :=
  Complex.exp (-((αg : ℂ) + Complex.I * (βg : ℂ)) * (z : ℂ))

@[simp]
lemma normSq_waveguideProp (αg βg z : ℝ) :
    Complex.normSq (waveguideProp αg βg z) = Real.exp (-2 * αg * z) := by
  unfold waveguideProp
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
  have hre : (-((αg : ℂ) + Complex.I * (βg : ℂ)) * (z : ℂ)).re = -(αg * z) := by
    simp
  rw [hre, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Cascaded transmission coefficient $a_n = (\prod_{i < n} T_{11}^{(i)}) T_{21}^{(n)}$ of the
$n$-th pinching antenna along a single waveguide. -/
noncomputable def cascadedCoeff {Nₐ : ℕ} (L₀ : ℝ) (Δβ : Fin Nₐ → ℝ) (n : Fin Nₐ) : ℂ :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin Nₐ ↦ i < n), transmissionCoeff₁₁ (Δβ i) L₀) *
    transmissionCoeff₂₁ (Δβ n) L₀

/-- Complex radiated signal $x_n = a_n g_n$ emitted by the $n$-th pinching antenna. -/
noncomputable def radiatedSignal {Nₐ : ℕ} (αg βg L₀ : ℝ) (z Δβ : Fin Nₐ → ℝ) (n : Fin Nₐ) : ℂ :=
  cascadedCoeff L₀ Δβ n * waveguideProp αg βg (z n)

/-- Radiated power $P_n = |a_n|^2 e^{-2\alpha_g z_n}$ of the $n$-th pinching antenna under unit
input power. -/
noncomputable def radiatedPower {Nₐ : ℕ} (αg L₀ : ℝ) (z Δβ : Fin Nₐ → ℝ) (n : Fin Nₐ) : ℝ :=
  Complex.normSq (cascadedCoeff L₀ Δβ n) * Real.exp (-2 * αg * z n)

@[simp]
lemma normSq_radiatedSignal_eq_radiatedPower {Nₐ : ℕ} (αg βg L₀ : ℝ) (z Δβ : Fin Nₐ → ℝ)
    (n : Fin Nₐ) :
    Complex.normSq (radiatedSignal αg βg L₀ z Δβ n) = radiatedPower αg L₀ z Δβ n := by
  unfold radiatedSignal radiatedPower
  rw [map_mul, normSq_waveguideProp]

/-- Cascaded squared amplitude $|a_n|^2 = \mathcal{T}(\Delta\beta_n) \prod_{i < n} (1 -
\mathcal{T}(\Delta\beta_i))$. -/
theorem normSq_cascadedCoeff {Nₐ : ℕ} (L₀ : ℝ) (Δβ : Fin Nₐ → ℝ) (n : Fin Nₐ) :
    Complex.normSq (cascadedCoeff L₀ Δβ n) =
      powerTransfer (Δβ n) L₀ *
        ∏ i ∈ Finset.univ.filter (fun i : Fin Nₐ ↦ i < n), (1 - powerTransfer (Δβ i) L₀) := by
  unfold cascadedCoeff
  rw [map_mul, map_prod, ← powerTransfer_eq_normSq_transmissionCoeff₂₁, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact normSq_transmissionCoeff₁₁_eq (Δβ i) L₀

/-- Radiated power of the $n$-th pinching antenna in terms of power-transfer factors. -/
theorem radiatedPower_eq {Nₐ : ℕ} (αg L₀ : ℝ) (z Δβ : Fin Nₐ → ℝ) (n : Fin Nₐ) :
    radiatedPower αg L₀ z Δβ n =
      powerTransfer (Δβ n) L₀ *
        (∏ i ∈ Finset.univ.filter (fun i : Fin Nₐ ↦ i < n), (1 - powerTransfer (Δβ i) L₀)) *
        Real.exp (-2 * αg * z n) := by
  unfold radiatedPower
  rw [normSq_cascadedCoeff]

/-- Telescoping conservation law for cascaded power-transfer fractions:
$\sum_{n=1}^{N_a} |a_n|^2 = 1 - \prod_{n=1}^{N_a} (1 - \mathcal{T}(\Delta\beta_n))$. -/
theorem sum_normSq_cascadedCoeff :
    ∀ {Nₐ : ℕ} (L₀ : ℝ) (Δβ : Fin Nₐ → ℝ),
      ∑ n : Fin Nₐ, Complex.normSq (cascadedCoeff L₀ Δβ n) =
        1 - ∏ n : Fin Nₐ, (1 - powerTransfer (Δβ n) L₀)
  | 0, _, _ => by simp
  | Nₐ + 1, L₀, Δβ => by
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hprev :
        ∑ i : Fin Nₐ, Complex.normSq (cascadedCoeff L₀ (fun j ↦ Δβ j.castSucc) i) =
          1 - ∏ i : Fin Nₐ, (1 - powerTransfer (Δβ i.castSucc) L₀) :=
      sum_normSq_cascadedCoeff L₀ (fun j ↦ Δβ j.castSucc)
    have hcast :
        ∀ i : Fin Nₐ,
          Complex.normSq (cascadedCoeff L₀ Δβ i.castSucc) =
            Complex.normSq (cascadedCoeff L₀ (fun j ↦ Δβ j.castSucc) i) := by
      intro i
      rw [normSq_cascadedCoeff, normSq_cascadedCoeff]
      congr 1
      refine Finset.prod_bij
        (fun (j : Fin (Nₐ + 1)) (hj : j ∈ Finset.univ.filter (· < i.castSucc)) ↦
          (⟨j.val, lt_trans (Finset.mem_filter.mp hj).2 i.isLt⟩ : Fin Nₐ)) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h
        ext
        exact Fin.mk.inj h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨j.castSucc, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.castSucc_lt_castSucc_iff.mpr hj
        · ext
          rfl
      · intro j _
        rfl
    have hlast :
        Complex.normSq (cascadedCoeff L₀ Δβ (Fin.last Nₐ)) =
          powerTransfer (Δβ (Fin.last Nₐ)) L₀ *
            ∏ i : Fin Nₐ, (1 - powerTransfer (Δβ i.castSucc) L₀) := by
      rw [normSq_cascadedCoeff]
      congr 1
      refine Finset.prod_bij (fun (j : Fin (Nₐ + 1))
        (hj : j ∈ Finset.univ.filter (· < Fin.last Nₐ)) ↦
        (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin Nₐ)) ?_ ?_ ?_ ?_
      · intro j _
        exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h
        ext
        exact Fin.mk.inj h
      · intro j _
        refine ⟨j.castSucc, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc,
            Fin.val_last]
          exact j.isLt
        · ext
          rfl
      · intro j _
        rfl
    simp_rw [hcast]
    rw [hprev, hlast]
    ring

theorem sum_normSq_cascadedCoeff_le_one {Nₐ : ℕ} (L₀ : ℝ) (Δβ : Fin Nₐ → ℝ) :
    ∑ n : Fin Nₐ, Complex.normSq (cascadedCoeff L₀ Δβ n) ≤ 1 := by
  rw [sum_normSq_cascadedCoeff]
  have hprod : 0 ≤ ∏ n : Fin Nₐ, (1 - powerTransfer (Δβ n) L₀) := by
    refine Finset.prod_nonneg fun n _ ↦ ?_
    linarith [powerTransfer_le_one (Δβ n) L₀]
  linarith

/-! ### Lemma 1: Amplitude-Tunable Pinching Antennas (AT-PASS) -/

/-- Closed-form radiation amplitude $|T_{21}^{(n)}| = \frac{\pi}{2}\mathrm{sinc}(\theta_n / 2)$
for $\Delta\beta_n \in \mathcal{B}$. -/
theorem atPass_norm_transmissionCoeff₂₁ {L₀ Δβ : ℝ} (hL : 0 < L₀)
    (hmem : Δβ ∈ feasiblePhaseMismatchSet L₀) :
    ‖transmissionCoeff₂₁ Δβ L₀‖ = (Real.pi / 2) * normSinc (coupledModeTheta Δβ L₀ / 2) := by
  have hθmem := coupledModeTheta_div_two_mem_Icc hL hmem
  have hsinc_nn : 0 ≤ normSinc (coupledModeTheta Δβ L₀ / 2) :=
    normSinc_nonneg_of_mem_Icc (by linarith [hθmem.1]) hθmem.2
  have hamp_nn : 0 ≤ (Real.pi / 2) * normSinc (coupledModeTheta Δβ L₀ / 2) :=
    mul_nonneg (by positivity) hsinc_nn
  rw [transmissionCoeff₂₁_polar_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hamp_nn]
  have hexp : ‖Complex.exp (-Complex.I * ((Real.pi / 2 + Δβ * L₀ / 2 : ℝ) : ℂ))‖ = 1 := by
    have h1 :
        -Complex.I * ((Real.pi / 2 + Δβ * L₀ / 2 : ℝ) : ℂ) =
          ((-(Real.pi / 2 + Δβ * L₀ / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one]

/-- Polar decomposition of $T_{21}^{(n)}$ with unwrapped phase
$\angle T_{21}^{(n)} = -(\frac{\pi}{2} + \frac{\Delta\beta_n L_0}{2})$ for
$\Delta\beta_n \in \mathcal{B}$. -/
theorem atPass_polar_transmissionCoeff₂₁ {L₀ Δβ : ℝ} (hL : 0 < L₀)
    (hmem : Δβ ∈ feasiblePhaseMismatchSet L₀) :
    transmissionCoeff₂₁ Δβ L₀ =
      ((‖transmissionCoeff₂₁ Δβ L₀‖ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi / 2 + Δβ * L₀ / 2 : ℝ) : ℂ)) := by
  rw [atPass_norm_transmissionCoeff₂₁ hL hmem, transmissionCoeff₂₁_polar_eq]

/-- Principal argument $\arg(T_{21}^{(n)}) = -(\frac{\pi}{2} + \frac{\Delta\beta_n L_0}{2})$
on the lower-half-plane regime $0 \le \Delta\beta_n L_0 < \pi$. -/
theorem atPass_arg_transmissionCoeff₂₁ {L₀ Δβ : ℝ} (hL : 0 < L₀) (h0 : 0 ≤ Δβ)
    (h1 : Δβ * L₀ < Real.pi) :
    Complex.arg (transmissionCoeff₂₁ Δβ L₀) = -(Real.pi / 2 + Δβ * L₀ / 2) := by
  have hmem : Δβ ∈ feasiblePhaseMismatchSet L₀ := by
    rw [mem_feasiblePhaseMismatchSet_iff hL]
    refine ⟨mul_nonneg h0 hL.le, ?_⟩
    have hsq3 : (1 : ℝ) < Real.sqrt 3 := by
      refine Real.lt_sqrt_of_sq_lt ?_
      norm_num
    nlinarith [Real.pi_pos]
  have hθmem := coupledModeTheta_div_two_mem_Icc hL hmem
  have hθlt1 : coupledModeTheta Δβ L₀ / 2 < 1 := by
    suffices h : coupledModeTheta Δβ L₀ < 2 by linarith
    rw [coupledModeTheta_def]
    rw [Real.sqrt_lt' (by norm_num)]
    have hdiv0 : 0 ≤ Δβ * L₀ / Real.pi := div_nonneg (mul_nonneg h0 hL.le) Real.pi_pos.le
    have hdiv1 : Δβ * L₀ / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr h1
    nlinarith
  have hamp_pos : 0 < (Real.pi / 2) * normSinc (coupledModeTheta Δβ L₀ / 2) :=
    mul_pos (by positivity)
      (normSinc_pos_of_mem_Ioo (by linarith [hθmem.1]) hθlt1)
  rw [transmissionCoeff₂₁_polar_eq, Complex.arg_real_mul _ hamp_pos]
  have hexp :
      -Complex.I * ((Real.pi / 2 + Δβ * L₀ / 2 : ℝ) : ℂ) =
        ((-(Real.pi / 2 + Δβ * L₀ / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
  simp only [Set.mem_Ioc]
  constructor
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos, mul_nonneg h0 hL.le]

/-- Full multi-antenna power-transfer controllability: any desired profile
$\eta \in [0, 1]^{N_a}$ is realized by a unique feasible phase-mismatch vector
$\boldsymbol{\Delta\beta} \in \mathcal{B}^{N_a}$. -/
theorem atPass_multiAntenna_controllability {Nₐ : ℕ} {L₀ : ℝ} (hL : 0 < L₀)
    (η : Fin Nₐ → ℝ) (hη : ∀ n, η n ∈ Set.Icc (0 : ℝ) 1) :
    ∃! Δβ : Fin Nₐ → ℝ,
      (∀ n, Δβ n ∈ feasiblePhaseMismatchSet L₀) ∧ ∀ n, powerTransfer (Δβ n) L₀ = η n := by
  have hbij := bijOn_powerTransfer hL
  choose Δβ hΔβ using fun n ↦ hbij.surjOn (hη n)
  refine ⟨Δβ, ⟨fun n ↦ (hΔβ n).1, fun n ↦ (hΔβ n).2⟩, ?_⟩
  rintro Δβ' ⟨hmem', heq'⟩
  ext n
  exact hbij.injOn (hmem' n) (hΔβ n).1 ((heq' n).trans (hΔβ n).2.symm)

/-! ### Lemma 2: Equal-Power Radiation via Phase-Mismatch (EPA-PASS) -/

/-- Inverse normalized cardinal sine $\mathrm{sinc}^{-1} : [0, 2/\pi] \to [1/2, 1]$ restricted to
the principal half-period $[1/2, 1]$. -/
noncomputable def invNormSinc (y : ℝ) : ℝ :=
  Function.invFunOn normSinc (Set.Icc (1 / 2) 1) y

lemma invNormSinc_mem_Icc {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 2 / Real.pi) :
    invNormSinc y ∈ Set.Icc (1 / 2) 1 :=
  Function.invFunOn_mem (normSinc_surjOn_half_one ⟨hy0, hy1⟩)

lemma normSinc_invNormSinc {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 2 / Real.pi) :
    normSinc (invNormSinc y) = y :=
  Function.invFunOn_eq (normSinc_surjOn_half_one ⟨hy0, hy1⟩)

/-- Equal-power phase-mismatch formula
$\Delta\beta^{\mathrm{equal}}(\delta) =
\frac{\pi}{L_0}\sqrt{(2\,\mathrm{sinc}^{-1}(2\delta/\pi))^2 - 1}$. -/
noncomputable def equalPowerPhaseMismatch (L₀ δ : ℝ) : ℝ :=
  (Real.pi / L₀) * Real.sqrt ((2 * invNormSinc (2 * δ / Real.pi)) ^ 2 - 1)

/-- Inverting $\mathcal{T}(\Delta\beta, L_0) = \delta^2$ via `equalPowerPhaseMismatch` yields a
feasible phase mismatch in $\mathcal{B}$ realizing target power transfer $\delta^2$. -/
theorem powerTransfer_equalPowerPhaseMismatch {L₀ δ : ℝ} (hL : 0 < L₀) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) :
    equalPowerPhaseMismatch L₀ δ ∈ feasiblePhaseMismatchSet L₀ ∧
      powerTransfer (equalPowerPhaseMismatch L₀ δ) L₀ = δ ^ 2 := by
  have hy0 : 0 ≤ 2 * δ / Real.pi := by positivity
  have hy1 : 2 * δ / Real.pi ≤ 2 / Real.pi :=
    div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
  have hxmem := invNormSinc_mem_Icc hy0 hy1
  have hxsinc := normSinc_invNormSinc hy0 hy1
  have hrad0 : 0 ≤ (2 * invNormSinc (2 * δ / Real.pi)) ^ 2 - 1 := by
    have : 1 ≤ 2 * invNormSinc (2 * δ / Real.pi) := by linarith [hxmem.1]
    nlinarith
  have hrad3 : (2 * invNormSinc (2 * δ / Real.pi)) ^ 2 - 1 ≤ 3 := by
    have hge : 0 ≤ 2 * invNormSinc (2 * δ / Real.pi) := by linarith [hxmem.1]
    have hle : 2 * invNormSinc (2 * δ / Real.pi) ≤ 2 := by linarith [hxmem.2]
    nlinarith
  have hmul :
      equalPowerPhaseMismatch L₀ δ * L₀ =
        Real.pi * Real.sqrt ((2 * invNormSinc (2 * δ / Real.pi)) ^ 2 - 1) := by
    unfold equalPowerPhaseMismatch
    field_simp [hL.ne']
  have hmem : equalPowerPhaseMismatch L₀ δ ∈ feasiblePhaseMismatchSet L₀ := by
    rw [mem_feasiblePhaseMismatchSet_iff hL, hmul]
    refine ⟨mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _), ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad3) Real.pi_pos.le
  have hθ : coupledModeTheta (equalPowerPhaseMismatch L₀ δ) L₀ =
      2 * invNormSinc (2 * δ / Real.pi) := by
    rw [coupledModeTheta_def, hmul]
    have hdiv :
        (Real.pi * Real.sqrt ((2 * invNormSinc (2 * δ / Real.pi)) ^ 2 - 1) / Real.pi) ^ 2 =
          (2 * invNormSinc (2 * δ / Real.pi)) ^ 2 - 1 := by
      have h1 :
          Real.pi * Real.sqrt ((2 * invNormSinc (2 * δ / Real.pi)) ^ 2 - 1) / Real.pi =
            Real.sqrt ((2 * invNormSinc (2 * δ / Real.pi)) ^ 2 - 1) := by
        field_simp [Real.pi_ne_zero]
      rw [h1, Real.sq_sqrt hrad0]
    rw [hdiv]
    have hsub : 1 + ((2 * invNormSinc (2 * δ / Real.pi)) ^ 2 - 1) =
        (2 * invNormSinc (2 * δ / Real.pi)) ^ 2 := by ring
    rw [hsub, Real.sqrt_sq (by linarith [hxmem.1])]
  refine ⟨hmem, ?_⟩
  rw [powerTransfer_def, hθ]
  have hhalf : 2 * invNormSinc (2 * δ / Real.pi) / 2 = invNormSinc (2 * δ / Real.pi) := by ring
  rw [hhalf, hxsinc]
  field_simp [Real.pi_ne_zero]
  ring

/-- Zero-based active rank $|\{ i \in \mathcal{M} \mid i < n \}|$ of an element along a
waveguide. -/
def activeRank {Nₐ : ℕ} (S : Finset (Fin Nₐ)) (n : Fin Nₐ) : ℕ :=
  (S.filter (fun i ↦ i < n)).card

private lemma activeRank_lt_card {Nₐ : ℕ} {S : Finset (Fin Nₐ)} {n : Fin Nₐ} (hn : n ∈ S) :
    activeRank S n < S.card := by
  unfold activeRank
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
  have hmem := hsub hn
  simp at hmem

private lemma activeRank_strictMono {Nₐ : ℕ} {S : Finset (Fin Nₐ)} {i j : Fin Nₐ}
    (hi : i ∈ S) (hij : i < j) :
    activeRank S i < activeRank S j := by
  unfold activeRank
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 hij⟩
  · intro hsub
    have hmem := hsub (Finset.mem_filter.mpr ⟨hi, hij⟩)
    simp at hmem

private lemma prod_filter_activeRank {Nₐ : ℕ} (S : Finset (Fin Nₐ)) (n : Fin Nₐ) (g : ℕ → ℝ) :
    (∏ i ∈ S.filter (fun i ↦ i < n), g (activeRank S i)) =
      ∏ r ∈ Finset.range (activeRank S n), g r := by
  have hinj : Set.InjOn (activeRank S) ↑(S.filter (fun i ↦ i < n)) := by
    intro i hi j hj hij
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (activeRank_strictMono hi.1 hlt).ne
    · rfl
    · exact absurd hij.symm (activeRank_strictMono hj.1 hgt).ne
  have himg :
      (S.filter (fun i ↦ i < n)).image (activeRank S) = Finset.range (activeRank S n) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
      simp only [Finset.mem_filter] at hi
      exact Finset.mem_range.mpr (activeRank_strictMono hi.1 hi.2)
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      rfl
  rw [← himg, Finset.prod_image hinj]

private lemma filter_lt_eq_biUnion_activeRank {Nₐ : ℕ} (S : Finset (Fin Nₐ)) (n : Fin Nₐ) :
    Finset.univ.filter (fun i : Fin Nₐ ↦ i < n) =
      (S.filter (fun i ↦ i < n)) ∪ ((Finset.univ \ S).filter (fun i ↦ i < n)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
  tauto

private lemma telescoping_range_prod (f : ℕ → ℝ) (hf0 : f 0 = 1) :
    ∀ k : ℕ, (∀ r < k, f r ≠ 0) →
      (∏ r ∈ Finset.range k, (f (r + 1) / f r)) = f k
  | 0, _ => by simp [hf0]
  | k + 1, hk => by
    rw [Finset.prod_range_succ,
      telescoping_range_prod f hf0 k (fun r hr ↦ hk r (Nat.lt_succ_of_lt hr))]
    exact mul_div_cancel₀ _ (hk k (Nat.lt_succ_self k))

/-- Lossless ($\alpha_g = 0$) equal-power phase-mismatch synthesis across an active subset
$\mathcal{M}$ of $M = |\mathcal{M}| > 0$ pinching antennas, with inactive antennas deactivated at
$\Delta\beta_n = \pi\sqrt{3}/L_0$. -/
theorem epaPass_lossless_equal_power {Nₐ : ℕ} {L₀ : ℝ} (hL : 0 < L₀) (z : Fin Nₐ → ℝ)
    (S : Finset (Fin Nₐ)) (hS : 0 < S.card) :
    let M : ℝ := (S.card : ℝ)
    let δ : ℕ → ℝ := fun r ↦ Real.sqrt ((1 / M) / (1 - (r : ℝ) / M))
    let Δβ : Fin Nₐ → ℝ := fun n ↦
      if n ∈ S then equalPowerPhaseMismatch L₀ (δ (activeRank S n))
      else Real.pi * Real.sqrt 3 / L₀
    (∀ n, Δβ n ∈ feasiblePhaseMismatchSet L₀) ∧
      (∀ n ∈ S, radiatedPower 0 L₀ z Δβ n = 1 / M) ∧
      (∀ n ∉ S, radiatedPower 0 L₀ z Δβ n = 0) := by
  intro M δ Δβ
  have hM_pos : 0 < M := Nat.cast_pos.mpr hS
  have hδ_spec :
      ∀ {r : ℕ}, r < S.card →
        0 ≤ δ r ∧ δ r ≤ 1 ∧ δ r ^ 2 = (1 / M) / (1 - (r : ℝ) / M) ∧
          1 - δ r ^ 2 = (1 - ((r + 1 : ℕ) : ℝ) / M) / (1 - (r : ℝ) / M) := by
    intro r hr
    have hrM : (r : ℝ) < M := Nat.cast_lt.mpr hr
    have hr1M : ((r + 1 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr hr
    have hden_pos : 0 < 1 - (r : ℝ) / M := by
      rw [sub_pos, div_lt_one hM_pos]
      exact hrM
    have hsq_eq : (1 / M) / (1 - (r : ℝ) / M) = 1 / (M - (r : ℝ)) := by
      field_simp [hM_pos.ne', hden_pos.ne']
    have hsq_le : (1 / M) / (1 - (r : ℝ) / M) ≤ 1 := by
      rw [hsq_eq, div_le_one (by linarith)]
      have hle : ((r + 1 : ℕ) : ℝ) ≤ M := hr1M
      push_cast at hle
      linarith
    have hδsq : δ r ^ 2 = (1 / M) / (1 - (r : ℝ) / M) := by
      dsimp only [δ]
      exact Real.sq_sqrt (div_nonneg (by positivity) hden_pos.le)
    refine ⟨Real.sqrt_nonneg _,
      Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa only [one_pow, one_div] using hsq_le⟩,
      hδsq, ?_⟩
    rw [hδsq]
    push_cast
    field_simp [hM_pos.ne', hden_pos.ne']
    ring
  have hfeas : ∀ n, Δβ n ∈ feasiblePhaseMismatchSet L₀ := by
    intro n
    dsimp only [Δβ]
    split_ifs with hn
    · rcases hδ_spec (activeRank_lt_card hn) with ⟨h0, h1, _, _⟩
      exact (powerTransfer_equalPowerPhaseMismatch hL h0 h1).1
    · rw [mem_feasiblePhaseMismatchSet_iff hL]
      refine ⟨mul_nonneg (div_nonneg (by positivity) hL.le) hL.le, ?_⟩
      calc
        Real.pi * Real.sqrt 3 / L₀ * L₀ = Real.pi * Real.sqrt 3 := div_mul_cancel₀ _ hL.ne'
        _ ≤ Real.pi * Real.sqrt 3 := le_rfl
  have hprod_prefix :
      ∀ n : Fin Nₐ,
        (∏ i ∈ Finset.univ.filter (fun i : Fin Nₐ ↦ i < n), (1 - powerTransfer (Δβ i) L₀)) =
          1 - (activeRank S n : ℝ) / M := by
    intro n
    rw [filter_lt_eq_biUnion_activeRank S n, Finset.prod_union]
    · have hinact :
          (∏ i ∈ (Finset.univ \ S).filter (fun i : Fin Nₐ ↦ i < n),
            (1 - powerTransfer (Δβ i) L₀)) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_sdiff] at hi
        dsimp only [Δβ]
        simp [hi.1.2, powerTransfer_deactivated hL.ne']
      rw [hinact, mul_one]
      have hact_eq :
          (∏ i ∈ S.filter (fun i ↦ i < n), (1 - powerTransfer (Δβ i) L₀)) =
            ∏ i ∈ S.filter (fun i ↦ i < n), (1 - δ (activeRank S i) ^ 2) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_filter] at hi
        dsimp only [Δβ]
        simp only [hi.1, ↓reduceIte]
        rcases hδ_spec (activeRank_lt_card hi.1) with ⟨h0, h1, _, _⟩
        rw [(powerTransfer_equalPowerPhaseMismatch hL h0 h1).2]
      rw [hact_eq, prod_filter_activeRank S n (fun r ↦ 1 - δ r ^ 2)]
      have hrank_le : activeRank S n ≤ S.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have htele :
          (∏ r ∈ Finset.range (activeRank S n), (1 - δ r ^ 2)) =
            ∏ r ∈ Finset.range (activeRank S n),
              ((1 - ((r + 1 : ℕ) : ℝ) / M) / (1 - (r : ℝ) / M)) := by
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hrcard : r < S.card := lt_of_lt_of_le (Finset.mem_range.mp hr) hrank_le
        exact (hδ_spec hrcard).2.2.2
      rw [htele, telescoping_range_prod (fun r : ℕ ↦ 1 - (r : ℝ) / M) (by simp)]
      intro r hr
      have hrcard : r < S.card := lt_of_lt_of_le hr hrank_le
      have hrM : (r : ℝ) < M := Nat.cast_lt.mpr hrcard
      have hden_pos : 0 < 1 - (r : ℝ) / M := by
        rw [sub_pos, div_lt_one hM_pos]
        exact hrM
      exact hden_pos.ne'
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_sdiff] at hi1 hi2
      exact hi2.1.2 hi1.1
  refine ⟨hfeas, ?_, ?_⟩
  · intro n hn
    rw [radiatedPower_eq, hprod_prefix n]
    have hrank_lt := activeRank_lt_card hn
    rcases hδ_spec hrank_lt with ⟨h0, h1, hδsq, _⟩
    have hT : powerTransfer (Δβ n) L₀ = δ (activeRank S n) ^ 2 := by
      dsimp only [Δβ]
      simp only [hn, ↓reduceIte]
      exact (powerTransfer_equalPowerPhaseMismatch hL h0 h1).2
    rw [hT, hδsq]
    have hden_ne : 1 - (activeRank S n : ℝ) / M ≠ 0 := by
      rw [sub_ne_zero]
      exact (div_lt_one hM_pos).mpr (Nat.cast_lt.mpr hrank_lt) |>.ne'
    have hexp0 : Real.exp (-2 * 0 * z n) = 1 := by simp
    rw [hexp0, mul_one]
    exact div_mul_cancel₀ _ hden_ne
  · intro n hn
    rw [radiatedPower_eq]
    have hT : powerTransfer (Δβ n) L₀ = 0 := by
      dsimp only [Δβ]
      simp [hn, powerTransfer_deactivated hL.ne']
    rw [hT, zero_mul, zero_mul]

/-- General lossy ($\alpha_g \ge 0$) equal-power phase-mismatch synthesis across an active subset
$\mathcal{M}$ of pinching antennas via cascaded phase-mismatch recursion, showing that every active
antenna radiates exact target power $P_{\mathrm{equal}}$ whenever
$0 < P_{\mathrm{equal}} \sum_{i \in \mathcal{M}} e^{2\alpha_g z_i} \le 1$. -/
theorem epaPass_lossy_equal_power {Nₐ : ℕ} {αg L₀ Peq : ℝ} (hL : 0 < L₀)
    (hPeq_pos : 0 < Peq) (z : Fin Nₐ → ℝ) (S : Finset (Fin Nₐ))
    (hfeas_sum : Peq * ∑ i ∈ S, Real.exp (2 * αg * z i) ≤ 1) :
    let δlossy : Fin Nₐ → ℝ := fun n ↦
      Real.sqrt
        (Peq /
          (Real.exp (-2 * αg * z n) -
            Peq * ∑ i ∈ S.filter (fun i ↦ i < n), Real.exp (-2 * αg * (z n - z i))))
    let Δβ : Fin Nₐ → ℝ := fun n ↦
      if n ∈ S then equalPowerPhaseMismatch L₀ (δlossy n)
      else Real.pi * Real.sqrt 3 / L₀
    (∀ n, Δβ n ∈ feasiblePhaseMismatchSet L₀) ∧
      (∀ n ∈ S, radiatedPower αg L₀ z Δβ n = Peq) ∧
      (∀ n ∉ S, radiatedPower αg L₀ z Δβ n = 0) := by
  intro δlossy Δβ
  let R : Finset (Fin Nₐ) → ℝ := fun T ↦ 1 - Peq * ∑ i ∈ T, Real.exp (2 * αg * z i)
  have hR_pos : ∀ {T : Finset (Fin Nₐ)}, T ⊂ S → 0 < R T := by
    intro T hTS
    dsimp only [R]
    rcases Finset.sdiff_nonempty.mpr hTS.not_subset with ⟨x, hx⟩
    rw [Finset.mem_sdiff] at hx
    have hsum_add :
        ∑ i ∈ S, Real.exp (2 * αg * z i) =
          ∑ i ∈ T, Real.exp (2 * αg * z i) + ∑ i ∈ S \ T, Real.exp (2 * αg * z i) := by
      rw [add_comm]
      exact (Finset.sum_sdiff hTS.le).symm
    have hrem_pos : 0 < ∑ i ∈ S \ T, Real.exp (2 * αg * z i) :=
      Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨x, Finset.mem_sdiff.mpr hx⟩
    nlinarith
  have hR_nonneg : ∀ {T : Finset (Fin Nₐ)}, T ⊆ S → 0 ≤ R T := by
    intro T hTS
    dsimp only [R]
    have hsum_le :
        ∑ i ∈ T, Real.exp (2 * αg * z i) ≤ ∑ i ∈ S, Real.exp (2 * αg * z i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hTS fun i _ _ ↦ (Real.exp_pos _).le
    nlinarith
  have hden_eq :
      ∀ n : Fin Nₐ,
        Real.exp (-2 * αg * z n) -
            Peq * ∑ i ∈ S.filter (fun i ↦ i < n), Real.exp (-2 * αg * (z n - z i)) =
          Real.exp (-2 * αg * z n) * R (S.filter (fun i ↦ i < n)) := by
    intro n
    dsimp only [R]
    rw [mul_sub, mul_one, Finset.mul_sum, Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp :
        Real.exp (-2 * αg * (z n - z i)) =
          Real.exp (-2 * αg * z n) * Real.exp (2 * αg * z i) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have hδ_spec :
      ∀ {n : Fin Nₐ}, n ∈ S →
        0 ≤ δlossy n ∧ δlossy n ≤ 1 ∧
          δlossy n ^ 2 = Peq / (Real.exp (-2 * αg * z n) * R (S.filter (fun i ↦ i < n))) ∧
          1 - δlossy n ^ 2 =
            R (S.filter (fun i ↦ i ≤ n)) / R (S.filter (fun i ↦ i < n)) := by
    intro n hn
    have hsub_lt : S.filter (fun i ↦ i < n) ⊂ S := by
      refine ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
      have hmem := hsub hn
      simp at hmem
    have hsub_le : S.filter (fun i ↦ i ≤ n) ⊆ S := Finset.filter_subset _ _
    have hRlt_pos : 0 < R (S.filter (fun i ↦ i < n)) := hR_pos hsub_lt
    have hRle_nn : 0 ≤ R (S.filter (fun i ↦ i ≤ n)) := hR_nonneg hsub_le
    have hfilter_ins :
        S.filter (fun i ↦ i ≤ n) = insert n (S.filter (fun i ↦ i < n)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hiS, hin⟩ ↦ by
        rcases eq_or_lt_of_le hin with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hiS, hlt⟩,
        fun h ↦ h.elim (fun h1 ↦ by subst h1; exact ⟨hn, le_rfl⟩)
          (fun ⟨hiS, hlt⟩ ↦ ⟨hiS, hlt.le⟩)⟩
    have hn_not_lt : n ∉ S.filter (fun i ↦ i < n) := by simp
    have hR_step :
        R (S.filter (fun i ↦ i ≤ n)) =
          R (S.filter (fun i ↦ i < n)) - Peq * Real.exp (2 * αg * z n) := by
      dsimp only [R]
      rw [hfilter_ins, Finset.sum_insert hn_not_lt]
      ring
    have hexp_inv :
        Peq / (Real.exp (-2 * αg * z n) * R (S.filter (fun i ↦ i < n))) =
          (Peq * Real.exp (2 * αg * z n)) / R (S.filter (fun i ↦ i < n)) := by
      have hexp_prod : Real.exp (-2 * αg * z n) * Real.exp (2 * αg * z n) = 1 := by
        rw [← Real.exp_add]
        simp
      calc
        Peq / (Real.exp (-2 * αg * z n) * R (S.filter (fun i ↦ i < n)))
          = (Peq * Real.exp (2 * αg * z n)) /
              (Real.exp (-2 * αg * z n) * Real.exp (2 * αg * z n) *
                R (S.filter (fun i ↦ i < n))) := by
            field_simp [(Real.exp_pos _).ne', hRlt_pos.ne']
        _ = (Peq * Real.exp (2 * αg * z n)) / R (S.filter (fun i ↦ i < n)) := by
            rw [hexp_prod, one_mul]
    have hδsq :
        δlossy n ^ 2 = Peq / (Real.exp (-2 * αg * z n) * R (S.filter (fun i ↦ i < n))) := by
      dsimp only [δlossy]
      rw [hden_eq n]
      exact Real.sq_sqrt (div_nonneg hPeq_pos.le (mul_nonneg (Real.exp_pos _).le hRlt_pos.le))
    have hδsq_le : δlossy n ^ 2 ≤ 1 := by
      rw [hδsq, hexp_inv, div_le_one hRlt_pos]
      linarith
    have hδsq_le' :
        Peq / (Real.exp (-2 * αg * z n) -
          Peq * ∑ i ∈ S.filter (fun i ↦ i < n), Real.exp (-2 * αg * (z n - z i))) ≤ 1 ^ 2 := by
      rw [one_pow, hden_eq n, ← hδsq]
      exact hδsq_le
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by norm_num, hδsq_le'⟩,
      hδsq, ?_⟩
    rw [hδsq, hexp_inv, hR_step]
    field_simp [hRlt_pos.ne']
  have hfeas : ∀ n, Δβ n ∈ feasiblePhaseMismatchSet L₀ := by
    intro n
    dsimp only [Δβ]
    split_ifs with hn
    · rcases hδ_spec hn with ⟨h0, h1, _, _⟩
      exact (powerTransfer_equalPowerPhaseMismatch hL h0 h1).1
    · rw [mem_feasiblePhaseMismatchSet_iff hL]
      refine ⟨mul_nonneg (div_nonneg (by positivity) hL.le) hL.le, ?_⟩
      calc
        Real.pi * Real.sqrt 3 / L₀ * L₀ = Real.pi * Real.sqrt 3 := div_mul_cancel₀ _ hL.ne'
        _ ≤ Real.pi * Real.sqrt 3 := le_rfl
  have hprod_prefix :
      ∀ n : Fin Nₐ,
        (∏ i ∈ Finset.univ.filter (fun i : Fin Nₐ ↦ i < n), (1 - powerTransfer (Δβ i) L₀)) =
          R (S.filter (fun i ↦ i < n)) := by
    intro n
    rw [filter_lt_eq_biUnion_activeRank S n, Finset.prod_union]
    · have hinact :
          (∏ i ∈ (Finset.univ \ S).filter (fun i : Fin Nₐ ↦ i < n),
            (1 - powerTransfer (Δβ i) L₀)) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_sdiff] at hi
        dsimp only [Δβ]
        simp [hi.1.2, powerTransfer_deactivated hL.ne']
      rw [hinact, mul_one]
      have hact_eq :
          (∏ i ∈ S.filter (fun i ↦ i < n), (1 - powerTransfer (Δβ i) L₀)) =
            ∏ i ∈ S.filter (fun i ↦ i < n),
              (R (S.filter (fun j ↦ j ≤ i)) / R (S.filter (fun j ↦ j < i))) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_filter] at hi
        dsimp only [Δβ]
        simp only [hi.1, ↓reduceIte]
        rcases hδ_spec hi.1 with ⟨h0, h1, _, hstep⟩
        rw [(powerTransfer_equalPowerPhaseMismatch hL h0 h1).2, hstep]
      rw [hact_eq]
      let f_rank : ℕ → ℝ := fun r ↦
        1 - Peq * ∑ i ∈ S.filter (fun i ↦ activeRank S i < r), Real.exp (2 * αg * z i)
      have hf_zero : f_rank 0 = 1 := by simp [f_rank]
      have hf_eq_lt : ∀ i ∈ S, R (S.filter (fun j ↦ j < i)) = f_rank (activeRank S i) := by
        intro i hi
        dsimp only [R, f_rank]
        congr 3
        refine Finset.filter_congr fun j hj ↦ ?_
        refine ⟨fun hji ↦ activeRank_strictMono hj hji, fun hr ↦ ?_⟩
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · exact hlt
        · exact absurd hr (lt_irrefl _)
        · exact absurd (lt_trans (activeRank_strictMono hi hgt) hr) (lt_irrefl _)
      have hf_eq_le : ∀ i ∈ S, R (S.filter (fun j ↦ j ≤ i)) = f_rank (activeRank S i + 1) := by
        intro i hi
        dsimp only [R, f_rank]
        congr 3
        refine Finset.filter_congr fun j hj ↦ ?_
        refine ⟨fun hji ↦ ?_, fun hr ↦ ?_⟩
        · rcases eq_or_lt_of_le hji with rfl | hlt
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (activeRank_strictMono hj hlt)
        · rcases lt_trichotomy j i with hlt | rfl | hgt
          · exact hlt.le
          · exact le_rfl
          · have hlt2 : activeRank S i + 1 ≤ activeRank S j :=
              Nat.succ_le_of_lt (activeRank_strictMono hi hgt)
            exact absurd (lt_of_le_of_lt hlt2 hr) (lt_irrefl _)
      have hcongr2 :
          (∏ i ∈ S.filter (fun i ↦ i < n),
            (R (S.filter (fun j ↦ j ≤ i)) / R (S.filter (fun j ↦ j < i)))) =
          ∏ i ∈ S.filter (fun i ↦ i < n),
            (f_rank (activeRank S i + 1) / f_rank (activeRank S i)) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_filter] at hi
        rw [hf_eq_le i hi.1, hf_eq_lt i hi.1]
      have hf_n : R (S.filter (fun j ↦ j < n)) = f_rank (activeRank S n) := by
        dsimp only [R, f_rank]
        congr 3
        refine Finset.filter_congr fun j hj ↦ ?_
        refine ⟨fun hjn ↦ activeRank_strictMono hj hjn, fun hr ↦ ?_⟩
        rcases lt_trichotomy j n with hlt | rfl | hgt
        · exact hlt
        · exact absurd hr (lt_irrefl _)
        · have hle : activeRank S n ≤ activeRank S j := by
            unfold activeRank
            exact Finset.card_le_card fun x hx ↦ by
              simp only [Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, lt_trans hx.2 hgt⟩
          exact absurd (lt_of_le_of_lt hle hr) (lt_irrefl _)
      rw [hcongr2, prod_filter_activeRank S n (fun r ↦ f_rank (r + 1) / f_rank r), hf_n,
        telescoping_range_prod f_rank hf_zero]
      intro r hr
      have himg :
          (S.filter (fun i ↦ i < n)).image (activeRank S) = Finset.range (activeRank S n) := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro r' hr'
          rcases Finset.mem_image.mp hr' with ⟨i, hi, rfl⟩
          simp only [Finset.mem_filter] at hi
          exact Finset.mem_range.mpr (activeRank_strictMono hi.1 hi.2)
        · rw [Finset.card_image_of_injOn, Finset.card_range]
          · rfl
          · intro i hi j hj hij
            simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi hj
            rcases lt_trichotomy i j with hlt | rfl | hgt
            · exact absurd hij (activeRank_strictMono hi.1 hlt).ne
            · rfl
            · exact absurd hij.symm (activeRank_strictMono hj.1 hgt).ne
      have hr_mem : r ∈ (S.filter (fun i ↦ i < n)).image (activeRank S) := by
        rw [himg]
        exact Finset.mem_range.mpr hr
      rcases Finset.mem_image.mp hr_mem with ⟨i, hi, rfl⟩
      simp only [Finset.mem_filter] at hi
      rw [← hf_eq_lt i hi.1]
      have hsub_lt : S.filter (fun j ↦ j < i) ⊂ S := by
        refine ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
        have hmem := hsub hi.1
        simp at hmem
      exact (hR_pos hsub_lt).ne'
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_sdiff] at hi1 hi2
      exact hi2.1.2 hi1.1
  refine ⟨hfeas, ?_, ?_⟩
  · intro n hn
    rw [radiatedPower_eq, hprod_prefix n]
    rcases hδ_spec hn with ⟨h0, h1, hδsq, _⟩
    have hT : powerTransfer (Δβ n) L₀ = δlossy n ^ 2 := by
      dsimp only [Δβ]
      simp only [hn, ↓reduceIte]
      exact (powerTransfer_equalPowerPhaseMismatch hL h0 h1).2
    rw [hT, hδsq]
    have hsub_lt : S.filter (fun i ↦ i < n) ⊂ S := by
      refine ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
      have hmem := hsub hn
      simp at hmem
    have hRlt_pos : 0 < R (S.filter (fun i ↦ i < n)) := hR_pos hsub_lt
    have hden_ne : Real.exp (-2 * αg * z n) * R (S.filter (fun i ↦ i < n)) ≠ 0 :=
      mul_ne_zero (Real.exp_pos _).ne' hRlt_pos.ne'
    calc
      Peq / (Real.exp (-2 * αg * z n) * R (S.filter (fun i ↦ i < n))) *
          R (S.filter (fun i ↦ i < n)) * Real.exp (-2 * αg * z n)
        = Peq * (Real.exp (-2 * αg * z n) * R (S.filter (fun i ↦ i < n))) /
            (Real.exp (-2 * αg * z n) * R (S.filter (fun i ↦ i < n))) := by ring
      _ = Peq := mul_div_cancel_right₀ Peq hden_ne
  · intro n hn
    rw [radiatedPower_eq]
    have hT : powerTransfer (Δβ n) L₀ = 0 := by
      dsimp only [Δβ]
      simp [hn, powerTransfer_deactivated hL.ne']
    rw [hT, zero_mul, zero_mul]

/-! ### Compiling Source Discrepancy Counterexamples -/

/-- Counterexample showing that assigning $\Delta\beta_0 = 0$ to an inactive first antenna
($b_0 = 0$) yields $\mathcal{T}(0, L_0) = 1$ (full radiation) rather than $0$ radiation. -/
theorem erratum_inactive_zero_radiates_all {L₀ : ℝ} (z : Fin 2 → ℝ) :
    radiatedPower 0 L₀ z ![0, 0] 0 = 1 := by
  rw [radiatedPower_eq]
  simp

/-- Counterexample under positive attenuation ($\alpha_g > 0$, $z_0 < z_1$) showing that the
unattenuated recurrence $\delta_2^2 = P_{\mathrm{equal}} /
(e^{-2\alpha_g z_1} - P_{\mathrm{equal}})$ yields strictly higher radiated power at the second
active antenna than $P_{\mathrm{equal}}$. -/
theorem erratum_lossy_paper_formula_unequal {αg z₀ z₁ Peq : ℝ} (hα : 0 < αg) (hz : z₀ < z₁)
    (hPeq : 0 < Peq) (hden : 0 < Real.exp (-2 * αg * z₁) - Peq) :
    let δ₁_sq : ℝ := Peq / Real.exp (-2 * αg * z₀)
    let δ₂_sq_paper : ℝ := Peq / (Real.exp (-2 * αg * z₁) - Peq)
    let P₂_paper : ℝ := δ₂_sq_paper * (1 - δ₁_sq) * Real.exp (-2 * αg * z₁)
    Peq < P₂_paper := by
  intro δ₁_sq δ₂_sq_paper P₂_paper
  have hdiff_neg : -2 * αg * (z₁ - z₀) < 0 := by nlinarith
  have hexp_lt : Real.exp (-2 * αg * (z₁ - z₀)) < 1 := Real.exp_lt_one_iff.mpr hdiff_neg
  have hexp_rel : Real.exp (-2 * αg * z₁) * Real.exp (2 * αg * z₀) =
      Real.exp (-2 * αg * (z₁ - z₀)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1mδ₁ :
      Real.exp (-2 * αg * z₁) * (1 - δ₁_sq) =
        Real.exp (-2 * αg * z₁) - Peq * Real.exp (-2 * αg * (z₁ - z₀)) := by
    dsimp only [δ₁_sq]
    have hexp0 : Real.exp (-(2 * αg * z₀)) * Real.exp (2 * αg * z₀) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      Real.exp (-2 * αg * z₁) * (1 - Peq / Real.exp (-2 * αg * z₀))
        = Real.exp (-2 * αg * z₁) -
            Peq * (Real.exp (-2 * αg * z₁) * Real.exp (2 * αg * z₀)) := by
          field_simp [(Real.exp_pos _).ne']
          rw [mul_sub, mul_one]
          congr 1
          linear_combination -Peq * hexp0
      _ = Real.exp (-2 * αg * z₁) - Peq * Real.exp (-2 * αg * (z₁ - z₀)) := by
          rw [hexp_rel]
  have hnum_gt :
      Real.exp (-2 * αg * z₁) - Peq < Real.exp (-2 * αg * z₁) * (1 - δ₁_sq) := by
    rw [h1mδ₁]
    nlinarith
  dsimp only [P₂_paper, δ₂_sq_paper]
  have hrewrite :
      Peq / (Real.exp (-2 * αg * z₁) - Peq) * (1 - δ₁_sq) * Real.exp (-2 * αg * z₁) =
        Peq * (Real.exp (-2 * αg * z₁) * (1 - δ₁_sq)) / (Real.exp (-2 * αg * z₁) - Peq) := by
    ring
  rw [hrewrite, lt_div_iff₀ hden]
  nlinarith

end Papers.arxiv_2605_26714
