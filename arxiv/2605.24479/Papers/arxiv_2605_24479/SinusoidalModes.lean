/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarong Deng, Liu Chang, Quanshun Yang,
   "Single-Chord Augmentation of Weighted Cycles for Algebraic Connectivity and Network
   Coherence", arXiv:2605.24479, https://arxiv.org/abs/2605.24479. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24479.CycleInterpolation
public import Papers.arxiv_2605_24479.CycleModeBridge
public import Papers.arxiv_2605_24479.Defs
public import Papers.arxiv_2605_24479.RankOneSpectral

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sinusoidal Approximation of the First Two Modes and Spectral Localization

Formalization of Appendix A.2 of Jiarong Deng, Liu Chang, and Quanshun Yang, *Single-Chord
Augmentation of Weighted Cycles for Algebraic Connectivity and Network Coherence* under standard
Lean axioms (`Manuscript_0521.tex` App A.2, L1880–2344):

## Main declarations (in `Papers.«arxiv-2605.24479»`)

- **Mode approximations & localization**: `fiedler_vector_nearly_sinusoidal`,
  `second_mode_nearly_cosine`, `spectral_localization` (building on variational and
  piecewise-Sobolev helpers in `CycleModeBridge`).

## Source correspondence

- `\label{thm:fiedler-sine}`, `\eqref{eq:fiedler_sine_sup}`,
  `\eqref{eq:lambda1_upper_for_later}`: `algConn_weightedCycle_le_of_discParam`
  (`CycleModeBridge`), `fiedler_vector_nearly_sinusoidal`.
- `\label{cor:second-cosine}`, `\eqref{eq:second_cosine_sup}`,
  `\eqref{eq:lambda2_upper_for_later}`: `eigInc_two_weightedCycle_le_of_discParam`,
  `exists_unit_second_eigenvector_orth` (`CycleModeBridge`), `second_mode_nearly_cosine`.
- `\label{lem:spectral-localization}`, `\eqref{eq:lambda12_localization}`,
  `\eqref{eq:gamma_small_delta}`, `\eqref{eq:lambda2_lambda3_gap}`,
  `\eqref{eq:lambda2_Lkappa}`: `four_le_of_discParam_le` (`CycleModeBridge`),
  `spectral_localization`.

## Formalization notes

None (note that `discParam c ≤ δ₀` with `δ₀ ≤ sinTestThreshold < 1 / 4` automatically
guarantees `4 ≤ n` from `1 / n ≤ maxEdgeRatio c ≤ discParam c`, and `second_mode_nearly_cosine`
holds for any orthogonal unit eigenvector of `eigInc L 2`, matching Appendix A.2 L2054).
-/

public section

open ElectricalNetwork Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2605_24479

/-! ### 1. Low-Energy Centered Interpolant and Sinusoidal Approximations of the First Two Modes -/

section SinusoidalApproximation

private lemma le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans <| Real.sqrt_sq_eq_abs a ▸ Real.sqrt_sq hb ▸ Real.sqrt_le_sqrt h

private lemma symm_dotProduct_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (x y : Fin n → ℝ) : x ⬝ᵥ M.mulVec y = M.mulVec x ⬝ᵥ y := by
  have hT : Mᵀ = M := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose]; conv_lhs => rw [← hT]

private lemma ascBasis_dot {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian)
    (i j : Fin n) : (ascEigenvectorBasis hL i).ofLp ⬝ᵥ (ascEigenvectorBasis hL j).ofLp =
      if i.val = j.val then 1 else 0 := by
  simpa [Fin.ext_iff] using dotProduct_ascEigenvectorBasis hL i j

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  le_of_sq_le_sq (by positivity) <| by
    rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma abs_sub_le_of_sq_sub {a b d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |a ^ 2 - b ^ 2| ≤ d * b ^ 2) : |a - b| ≤ d * b := by
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_pos (add_pos ha hb)] at h
  exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans
    (h.trans_eq (by ring))) hb

private lemma inv_prod_le_of_sq_ge {x y B : ℝ} (hx : 0 < x) (hy : 0 < y) (hB : 0 < B)
    (hx_sq : B ≤ x ^ 2) (hy_sq : B ≤ y ^ 2) : x⁻¹ * y⁻¹ ≤ B⁻¹ := by
  rw [← mul_inv_rev, mul_comm y x]; refine inv_anti₀ hB (le_of_sq_le_sq (mul_pos hx hy).le ?_)
  rw [mul_pow]; nlinarith only [hx_sq, hy_sq, hB]

private lemma rpow_half_mul_inv {S : ℝ} (hS : 0 < S) :
    S ^ (1 / 2 : ℝ) * S⁻¹ = S ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_neg_one S, ← Real.rpow_add hS]; norm_num

private lemma rpow_neg_half_sq_mul {S : ℝ} (hS : 0 < S) :
    S * (S ^ (-(1 / 2 : ℝ))) ^ 2 = 1 := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hS.le, show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by
    norm_num, Real.rpow_neg_one, mul_inv_cancel₀ hS.ne']

private lemma rpow_neg_half_mul_sqrt {S : ℝ} (hS : 0 < S) :
    S ^ (-(1 / 2 : ℝ)) * Real.sqrt S = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hS]; norm_num

private noncomputable def modeMassC (K A : ℝ) : ℝ := 4 * Real.pi * K * Real.sqrt (K * A)
private noncomputable def modeMeanC (K A : ℝ) : ℝ := (1 + K) * Real.sqrt (8 * Real.pi ^ 2 * A)
private noncomputable def modeNormC (K A : ℝ) : ℝ := modeMassC K A + modeMeanC K A ^ 2
private noncomputable def modeEnC (K A : ℝ) : ℝ := 4 * (sinTestConst + modeNormC K A)
private noncomputable def modeB0 (K A : ℝ) : ℝ :=
  2 * (4 * Real.pi * Real.sqrt (2 * K) + 2 * modeMeanC K A + modeNormC K A) + 4 * modeNormC K A
private noncomputable def modeDelta0 (K A X : ℝ) : ℝ := min sinTestThreshold (min 1
  (min (1 / (4 * modeMassC K A)) (min (1 / (2 * modeMeanC K A ^ 2)) (1 / (8 * X)))))

private lemma modeDelta0_pos {K A X : ℝ} (hK : 0 < K) (hA : 0 < A) (hX : 0 < X) :
    0 < modeDelta0 K A X := by
  dsimp [modeDelta0, modeMassC, modeMeanC]
  exact lt_min sinTestThreshold_pos (lt_min zero_lt_one (lt_min (by positivity)
    (lt_min (by positivity) (by positivity))))

private lemma smallDelta_bounds {K A X δ : ℝ} (hK : 0 < K) (hA : 0 < A) (hX : 0 < X)
    (hδ_nn : 0 ≤ δ) (hδ : δ ≤ modeDelta0 K A X) :
    δ ≤ sinTestThreshold ∧ δ ≤ 1 ∧ δ ≤ Real.sqrt δ ∧ modeMassC K A * δ ≤ 1 / 4 ∧
      modeMeanC K A ^ 2 * δ ≤ 1 / 2 ∧ X * δ ≤ 1 / 8 ∧ sinTestConst * δ ≤ 1 := by
  have hMm : 0 < modeMassC K A := by dsimp [modeMassC]; positivity
  have hMn : 0 < modeMeanC K A := by dsimp [modeMeanC]; positivity
  have h1 := hδ.trans (min_le_left _ _)
  have h2 := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmul {u v : ℝ} (hu : 0 < u) (hv : δ ≤ 1 / (v * u)) : u * δ ≤ 1 / v :=
    (mul_le_mul_of_nonneg_left hv hu.le).trans_eq
      (by rw [mul_one_div, mul_comm v u, div_mul_eq_div_div, div_self hu.ne', one_div])
  have h8 : sinTestConst * δ ≤ 1 := (mul_le_mul_of_nonneg_left h1 sinTestConst_pos.le).trans_eq (by
    rw [sinTestConst_def, sinTestThreshold_def]
    field_simp [(by positivity : (0 : ℝ) < 4 * Real.pi + 16 * Real.pi ^ 2).ne'])
  exact ⟨h1, h2, Real.le_sqrt_of_sq_le (by nlinarith only [h2, hδ_nn]),
    hmul hMm (hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
    hmul (sq_pos_of_pos hMn) (hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))),
    hmul hX (hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))), h8⟩

private lemma sqrt_div_totalRes_eq {n : ℕ} (hn : 0 < n) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    Real.sqrt (meanRes c) * Real.sqrt (2 / totalRes c) = Real.sqrt (2 / (n : ℝ)) := by
  rw [← Real.sqrt_mul (meanRes_pos hn hc).le, meanRes_def]
  congr 1; field_simp [(Nat.cast_pos.mpr hn).ne', (totalRes_pos hn hc).ne']

private lemma sqrt_meanRes_mul_rpow {n : ℕ} (hn : 0 < n) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    Real.sqrt (meanRes c) * (totalRes c) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hS_pos := totalRes_pos hn hc
  rw [Real.sqrt_eq_rpow, meanRes_def, Real.div_rpow hS_pos.le hn_pos.le, div_eq_mul_inv,
    ← Real.rpow_neg hn_pos.le, mul_right_comm, ← Real.rpow_add hS_pos]; norm_num

private lemma mu1_weightedCycle_le_inv_sq {n : ℕ} (hn : 0 < n) {κ : ℝ} {c : Fin n → ℝ}
    (hc : IsBoundedConductance κ c) :
    meanRes c * (2 * Real.pi / totalRes c) ^ 2 ≤ 4 * Real.pi ^ 2 * κ ^ 2 * (n : ℝ)⁻¹ ^ 2 := by
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one (hc.one_le_kappa hn)
  have hinv := one_div_le_one_div_of_le (div_pos (Nat.cast_pos.mpr hn) hκ) hc.totalRes_bounds.1
  rw [one_div, one_div_div, div_eq_mul_inv] at hinv
  refine (mul_le_of_le_one_left (sq_nonneg _) (hc.meanRes_bounds hn).2).trans ?_
  rw [div_eq_mul_inv, mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (totalRes_pos hn hc.pos).le)
    hinv 2) (sq_nonneg _)).trans_eq (by ring)

private lemma energy_bound_of_mul_mu1 {n : ℕ} (hn : 3 ≤ n) {κ A : ℝ} {c : Fin n → ℝ}
    (hc : IsBoundedConductance κ c) (hA : 0 < A) {x : Fin n → ℝ}
    (hx : x ⬝ᵥ (weightedCycleNetwork hn c hc.pos).laplacianMatrix.mulVec x ≤
      A * (meanRes c * (2 * Real.pi / totalRes c) ^ 2) * (x ⬝ᵥ x)) :
    x ⬝ᵥ (weightedCycleNetwork hn c hc.pos).laplacianMatrix.mulVec x ≤
      (4 * Real.pi ^ 2 * κ ^ 2 * A) * (n : ℝ)⁻¹ ^ 2 * (x ⬝ᵥ x) :=
  hx.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (mu1_weightedCycle_le_inv_sq (by omega) hc) hA.le).trans_eq (by ring))
    (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)))

private noncomputable def modeNormF {n : ℕ} [NeZero n] {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    [Fact (0 < totalRes c)] (x : Fin n → ℝ) : ℝ := ‖(cycleInterpToSobolev hc x).toL2‖
private noncomputable def modeMeanG {n : ℕ} [NeZero n] {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    [Fact (0 < totalRes c)] (x : Fin n → ℝ) : ℝ :=
  UnitAddTorus.periodicMean ((modeNormF hc x)⁻¹ • cycleInterpToSobolev hc x).toL2
private noncomputable def modeNormTilde {n : ℕ} [NeZero n] {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    [Fact (0 < totalRes c)] (x : Fin n → ℝ) : ℝ :=
  ‖(UnitAddTorus.periodicFluctProj 1 (totalRes c) 1
    ((modeNormF hc x)⁻¹ • cycleInterpToSobolev hc x)).toL2‖
private noncomputable def modeGHat {n : ℕ} [NeZero n] {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    [Fact (0 < totalRes c)] (x : Fin n → ℝ) : UnitAddTorus.PeriodicSobolev 1 (totalRes c) 1 :=
  (modeNormTilde hc x)⁻¹ • UnitAddTorus.periodicFluctProj 1 (totalRes c) 1
    ((modeNormF hc x)⁻¹ • cycleInterpToSobolev hc x)

private lemma modeMassC_eq {K A : ℝ} (hK : 0 ≤ K) :
    2 * Real.sqrt (K * (4 * Real.pi ^ 2 * K ^ 2 * A)) = modeMassC K A := by
  dsimp [modeMassC]; rw [show K * (4 * Real.pi ^ 2 * K ^ 2 * A) = (2 * Real.pi * K) ^ 2 * (K * A) by
    ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring

private structure LowEnergyModeBound {n : ℕ} [NeZero n] (hn : 3 ≤ n) (K A : ℝ)
    {c : Fin n → ℝ} (hcK : IsBoundedConductance K c) [Fact (0 < totalRes c)]
    (x : Fin n → ℝ) : Prop where
  nF_pos : 0 < modeNormF hcK.pos x
  nT_pos : 0 < modeNormTilde hcK.pos x
  gHat_eq : modeGHat hcK.pos x = ((modeNormTilde hcK.pos x)⁻¹ * (modeNormF hcK.pos x)⁻¹) •
      cycleInterpToSobolev hcK.pos x -
    ((modeNormTilde hcK.pos x)⁻¹ * modeMeanG hcK.pos x) • cycleInterpToSobolev hcK.pos (fun _ ↦ 1)
  zm : UnitAddTorus.IsPeriodicZeroMean (modeGHat hcK.pos x).toL2
  unit : ‖(modeGHat hcK.pos x).toL2‖ ^ 2 = 1
  nT_le : modeNormTilde hcK.pos x ≤ 1
  nF_le : modeNormF hcK.pos x ≤ 2 * Real.sqrt (meanRes c)
  nF_ge : (1 / 2 : ℝ) * meanRes c ≤ modeNormF hcK.pos x ^ 2
  nT_ge : (1 / 2 : ℝ) ≤ modeNormTilde hcK.pos x ^ 2
  prod_ge : meanRes c * (1 - modeNormC K A * discParam c) ≤
    modeNormF hcK.pos x ^ 2 * modeNormTilde hcK.pos x ^ 2
  mG_le : |modeMeanG hcK.pos x| ≤ modeMeanC K A * discParam c * (totalRes c) ^ (-(1 / 2 : ℝ))
  norm_dev : |modeNormF hcK.pos x * modeNormTilde hcK.pos x - Real.sqrt (meanRes c)| ≤
    modeNormC K A * Real.sqrt (discParam c) * Real.sqrt (meanRes c)
  en_eq : modeNormF hcK.pos x ^ 2 * modeNormTilde hcK.pos x ^ 2 *
      UnitAddTorus.periodicGradEnergy 1 (totalRes c) (modeGHat hcK.pos x) =
    x ⬝ᵥ (weightedCycleNetwork hn c hcK.pos).laplacianMatrix.mulVec x

private lemma sobolev_mode_setup {n : ℕ} [NeZero n] (hn : 3 ≤ n) {K A X : ℝ}
    {c : Fin n → ℝ} (hcK : IsBoundedConductance K c) [hS : Fact (0 < totalRes c)]
    (hA : 0 < A) (hX : 0 < X) (hδ : discParam c ≤ modeDelta0 K A X)
    {x : Fin n → ℝ} (hx_sum : ∑ i : Fin n, x i = 0) (hx_norm : x ⬝ᵥ x = 1)
    (hx_en : x ⬝ᵥ (weightedCycleNetwork hn c hcK.pos).laplacianMatrix.mulVec x ≤
      A * (meanRes c * (2 * Real.pi / totalRes c) ^ 2)) : LowEnergyModeBound hn K A hcK x := by
  let nF := modeNormF hcK.pos x; let mG := modeMeanG hcK.pos x
  let nT := modeNormTilde hcK.pos x; let gH := modeGHat hcK.pos x
  have hn0 := NeZero.pos n; have hS_pos : 0 < totalRes c := hS.out
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (hcK.one_le_kappa hn0)
  have hm_pos := meanRes_pos hn0 hcK.pos; have hδ_nn := discParam_nonneg fun i ↦ (hcK.pos i).le
  have hMm : 0 < modeMassC K A := by dsimp [modeMassC]; positivity
  obtain ⟨_, hδ1, hδ_sqrt, hδ_mass, hδ_mean, _, _⟩ := smallDelta_bounds hK_pos hA hX hδ_nn hδ
  have hmass := low_energy_mass_transfer hn hcK (by positivity)
    (energy_bound_of_mul_mu1 hn hcK hA (by rwa [hx_norm, mul_one]))
  rw [hx_norm, mul_one, mul_one, ← norm_sq_toL2_cycleInterpToSobolev hcK.pos x,
    modeMassC_eq hK_pos.le] at hmass
  change |nF ^ 2 - meanRes c| ≤ modeMassC K A * discParam c * meanRes c at hmass
  have hnF_ge : (1 / 2 : ℝ) * meanRes c ≤ nF ^ 2 := by
    linarith only [(abs_le.mp hmass).1, mul_le_mul_of_nonneg_right hδ_mass hm_pos.le, hm_pos]
  have hnF_pos : 0 < nF := lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
    rw [← h0, zero_pow two_ne_zero] at hnF_ge; linarith only [hnF_ge, hm_pos]
  have hnF_le : nF ≤ 2 * Real.sqrt (meanRes c) := le_of_sq_le_sq (by positivity) <| by
    rw [mul_pow, Real.sq_sqrt hm_pos.le]
    linarith only [(abs_le.mp hmass).2, mul_le_mul_of_nonneg_right hδ_mass hm_pos.le, hm_pos]
  let g := nF⁻¹ • cycleInterpToSobolev hcK.pos x
  have hg_unit : ‖g.toL2‖ ^ 2 = 1 := by
    dsimp [g]; rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnF_pos)]
    change (nF⁻¹ * nF) ^ 2 = 1; rw [inv_mul_cancel₀ hnF_pos.ne', one_pow]
  have hgrad_g : UnitAddTorus.periodicGradEnergy 1 (totalRes c) g ≤
      2 * A * (2 * Real.pi / totalRes c) ^ 2 := by
    dsimp [g]; rw [periodicGradEnergy_smul, ← dotProduct_laplacianMatrix_eq_periodicGradEnergy hn
      hcK.pos x, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hnF_pos)]
    exact hx_en.trans ((by ring : A * (meanRes c * (2 * Real.pi / totalRes c) ^ 2) =
      ((1 / 2 : ℝ) * meanRes c) * (2 * A * (2 * Real.pi / totalRes c) ^ 2)).trans_le
      (mul_le_mul_of_nonneg_right hnF_ge (by positivity)))
  have hmean_g : |mG| ≤ modeMeanC K A * discParam c * (totalRes c) ^ (-(1 / 2 : ℝ)) := by
    have hmean_f := continuous_mean_control_of_bounded hcK hx_sum
    rw [← periodicMean_toL2_cycleInterpToSobolev hcK.pos x,
      ← periodicGradEnergy_cycleInterpToSobolev hcK.pos x] at hmean_f
    have hgrad_sqrt := Real.sqrt_le_sqrt hgrad_g
    rw [show 2 * A * (2 * Real.pi / totalRes c) ^ 2 = (8 * Real.pi ^ 2 * A) * ((totalRes c)⁻¹) ^ 2
      by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hS_pos.le)] at hgrad_sqrt
    have hmG_eq : mG = nF⁻¹ * UnitAddTorus.periodicMean (cycleInterpToSobolev hcK.pos x).toL2 := by
      dsimp [mG, modeMeanG]; rw [map_smul, UnitAddTorus.periodicMean_def,
        UnitAddTorus.periodicMean_def, UnitAddTorus.torusCosCoeff_smul_periodic hS_pos]
    have hg_sq : Real.sqrt (UnitAddTorus.periodicGradEnergy 1 (totalRes c)
        (cycleInterpToSobolev hcK.pos x)) =
        nF * Real.sqrt (UnitAddTorus.periodicGradEnergy 1 (totalRes c) g) := by
      dsimp [g]; rw [periodicGradEnergy_smul, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (inv_nonneg.mpr hnF_pos.le)]; field_simp [hnF_pos.ne']
    have hm2 := mul_le_mul_of_nonneg_left hmean_f (inv_nonneg.mpr hnF_pos.le)
    rw [hg_sq, show nF⁻¹ * ((1 + K) * discParam c * (totalRes c) ^ (1 / 2 : ℝ) *
        (nF * Real.sqrt (UnitAddTorus.periodicGradEnergy 1 (totalRes c) g))) =
        (1 + K) * discParam c * (totalRes c) ^ (1 / 2 : ℝ) *
          Real.sqrt (UnitAddTorus.periodicGradEnergy 1 (totalRes c) g) by
      field_simp [hnF_pos.ne']] at hm2
    rw [hmG_eq, abs_mul, abs_of_pos (inv_pos.mpr hnF_pos)]
    refine hm2.trans ((mul_le_mul_of_nonneg_left hgrad_sqrt (by positivity)).trans_eq ?_)
    dsimp [modeMeanC]; rw [← rpow_half_mul_inv hS_pos]; ring
  have hfl_sq : nT ^ 2 = 1 - totalRes c * mG ^ 2 := by
    have h := inner_periodicFluctProj_toL2 hcK.pos g g
    rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hg_unit, mul_assoc, ← sq] at h
  have htilde_lin : |nT ^ 2 - 1| ≤ modeMeanC K A ^ 2 * discParam c := by
    have hsq : mG ^ 2 ≤ (modeMeanC K A * discParam c) ^ 2 * ((totalRes c) ^ (-(1 / 2 : ℝ))) ^ 2 :=
      sq_abs mG ▸ (pow_le_pow_left₀ (abs_nonneg _) hmean_g 2).trans_eq (by rw [mul_pow])
    rw [hfl_sq, show 1 - totalRes c * mG ^ 2 - 1 = -(totalRes c * mG ^ 2) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hS_pos.le (sq_nonneg _))]
    exact ((mul_le_mul_of_nonneg_left hsq hS_pos.le).trans_eq (by
      rw [mul_left_comm, rpow_neg_half_sq_mul hS_pos, mul_one, mul_pow])).trans
      (mul_le_mul_of_nonneg_left (by nlinarith only [hδ1, hδ_nn]) (sq_nonneg _))
  have hnT_ge : (1 / 2 : ℝ) ≤ nT ^ 2 := by linarith only [(abs_le.mp htilde_lin).1, hδ_mean]
  have hnT_pos : 0 < nT := lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
    rw [← h0, zero_pow two_ne_zero] at hnT_ge; linarith only [hnT_ge]
  have hnT_le : nT ≤ 1 := le_of_sq_le_sq zero_le_one <| by
    rw [one_pow, hfl_sq]; linarith only [mul_nonneg hS_pos.le (sq_nonneg mG)]
  have hprod_ge : meanRes c * (1 - modeNormC K A * discParam c) ≤ nF ^ 2 * nT ^ 2 := by
    have h12 : 1 - modeNormC K A * discParam c ≤
        (1 - modeMassC K A * discParam c) * (1 - modeMeanC K A ^ 2 * discParam c) := by
      dsimp [modeNormC]; linarith only [mul_nonneg (mul_nonneg hMm.le hδ_nn)
        (mul_nonneg (sq_nonneg (modeMeanC K A)) hδ_nn)]
    have hm1 : meanRes c * (1 - modeMassC K A * discParam c) ≤ nF ^ 2 := by
      linarith only [(abs_le.mp hmass).1]
    have hm2 : 1 - modeMeanC K A ^ 2 * discParam c ≤ nT ^ 2 := by
      linarith only [(abs_le.mp htilde_lin).1]
    have hmul := mul_le_mul hm1 hm2 (by linarith only [hδ_mean]) (sq_nonneg nF)
    have hpre : meanRes c * (1 - modeNormC K A * discParam c) ≤
        meanRes c * (1 - modeMassC K A * discParam c) * (1 - modeMeanC K A ^ 2 * discParam c) :=
      ((mul_le_mul_of_nonneg_left h12 hm_pos.le).trans_eq (by ring))
    exact hpre.trans hmul
  have hnorm_dev : |nF * nT - Real.sqrt (meanRes c)| ≤
      modeNormC K A * Real.sqrt (discParam c) * Real.sqrt (meanRes c) := by
    have ht1 : |(nF - Real.sqrt (meanRes c)) * nT| ≤
        modeMassC K A * discParam c * Real.sqrt (meanRes c) := by
      rw [abs_mul, abs_of_pos hnT_pos]
      exact (mul_le_of_le_one_right (abs_nonneg _) hnT_le).trans
        (abs_sub_le_of_sq_sub hnF_pos (Real.sqrt_pos.mpr hm_pos) (by rwa [Real.sq_sqrt hm_pos.le]))
    have ht2 : |Real.sqrt (meanRes c) * (nT - 1)| ≤
        modeMeanC K A ^ 2 * discParam c * Real.sqrt (meanRes c) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm (Real.sqrt (meanRes c))]
      exact (mul_le_mul_of_nonneg_right (abs_sub_le_of_sq_sub hnT_pos zero_lt_one
        (by simpa using htilde_lin)) (Real.sqrt_nonneg _)).trans_eq (by ring)
    rw [show nF * nT - Real.sqrt (meanRes c) =
      (nF - Real.sqrt (meanRes c)) * nT + Real.sqrt (meanRes c) * (nT - 1) by ring]
    exact (abs_add_le _ _).trans (((add_le_add ht1 ht2).trans_eq (by dsimp [modeNormC]; ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_sqrt
        (by dsimp [modeNormC]; positivity)) (Real.sqrt_nonneg _)))
  refine ⟨hnF_pos, hnT_pos, by dsimp [gH, modeGHat, mG, modeMeanG]; rw [← sub_periodicMean_constOne
      hcK.pos, smul_sub, smul_smul, smul_smul],
    by dsimp [gH, modeGHat]; rw [map_smul]; exact
      (UnitAddTorus.isPeriodicZeroMean_periodicFluctProj _).smul hS_pos _,
    by dsimp [gH, modeGHat]; rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos
      (inv_pos.mpr hnT_pos)]; change (nT⁻¹ * nT) ^ 2 = 1; rw [inv_mul_cancel₀ hnT_pos.ne', one_pow],
    hnT_le, hnF_le, hnF_ge, hnT_ge, hprod_ge, hmean_g, hnorm_dev, ?_⟩
  dsimp only [gH, modeGHat]; rw [periodicGradEnergy_smul, periodicGradEnergy_periodicFluctProj,
    periodicGradEnergy_smul, ← dotProduct_laplacianMatrix_eq_periodicGradEnergy hn hcK.pos x,
    inv_pow, inv_pow]; change nF ^ 2 * nT ^ 2 * ((nT ^ 2)⁻¹ * ((nF ^ 2)⁻¹ * _)) = _
  field_simp [hnF_pos.ne', hnT_pos.ne']

private lemma cycleInterp_sinTestVec_sub_shiftedSinMode_l2 {n : ℕ} [NeZero n] {K : ℝ}
    {c : Fin n → ℝ} (hcK : IsBoundedConductance K c) [hS : Fact (0 < totalRes c)]
    (θ s : ℝ) (hs : s = 1 ∨ s = -1) :
    let vθ : Fin n → ℝ := fun i ↦ s * sinTestVec c θ i
    ‖(cycleInterpToSobolev hcK.pos vθ -
        Real.sqrt (meanRes c) • (s • shiftedSinMode (totalRes c) θ)).toL2‖ ≤
      4 * Real.pi * Real.sqrt (2 * K) * discParam c * Real.sqrt (meanRes c) := by
  intro vθ; have hn0 := NeZero.pos n; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hK1 : 1 ≤ K := hcK.one_le_kappa hn0; have hm_pos := meanRes_pos hn0 hcK.pos
  have hS_pos : 0 < totalRes c := hS.out
  have hδ_nn := discParam_nonneg fun i ↦ (hcK.pos i).le
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  let γ := -(Real.sqrt (meanRes c) * s)
  let B := 4 * Real.pi * Real.sqrt (2 / (n : ℝ)) * maxEdgeRatio c
  let gSin := fun u ↦ s * Real.sqrt (2 / (n : ℝ)) * Real.sin (2 * Real.pi * u / totalRes c + θ)
  have hpt_bd : ∀ t ∈ Icc (0 : ℝ) (totalRes c), |1 * cycleInterp hcK.pos vθ t + 0 +
      γ * Real.sqrt (2 / totalRes c) * Real.sin (2 * Real.pi * t / totalRes c + θ)| ≤ B := by
    intro t ht; obtain ⟨j, hj⟩ := (cycleSubdivision hcK.pos).exists_mem_Icc ht
    have hlip (u v : ℝ) :
        |gSin u - gSin v| ≤ Real.sqrt (2 / (n : ℝ)) * (2 * Real.pi / totalRes c) * |u - v| := by
      dsimp [gSin]; rw [← mul_sub, abs_mul, abs_mul, hs_abs, one_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 := Real.lipschitzWith_sin.dist_le_mul (2 * Real.pi * u / totalRes c + θ)
        (2 * Real.pi * v / totalRes c + θ)
      simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h1
      rw [show (2 * Real.pi * u / totalRes c + θ) - (2 * Real.pi * v / totalRes c + θ) =
          (2 * Real.pi / totalRes c) * (u - v) by ring, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi / totalRes c)] at h1
      exact (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hj' : t ∈ Icc (prefixRes c j.val) (prefixRes c (j.val + 1)) := hj
    let j₀ : Fin n := ⟨j.val, j.isLt⟩
    have hv_j1 : vθ (j₀ + 1) = gSin (prefixRes c (j₀.val + 1)) := by
      have hmod : (j₀ + 1).val = (j₀.val + 1) % n := by simp [Fin.val_add]
      by_cases hlt : j₀.val + 1 < n
      · simp only [vθ, sinTestVec_def, hmod.trans (Nat.mod_eq_of_lt hlt), gSin]; ring
      · have heqn : j₀.val + 1 = n := by omega
        simp only [vθ, sinTestVec_def, (by rw [hmod, heqn, Nat.mod_self] : (j₀ + 1).val = 0),
          prefixRes_zero, heqn, prefixRes_n_eq_totalRes, gSin, mul_zero, zero_div, zero_add]
        rw [show 2 * Real.pi * totalRes c / totalRes c + θ = θ + 2 * Real.pi by
          rw [mul_div_cancel_right₀ _ hS_pos.ne']; ring, Real.sin_add_two_pi]; ring
    have hlam_bd : |(t - prefixRes c j₀.val) / edgeRes c j₀ *
        (gSin (prefixRes c (j₀.val + 1)) - gSin (prefixRes c j₀.val))| ≤
        |gSin (prefixRes c (j₀.val + 1)) - gSin (prefixRes c j₀.val)| := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hj'.1) (edgeRes_pos hcK.pos j₀).le)]
      exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (edgeRes_pos hcK.pos j₀)).mpr
        (by linarith [prefixRes_succ_fin c j₀ ▸ hj'.2]))
    have hts_le : |prefixRes c j₀.val - t| ≤ maxEdgeRes c := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hj'.1)]
      linarith [edgeRes_le_maxEdgeRes c j₀, prefixRes_succ_fin c j₀ ▸ hj'.2]
    have hss_le : |prefixRes c (j₀.val + 1) - prefixRes c j₀.val| ≤ maxEdgeRes c := by
      rw [prefixRes_succ_fin, add_sub_cancel_left, abs_of_pos (edgeRes_pos hcK.pos j₀)]
      exact edgeRes_le_maxEdgeRes c j₀
    rw [one_mul, add_zero, show cycleInterp hcK.pos vθ t + γ * Real.sqrt (2 / totalRes c) *
        Real.sin (2 * Real.pi * t / totalRes c + θ) = cycleInterp hcK.pos vθ t - gSin t by
        dsimp [γ, gSin]; rw [show -(Real.sqrt (meanRes c) * s) * Real.sqrt (2 / totalRes c) =
            -(s * (Real.sqrt (meanRes c) * Real.sqrt (2 / totalRes c))) by ring,
          sqrt_div_totalRes_eq hn0 hcK.pos]; ring,
      cycleInterp_eq_on_Icc hcK.pos vθ j₀ hj',
      (by simp [vθ, gSin, mul_assoc] : vθ j₀ = gSin (prefixRes c j₀.val)),
      hv_j1, add_sub_right_comm]
    linarith only [(abs_add_le (gSin (prefixRes c j₀.val) - gSin t) _).trans
        (add_le_add_right hlam_bd _),
      (hlip _ _).trans (mul_le_mul_of_nonneg_left hts_le (by positivity)),
      (hlip _ _).trans (mul_le_mul_of_nonneg_left hss_le (by positivity)),
      (by dsimp [B]; rw [maxEdgeRatio_def]; ring :
        2 * (Real.sqrt (2 / (n : ℝ)) * (2 * Real.pi / totalRes c) * maxEdgeRes c) = B)]
  have hsq_le : ‖(cycleInterpToSobolev hcK.pos vθ -
        Real.sqrt (meanRes c) • (s • shiftedSinMode (totalRes c) θ)).toL2‖ ^ 2 ≤
      totalRes c * B ^ 2 := by
    rw [← show (1 : ℝ) • cycleInterpToSobolev hcK.pos vθ +
        (0 : ℝ) • cycleInterpToSobolev hcK.pos (fun _ ↦ 1) + γ • shiftedSinMode (totalRes c) θ =
        cycleInterpToSobolev hcK.pos vθ -
          Real.sqrt (meanRes c) • (s • shiftedSinMode (totalRes c) θ) by
      dsimp [γ]; rw [one_smul, zero_smul, add_zero, neg_smul, smul_smul]; abel,
      (cycleInterp_linear_sobolev_id hcK.pos vθ 1 0 γ θ).1]
    have hcont : Continuous (fun t : ℝ ↦ (1 * cycleInterp hcK.pos vθ t + 0 +
        γ * Real.sqrt (2 / totalRes c) * Real.sin (2 * Real.pi * t / totalRes c + θ)) ^ 2) := by
      have := continuous_cycleInterp hcK.pos vθ; fun_prop
    refine (intervalIntegral.integral_mono_on (μ := volume) hS_pos.le (hcont.intervalIntegrable 0 _)
      (intervalIntegrable_const (c := B ^ 2)) fun t ht ↦ ?_).trans_eq
      (by simp [intervalIntegral.integral_const, smul_eq_mul])
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt_bd t ht) 2
  have hS_le_Km : totalRes c * (2 / (n : ℝ)) ≤ 2 * K * meanRes c := by
    rw [← mul_meanRes hn0 c, show (n : ℝ) * meanRes c * (2 / (n : ℝ)) = 2 * meanRes c by
      field_simp [hn_pos.ne']]; linarith [mul_le_mul_of_nonneg_right hK1 hm_pos.le]
  have hη_le : maxEdgeRatio c ≤ discParam c := by
    rw [discParam_def]; linarith [relDiscrepancy_nonneg fun i ↦ (hcK.pos i).le]
  have h2K : 0 ≤ 2 * K := mul_nonneg zero_le_two (le_trans zero_le_one hK1)
  refine le_of_sq_le_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) <| hsq_le.trans ?_
  rw [show totalRes c * B ^ 2 = 16 * Real.pi ^ 2 * (totalRes c * (2 / (n : ℝ))) * maxEdgeRatio c ^ 2
    by dsimp [B]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hS_le_Km (by positivity))
    (pow_le_pow_left₀ (maxEdgeRatio_nonneg fun i ↦ (hcK.pos i).le) hη_le 2) (sq_nonneg _)
    (mul_nonneg (by positivity) (mul_nonneg h2K hm_pos.le))).trans_eq <| by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt h2K, Real.sq_sqrt hm_pos.le]; ring

private lemma node_approx_of_gHat_sin {n : ℕ} [NeZero n] (hn : 3 ≤ n) {K A : ℝ}
    {c : Fin n → ℝ} (hcK : IsBoundedConductance K c) [hS : Fact (0 < totalRes c)]
    (hδ1 : discParam c ≤ 1) {y : Fin n → ℝ} (hy_p : LowEnergyModeBound hn K A hcK y)
    {s θ C_l2 C_en : ℝ}
    (hL2 : ‖(modeGHat hcK.pos y - s • shiftedSinMode (totalRes c) θ).toL2‖ ≤
      C_l2 * Real.sqrt (discParam c))
    (hen : UnitAddTorus.periodicGradEnergy 1 (totalRes c)
        (modeGHat hcK.pos y - s • shiftedSinMode (totalRes c) θ) ≤
      C_en * (2 * Real.pi / totalRes c) ^ 2 * discParam c)
    (hs : s = 1 ∨ s = -1) (hCl2 : 0 ≤ C_l2) (hCen : 0 ≤ C_en) :
    ∀ i : Fin n,
      |y i - s * Real.sqrt (2 / (n : ℝ)) *
          Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + θ)| ≤
        (2 * (C_l2 + 2 * Real.pi * Real.sqrt C_en) + 2 * modeMeanC K A * Real.sqrt K +
          modeNormC K A * Real.sqrt 2) * Real.sqrt (discParam c / (n : ℝ)) := by
  intro i; have hn0 := NeZero.pos n; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hK1 : 1 ≤ K := hcK.one_le_kappa hn0; have hS_pos : 0 < totalRes c := hS.out
  have hδ_nn := discParam_nonneg fun k ↦ (hcK.pos k).le
  have hMn_nn : 0 ≤ modeMeanC K A := by dsimp [modeMeanC]; positivity
  have hδ_sqrt := Real.le_sqrt_of_sq_le (by nlinarith only [hδ1, hδ_nn])
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  let nF := modeNormF hcK.pos y; let nT := modeNormTilde hcK.pos y
  let mG := modeMeanG hcK.pos y; let gH := modeGHat hcK.pos y
  have hsup := (cycleInterp_linear_sobolev_id hcK.pos y (nT⁻¹ * nF⁻¹) (-(nT⁻¹ * mG)) (-s) θ).2
    (prefixRes c i.val) ⟨(prefixRes_zero c).symm ▸ prefixRes_mono (fun k ↦ (hcK.pos k).le)
      (Nat.zero_le _), (prefixRes_n_eq_totalRes c).symm ▸
      prefixRes_mono (fun k ↦ (hcK.pos k).le) i.isLt.le⟩
  dsimp only at hsup
  rw [show (nT⁻¹ * nF⁻¹) • cycleInterpToSobolev hcK.pos y +
      (-(nT⁻¹ * mG)) • cycleInterpToSobolev hcK.pos (fun _ ↦ 1) +
      (-s) • shiftedSinMode (totalRes c) θ = gH - s • shiftedSinMode (totalRes c) θ by
    dsimp only [gH, nF, nT, mG]; rw [hy_p.gHat_eq, neg_smul, sub_eq_add_neg, neg_smul]; abel,
    cycleInterp_prefixRes] at hsup
  have hsqrt_en := Real.sqrt_le_sqrt hen
  rw [mul_assoc, Real.sqrt_mul hCen, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    ← mul_assoc] at hsqrt_en
  have hu_bd : |(nT⁻¹ * nF⁻¹) * y i + -(nT⁻¹ * mG) + (-s) * Real.sqrt (2 / totalRes c) *
        Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + θ)| ≤
      (C_l2 + 2 * Real.pi * Real.sqrt C_en) * Real.sqrt (discParam c) *
        (totalRes c) ^ (-(1 / 2 : ℝ)) :=
    (hsup.trans (add_le_add (mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hS_pos.le _))
      (mul_le_mul_of_nonneg_left hsqrt_en (Real.rpow_nonneg hS_pos.le _)))).trans_eq <| by
      rw [show (totalRes c) ^ (1 / 2 : ℝ) *
        (Real.sqrt C_en * (2 * Real.pi / totalRes c) * Real.sqrt (discParam c)) = 2 * Real.pi *
        Real.sqrt C_en * ((totalRes c) ^ (1 / 2 : ℝ) * (totalRes c)⁻¹) * Real.sqrt (discParam c)
        by ring, rpow_half_mul_inv hS_pos]; ring
  have hmul_FT := mul_le_mul_of_nonneg_left hu_bd (mul_pos hy_p.nF_pos hy_p.nT_pos).le
  rw [← abs_of_pos (mul_pos hy_p.nF_pos hy_p.nT_pos), ← abs_mul,
    show nF * nT * ((nT⁻¹ * nF⁻¹) * y i + -(nT⁻¹ * mG) + (-s) * Real.sqrt (2 / totalRes c) *
        Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + θ)) =
      y i - nF * nT * s * Real.sqrt (2 / totalRes c) *
        Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + θ) - nF * mG by
      dsimp only [nF, nT, mG]; field_simp [hy_p.nF_pos.ne', hy_p.nT_pos.ne']; ring,
    abs_of_pos (mul_pos hy_p.nF_pos hy_p.nT_pos)] at hmul_FT
  have hprod_S := sqrt_meanRes_mul_rpow hn0 hcK.pos
  have hsqrt_div : Real.sqrt (discParam c) * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt (discParam c / (n : ℝ)) := by
    rw [Real.sqrt_div hδ_nn, Real.sqrt_eq_rpow (n : ℝ), Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
  have hterm1 : nF * nT * ((C_l2 + 2 * Real.pi * Real.sqrt C_en) * Real.sqrt (discParam c) *
      (totalRes c) ^ (-(1 / 2 : ℝ))) ≤
      2 * (C_l2 + 2 * Real.pi * Real.sqrt C_en) * Real.sqrt (discParam c / (n : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hy_p.nF_pos.le hy_p.nT_le).trans
      hy_p.nF_le) (by positivity)).trans_eq ?_
    rw [show 2 * Real.sqrt (meanRes c) * ((C_l2 + 2 * Real.pi * Real.sqrt C_en) *
        Real.sqrt (discParam c) * (totalRes c) ^ (-(1 / 2 : ℝ))) =
        2 * (C_l2 + 2 * Real.pi * Real.sqrt C_en) * (Real.sqrt (discParam c) *
          (Real.sqrt (meanRes c) * (totalRes c) ^ (-(1 / 2 : ℝ)))) by ring, hprod_S, hsqrt_div]
  have hterm2 :
      |nF * mG| ≤ 2 * modeMeanC K A * Real.sqrt K * Real.sqrt (discParam c / (n : ℝ)) := by
    rw [abs_mul, abs_of_pos hy_p.nF_pos]
    have h1K : 1 ≤ Real.sqrt K := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hK1
    have h2 := ((mul_le_mul hy_p.nF_le hy_p.mG_le (abs_nonneg _) (by positivity)).trans_eq (by
      rw [show 2 * Real.sqrt (meanRes c) * (modeMeanC K A * discParam c *
        (totalRes c) ^ (-(1 / 2 : ℝ))) = 2 * modeMeanC K A * (discParam c *
        (Real.sqrt (meanRes c) * (totalRes c) ^ (-(1 / 2 : ℝ)))) by ring, hprod_S])).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ_sqrt (Real.rpow_nonneg hn_pos.le _))
        (mul_nonneg zero_le_two hMn_nn))
    rw [hsqrt_div] at h2; exact h2.trans ((one_mul _).symm.trans_le
      ((mul_le_mul_of_nonneg_right h1K (mul_nonneg (mul_nonneg zero_le_two hMn_nn)
        (Real.sqrt_nonneg _))).trans_eq (by ring)))
  have hterm3 : |(nF * nT - Real.sqrt (meanRes c)) * s * Real.sqrt (2 / totalRes c) *
      Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + θ)| ≤
      modeNormC K A * Real.sqrt 2 * Real.sqrt (discParam c / (n : ℝ)) := by
    rw [abs_mul, abs_mul, abs_mul, hs_abs, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (Real.abs_sin_le_one _)).trans (mul_le_mul_of_nonneg_right hy_p.norm_dev
      (Real.sqrt_nonneg _))).trans_eq (by
      rw [mul_assoc _ (Real.sqrt (meanRes c)), sqrt_div_totalRes_eq hn0 hcK.pos,
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div hδ_nn]; ring)
  rw [show y i - s * Real.sqrt (2 / (n : ℝ)) *
        Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + θ) =
      (y i - nF * nT * s * Real.sqrt (2 / totalRes c) *
        Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + θ) - nF * mG) + nF * mG +
      (nF * nT - Real.sqrt (meanRes c)) * s * Real.sqrt (2 / totalRes c) *
        Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + θ) by
    rw [← sqrt_div_totalRes_eq hn0 hcK.pos]; ring]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add (hmul_FT.trans hterm1) hterm2) hterm3).trans_eq (by ring))

private lemma periodicGradEnergy_gHat_le_of_rayleigh {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {K A X : ℝ} {c : Fin n → ℝ} (hcK : IsBoundedConductance K c) [Fact (0 < totalRes c)]
    (hA : 0 < A) (hX : 0 < X) (hδ : discParam c ≤ modeDelta0 K A X) {x : Fin n → ℝ}
    (hx_p : LowEnergyModeBound hn K A hcK x)
    (hx_ray : x ⬝ᵥ (weightedCycleNetwork hn c hcK.pos).laplacianMatrix.mulVec x ≤
      meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (1 + sinTestConst * discParam c)) :
    UnitAddTorus.periodicGradEnergy 1 (totalRes c) (modeGHat hcK.pos x) ≤
      (2 * Real.pi / totalRes c) ^ 2 * (1 + modeEnC K A * discParam c) := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (hcK.one_le_kappa (NeZero.pos n))
  have hδ_nn := discParam_nonneg fun i ↦ (hcK.pos i).le
  obtain ⟨_, _, _, hδ_m, hδ_mn, _⟩ := smallDelta_bounds hK_pos hA hX hδ_nn hδ
  have hden_ge : 1 / 4 ≤ 1 - modeNormC K A * discParam c := by
    dsimp [modeNormC]; linarith only [hδ_m, hδ_mn]
  have hden_pos : 0 < 1 - modeNormC K A * discParam c := by linarith only [hden_ge]
  have hgrad_le : UnitAddTorus.periodicGradEnergy 1 (totalRes c) (modeGHat hcK.pos x) ≤
      (2 * Real.pi / totalRes c) ^ 2 *
        ((1 + sinTestConst * discParam c) / (1 - modeNormC K A * discParam c)) := by
    rw [← mul_le_mul_iff_left₀ (mul_pos (sq_pos_of_pos hx_p.nF_pos) (sq_pos_of_pos hx_p.nT_pos)),
      mul_comm _ (modeNormF hcK.pos x ^ 2 * modeNormTilde hcK.pos x ^ 2), hx_p.en_eq]
    have heq_mul : meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (1 + sinTestConst * discParam c) =
        meanRes c * (1 - modeNormC K A * discParam c) * ((2 * Real.pi / totalRes c) ^ 2 *
          ((1 + sinTestConst * discParam c) / (1 - modeNormC K A * discParam c))) := by
      conv_lhs => rw [← mul_div_cancel₀ (1 + sinTestConst * discParam c) hden_pos.ne']
      ring
    exact (hx_ray.trans_eq heq_mul).trans ((mul_le_mul_of_nonneg_right hx_p.prod_ge
      (mul_nonneg (sq_nonneg _) (div_nonneg (add_nonneg zero_le_one
        (mul_nonneg sinTestConst_pos.le hδ_nn)) hden_pos.le))).trans_eq (mul_comm _ _))
  have hEn_nn : 0 ≤ modeEnC K A := by
    dsimp [modeEnC, modeNormC, modeMassC, modeMeanC]; have := sinTestConst_pos; positivity
  refine hgrad_le.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hden_pos).mpr ?_) (sq_nonneg _))
  nlinarith only [hden_ge, (by dsimp [modeEnC]; linarith only [] :
    4 * (sinTestConst * discParam c + modeNormC K A * discParam c) ≤ modeEnC K A * discParam c),
    mul_nonneg hEn_nn hδ_nn]

private lemma perp_norm_sq_and_energy_of_circle_gap {S : ℝ} [hS : Fact (0 < S)]
    {gHat : UnitAddTorus.PeriodicSobolev 1 S 1} (hzm : UnitAddTorus.IsPeriodicZeroMean gHat.toL2)
    (hunit : ‖gHat.toL2‖ ^ 2 = 1) {C_en δ : ℝ}
    (hen : UnitAddTorus.periodicGradEnergy 1 S gHat ≤ (2 * Real.pi / S) ^ 2 * (1 + C_en * δ)) :
    let hPerp := gHat - firstHarmonicProj S gHat
    ‖hPerp.toL2‖ ^ 2 ≤ (C_en / 3) * δ ∧ UnitAddTorus.periodicGradEnergy 1 S hPerp ≤
      (4 / 3 : ℝ) * C_en * (2 * Real.pi / S) ^ 2 * δ := by
  intro hPerp; have hgap := circle_spectral_gap gHat hzm
  change (2 * Real.pi / S) ^ 2 * ‖gHat.toL2‖ ^ 2 + 3 * (2 * Real.pi / S) ^ 2 * ‖hPerp.toL2‖ ^ 2 ≤
    UnitAddTorus.periodicGradEnergy 1 S gHat at hgap
  rw [hunit, mul_one] at hgap; have hS_pos : 0 < S := hS.out
  have hperp_sq : ‖hPerp.toL2‖ ^ 2 ≤ (C_en / 3) * δ := le_of_mul_le_mul_left (by
    linarith only [hgap, hen] : 3 * (2 * Real.pi / S) ^ 2 * ‖hPerp.toL2‖ ^ 2 ≤
      3 * (2 * Real.pi / S) ^ 2 * ((C_en / 3) * δ)) (by positivity)
  refine ⟨hperp_sq, ?_⟩
  dsimp [hPerp]; rw [periodicGradEnergy_sub_firstHarmonicProj gHat,
    show ‖(firstHarmonicProj S gHat).toL2‖ ^ 2 = 1 - ‖hPerp.toL2‖ ^ 2 by
      have := norm_sq_firstHarmonicProj_add_perp gHat; rw [hunit] at this; linarith only [this]]
  linarith only [hen, mul_le_mul_of_nonneg_left hperp_sq (sq_nonneg (2 * Real.pi / S))]

private lemma gHat_sin_mode_bounds {S : ℝ} [Fact (0 < S)]
    {gHat : UnitAddTorus.PeriodicSobolev 1 S 1} (hzm : UnitAddTorus.IsPeriodicZeroMean gHat.toL2)
    (hunit : ‖gHat.toL2‖ ^ 2 = 1) {C_en δ : ℝ} (hCen : 0 ≤ C_en)
    (hen : UnitAddTorus.periodicGradEnergy 1 S gHat ≤ (2 * Real.pi / S) ^ 2 * (1 + C_en * δ)) :
    ∃ φ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ‖(gHat - σ • shiftedSinMode S φ).toL2‖ ≤ Real.sqrt C_en * Real.sqrt δ ∧
      UnitAddTorus.periodicGradEnergy 1 S (gHat - σ • shiftedSinMode S φ) ≤
        (7 * C_en / 3) * (2 * Real.pi / S) ^ 2 * δ := by
  let hPerp := gHat - firstHarmonicProj S gHat
  obtain ⟨hperp_sq, hperp_en⟩ := perp_norm_sq_and_energy_of_circle_gap hzm hunit hen
  obtain ⟨φ, σ, hσ, hproj_eq⟩ := exists_phase_sign_of_firstHarmonicProj gHat
  let ψ := σ • shiftedSinMode S φ; let a := ‖(firstHarmonicProj S gHat).toL2‖
  have hψ_unit : ‖ψ.toL2‖ = 1 := by
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    dsimp [ψ]; rw [map_smul, norm_smul, Real.norm_eq_abs, hσ_abs, norm_shiftedSinMode_toL2, mul_one]
  have ha2 : a ^ 2 + ‖hPerp.toL2‖ ^ 2 = 1 := by
    have h := norm_sq_firstHarmonicProj_add_perp gHat; rwa [hunit] at h
  have ha_sub : |a - 1| ≤ ‖hPerp.toL2‖ ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_sq_le_sq zero_le_one
      (by nlinarith only [ha2, sq_nonneg ‖hPerp.toL2‖]))), neg_sub]
    have hpos : 0 < 1 + a := by linarith only [norm_nonneg (firstHarmonicProj S gHat).toL2]
    rw [show 1 - a = ‖hPerp.toL2‖ ^ 2 / (1 + a) by field_simp [hpos.ne']; linarith only [ha2]]
    exact div_le_self (sq_nonneg _) (by linarith only [norm_nonneg (firstHarmonicProj S gHat).toL2])
  have hL2_sq : ‖(gHat - ψ).toL2‖ ^ 2 ≤ C_en * δ := by
    have hdiff_eq : (gHat - ψ).toL2 = hPerp.toL2 + (a - 1) • ψ.toL2 := by
      rw [show gHat - ψ = hPerp + (a - 1) • ψ by
        calc gHat - ψ = hPerp + (firstHarmonicProj S gHat - ψ) := by dsimp [hPerp]; abel
          _ = hPerp + (a • ψ - (1 : ℝ) • ψ) := by rw [← hproj_eq, one_smul]
          _ = hPerp + (a - 1) • ψ := by rw [sub_smul], map_add, map_smul]
    have hnorm_sum : ‖(gHat - ψ).toL2‖ ^ 2 = ‖hPerp.toL2‖ ^ 2 + (a - 1) ^ 2 := by
      rw [hdiff_eq, orth_add_smul_norm_sq (by rw [hψ_unit, one_pow])
        (inner_sub_firstHarmonicProj_eq_zero gHat (Submodule.smul_mem _ σ (shiftedSinMode_mem φ)))
        (a - 1), add_comm]
    have ha_sq : (a - 1) ^ 2 ≤ ‖hPerp.toL2‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) ha_sub 2; rw [sq_abs] at h2
      nlinarith only [h2, (by linarith only [ha2, sq_nonneg a] : ‖hPerp.toL2‖ ^ 2 ≤ 1),
        sq_nonneg ‖hPerp.toL2‖]
    by_cases hC0 : C_en = 0
    · rw [hC0] at hperp_sq ⊢; nlinarith only [hnorm_sum, hperp_sq, ha_sq]
    · have hδ_nn := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hperp_sq)
        (div_pos (lt_of_le_of_ne hCen (Ne.symm hC0)) (by norm_num))
      nlinarith only [hnorm_sum, hperp_sq, ha_sq, hCen, hδ_nn]
  have hL2 : ‖(gHat - ψ).toL2‖ ≤ Real.sqrt C_en * Real.sqrt δ := by
    have h1 := Real.sqrt_le_sqrt hL2_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hCen] at h1
  have hsub := periodicGradEnergy_sub_mem_firstHarmonicSubspace_le gHat ψ
    (Submodule.smul_mem _ _ (shiftedSinMode_mem φ))
  dsimp [hPerp, ψ] at hperp_en hsub hL2
  exact ⟨φ, σ, hσ, hL2, by
    have hmul := (mul_le_mul_of_nonneg_left hL2_sq (sq_nonneg (2 * Real.pi / S))).trans_eq
      (by ring : (2 * Real.pi / S) ^ 2 * (C_en * δ) = C_en * (2 * Real.pi / S) ^ 2 * δ)
    linarith only [hsub, hperp_en, hmul]⟩

private lemma abs_inner_gHat_shiftedMode_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) {K A X : ℝ}
    {c : Fin n → ℝ} (hcK : IsBoundedConductance K c) [hS : Fact (0 < totalRes c)]
    (hA : 0 < A) (hX : 0 < X) (hδ : discParam c ≤ modeDelta0 K A X) {x y : Fin n → ℝ}
    (hx_p : LowEnergyModeBound hn K A hcK x) (hy_p : LowEnergyModeBound hn K A hcK y)
    (hx_norm : x ⬝ᵥ x = 1) (hy_norm : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 0)
    (hx_en : x ⬝ᵥ (weightedCycleNetwork hn c hcK.pos).laplacianMatrix.mulVec x ≤
      A * (meanRes c * (2 * Real.pi / totalRes c) ^ 2))
    (hy_en : y ⬝ᵥ (weightedCycleNetwork hn c hcK.pos).laplacianMatrix.mulVec y ≤
      A * (meanRes c * (2 * Real.pi / totalRes c) ^ 2))
    {θ s C_y : ℝ} (hCy : 0 ≤ C_y) (hs : s = 1 ∨ s = -1)
    (hy_approx : ∀ i : Fin n, |y i - s * Real.sqrt (2 / (n : ℝ)) *
        Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + θ)| ≤
      C_y * Real.sqrt (discParam c / (n : ℝ))) :
    |⟪(modeGHat hcK.pos x).toL2, (shiftedSinMode (totalRes c) θ).toL2⟫_ℝ| ≤
      (modeB0 K A + 2 * Real.sqrt K * C_y) * Real.sqrt (discParam c) := by
  have hn0 := NeZero.pos n; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (hcK.one_le_kappa hn0)
  have hm_pos := meanRes_pos hn0 hcK.pos; have hS_pos : 0 < totalRes c := hS.out
  have hδ_nn := discParam_nonneg fun i ↦ (hcK.pos i).le
  have hMn : 0 < modeMeanC K A := by dsimp [modeMeanC]; positivity
  have hMm : 0 < modeMassC K A := by dsimp [modeMassC]; positivity
  obtain ⟨_, hδ1, hδ_sqrt, _⟩ := smallDelta_bounds hK_pos hA hX hδ_nn hδ
  have hinner : |⟪(modeGHat hcK.pos x).toL2, (modeGHat hcK.pos y).toL2⟫_ℝ| ≤
      4 * modeNormC K A * discParam c := by
    have hbilin := bilinear_mass_transfer hn hcK (by positivity : 0 < 4 * Real.pi ^ 2 * K ^ 2 * A)
      (energy_bound_of_mul_mu1 hn hcK hA (by rwa [hx_norm, mul_one]))
      (energy_bound_of_mul_mu1 hn hcK hA (by rwa [hy_norm, mul_one]))
    rw [hxy, mul_zero, sub_zero, hx_norm, hy_norm, Real.sqrt_one, mul_one, mul_one,
      ← inner_toL2_cycleInterpToSobolev hcK.pos x y, modeMassC_eq hK_pos.le] at hbilin
    have hinv_T : (modeNormTilde hcK.pos x)⁻¹ * (modeNormTilde hcK.pos y)⁻¹ ≤ 2 :=
      (inv_prod_le_of_sq_ge hx_p.nT_pos hy_p.nT_pos (by norm_num : (0 : ℝ) < 1 / 2)
        hx_p.nT_ge hy_p.nT_ge).trans_eq (by norm_num)
    have hinv_F : (modeNormF hcK.pos x)⁻¹ * (modeNormF hcK.pos y)⁻¹ ≤ 2 / meanRes c :=
      (inv_prod_le_of_sq_ge hx_p.nF_pos hy_p.nF_pos (by positivity : 0 < (1 / 2 : ℝ) * meanRes c)
        hx_p.nF_ge hy_p.nF_ge).trans_eq (by field_simp [hm_pos.ne'])
    have ht1 : |(modeNormF hcK.pos x)⁻¹ * (modeNormF hcK.pos y)⁻¹ *
        ⟪(cycleInterpToSobolev hcK.pos x).toL2, (cycleInterpToSobolev hcK.pos y).toL2⟫_ℝ| ≤
        2 * modeMassC K A * discParam c := by
      rw [abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hx_p.nF_pos) (inv_pos.mpr hy_p.nF_pos))]
      exact (mul_le_mul hinv_F hbilin (abs_nonneg _) (by positivity)).trans_eq
        (by field_simp [hm_pos.ne'])
    have ht2 : |totalRes c * modeMeanG hcK.pos x * modeMeanG hcK.pos y| ≤
        modeMeanC K A ^ 2 * discParam c := by
      rw [abs_mul, abs_mul, abs_of_pos hS_pos, mul_assoc (totalRes c)]
      exact ((mul_le_mul_of_nonneg_left (mul_le_mul hx_p.mG_le hy_p.mG_le (abs_nonneg _)
        ((abs_nonneg _).trans hx_p.mG_le)) hS_pos.le).trans_eq (by
          rw [show totalRes c * (modeMeanC K A * discParam c * (totalRes c) ^ (-(1 / 2 : ℝ)) *
              (modeMeanC K A * discParam c * (totalRes c) ^ (-(1 / 2 : ℝ)))) = modeMeanC K A ^ 2 *
              discParam c ^ 2 * (totalRes c * ((totalRes c) ^ (-(1 / 2 : ℝ))) ^ 2) by ring,
            rpow_neg_half_sq_mul hS_pos, mul_one])).trans
        (mul_le_mul_of_nonneg_left (by nlinarith only [hδ1, hδ_nn]) (sq_nonneg _))
    have hmean (z : Fin n → ℝ) : UnitAddTorus.periodicMean
        ((modeNormF hcK.pos z)⁻¹ • (cycleInterpToSobolev hcK.pos z).toL2) = modeMeanG hcK.pos z :=
      congrArg UnitAddTorus.periodicMean (map_smul _ _ _).symm
    have hfl (z : Fin n → ℝ) : (modeGHat hcK.pos z).toL2 = (modeNormTilde hcK.pos z)⁻¹ •
        (UnitAddTorus.periodicFluctProj 1 (totalRes c) 1
          ((modeNormF hcK.pos z)⁻¹ • cycleInterpToSobolev hcK.pos z)).toL2 := by
      dsimp [modeGHat]; rw [map_smul]
    rw [hfl x, hfl y, real_inner_smul_left, real_inner_smul_right,
      inner_periodicFluctProj_toL2 hcK.pos, map_smul, map_smul, real_inner_smul_left,
      real_inner_smul_right, hmean x, hmean y,
      show (modeNormTilde hcK.pos x)⁻¹ * ((modeNormTilde hcK.pos y)⁻¹ * ((modeNormF hcK.pos x)⁻¹ *
        ((modeNormF hcK.pos y)⁻¹ * ⟪(cycleInterpToSobolev hcK.pos x).toL2,
          (cycleInterpToSobolev hcK.pos y).toL2⟫_ℝ) -
        totalRes c * modeMeanG hcK.pos x * modeMeanG hcK.pos y)) =
      ((modeNormTilde hcK.pos x)⁻¹ * (modeNormTilde hcK.pos y)⁻¹) *
        ((modeNormF hcK.pos x)⁻¹ * (modeNormF hcK.pos y)⁻¹ *
          ⟪(cycleInterpToSobolev hcK.pos x).toL2, (cycleInterpToSobolev hcK.pos y).toL2⟫_ℝ -
          totalRes c * modeMeanG hcK.pos x * modeMeanG hcK.pos y) by ring,
      abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hx_p.nT_pos) (inv_pos.mpr hy_p.nT_pos))]
    exact (mul_le_mul hinv_T ((abs_sub _ _).trans (add_le_add ht1 ht2)) (abs_nonneg _)
      (by norm_num)).trans (by
      dsimp [modeNormC]; linarith only [mul_nonneg (sq_nonneg (modeMeanC K A)) hδ_nn])
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hy_sin : ‖(modeGHat hcK.pos y - s • shiftedSinMode (totalRes c) θ).toL2‖ ≤
      2 * (Real.sqrt K * C_y + 4 * Real.pi * Real.sqrt (2 * K) + 2 * modeMeanC K A +
        modeNormC K A) * Real.sqrt (discParam c) := by
    let ψθ := s • shiftedSinMode (totalRes c) θ; let vθ := fun i ↦ s * sinTestVec c θ i
    have hψθ_unit : ‖ψθ.toL2‖ = 1 := by
      dsimp [ψθ]; rw [map_smul, norm_smul, Real.norm_eq_abs, hs_abs, norm_shiftedSinMode_toL2,
        mul_one]
    have hyv_sq : (y - vθ) ⬝ᵥ (y - vθ) ≤ C_y ^ 2 * discParam c := by
      rw [dotProduct]
      exact (Finset.sum_le_sum (g := fun _ ↦ C_y ^ 2 * (discParam c / (n : ℝ))) fun i _ ↦ by
        have hv_eq : vθ i = s * Real.sqrt (2 / (n : ℝ)) *
            Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + θ) := by simp [vθ, mul_assoc]
        rw [Pi.sub_apply, ← sq, ← sq_abs (y i - vθ i)]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hv_eq ▸ hy_approx i) 2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt (div_nonneg hδ_nn hn_pos.le)])).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne'])
    have hdiff_l2 : ‖(cycleInterpToSobolev hcK.pos y - cycleInterpToSobolev hcK.pos vθ).toL2‖ ≤
        Real.sqrt K * C_y * Real.sqrt (discParam c) * Real.sqrt (meanRes c) := by
      rw [cycleInterpToSobolev_sub]
      refine le_of_sq_le_sq (by positivity) (((norm_sq_toL2_cycleInterpToSobolev hcK.pos _).symm ▸
        ((integral_cycleInterp_sq_bounds hcK (y - vθ)).2.trans (mul_le_mul_of_nonneg_left hyv_sq
          (by positivity)))).trans_eq (by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK_pos.le,
            Real.sq_sqrt hδ_nn, Real.sq_sqrt hm_pos.le]; ring))
    have htri1 : ‖(cycleInterpToSobolev hcK.pos y - Real.sqrt (meanRes c) • ψθ).toL2‖ ≤
        (Real.sqrt K * C_y + 4 * Real.pi * Real.sqrt (2 * K)) *
          Real.sqrt (discParam c) * Real.sqrt (meanRes c) := by
      rw [show cycleInterpToSobolev hcK.pos y - Real.sqrt (meanRes c) • ψθ =
        (cycleInterpToSobolev hcK.pos y - cycleInterpToSobolev hcK.pos vθ) +
          (cycleInterpToSobolev hcK.pos vθ - Real.sqrt (meanRes c) • ψθ) by abel, map_add]
      exact (norm_add_le _ _).trans (by linarith only [hdiff_l2,
        (cycleInterp_sinTestVec_sub_shiftedSinMode_l2 hcK θ s hs).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hδ_sqrt (by positivity)) (Real.sqrt_nonneg _))])
    have htri2 : ‖(modeNormF hcK.pos y * modeMeanG hcK.pos y) •
          (cycleInterpToSobolev hcK.pos (fun _ ↦ 1)).toL2‖ ≤
        2 * modeMeanC K A * Real.sqrt (discParam c) * Real.sqrt (meanRes c) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hy_p.nF_pos,
        show ‖(cycleInterpToSobolev hcK.pos (fun _ ↦ 1)).toL2‖ = Real.sqrt (totalRes c) by
          rw [← Real.sqrt_sq (norm_nonneg _), (norm_sq_constOne hcK.pos).1]]
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul hy_p.nF_le hy_p.mG_le (abs_nonneg _)
          (by positivity)) (Real.sqrt_nonneg _)).trans_eq (by
        rw [show 2 * Real.sqrt (meanRes c) * (modeMeanC K A * discParam c *
            (totalRes c) ^ (-(1 / 2 : ℝ))) * Real.sqrt (totalRes c) = 2 * modeMeanC K A *
            discParam c * Real.sqrt (meanRes c) * ((totalRes c) ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (totalRes c)) by ring, rpow_neg_half_mul_sqrt hS_pos, mul_one])).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_sqrt (by positivity))
          (Real.sqrt_nonneg _))
    have hscaled : (modeNormF hcK.pos y * modeNormTilde hcK.pos y) *
          ‖(modeGHat hcK.pos y - ψθ).toL2‖ ≤
        (Real.sqrt K * C_y + 4 * Real.pi * Real.sqrt (2 * K) + 2 * modeMeanC K A + modeNormC K A) *
          Real.sqrt (discParam c) * Real.sqrt (meanRes c) := by
      have hvec : (modeNormF hcK.pos y * modeNormTilde hcK.pos y) • (modeGHat hcK.pos y - ψθ) =
          (cycleInterpToSobolev hcK.pos y - Real.sqrt (meanRes c) • ψθ) -
            (modeNormF hcK.pos y * modeMeanG hcK.pos y) • cycleInterpToSobolev hcK.pos (fun _ ↦ 1) -
            (modeNormF hcK.pos y * modeNormTilde hcK.pos y - Real.sqrt (meanRes c)) • ψθ := by
        rw [smul_sub, hy_p.gHat_eq, smul_sub, smul_smul, smul_smul,
          show modeNormF hcK.pos y * modeNormTilde hcK.pos y * ((modeNormTilde hcK.pos y)⁻¹ *
            (modeNormF hcK.pos y)⁻¹) = 1 by field_simp [hy_p.nF_pos.ne', hy_p.nT_pos.ne'],
          show modeNormF hcK.pos y * modeNormTilde hcK.pos y * ((modeNormTilde hcK.pos y)⁻¹ *
            modeMeanG hcK.pos y) = modeNormF hcK.pos y * modeMeanG hcK.pos y by
            field_simp [hy_p.nT_pos.ne'], one_smul, sub_smul]; abel
      rw [← abs_of_pos (mul_pos hy_p.nF_pos hy_p.nT_pos), ← Real.norm_eq_abs, ← norm_smul,
        ← map_smul, hvec, map_sub, map_sub, map_smul, map_smul]
      have htri3 : ‖(modeNormF hcK.pos y * modeNormTilde hcK.pos y - Real.sqrt (meanRes c)) •
          ψθ.toL2‖ ≤ modeNormC K A * Real.sqrt (discParam c) * Real.sqrt (meanRes c) := by
        rw [norm_smul, Real.norm_eq_abs, hψθ_unit, mul_one]; exact hy_p.norm_dev
      exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add htri1 htri2))
        htri3).trans_eq (by ring))
    have hFT_ge : (1 / 2 : ℝ) * Real.sqrt (meanRes c) ≤ modeNormF hcK.pos y *
        modeNormTilde hcK.pos y := le_of_sq_le_sq (mul_pos hy_p.nF_pos hy_p.nT_pos).le <| by
      rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; nlinarith only [hy_p.nF_ge, hy_p.nT_ge, hm_pos]
    exact le_of_mul_le_mul_right (by linarith only [(mul_le_mul_of_nonneg_right hFT_ge
      (norm_nonneg (modeGHat hcK.pos y - ψθ).toL2)).trans hscaled]) (Real.sqrt_pos.mpr hm_pos)
  have hgx_norm : ‖(modeGHat hcK.pos x).toL2‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hx_p.unit, Real.sqrt_one]
  have hcs := (abs_real_inner_le_norm (modeGHat hcK.pos x).toL2
    (modeGHat hcK.pos y - s • shiftedSinMode (totalRes c) θ).toL2).trans_eq
    (by rw [hgx_norm, one_mul])
  have hcomb : |⟪(modeGHat hcK.pos x).toL2, (shiftedSinMode (totalRes c) θ).toL2⟫_ℝ| ≤
      4 * modeNormC K A * discParam c +
        2 * (Real.sqrt K * C_y + 4 * Real.pi * Real.sqrt (2 * K) +
          2 * modeMeanC K A + modeNormC K A) * Real.sqrt (discParam c) := by
    have hs_eq : |⟪(modeGHat hcK.pos x).toL2, (shiftedSinMode (totalRes c) θ).toL2⟫_ℝ| =
        |⟪(modeGHat hcK.pos x).toL2, (s • shiftedSinMode (totalRes c) θ).toL2⟫_ℝ| := by
      rw [map_smul, real_inner_smul_right, abs_mul, hs_abs, one_mul]
    rw [hs_eq, show ⟪(modeGHat hcK.pos x).toL2, (s • shiftedSinMode (totalRes c) θ).toL2⟫_ℝ =
        ⟪(modeGHat hcK.pos x).toL2, (modeGHat hcK.pos y).toL2⟫_ℝ -
          ⟪(modeGHat hcK.pos x).toL2,
            (modeGHat hcK.pos y - s • shiftedSinMode (totalRes c) θ).toL2⟫_ℝ
        by rw [map_sub, inner_sub_right]; ring]
    exact (abs_sub _ _).trans (add_le_add hinner (hcs.trans hy_sin))
  dsimp only [modeB0]
  have h4nn : 0 ≤ 4 * modeNormC K A := by dsimp [modeNormC]; positivity
  linarith only [hcomb, mul_le_mul_of_nonneg_left hδ_sqrt h4nn]

private lemma sqrt_two_mul_add_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (2 * x + 2 * y ^ 2) ≤ Real.sqrt (2 * x) + Real.sqrt 2 * y :=
  (sqrt_add_le (mul_nonneg zero_le_two hx) (mul_nonneg zero_le_two (sq_nonneg y))).trans_eq <| by
    rw [Real.sqrt_mul zero_le_two x, Real.sqrt_mul zero_le_two (y ^ 2), Real.sqrt_sq hy]

/-- **Theorem (`thm:fiedler-sine`)**: Fiedler vector is nearly sinusoidal in resistance arclength,
and `algConn L ≤ r̄ μ₁ (1 + C_κ δ_n)`. -/
theorem fiedler_vector_nearly_sinusoidal (κ : ℝ) :
    ∃ δ₀ > 0, ∃ C_κ > 0,
      ∀ {n : ℕ} (hn : 3 ≤ n) {c : Fin n → ℝ} (_hc : IsBoundedConductance κ c)
        (_hδ : discParam c ≤ δ₀),
        let L := (weightedCycleNetwork hn c _hc.pos).laplacianMatrix
        algConn L ≤ meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (1 + C_κ * discParam c) ∧
        ∀ u₁ : Fin n → ℝ, L *ᵥ u₁ = algConn L • u₁ → u₁ ⬝ᵥ u₁ = 1 → ∑ i : Fin n, u₁ i = 0 →
          ∃ φ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i : Fin n,
            |u₁ i - σ * Real.sqrt (2 / (n : ℝ)) *
                Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + φ)| ≤
              C_κ * Real.sqrt (discParam c / (n : ℝ)) := by
  let K := max κ 1; have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right κ 1)
  let C_en := modeEnC K 2
  let C_κ := max sinTestConst (2 * (Real.sqrt C_en + 2 * Real.pi * Real.sqrt (7 * C_en / 3)) +
    2 * modeMeanC K 2 * Real.sqrt K + modeNormC K 2 * Real.sqrt 2)
  have hCen : 0 < C_en := by
    dsimp [C_en, modeEnC, modeNormC, modeMassC, modeMeanC]; have := sinTestConst_pos; positivity
  refine ⟨modeDelta0 K 2 1, modeDelta0_pos hK_pos two_pos one_pos, C_κ,
    lt_of_lt_of_le sinTestConst_pos (le_max_left _ _), ?_⟩
  intro n hn c hc hδ L
  let _ : NeZero n := ⟨by omega⟩; have : Fact (0 < totalRes c) := ⟨totalRes_pos (by omega) hc.pos⟩
  have hcK : IsBoundedConductance K c := fun i ↦ ⟨(hc i).1, (hc i).2.trans (le_max_left _ _)⟩
  have hδ_nn := discParam_nonneg fun i ↦ (hc.pos i).le
  obtain ⟨hδ_test, hδ1, _, _, _, _, hδ_s⟩ := smallDelta_bounds hK_pos two_pos one_pos hδ_nn hδ
  have hlam1 := algConn_weightedCycle_le_of_discParam hn hc.pos hδ_test
  have hμ_nn : 0 ≤ meanRes c * (2 * Real.pi / totalRes c) ^ 2 :=
    mul_nonneg (meanRes_pos (by omega) hc.pos).le (sq_nonneg _)
  refine ⟨hlam1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_nn)) hμ_nn), fun u₁ hu₁_e hu₁_n hu₁_s ↦ ?_⟩
  have hx_en : u₁ ⬝ᵥ L.mulVec u₁ = algConn L := by
    rw [hu₁_e, dotProduct_smul, smul_eq_mul, hu₁_n, mul_one]
  have hp := sobolev_mode_setup hn hcK two_pos one_pos hδ hu₁_s hu₁_n
    (hx_en.trans_le (by nlinarith only [hlam1, hδ_s, hμ_nn]))
  obtain ⟨φ, σ, hσ, hL2, hen⟩ := gHat_sin_mode_bounds hp.zm hp.unit hCen.le
    (periodicGradEnergy_gHat_le_of_rayleigh hn hcK two_pos one_pos hδ hp (hx_en.symm ▸ hlam1))
  exact ⟨φ, σ, hσ, fun i ↦ (node_approx_of_gHat_sin hn hcK hδ1 hp hL2 hen hσ (by positivity)
    (by positivity) i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))⟩

/-- **Corollary (`cor:second-cosine`)**: Second Laplacian mode is nearly a cosine with the same
phase `φ` as a given unit Fiedler vector `u₁`, and `eigInc L 2 ≤ r̄ μ₁ (1 + C_κ δ_n)`. -/
theorem second_mode_nearly_cosine (κ : ℝ) :
    ∃ δ₀ > 0, ∃ C_κ > 0,
      ∀ {n : ℕ} (hn : 3 ≤ n) {c : Fin n → ℝ} (_hc : IsBoundedConductance κ c)
        (_hδ : discParam c ≤ δ₀),
        let L := (weightedCycleNetwork hn c _hc.pos).laplacianMatrix
        eigInc L 2 ≤ meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (1 + C_κ * discParam c) ∧
        ∀ (u₁ : Fin n → ℝ) (φ σ C₁ : ℝ),
          L *ᵥ u₁ = algConn L • u₁ → u₁ ⬝ᵥ u₁ = 1 → ∑ i : Fin n, u₁ i = 0 →
          0 ≤ C₁ → (σ = 1 ∨ σ = -1) →
          (∀ i : Fin n, |u₁ i - σ * Real.sqrt (2 / (n : ℝ)) *
              Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + φ)| ≤
            C₁ * Real.sqrt (discParam c / (n : ℝ))) →
          ∃ u₂ : Fin n → ℝ, ∃ τ : ℝ,
            L *ᵥ u₂ = eigInc L 2 • u₂ ∧ u₂ ⬝ᵥ u₂ = 1 ∧ ∑ i : Fin n, u₂ i = 0 ∧ u₂ ⬝ᵥ u₁ = 0 ∧
            (τ = 1 ∨ τ = -1) ∧ ∀ i : Fin n,
              |u₂ i - τ * Real.sqrt (2 / (n : ℝ)) *
                  Real.cos (2 * Real.pi * prefixRes c i.val / totalRes c + φ)| ≤
                C_κ * (1 + C₁) * Real.sqrt (discParam c / (n : ℝ)) := by
  let K := max κ 1; have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right κ 1)
  let C_en := modeEnC K 2; let B₀ := modeB0 K 2; let B₁ := 2 * Real.sqrt K
  let K₀ := Real.sqrt 2 * B₀ + Real.sqrt (2 * C_en / 3) +
    2 * Real.pi * (Real.sqrt (2 * C_en) + Real.sqrt 2 * B₀)
  let K₁ := (1 + 2 * Real.pi) * Real.sqrt 2 * B₁
  let A₀ := 2 * K₀ + 2 * modeMeanC K 2 * Real.sqrt K + modeNormC K 2 * Real.sqrt 2
  let C_κ := max sinTestConst (max A₀ (2 * K₁))
  have hCen : 0 < C_en := by
    dsimp [C_en, modeEnC, modeNormC, modeMassC, modeMeanC]; have := sinTestConst_pos; positivity
  have hB0 : 0 ≤ B₀ := by dsimp [B₀, modeB0, modeNormC, modeMassC, modeMeanC]; positivity
  have hB1 : 0 ≤ B₁ := by dsimp [B₁]; positivity
  refine ⟨modeDelta0 K 2 1, modeDelta0_pos hK_pos two_pos one_pos, C_κ,
    lt_of_lt_of_le sinTestConst_pos (le_max_left _ _), ?_⟩
  intro n hn c hc hδ L
  let _ : NeZero n := ⟨by omega⟩; have : Fact (0 < totalRes c) := ⟨totalRes_pos (by omega) hc.pos⟩
  have hcK : IsBoundedConductance K c := fun i ↦ ⟨(hc i).1, (hc i).2.trans (le_max_left _ _)⟩
  have hδ_nn := discParam_nonneg fun i ↦ (hc.pos i).le
  obtain ⟨hδ_test, hδ1, _, _, _, _, hδ_s⟩ := smallDelta_bounds hK_pos two_pos one_pos hδ_nn hδ
  have hlam2 := eigInc_two_weightedCycle_le_of_discParam hn hc.pos hδ_test
  have hμ_nn : 0 ≤ meanRes c * (2 * Real.pi / totalRes c) ^ 2 :=
    mul_nonneg (meanRes_pos (by omega) hc.pos).le (sq_nonneg _)
  have hlam2_2 : eigInc L 2 ≤ 2 * (meanRes c * (2 * Real.pi / totalRes c) ^ 2) := by
    nlinarith only [hlam2, hδ_s, hμ_nn]
  refine ⟨hlam2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_nn)) hμ_nn),
    fun u₁ φ σ C₁ hu₁_eig hu₁_norm hu₁_sum hC1 hσ hu₁_sup ↦ ?_⟩
  obtain ⟨u₂, hu₂_eig, hu₂_norm, hu₂_orth⟩ := exists_unit_second_eigenvector_orth hn hc.pos hu₁_eig
  have hu₂_sum : ∑ i : Fin n, u₂ i = 0 := by
    let N := weightedCycleNetwork hn c hc.pos
    have hdot := congrArg ((1 : Fin n → ℝ) ⬝ᵥ ·) hu₂_eig.symm
    rw [symm_dotProduct_mulVec N.isHermitian_laplacianMatrix,
      show N.laplacianMatrix *ᵥ (1 : Fin n → ℝ) = 0 from N.laplacianMatrix_mulVec_const 1,
      zero_dotProduct, dotProduct_smul, smul_eq_mul] at hdot
    exact (mul_eq_zero.mp (by simpa [dotProduct] using hdot)).resolve_left
      (eigInc_pos_of_connected (weightedCycleNetwork_connected hn c hc.pos)
        (by omega) (by omega)).ne'
  have hu₁_en : u₁ ⬝ᵥ L.mulVec u₁ = algConn L := by
    rw [hu₁_eig, dotProduct_smul, smul_eq_mul, hu₁_norm, mul_one]
  have hu₂_en : u₂ ⬝ᵥ L.mulVec u₂ = eigInc L 2 := by
    rw [hu₂_eig, dotProduct_smul, smul_eq_mul, hu₂_norm, mul_one]
  have hu₁_en_le := hu₁_en.trans_le ((algConn_def L ▸ eigInc_mono
    (weightedCycleNetwork hn c hc.pos).isHermitian_laplacianMatrix (by omega : 1 ≤ 2)
    (by omega)).trans hlam2_2)
  have hu₂_en_le := hu₂_en.trans_le hlam2_2; let g₂ := modeGHat hcK.pos u₂
  have hp1 := sobolev_mode_setup hn hcK two_pos one_pos hδ hu₁_sum hu₁_norm hu₁_en_le
  have hp2 := sobolev_mode_setup hn hcK two_pos one_pos hδ hu₂_sum hu₂_norm hu₂_en_le
  have hg2_sin_in := abs_inner_gHat_shiftedMode_le hn hcK two_pos one_pos hδ hp2 hp1 hu₂_norm
    hu₁_norm hu₂_orth hu₂_en_le hu₁_en_le hC1 hσ hu₁_sup
  let ψs := shiftedSinMode (totalRes c) φ; let ψc := shiftedCosMode (totalRes c) φ
  obtain ⟨hs_sq, hc_sq, hsc⟩ := orthonormal_shiftedModes (S := totalRes c) φ
  let hPerp := g₂ - firstHarmonicProj (totalRes c) g₂
  obtain ⟨hperp_sq, hperp_en⟩ := perp_norm_sq_and_energy_of_circle_gap hp2.zm hp2.unit
    (periodicGradEnergy_gHat_le_of_rayleigh hn hcK two_pos one_pos hδ hp2 (hu₂_en.symm ▸ hlam2))
  let a := ⟪g₂.toL2, ψs.toL2⟫_ℝ; let b := ⟪g₂.toL2, ψc.toL2⟫_ℝ
  have hab_perp : a ^ 2 + b ^ 2 + ‖hPerp.toL2‖ ^ 2 = 1 := by
    rw [← norm_sq_firstHarmonicProj_shiftedModes φ g₂]
    have h := norm_sq_firstHarmonicProj_add_perp g₂; rwa [hp2.unit] at h
  let τ : ℝ := if 0 ≤ b then 1 else -1
  have hτ : τ = 1 ∨ τ = -1 := by dsimp [τ]; split_ifs <;> simp
  have hg2_cos_sq : ‖(g₂ - τ • ψc).toL2‖ ^ 2 = a ^ 2 + (b - τ) ^ 2 + ‖hPerp.toL2‖ ^ 2 := by
    have hdec : (g₂ - τ • ψc).toL2 = hPerp.toL2 + a • ψs.toL2 + (b - τ) • ψc.toL2 := by
      rw [show g₂ - τ • ψc = hPerp + a • ψs + (b - τ) • ψc by
        dsimp [hPerp]; rw [firstHarmonicProj_eq_inner_shiftedModes φ g₂, sub_smul]; abel,
        map_add, map_add, map_smul, map_smul]
    rw [hdec]; exact orth_two_mode_norm_sq hs_sq hc_sq hsc
      (inner_sub_firstHarmonicProj_eq_zero g₂ (shiftedSinMode_mem φ))
      (inner_sub_firstHarmonicProj_eq_zero g₂ (shiftedCosMode_mem φ)) a (b - τ)
  have hbt_sq : (b - τ) ^ 2 ≤ a ^ 2 + ‖hPerp.toL2‖ ^ 2 := by
    have hb1 : |b| ≤ 1 := le_of_sq_le_sq zero_le_one
      (by rw [sq_abs]; linarith only [hab_perp, sq_nonneg a, sq_nonneg ‖hPerp.toL2‖])
    have h1 : (b - τ) ^ 2 = (1 - |b|) ^ 2 := by
      dsimp [τ]; split_ifs with hb
      · rw [abs_of_nonneg hb]; ring
      · rw [abs_of_neg (not_le.mp hb)]; ring
    linarith only [h1, hab_perp, (by rw [← sq_abs b]; nlinarith only [hb1, abs_nonneg b] :
      (1 - |b|) ^ 2 ≤ 1 - b ^ 2)]
  have ha_sq : a ^ 2 ≤ (B₀ + B₁ * C₁) ^ 2 * discParam c := sq_abs a ▸
    (pow_le_pow_left₀ (abs_nonneg _) hg2_sin_in 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hδ_nn])
  have hcos_L2_sq :
      ‖(g₂ - τ • ψc).toL2‖ ^ 2 ≤ (2 * (C_en / 3) + 2 * (B₀ + B₁ * C₁) ^ 2) * discParam c := by
    linarith only [hg2_cos_sq, hbt_sq, ha_sq, hperp_sq]
  have hcos_L2 : ‖(g₂ - τ • ψc).toL2‖ ≤
      (Real.sqrt 2 * B₀ + Real.sqrt (2 * C_en / 3) + Real.sqrt 2 * B₁ * C₁) *
        Real.sqrt (discParam c) := by
    have h1 := Real.sqrt_le_sqrt hcos_L2_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity)] at h1
    have h2 := sqrt_two_mul_add_sq (by positivity : 0 ≤ C_en / 3)
      (add_nonneg hB0 (mul_nonneg hB1 hC1))
    rw [show Real.sqrt (2 * (C_en / 3)) = Real.sqrt (2 * C_en / 3) by congr 1; ring] at h2
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)).trans_eq (by ring))
  have hcos_en : UnitAddTorus.periodicGradEnergy 1 (totalRes c) (g₂ - τ • ψc) ≤
      (2 * C_en + 2 * (B₀ + B₁ * C₁) ^ 2) * (2 * Real.pi / totalRes c) ^ 2 * discParam c := by
    have hsplit := periodicGradEnergy_sub_mem_firstHarmonicSubspace_le g₂ (τ • ψc)
      (Submodule.smul_mem _ _ (shiftedCosMode_mem φ))
    have hL2_en := (mul_le_mul_of_nonneg_left hcos_L2_sq
      (sq_nonneg (2 * Real.pi / totalRes c))).trans_eq (by ring :
        (2 * Real.pi / totalRes c) ^ 2 * ((2 * (C_en / 3) + 2 * (B₀ + B₁ * C₁) ^ 2) *
          discParam c) = (2 * (C_en / 3) + 2 * (B₀ + B₁ * C₁) ^ 2) *
          (2 * Real.pi / totalRes c) ^ 2 * discParam c)
    dsimp [hPerp, C_en] at hsplit hperp_en hL2_en ⊢; linarith only [hsplit, hperp_en, hL2_en]
  have hCe2_le := sqrt_two_mul_add_sq hCen.le (add_nonneg hB0 (mul_nonneg hB1 hC1))
  have hnode := node_approx_of_gHat_sin hn hcK hδ1 hp2 (θ := φ + Real.pi / 2)
    (by rwa [shiftedSinMode_add_pi_div_two]) (by rwa [shiftedSinMode_add_pi_div_two]) hτ
    (by positivity) (by positivity)
  have hA0 : A₀ ≤ C_κ := (le_max_left _ _).trans (le_max_right _ _)
  have hK1_le : 2 * K₁ * C₁ ≤ C_κ * C₁ := mul_le_mul_of_nonneg_right
    ((le_max_right A₀ (2 * K₁)).trans (le_max_right sinTestConst _)) hC1
  dsimp only [A₀, K₀, K₁] at hA0 hK1_le hCe2_le
  have hcoeff : 2 * (Real.sqrt 2 * B₀ + Real.sqrt (2 * C_en / 3) + Real.sqrt 2 * B₁ * C₁ +
        2 * Real.pi * Real.sqrt (2 * C_en + 2 * (B₀ + B₁ * C₁) ^ 2)) +
      2 * modeMeanC K 2 * Real.sqrt K + modeNormC K 2 * Real.sqrt 2 ≤ C_κ * (1 + C₁) := by
    have hpi := mul_le_mul_of_nonneg_left hCe2_le (by positivity : 0 ≤ 4 * Real.pi)
    have hCeq : C_κ * (1 + C₁) = C_κ + C_κ * C₁ := by ring
    linarith only [hpi, hA0, hK1_le, hCeq]
  refine ⟨u₂, τ, hu₂_eig, hu₂_norm, hu₂_sum, hu₂_orth, hτ, fun i ↦ ?_⟩
  have hi_bd := hnode i
  rw [← add_assoc (2 * Real.pi * prefixRes c i.val / totalRes c), Real.sin_add_pi_div_two] at hi_bd
  exact hi_bd.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))

end SinusoidalApproximation

/-! ### 2. Spectral Localization Under Discrepancy Control -/

section SpectralLocalization

private lemma sobolev_rayleigh_lower_of_proj {n : ℕ} [NeZero n] {hn : 3 ≤ n} {K A : ℝ}
    {c : Fin n → ℝ} {hcK : IsBoundedConductance K c} [Fact (0 < totalRes c)] {x : Fin n → ℝ}
    (hx : LowEnergyModeBound hn K A hcK x) {α β : ℝ} (hβ : 0 ≤ β)
    (hprod : meanRes c * α ≤ modeNormF hcK.pos x ^ 2 * modeNormTilde hcK.pos x ^ 2)
    (hperp : β ≤ ‖(modeGHat hcK.pos x - firstHarmonicProj (totalRes c)
      (modeGHat hcK.pos x)).toL2‖ ^ 2) :
    meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (α * (1 + 3 * β)) ≤
      x ⬝ᵥ (weightedCycleNetwork hn c hcK.pos).laplacianMatrix.mulVec x := by
  have hgap := circle_spectral_gap (modeGHat hcK.pos x) hx.zm
  change (2 * Real.pi / totalRes c) ^ 2 * ‖(modeGHat hcK.pos x).toL2‖ ^ 2 +
      3 * (2 * Real.pi / totalRes c) ^ 2 *
        ‖(modeGHat hcK.pos x - firstHarmonicProj (totalRes c) (modeGHat hcK.pos x)).toL2‖ ^ 2 ≤
    UnitAddTorus.periodicGradEnergy 1 (totalRes c) (modeGHat hcK.pos x) at hgap
  rw [hx.unit, mul_one] at hgap
  have h3 := mul_le_mul_of_nonneg_left hperp
    (by positivity : 0 ≤ 3 * (2 * Real.pi / totalRes c) ^ 2)
  have hgrad : (1 + 3 * β) * (2 * Real.pi / totalRes c) ^ 2 ≤
      UnitAddTorus.periodicGradEnergy 1 (totalRes c) (modeGHat hcK.pos x) := by
    nlinarith only [hgap, h3, sq_nonneg (2 * Real.pi / totalRes c)]
  rw [← hx.en_eq]
  exact (mul_le_mul hprod hgrad (mul_nonneg (by linarith only [hβ]) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq' (by ring)

/-- **Lemma (`lem:spectral-localization`)**: Under small discrepancy `discParam c ≤ δ₀`,
`4 ≤ n`, both `algConn L` and `eigInc L 2` lie in `r̄ μ₁ (1 ± C_κ δ_n)`,
`0 ≤ eigInc L 2 - algConn L ≤ C_κ (δ_n / n ^ 2)`, `eigInc L 2 ≤ ρ₀ * eigInc L 3`, and
`eigInc L 2 ≤ L_κ / n ^ 2`. -/
theorem spectral_localization (κ : ℝ) :
    ∃ δ₀ > 0, ∃ C_κ > 0, ∃ ρ₀ ∈ Ioo (0 : ℝ) 1, ∃ L_κ > 0,
      ∀ {n : ℕ} (hn : 3 ≤ n) {c : Fin n → ℝ} (_hc : IsBoundedConductance κ c)
        (_hδ : discParam c ≤ δ₀),
        let L := (weightedCycleNetwork hn c _hc.pos).laplacianMatrix
        4 ≤ n ∧
        meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (1 - C_κ * discParam c) ≤ algConn L ∧
        algConn L ≤ meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (1 + C_κ * discParam c) ∧
        meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (1 - C_κ * discParam c) ≤ eigInc L 2 ∧
        eigInc L 2 ≤ meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (1 + C_κ * discParam c) ∧
        0 ≤ eigInc L 2 - algConn L ∧ eigInc L 2 - algConn L ≤ C_κ * (discParam c / (n : ℝ) ^ 2) ∧
        eigInc L 2 ≤ ρ₀ * eigInc L 3 ∧ eigInc L 2 ≤ L_κ / (n : ℝ) ^ 2 := by
  let K := max κ 1; have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right κ 1)
  obtain ⟨δ_sin, hδ_sin, C_sin, hC_sin, hsin_all⟩ := fiedler_vector_nearly_sinusoidal K
  obtain ⟨δ_cos, hδ_cos, C_cos, hC_cos, hcos_all⟩ := second_mode_nearly_cosine K
  let B₀ := modeB0 K 8; let B₁ := 2 * Real.sqrt K
  let C_ab := 2 * (B₀ + B₁ * C_sin) ^ 2 + 2 * (B₀ + B₁ * (C_cos * (1 + C_sin))) ^ 2
  let X := max (C_ab + 1) (modeNormC K 8)
  have hX_pos : 0 < X := lt_of_lt_of_le
    (by dsimp [modeNormC, modeMassC, modeMeanC]; positivity) (le_max_right _ _)
  let M₁ := max (max C_sin C_cos) (modeNormC K 8)
  let C_loc := max M₁ (8 * Real.pi ^ 2 * K ^ 2 * M₁); let L_κ : ℝ := 8 * Real.pi ^ 2 * K ^ 2
  refine ⟨min (modeDelta0 K 8 X) (min δ_sin δ_cos),
    lt_min (modeDelta0_pos hK_pos (by norm_num) hX_pos) (lt_min hδ_sin hδ_cos), C_loc,
    lt_of_lt_of_le hC_sin ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    2 / 3, ⟨by norm_num, by norm_num⟩, L_κ, by positivity, ?_⟩
  intro n hn c hc hδ L
  let _ : NeZero n := ⟨by omega⟩; have : Fact (0 < totalRes c) := ⟨totalRes_pos (by omega) hc.pos⟩
  have hcK : IsBoundedConductance K c := fun i ↦ ⟨(hc i).1, (hc i).2.trans (le_max_left _ _)⟩
  have hδ_nn := discParam_nonneg fun i ↦ (hc.pos i).le; have hδ_8 := hδ.trans (min_le_left _ _)
  obtain ⟨hδ_test, _, _, _, _, hδ_X, hδ_s⟩ :=
    smallDelta_bounds hK_pos (by norm_num) hX_pos hδ_nn hδ_8
  have hn4 := four_le_of_discParam_le hn hc.pos hδ_test
  have hL := (weightedCycleNetwork hn c hc.pos).isHermitian_laplacianMatrix
  have hconn := weightedCycleNetwork_connected hn c hc.pos
  have hlam1_le2 : algConn L ≤ eigInc L 2 := algConn_def L ▸ eigInc_mono hL (by omega) (by omega)
  have hμ_nn : 0 ≤ meanRes c * (2 * Real.pi / totalRes c) ^ 2 :=
    mul_nonneg (meanRes_pos (by omega) hc.pos).le (sq_nonneg _)
  have h_sin_pkg := hsin_all hn hcK (hδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h_cos_pkg := hcos_all hn hcK (hδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hup (d : ℝ) {a b : ℝ} (hb : b ≤ d)
      (h1 : a ≤ meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (1 + b * discParam c)) :
      a ≤ meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (1 + d * discParam c) :=
    h1.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_right hb hδ_nn) 1) hμ_nn)
  have hlam1_M1 := hup M₁ ((le_max_left C_sin C_cos).trans (le_max_left _ _)) h_sin_pkg.1
  have hlam2_M1 := hup M₁ ((le_max_right C_sin C_cos).trans (le_max_left _ _)) h_cos_pkg.1
  have hlam2_2 : eigInc L 2 ≤ 2 * (meanRes c * (2 * Real.pi / totalRes c) ^ 2) := by
    nlinarith only [eigInc_two_weightedCycle_le_of_discParam hn hc.pos hδ_test, hδ_s, hμ_nn]
  let u₁ : Fin n → ℝ := (ascEigenvectorBasis hL ⟨1, by omega⟩).ofLp
  have hu₁_eig : L *ᵥ u₁ = algConn L • u₁ := by
    simpa [u₁, algConn_def] using mulVec_ascEigenvectorBasis hL ⟨1, by omega⟩
  have hu₁_norm : u₁ ⬝ᵥ u₁ = 1 := by simp [u₁, ascBasis_dot]
  have hu₁_sum : ∑ i : Fin n, u₁ i = 0 := by
    rw [← ascBasis_zero_dotProduct_iff_sum_eq_zero (by omega) hconn u₁]; simp [u₁, ascBasis_dot]
  obtain ⟨φ, σ, hσ, hu₁_sup⟩ := h_sin_pkg.2 u₁ hu₁_eig hu₁_norm hu₁_sum
  obtain ⟨u₂, τ, hu₂_eig, hu₂_norm, hu₂_sum, hu₂_orth, hτ, hu₂_sup⟩ :=
    h_cos_pkg.2 u₁ φ σ C_sin hu₁_eig hu₁_norm hu₁_sum hC_sin.le hσ hu₁_sup
  have hu₁_en : u₁ ⬝ᵥ L.mulVec u₁ = algConn L := by
    rw [hu₁_eig, dotProduct_smul, smul_eq_mul, hu₁_norm, mul_one]
  have hu₂_en : u₂ ⬝ᵥ L.mulVec u₂ = eigInc L 2 := by
    rw [hu₂_eig, dotProduct_smul, smul_eq_mul, hu₂_norm, mul_one]
  have hu₁_en8 : u₁ ⬝ᵥ L.mulVec u₁ ≤ 8 * (meanRes c * (2 * Real.pi / totalRes c) ^ 2) := by
    linarith only [hu₁_en, hlam1_le2, hlam2_2, hμ_nn]
  have hu₂_en8 : u₂ ⬝ᵥ L.mulVec u₂ ≤ 8 * (meanRes c * (2 * Real.pi / totalRes c) ^ 2) := by
    linarith only [hu₂_en, hlam2_2, hμ_nn]
  have hp1 := sobolev_mode_setup hn hcK (by norm_num : (0 : ℝ) < 8) hX_pos hδ_8
    hu₁_sum hu₁_norm hu₁_en8
  have hp2 := sobolev_mode_setup hn hcK (by norm_num : (0 : ℝ) < 8) hX_pos hδ_8
    hu₂_sum hu₂_norm hu₂_en8
  have hδ_CM : modeNormC K 8 * discParam c ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_right (le_max_right (C_ab + 1) (modeNormC K 8)) hδ_nn).trans hδ_X
  have hlam1_M1_lo :
      meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (1 - M₁ * discParam c) ≤ algConn L := by
    have hlow := sobolev_rayleigh_lower_of_proj hp1 (α := 1 - modeNormC K 8 * discParam c)
      le_rfl hp1.prod_ge (sq_nonneg _)
    rw [mul_zero, add_zero, mul_one, hu₁_en] at hlow
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (le_max_right _ _) hδ_nn) _) hμ_nn).trans hlow
  have hM₁_nn : 0 ≤ M₁ := le_trans hC_sin.le ((le_max_left _ _).trans (le_max_left _ _))
  have hlam1_lo : meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (1 - C_loc * discParam c) ≤
      algConn L := (mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (le_max_left M₁ _) hδ_nn) 1) hμ_nn).trans hlam1_M1_lo
  have hgap12 : eigInc L 2 - algConn L ≤ C_loc * (discParam c / (n : ℝ) ^ 2) := by
    have hsc := mul_le_mul_of_nonneg_right (mu1_weightedCycle_le_inv_sq (by omega) hcK)
      (mul_nonneg (mul_nonneg zero_le_two hM₁_nn) hδ_nn)
    rw [inv_pow] at hsc
    have hsc' : meanRes c * (2 * Real.pi / totalRes c) ^ 2 * (2 * M₁ * discParam c) ≤
        8 * Real.pi ^ 2 * K ^ 2 * M₁ * (discParam c / (n : ℝ) ^ 2) :=
      hsc.trans_eq (by ring)
    have h1 : eigInc L 2 - algConn L ≤ (8 * Real.pi ^ 2 * K ^ 2 * M₁) *
        (discParam c / (n : ℝ) ^ 2) := by linarith only [hlam2_M1, hlam1_M1_lo, hsc']
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hδ_nn (sq_nonneg _)))
  have hlam23 : eigInc L 2 ≤ (2 / 3 : ℝ) * eigInc L 3 := by
    obtain ⟨x, hx_sum, hx_norm, hx_u1, hx_u2, hx_Lx⟩ :=
      exists_unit_orth_pair_le_eigInc_three hn4 hconn u₁ u₂
    suffices h : 3 * (meanRes c * (2 * Real.pi / totalRes c) ^ 2) ≤ x ⬝ᵥ L.mulVec x by
      linarith only [h, hx_Lx, hlam2_2]
    by_cases hx8 : 8 * (meanRes c * (2 * Real.pi / totalRes c) ^ 2) ≤ x ⬝ᵥ L.mulVec x
    · linarith only [hx8, hμ_nn]
    · have hx_en := (not_le.mp hx8).le
      have hpx := sobolev_mode_setup hn hcK (by norm_num : (0 : ℝ) < 8) hX_pos hδ_8
        hx_sum hx_norm hx_en
      have ha_le := abs_inner_gHat_shiftedMode_le hn hcK (by norm_num : (0 : ℝ) < 8) hX_pos hδ_8
        hpx hp1 hx_norm hu₁_norm hx_u1 hx_en hu₁_en8 hC_sin.le hσ hu₁_sup
      have hb_le : |⟪(modeGHat hcK.pos x).toL2, (shiftedCosMode (totalRes c) φ).toL2⟫_ℝ| ≤
          (B₀ + B₁ * (C_cos * (1 + C_sin))) * Real.sqrt (discParam c) := by
        rw [← shiftedSinMode_add_pi_div_two]
        exact abs_inner_gHat_shiftedMode_le hn hcK (by norm_num : (0 : ℝ) < 8) hX_pos hδ_8
          hpx hp2 hx_norm hu₂_norm hx_u2 hx_en hu₂_en8 (θ := φ + Real.pi / 2)
          (C_y := C_cos * (1 + C_sin)) (mul_nonneg hC_cos.le (by positivity)) hτ
          (fun i ↦ by have := hu₂_sup i; rwa [← Real.sin_add_pi_div_two, add_assoc] at this)
      have hsq {w C : ℝ} (hw : |w| ≤ C * Real.sqrt (discParam c)) :
          w ^ 2 ≤ C ^ 2 * discParam c := sq_abs w ▸
        (pow_le_pow_left₀ (abs_nonneg _) hw 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hδ_nn])
      have hproj_sq : ‖(firstHarmonicProj (totalRes c) (modeGHat hcK.pos x)).toL2‖ ^ 2 ≤
          (C_ab / 2) * discParam c := by
        rw [norm_sq_firstHarmonicProj_shiftedModes φ (modeGHat hcK.pos x)]
        dsimp [C_ab]; linarith only [hsq ha_le, hsq hb_le]
      have hδ_Cab := (mul_le_mul_of_nonneg_right
        (le_max_left (C_ab + 1) (modeNormC K 8)) hδ_nn).trans hδ_X
      have hperp_15 : (15 / 16 : ℝ) ≤ ‖(modeGHat hcK.pos x -
          firstHarmonicProj (totalRes c) (modeGHat hcK.pos x)).toL2‖ ^ 2 := by
        have h := norm_sq_firstHarmonicProj_add_perp (modeGHat hcK.pos x); rw [hpx.unit] at h
        have hcab : (C_ab / 2) * discParam c ≤ 1 / 16 := by nlinarith only [hδ_nn, hδ_Cab]
        linarith only [h, hproj_sq, hcab]
      have hlow := sobolev_rayleigh_lower_of_proj hpx (α := 7 / 8) (by norm_num)
        ((mul_le_mul_of_nonneg_left (by linarith only [hδ_CM])
          (meanRes_pos (NeZero.pos n) hc.pos).le).trans hpx.prod_ge) hperp_15
      linarith only [hlow, hμ_nn]
  have hlam2_Lk : eigInc L 2 ≤ L_κ / (n : ℝ) ^ 2 := by
    have h1 := energy_bound_of_mul_mu1 hn hcK two_pos (x := u₂) (by rwa [hu₂_norm, mul_one, hu₂_en])
    rw [hu₂_en, hu₂_norm, mul_one, inv_pow, ← div_eq_mul_inv] at h1
    exact h1.trans_eq (by dsimp [L_κ]; ring)
  exact ⟨hn4, hlam1_lo, hup C_loc (le_max_left _ _) hlam1_M1, hlam1_lo.trans hlam1_le2,
    hup C_loc (le_max_left _ _) hlam2_M1, sub_nonneg.mpr hlam1_le2, hgap12, hlam23, hlam2_Lk⟩

end SpectralLocalization

end Papers.arxiv_2605_24479

end
