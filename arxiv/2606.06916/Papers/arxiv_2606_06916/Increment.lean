module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Gismondi, Kunyi, Ma, Mandon
   Pathak, Alexandru F. Radu, "Non-unique solutions to the periodic gKdV equation",
   arXiv:2606.06916, https://arxiv.org/abs/2606.06916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06916.Defs
public import Papers.arxiv_2606_06916.LittlewoodPaley
public import Papers.arxiv_2606_06916.WienerSpace
public import Papers.arxiv_2606_06916.IntermittentSlab

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Convex Integration Increment, Relaxed Equation, and Stage Estimates

Formalizes Sections 5.1–5.5 of `arXiv:2606.06916` (`gkdv.tex`,
L887–916, L1079–1366): stage parameters, smooth temporal cutoff and
amplitude, increment construction `buildIncrement` and
`stageIncrement`, mean-free antiderivative `meanFreeAntideriv`, the four error terms
(`E_O, E_N, E_D, E_T`) and relaxed equation induction step (Item 2), Item 1 geometric-series step,
Lemma 5.2, frequency support annulus and diagonal $L^p$ / $\dot{H}^\alpha$
decay + $C_t^0 L_x^1$ lower bound (Item 3).

## Formalization Notes

* At `q = 0` (`q + 1 = 1`), `\label{subsec:param}` sets $\epsilon_1 = 2^{-1} = 1/2$ and
  $\nu_1 = \lambda_1^{1 + \epsilon_1} = \lambda_1^{3/2}$, so the upper support inequality
  $2(\nu_1 + \mu_1^{1/2}) < \lambda_1^{3/2}$ in `\eqref{eq:support_cond}` (L1280) fails for every
  $\lambda_1 > 0$ (`support_cond_fails_at_q_zero`). The inequality holds for all $q \ge 1$
  (`exists_N_freq_annulus`), or at all $q \ge 0$ upon shifting the intermittency index to
  $\epsilon_{q+2} = 2^{-(q+2)}$ (or raising the annulus exponent above $\gamma_{q+1}$,
  `exists_N_freq_annulus_rpow`).
-/

public section
noncomputable section

open Complex MeasureTheory AddCircle Set Filter Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2606_06916

/-! ### 1. Stage Parameters (`subsec:param`, L1081–1086) -/

/-- Intermittency exponent $\epsilon_q = 2^{-q}$. -/
def epsParam (q : ℕ) : ℝ := (2 : ℝ) ^ (-(q : ℤ))
/-- Upper frequency exponent $\gamma_q = 1 + \epsilon_q$. -/
def gammaParam (q : ℕ) : ℝ := 1 + epsParam q
/-- Stage frequency scale $\lambda_{q+1} = 2^{N \cdot 2^{q+2}}$. -/
def stageLam (q N : ℕ) : ℝ := (2 : ℝ) ^ (N * 2 ^ (q + 2))
/-- Integer periodicity scale $\mu_{q+1} = \lambda_{q+1}^{\epsilon_{q+1}} = 2^{2N}$. -/
def stageMu (q N : ℕ) : ℕ := 2 ^ (N * 2 ^ (q + 2) / 2 ^ (q + 1))
/-- Integer square root $\mu_{q+1}^{1/2} = \lambda_{q+1}^{\epsilon_{q+1}/2} = 2^N$. -/
def stageMuSqrt (q N : ℕ) : ℕ := 2 ^ (N * 2 ^ (q + 2) / 2 ^ (q + 2))
/-- Effective max frequency $\nu_{q+1} = \lambda_{q+1} \mu_{q+1} = \lambda_{q+1}^{\gamma_{q+1}}$.
-/
def stageNu (q N : ℕ) : ℝ := stageLam q N * (stageMu q N : ℝ)

theorem epsParam_def (q : ℕ) : epsParam q = (2 : ℝ) ^ (-(q : ℤ)) := by rfl
theorem gammaParam_def (q : ℕ) : gammaParam q = 1 + epsParam q := by rfl
theorem stageLam_def (q N : ℕ) : stageLam q N = (2 : ℝ) ^ (N * 2 ^ (q + 2)) := by rfl
theorem stageNu_def (q N : ℕ) : stageNu q N = stageLam q N * (stageMu q N : ℝ) := by rfl

theorem epsParam_pos (q : ℕ) : 0 < epsParam q := zpow_pos zero_lt_two _
theorem epsParam_le_one (q : ℕ) : epsParam q ≤ 1 := by
  rw [epsParam_def, zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
theorem epsParam_succ (q : ℕ) : epsParam (q + 1) = epsParam q / 2 := by
  rw [epsParam_def, epsParam_def, Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ two_ne_zero,
    zpow_neg_one, div_eq_mul_inv]
theorem epsParam_succ_le_half (q : ℕ) : epsParam (q + 1) ≤ 1 / 2 := by
  rw [epsParam_succ]; linarith [epsParam_le_one q]
theorem epsParam_succ_le_quarter {q : ℕ} (hq : 1 ≤ q) : epsParam (q + 1) ≤ 1 / 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [epsParam_succ, epsParam_succ]; linarith [epsParam_le_one m]
theorem half_le_one_sub_epsParam_succ (q : ℕ) : (1 : ℝ) / 2 ≤ 1 - epsParam (q + 1) := by
  linarith [epsParam_succ_le_half q]
theorem one_sub_epsParam_succ_pos (q : ℕ) : 0 < 1 - epsParam (q + 1) := by
  linarith [half_le_one_sub_epsParam_succ q]
theorem epsParam_antitone : Antitone epsParam := fun a b hab ↦ by
  rw [epsParam_def, epsParam_def, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos zero_lt_two a) (pow_le_pow_right₀ one_le_two hab)
theorem tendsto_epsParam : Tendsto epsParam atTop (𝓝 0) := by
  rw [show epsParam = fun q : ℕ ↦ ((1 / 2 : ℝ) ^ q) from funext fun q ↦ by
    rw [epsParam_def, zpow_neg, zpow_natCast, one_div, inv_pow]]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
theorem one_lt_gammaParam (q : ℕ) : 1 < gammaParam q := by
  rw [gammaParam_def]; linarith [epsParam_pos q]
theorem gammaParam_le_two (q : ℕ) : gammaParam q ≤ 2 := by
  rw [gammaParam_def]; linarith [epsParam_le_one q]

@[simp] theorem stageMu_eq (q N : ℕ) : stageMu q N = 2 ^ (2 * N) := by
  unfold stageMu
  rw [show N * 2 ^ (q + 2) = (2 * N) * 2 ^ (q + 1) by
      rw [show q + 2 = (q + 1) + 1 by omega, pow_succ]; ring,
    Nat.mul_div_cancel _ (pow_pos (by omega) _)]
@[simp] theorem stageMuSqrt_eq (q N : ℕ) : stageMuSqrt q N = 2 ^ N := by
  unfold stageMuSqrt; rw [Nat.mul_div_cancel _ (pow_pos (by omega) _)]

theorem stageLam_pos (q N : ℕ) : 0 < stageLam q N := by rw [stageLam_def]; positivity
theorem one_le_stageLam (q N : ℕ) : 1 ≤ stageLam q N := one_le_pow₀ one_le_two
theorem two_le_stageLam (q : ℕ) {N : ℕ} (hN : 1 ≤ N) : 2 ≤ stageLam q N := by
  rw [stageLam_def]
  simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (Nat.mul_pos hN (pow_pos (by omega) (q + 2)))
theorem stageLam_is_two_pow (q N : ℕ) : ∃ m : ℕ, stageLam q N = (2 : ℝ) ^ m :=
  ⟨N * 2 ^ (q + 2), by rfl⟩
theorem one_le_stageMu (q N : ℕ) : 1 ≤ stageMu q N := by rw [stageMu_eq]; exact Nat.one_le_two_pow
theorem one_le_stageMuSqrt (q N : ℕ) : 1 ≤ stageMuSqrt q N := by
  rw [stageMuSqrt_eq]; exact Nat.one_le_two_pow
theorem stageMu_pos (q N : ℕ) : (0 : ℝ) < (stageMu q N : ℝ) := by
  exact_mod_cast (show 0 < stageMu q N by have := one_le_stageMu q N; omega)
theorem stageMuSqrt_pos (q N : ℕ) : (0 : ℝ) < (stageMuSqrt q N : ℝ) := by
  exact_mod_cast (show 0 < stageMuSqrt q N by have := one_le_stageMuSqrt q N; omega)
theorem stageNu_pos (q N : ℕ) : 0 < stageNu q N := mul_pos (stageLam_pos q N) (stageMu_pos q N)

theorem stageMu_le_stageLam (q N : ℕ) : (stageMu q N : ℝ) ≤ stageLam q N := by
  rw [stageMu_eq, stageLam_def, Nat.cast_pow, Nat.cast_ofNat]
  refine pow_le_pow_right₀ one_le_two ((Nat.mul_comm 2 N).trans_le (Nat.mul_le_mul_left N ?_))
  exact (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
theorem stageMuSqrt_sq (q N : ℕ) : (stageMuSqrt q N : ℝ) ^ 2 = (stageMu q N : ℝ) := by
  rw [stageMuSqrt_eq, stageMu_eq, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]
theorem stageMuSqrt_le_stageMu (q N : ℕ) : (stageMuSqrt q N : ℝ) ≤ (stageMu q N : ℝ) := by
  rw [stageMuSqrt_eq, stageMu_eq, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact pow_le_pow_right₀ one_le_two (by omega)
theorem two_mul_stageMuSqrt_lt_stageMu (q : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    2 * (stageMuSqrt q N : ℝ) < (stageMu q N : ℝ) := by
  rw [stageMuSqrt_eq, stageMu_eq, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ']
  exact pow_lt_pow_right₀ one_lt_two (by omega)
theorem half_stageMu_le_sub_two_stageMuSqrt (q : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (stageMu q N : ℝ) / 2 ≤ (stageMu q N : ℝ) - 2 * (stageMuSqrt q N : ℝ) := by
  have h : 4 * (stageMuSqrt q N : ℝ) ≤ (stageMu q N : ℝ) := by
    rw [stageMuSqrt_eq, stageMu_eq, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      show (4 : ℝ) * (2 : ℝ) ^ N = (2 : ℝ) ^ (N + 2) by rw [pow_add]; norm_num; ring]
    exact pow_le_pow_right₀ one_le_two (by omega)
  linarith

theorem stageLam_rpow_epsParam (q N : ℕ) :
    stageLam q N ^ epsParam (q + 1) = (stageMu q N : ℝ) := by
  rw [stageLam_def, epsParam_def, stageMu_eq, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  have hexp : ((N * 2 ^ (q + 2) : ℕ) : ℝ) * (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ)) =
      ((2 * N : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, zpow_neg,
      zpow_natCast, show q + 2 = (q + 1) + 1 by omega, pow_succ]
    field_simp [show (2 : ℝ) ^ (q + 1) ≠ 0 by positivity]
  rw [hexp, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

theorem stageLam_rpow_half_epsParam (q N : ℕ) :
    stageLam q N ^ (epsParam (q + 1) / 2) = (stageMuSqrt q N : ℝ) := by
  rw [stageLam_def, epsParam_def, stageMuSqrt_eq, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  have hexp : ((N * 2 ^ (q + 2) : ℕ) : ℝ) * ((2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ)) / 2) = (N : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast,
      show q + 2 = (q + 1) + 1 by omega, pow_succ]
    field_simp [show (2 : ℝ) ^ (q + 1) ≠ 0 by positivity]
  rw [hexp, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

theorem stageLam_rpow_gammaParam (q N : ℕ) :
    stageLam q N ^ gammaParam (q + 1) = stageNu q N := by
  rw [gammaParam_def, Real.rpow_add (stageLam_pos q N), Real.rpow_one, stageLam_rpow_epsParam,
    stageNu_def]
theorem stageLam_div_stageMu (q N : ℕ) :
    stageLam q N / (stageMu q N : ℝ) = stageLam q N ^ (1 - epsParam (q + 1)) := by
  rw [← stageLam_rpow_epsParam q N, Real.rpow_sub (stageLam_pos q N), Real.rpow_one]
theorem two_mul_nu_add_muSqrt_le_four_nu (q N : ℕ) :
    2 * (stageNu q N + (stageMuSqrt q N : ℝ)) ≤ 4 * stageNu q N := by
  have h1 : (stageMuSqrt q N : ℝ) ≤ stageNu q N := by
    rw [stageNu_def]
    exact (stageMuSqrt_le_stageMu q N).trans
      (le_mul_of_one_le_left (stageMu_pos q N).le (one_le_stageLam q N))
  linarith

theorem tendsto_stageLam (q : ℕ) : Tendsto (stageLam q) atTop atTop :=
  tendsto_atTop_mono (fun N : ℕ ↦ by
    rw [stageLam_def]
    exact (show (N : ℝ) ≤ (2 : ℝ) ^ N by exact_mod_cast Nat.lt_two_pow_self.le).trans
      (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_right N (pow_pos (by omega) _))))
    tendsto_natCast_atTop_atTop
theorem tendsto_stageMu (q : ℕ) : Tendsto (fun N ↦ (stageMu q N : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun N : ℕ ↦ by
    rw [stageMu_eq, Nat.cast_pow, Nat.cast_ofNat]
    exact (show (N : ℝ) ≤ (2 : ℝ) ^ N by exact_mod_cast Nat.lt_two_pow_self.le).trans
      (pow_le_pow_right₀ one_le_two (by omega)))
    tendsto_natCast_atTop_atTop
theorem exists_N_stageLam_gt (q : ℕ) (M : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, M < stageLam q N :=
  Filter.eventually_atTop.1 ((tendsto_stageLam q).eventually_gt_atTop M)

/-- Counterexample witnessing that `\eqref{eq:support_cond}` (L1280) fails at `q = 0` under
$\epsilon_1 = 2^{-1} = 1/2$, since $\nu_1 = \lambda_1^{3/2}$ forces
$2(\nu_1 + \mu_1^{1/2}) > 2\lambda_1^{3/2} > \lambda_1^{3/2}$ for every $\lambda_1 > 0$. -/
theorem support_cond_fails_at_q_zero (N : ℕ) :
    stageLam 0 N ^ ((3 : ℝ) / 2) < 2 * (stageNu 0 N + (stageMuSqrt 0 N : ℝ)) := by
  have hg : gammaParam 1 = (3 : ℝ) / 2 := by rw [gammaParam_def, epsParam_def]; norm_num
  rw [← stageLam_rpow_gammaParam 0 N, hg]
  linarith [Real.rpow_pos_of_pos (stageLam_pos 0 N) ((3 : ℝ) / 2), stageMuSqrt_pos 0 N]

/-- General frequency-annulus threshold for any exponent `θ > γ_{q+1}`. -/
theorem exists_N_freq_annulus_rpow (q : ℕ) (lamPrev : ℝ) {θ : ℝ} (hθ : gammaParam (q + 1) < θ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      2 ≤ N ∧ 2 * lamPrev ^ θ < (stageMu q N : ℝ) - 2 * (stageMuSqrt q N : ℝ) ∧
      2 * (stageNu q N + (stageMuSqrt q N : ℝ)) < stageLam q N ^ θ := by
  have hδ : 0 < θ - gammaParam (q + 1) := sub_pos.2 hθ
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 ((eventually_ge_atTop 2).and
    (((tendsto_stageMu q).eventually_gt_atTop (4 * lamPrev ^ θ)).and
      ((tendsto_stageLam q).eventually_gt_atTop ((4 : ℝ) ^ ((θ - gammaParam (q + 1))⁻¹)))))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rcases hN₀ N hN with ⟨hN2, hmu, hlam⟩
  refine ⟨hN2, by linarith [half_stageMu_le_sub_two_stageMuSqrt q hN2],
    (two_mul_nu_add_muSqrt_le_four_nu q N).trans_lt ?_⟩
  have h4 : (4 : ℝ) < stageLam q N ^ (θ - gammaParam (q + 1)) := by
    have hpow := Real.rpow_lt_rpow (by positivity) hlam hδ
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), inv_mul_cancel₀ hδ.ne',
      Real.rpow_one] at hpow
  rw [← stageLam_rpow_gammaParam q N]
  exact (mul_lt_mul_of_pos_right h4 (Real.rpow_pos_of_pos (stageLam_pos q N) _)).trans_eq
    (by rw [← Real.rpow_add (stageLam_pos q N), sub_add_cancel])

/-- Frequency-annulus threshold `\eqref{eq:support_cond}` (L1280) with exponent `3 / 2` for every
`q ≥ 1` (where $\epsilon_{q+1} \le 1/4 < 1/2$). -/
theorem exists_N_freq_annulus {q : ℕ} (hq : 1 ≤ q) (lamPrev : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      2 ≤ N ∧ 2 * lamPrev ^ ((3 : ℝ) / 2) < (stageMu q N : ℝ) - 2 * (stageMuSqrt q N : ℝ) ∧
      2 * (stageNu q N + (stageMuSqrt q N : ℝ)) < stageLam q N ^ ((3 : ℝ) / 2) :=
  exists_N_freq_annulus_rpow q lamPrev
    (by rw [gammaParam_def]; linarith [epsParam_succ_le_quarter hq])

/-! ### 2. Smooth Temporal Cutoff (`def:wq+1`, L1098–1106) -/

/-- Explicit smooth temporal cutoff `h(t)` equal to `1` on `[1/2 - r₁, 1/2 + r₁]` and `0` outside
`(1/2 - r₂, 1/2 + r₂)` for `r₁ < r₂`. -/
def timeCutoff (r₁ r₂ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (1 / 2 - r₂)) / (r₂ - r₁)) *
    Real.smoothTransition (((1 / 2 + r₂) - t) / (r₂ - r₁))

/-- Universal derivative bound constant for `timeCutoff`. -/
def timeCutoffDerivConst : ℝ :=
  2 * max (Real.smoothTransition.exists_forall_norm_deriv_le.choose) 1

theorem timeCutoffDerivConst_pos : 0 < timeCutoffDerivConst := by
  unfold timeCutoffDerivConst; linarith [le_max_right
    (Real.smoothTransition.exists_forall_norm_deriv_le.choose) 1]
theorem timeCutoff_smooth (r₁ r₂ : ℝ) : ContDiff ℝ ∞ (timeCutoff r₁ r₂) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
theorem timeCutoff_nonneg (r₁ r₂ t : ℝ) : 0 ≤ timeCutoff r₁ r₂ t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
theorem timeCutoff_le_one (r₁ r₂ t : ℝ) : timeCutoff r₁ r₂ t ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (mul_one 1)

theorem timeCutoff_eq_one_of_mem_Icc {r₁ r₂ t : ℝ} (hr : r₁ < r₂)
    (ht : t ∈ Set.Icc (1 / 2 - r₁) (1 / 2 + r₁)) : timeCutoff r₁ r₂ t = 1 := by
  have hpos : 0 < r₂ - r₁ := sub_pos.2 hr
  rw [timeCutoff, Real.smoothTransition.one_of_one_le ((one_le_div hpos).2 (by linarith [ht.1])),
    Real.smoothTransition.one_of_one_le ((one_le_div hpos).2 (by linarith [ht.2])), mul_one]

theorem timeCutoff_eq_zero_of_notMem_Ioo {r₁ r₂ t : ℝ} (hr : r₁ < r₂)
    (ht : t ∉ Set.Ioo (1 / 2 - r₂) (1 / 2 + r₂)) : timeCutoff r₁ r₂ t = 0 := by
  have hpos : 0 < r₂ - r₁ := sub_pos.2 hr
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht; unfold timeCutoff
  rcases ht with hle | hge
  · rw [Real.smoothTransition.zero_of_nonpos (x := (t - (1 / 2 - r₂)) / (r₂ - r₁))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := ((1 / 2 + r₂) - t) / (r₂ - r₁))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le), mul_zero]

theorem abs_deriv_timeCutoff_le {r₁ r₂ : ℝ} (hr : r₁ < r₂) (t : ℝ) :
    |deriv (timeCutoff r₁ r₂) t| ≤ timeCutoffDerivConst / (r₂ - r₁) := by
  have hpos : 0 < r₂ - r₁ := sub_pos.2 hr
  set L0 : ℝ := Real.smoothTransition.exists_forall_norm_deriv_le.choose
  have hL : ∀ τ, |deriv Real.smoothTransition τ| ≤ max L0 1 := fun τ ↦ le_trans (by
    simpa [Real.norm_eq_abs] using Real.smoothTransition.exists_forall_norm_deriv_le.choose_spec τ)
    (le_max_left _ _)
  have hu : HasDerivAt (fun s : ℝ ↦ (s - (1 / 2 - r₂)) / (r₂ - r₁)) (1 / (r₂ - r₁)) t := by
    simpa using ((hasDerivAt_id t).sub_const (1 / 2 - r₂)).div_const (r₂ - r₁)
  have hv : HasDerivAt (fun s : ℝ ↦ ((1 / 2 + r₂) - s) / (r₂ - r₁)) (-1 / (r₂ - r₁)) t := by
    simpa [neg_div] using ((hasDerivAt_const t (1 / 2 + r₂)).sub (hasDerivAt_id t)).div_const _
  have htc : HasDerivAt (timeCutoff r₁ r₂) _ t := hu.smoothTransition.fun_mul hv.smoothTransition
  rw [htc.deriv]
  have ha1 : |deriv Real.smoothTransition ((t - (1 / 2 - r₂)) / (r₂ - r₁)) * (1 / (r₂ - r₁)) *
      Real.smoothTransition (((1 / 2 + r₂) - t) / (r₂ - r₁))| ≤ max L0 1 / (r₂ - r₁) := by
    rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hpos)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (hL _) (by positivity))
      (Real.smoothTransition.abs_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ha2 : |Real.smoothTransition ((t - (1 / 2 - r₂)) / (r₂ - r₁)) *
      (deriv Real.smoothTransition (((1 / 2 + r₂) - t) / (r₂ - r₁)) * (-1 / (r₂ - r₁)))| ≤
      max L0 1 / (r₂ - r₁) := by
    rw [abs_mul, abs_mul, neg_div, abs_neg, abs_of_pos (one_div_pos.2 hpos)]
    exact (mul_le_mul (Real.smoothTransition.abs_le_one _)
      (mul_le_mul_of_nonneg_right (hL _) (by positivity)) (by positivity) zero_le_one).trans_eq
        (by ring)
  exact (abs_add_le _ _).trans
    ((add_le_add ha1 ha2).trans_eq (by unfold timeCutoffDerivConst; ring))

/-- Existence of a smooth temporal cutoff with universal derivative constant independent of
`r₁, r₂` (`\label{def:wq+1}`, L1098–1106). -/
theorem exists_timeCutoff :
    ∃ C > 0, ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ → r₂ < 1 / 2 →
      ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 ≤ h t ∧ h t ≤ 1) ∧
        (∀ t ∈ Set.Icc (1 / 2 - r₁) (1 / 2 + r₁), h t = 1) ∧
        (∀ t ∉ Set.Ioo (1 / 2 - r₂) (1 / 2 + r₂), h t = 0) ∧
        (∀ t, |deriv h t| ≤ C / (r₂ - r₁)) :=
  ⟨timeCutoffDerivConst, timeCutoffDerivConst_pos, fun _ hr _ ↦
    ⟨timeCutoff _ _, timeCutoff_smooth _ _,
      fun t ↦ ⟨timeCutoff_nonneg _ _ t, timeCutoff_le_one _ _ t⟩,
      fun _ ↦ timeCutoff_eq_one_of_mem_Icc hr, fun _ ↦ timeCutoff_eq_zero_of_notMem_Ioo hr,
      abs_deriv_timeCutoff_le hr⟩⟩

/-! ### 3. Operations on `SmoothSpacetimeFun` and Smooth Amplitude (`eq:ak`, L1095–1097) -/

private theorem continuous_st_eval (u : SmoothSpacetimeFun) (t : ℝ) : Continuous (u.eval t) := by
  rw [← u.slice_eval]; exact (u.slice t).continuous_eval
private theorem integrable_st_eval (u : SmoothSpacetimeFun) (t : ℝ) :
    Integrable (u.eval t) circleMeasure :=
  (continuous_st_eval u t).integrable_of_hasCompactSupport (.of_compactSpace _)
private theorem diffAt_liftFun_t (u : SmoothSpacetimeFun) (t x : ℝ) :
    DifferentiableAt ℝ (fun s ↦ u.liftFun s x) t :=
  ((u.smooth.comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable
    (by simp)).differentiableAt
private theorem dt_liftFun_eq_fderiv (u : SmoothSpacetimeFun) (t x : ℝ) :
    deriv (fun s ↦ u.liftFun s x) t = fderiv ℝ (Function.uncurry u.liftFun) (t, x) (1, 0) := by
  have hd := (u.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp t
    ((hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t x).hasFDerivAt)
  simpa [Function.comp_def] using hd.hasDerivAt.deriv
private theorem dx_liftFun_eq_fderiv (u : SmoothSpacetimeFun) (t x : ℝ) :
    deriv (u.liftFun t) x = fderiv ℝ (Function.uncurry u.liftFun) (t, x) (0, 1) := by
  have hd := (u.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
    ((hasDerivAt_const x t).hasFDerivAt.prodMk (hasDerivAt_id x).hasFDerivAt)
  simpa [Function.comp_def] using hd.hasDerivAt.deriv

namespace SmoothSpacetimeFun

/-- Zero smooth spacetime function. -/
def zero : SmoothSpacetimeFun where
  liftFun _ _ := 0; smooth := contDiff_const; periodic_x _ _ := rfl
@[simp] theorem zero_liftFun (t x : ℝ) : zero.liftFun t x = 0 := by rfl
@[simp] theorem zero_eval (t : ℝ) (x : UnitCircle) : zero.eval t x = 0 := by
  induction x using QuotientAddGroup.induction_on with | H r => simp [eval_coe]

/-- Sum of two smooth spacetime functions. -/
def add (u v : SmoothSpacetimeFun) : SmoothSpacetimeFun where
  liftFun t x := u.liftFun t x + v.liftFun t x
  smooth := u.smooth.add v.smooth
  periodic_x t x := by simp [u.periodic_x t x, v.periodic_x t x]
@[simp] theorem add_liftFun (u v : SmoothSpacetimeFun) (t x : ℝ) :
    (u.add v).liftFun t x = u.liftFun t x + v.liftFun t x := by rfl
@[simp] theorem add_eval (u v : SmoothSpacetimeFun) (t : ℝ) (x : UnitCircle) :
    (u.add v).eval t x = u.eval t x + v.eval t x := by
  induction x using QuotientAddGroup.induction_on with | H r => simp [eval_coe]

/-- Real scalar multiple of a smooth spacetime function. -/
def smul (c : ℝ) (u : SmoothSpacetimeFun) : SmoothSpacetimeFun where
  liftFun t x := c * u.liftFun t x
  smooth := contDiff_const.mul u.smooth
  periodic_x t x := by simp [u.periodic_x t x]
@[simp] theorem smul_liftFun (c : ℝ) (u : SmoothSpacetimeFun) (t x : ℝ) :
    (u.smul c).liftFun t x = c * u.liftFun t x := by rfl
@[simp] theorem smul_eval (c : ℝ) (u : SmoothSpacetimeFun) (t : ℝ) (x : UnitCircle) :
    (u.smul c).eval t x = c * u.eval t x := by
  induction x using QuotientAddGroup.induction_on with | H r => simp [eval_coe]

/-- Finite sum of smooth spacetime functions. -/
def finsetSum {ι : Type*} (I : Finset ι) (f : ι → SmoothSpacetimeFun) : SmoothSpacetimeFun where
  liftFun t x := ∑ i ∈ I, (f i).liftFun t x
  smooth := ContDiff.sum fun i _ ↦ (f i).smooth
  periodic_x t x := Finset.sum_congr rfl fun i _ ↦ (f i).periodic_x t x
@[simp] theorem finsetSum_liftFun {ι : Type*} (I : Finset ι) (f : ι → SmoothSpacetimeFun)
    (t x : ℝ) : (finsetSum I f).liftFun t x = ∑ i ∈ I, (f i).liftFun t x := by rfl
@[simp] theorem finsetSum_eval {ι : Type*} (I : Finset ι) (f : ι → SmoothSpacetimeFun)
    (t : ℝ) (x : UnitCircle) : (finsetSum I f).eval t x = ∑ i ∈ I, (f i).eval t x := by
  induction x using QuotientAddGroup.induction_on with | H r => simp [eval_coe]

/-- Time derivative `∂_t u` bundled as a `SmoothSpacetimeFun`. -/
def dtFun (u : SmoothSpacetimeFun) : SmoothSpacetimeFun where
  liftFun t x := deriv (fun s ↦ u.liftFun s x) t
  smooth := by
    rw [show Function.uncurry (fun t x ↦ deriv (fun s ↦ u.liftFun s x) t) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u.liftFun) p (1, 0) from
      funext fun ⟨t, x⟩ ↦ dt_liftFun_eq_fderiv u t x]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (u.smooth.fderiv_right (by simp))
  periodic_x t x := by rw [show (fun s ↦ u.liftFun s (x + 1)) = (fun s ↦ u.liftFun s x) from
    funext fun s ↦ u.periodic_x s x]
@[simp] theorem dtFun_liftFun (u : SmoothSpacetimeFun) (t x : ℝ) :
    u.dtFun.liftFun t x = deriv (fun s ↦ u.liftFun s x) t := by rfl
@[simp] theorem dtFun_eval (u : SmoothSpacetimeFun) (t : ℝ) : u.dtFun.eval t = u.dt t := by
  ext x; induction x using QuotientAddGroup.induction_on with
  | H r => rw [eval_coe, dtFun_liftFun, dt_coe]

private def dxOne (u : SmoothSpacetimeFun) : SmoothSpacetimeFun where
  liftFun t x := deriv (u.liftFun t) x
  smooth := by
    rw [show Function.uncurry (fun t x ↦ deriv (u.liftFun t) x) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u.liftFun) p (0, 1) from
      funext fun ⟨t, x⟩ ↦ dx_liftFun_eq_fderiv u t x]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (u.smooth.fderiv_right (by simp))
  periodic_x t x := Function.Periodic.deriv (u.periodic_x t) x

/-- `n`-th spatial derivative `∂_x^n u` bundled as a `SmoothSpacetimeFun`. -/
def dxFun (u : SmoothSpacetimeFun) : ℕ → SmoothSpacetimeFun
  | 0 => u
  | n + 1 => dxOne (u.dxFun n)
theorem dxFun_liftFun (u : SmoothSpacetimeFun) (n : ℕ) (t x : ℝ) :
    (u.dxFun n).liftFun t x = iteratedDeriv n (u.liftFun t) x := by
  induction n generalizing x with
  | zero => simp [dxFun]
  | succ k ih => rw [iteratedDeriv_succ]; exact congrArg (deriv · x) (funext ih)
@[simp] theorem dxFun_eval (u : SmoothSpacetimeFun) (n : ℕ) (t : ℝ) :
    (u.dxFun n).eval t = u.dx n t := by
  ext x; induction x using QuotientAddGroup.induction_on with
  | H r => rw [eval_coe, dxFun_liftFun, dx_coe]

/-- Symmetry of mixed partial derivatives $\partial_x \partial_t u = \partial_t \partial_x u$. -/
theorem dtFun_dx_one (u : SmoothSpacetimeFun) (t : ℝ) : u.dtFun.dx 1 t = (u.dxFun 1).dt t := by
  ext x; induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [dx_coe, iteratedDeriv_one, dt_coe]
    have hfd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u.liftFun)) (t, r) :=
      ((u.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
    have hA : HasDerivAt (fun y : ℝ ↦ u.dtFun.liftFun t y)
        (fderiv ℝ (fderiv ℝ (Function.uncurry u.liftFun)) (t, r) (0, 1) (1, 0)) r := by
      rw [show (fun y : ℝ ↦ u.dtFun.liftFun t y) = fun y : ℝ ↦
          ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
            (fderiv ℝ (Function.uncurry u.liftFun) (t, y)) from
        funext fun y ↦ dt_liftFun_eq_fderiv u t y]
      simpa [Function.comp_def] using
        (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (t, r)
          hfd.hasFDerivAt).comp r
          ((hasDerivAt_const r t).hasFDerivAt.prodMk (hasDerivAt_id r).hasFDerivAt)).hasDerivAt
    have hB : HasDerivAt (fun s : ℝ ↦ (u.dxFun 1).liftFun s r)
        (fderiv ℝ (fderiv ℝ (Function.uncurry u.liftFun)) (t, r) (1, 0) (0, 1)) t := by
      rw [show (fun s : ℝ ↦ (u.dxFun 1).liftFun s r) = fun s : ℝ ↦
          ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
            (fderiv ℝ (Function.uncurry u.liftFun) (s, r)) from funext fun s ↦ by
        rw [dxFun_liftFun, iteratedDeriv_one]; exact dx_liftFun_eq_fderiv u s r]
      simpa [Function.comp_def] using
        (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (t, r)
          hfd.hasFDerivAt).comp t
          ((hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t r).hasFDerivAt)).hasDerivAt
    rw [hA.deriv, hB.deriv]
    exact (u.smooth.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

/-- Uniform $C^0([0, 1] \times \mathbb{T})$ supremum bound on any `SmoothSpacetimeFun`. -/
theorem exists_sup_bound (u : SmoothSpacetimeFun) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : UnitCircle, |u.eval t x| ≤ M := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image
    u.continuous_eval_uncurry.abs.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun t ht x ↦
    (hB ⟨(t, x), ⟨ht, Set.mem_univ x⟩, rfl⟩).trans (le_max_left _ _)⟩

/-- If `u.eval t = 0` outside `(a, b)`, then `u.dt t = 0` outside `(a, b)` as well. -/
theorem dt_eq_zero_of_eval_eq_zero_outside_Ioo (u : SmoothSpacetimeFun) {a b : ℝ}
    (hu : ∀ t ∉ Set.Ioo a b, u.eval t = 0) {t : ℝ} (ht : t ∉ Set.Ioo a b) : u.dt t = 0 := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
  ext x; induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [dt_coe, Pi.zero_apply]
    have hdiff := (diffAt_liftFun_t u t r).hasDerivAt
    have hval0 : ∀ s, s ∉ Set.Ioo a b → u.liftFun s r = 0 := fun s hs ↦ by
      have h0 := congrFun (hu s hs) (r : UnitCircle); rwa [eval_coe, Pi.zero_apply] at h0
    rcases ht with hle | hge
    · have hdw : HasDerivWithinAt (fun s ↦ u.liftFun s r) 0 (Set.Iio t) t :=
        (hasDerivWithinAt_const t (Set.Iio t) (0 : ℝ)).congr
          (fun s hs ↦ hval0 s fun h ↦ not_lt.2 (lt_of_lt_of_le hs hle).le h.1)
          (hval0 t fun h ↦ not_lt.2 hle h.1)
      simpa using ContinuousLinearMap.ext_iff.1 ((uniqueDiffWithinAt_Iio t).eq
        hdiff.hasDerivWithinAt hdw) 1
    · have hdw : HasDerivWithinAt (fun s ↦ u.liftFun s r) 0 (Set.Ioi t) t :=
        (hasDerivWithinAt_const t (Set.Ioi t) (0 : ℝ)).congr
          (fun s hs ↦ hval0 s fun h ↦ not_lt.2 (le_trans hge (le_of_lt hs)) h.2)
          (hval0 t fun h ↦ not_lt.2 hge h.2)
      simpa using ContinuousLinearMap.ext_iff.1 ((uniqueDiffWithinAt_Ioi t).eq
        hdiff.hasDerivWithinAt hdw) 1

end SmoothSpacetimeFun

/-- Smooth amplitude $a_q(t, x) = (A - \sigma E(t, x))^{1/k}$ (`\label{eq:ak}`, L1095–1097). -/
def amplitudeFun (k : ℕ) (σ A : ℝ) (E : SmoothSpacetimeFun)
    (hA : ∀ t x, 0 < A - σ * E.liftFun t x) : SmoothSpacetimeFun where
  liftFun t x := (A - σ * E.liftFun t x) ^ ((1 : ℝ) / (k : ℝ))
  smooth := (contDiff_const.sub (contDiff_const.mul E.smooth)).rpow_const_of_ne
    fun p ↦ (hA p.1 p.2).ne'
  periodic_x t x := by simp [E.periodic_x t x]

@[simp] theorem amplitudeFun_liftFun (k : ℕ) (σ A : ℝ) (E : SmoothSpacetimeFun)
    (hA : ∀ t x, 0 < A - σ * E.liftFun t x) (t x : ℝ) :
    (amplitudeFun k σ A E hA).liftFun t x = (A - σ * E.liftFun t x) ^ ((1 : ℝ) / (k : ℝ)) := by rfl

theorem amplitudeFun_eval_pos (k : ℕ) (σ A : ℝ) (E : SmoothSpacetimeFun)
    (hA : ∀ t x, 0 < A - σ * E.liftFun t x) (t : ℝ) (x : UnitCircle) :
    0 < (amplitudeFun k σ A E hA).eval t x := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [SmoothSpacetimeFun.eval_coe, amplitudeFun_liftFun]
    exact Real.rpow_pos_of_pos (hA t r) _

theorem amplitudeFun_pow_k {k : ℕ} (hk : 1 ≤ k) (σ A : ℝ) (E : SmoothSpacetimeFun)
    (hA : ∀ t x, 0 < A - σ * E.liftFun t x) (t x : ℝ) :
    ((amplitudeFun k σ A E hA).liftFun t x) ^ k = A - σ * E.liftFun t x := by
  rw [amplitudeFun_liftFun, ← Real.rpow_natCast, ← Real.rpow_mul (hA t x).le,
    one_div_mul_cancel (Nat.cast_ne_zero.2 (by omega)), Real.rpow_one]

theorem amplitudeFun_eval_pow_k {k : ℕ} (hk : 1 ≤ k) (σ A : ℝ) (E : SmoothSpacetimeFun)
    (hA : ∀ t x, 0 < A - σ * E.liftFun t x) (t : ℝ) (x : UnitCircle) :
    ((amplitudeFun k σ A E hA).eval t x) ^ k = A - σ * E.eval t x := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [SmoothSpacetimeFun.eval_coe, SmoothSpacetimeFun.eval_coe]
    exact amplitudeFun_pow_k hk σ A E hA t r

/-- Uniform supremum bounds on `amplitudeFun` and its time derivative on `[0, 1] × 𝕋`. -/
theorem exists_amplitudeFun_sup_bounds (k : ℕ) (σ A : ℝ) (E : SmoothSpacetimeFun)
    (hA : ∀ t x, 0 < A - σ * E.liftFun t x) :
    ∃ Ma ≥ 0, ∃ Mdt ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : UnitCircle,
      |(amplitudeFun k σ A E hA).eval t x| ≤ Ma ∧
      |(amplitudeFun k σ A E hA).dt t x| ≤ Mdt := by
  obtain ⟨Ma, hMa, hbound⟩ := (amplitudeFun k σ A E hA).exists_sup_bound
  obtain ⟨Mdt, hMdt, hdtbound⟩ := (amplitudeFun k σ A E hA).dtFun.exists_sup_bound
  exact ⟨Ma, hMa, Mdt, hMdt, fun t ht x ↦
    ⟨hbound t ht x, by simpa [SmoothSpacetimeFun.dtFun_eval] using hdtbound t ht x⟩⟩

/-! ### 4. Increment Construction, Mean-Free Antiderivative, and Relaxed Equation (Item 2) -/

/-- General frequency-localized convex-integration increment
$w(t, x) = \mathbb{P}_{\le \Lambda_1}(a)(t, x)\, \mathbb{P}_{\le \Lambda_2}(\rho)(x)\, h(t)$
(`\label{def:wq+1}`, L1089–1107). -/
def buildIncrement (a : SmoothSpacetimeFun) (ρ : SmoothPeriodicFun) (Λ₁ Λ₂ : ℝ)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) : SmoothSpacetimeFun where
  liftFun t x := (lpProjSpacetime Λ₁ a).liftFun t x * lpProj Λ₂ ρ.eval (x : UnitCircle) * h t
  smooth := by
    rw [show Function.uncurry (fun t x : ℝ ↦
        (lpProjSpacetime Λ₁ a).liftFun t x * lpProj Λ₂ ρ.eval (x : UnitCircle) * h t) =
      fun p : ℝ × ℝ ↦ (lpProjSpacetime Λ₁ a).liftFun p.1 p.2 *
        (lpProjSmooth Λ₂ ρ.eval).liftFun p.2 * h p.1 from funext fun ⟨t, x⟩ ↦ by
      simp only [Function.uncurry, ← (lpProjSmooth Λ₂ ρ.eval).eval_coe, lpProjSmooth_eval]]
    exact ((lpProjSpacetime Λ₁ a).smooth.mul
      ((lpProjSmooth Λ₂ ρ.eval).smooth.comp contDiff_snd)).mul (hh.comp contDiff_fst)
  periodic_x t x := by rw [(lpProjSpacetime Λ₁ a).periodic_x t x, AddCircle.coe_add_period]

@[simp] theorem buildIncrement_liftFun (a : SmoothSpacetimeFun) (ρ : SmoothPeriodicFun)
    (Λ₁ Λ₂ : ℝ) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (t x : ℝ) :
    (buildIncrement a ρ Λ₁ Λ₂ h hh).liftFun t x =
      (lpProjSpacetime Λ₁ a).liftFun t x * lpProj Λ₂ ρ.eval (x : UnitCircle) * h t := by rfl

@[simp] theorem buildIncrement_eval (a : SmoothSpacetimeFun) (ρ : SmoothPeriodicFun)
    (Λ₁ Λ₂ : ℝ) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (t : ℝ) (x : UnitCircle) :
    (buildIncrement a ρ Λ₁ Λ₂ h hh).eval t x =
      (lpProjSpacetime Λ₁ a).eval t x * lpProj Λ₂ ρ.eval x * h t := by
  induction x using QuotientAddGroup.induction_on with
  | H r => rw [SmoothSpacetimeFun.eval_coe, SmoothSpacetimeFun.eval_coe, buildIncrement_liftFun]

theorem buildIncrement_support_t (a : SmoothSpacetimeFun) (ρ : SmoothPeriodicFun) (Λ₁ Λ₂ : ℝ)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) {t : ℝ} (ht : h t = 0) :
    (buildIncrement a ρ Λ₁ Λ₂ h hh).eval t = 0 := by ext x; simp [buildIncrement_eval, ht]

/-- Product rule for the time derivative of `buildIncrement`. -/
theorem buildIncrement_dt (a : SmoothSpacetimeFun) (ρ : SmoothPeriodicFun) (Λ₁ Λ₂ : ℝ)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (t : ℝ) (x : UnitCircle) :
    (buildIncrement a ρ Λ₁ Λ₂ h hh).dt t x =
      (lpProjSpacetime Λ₁ a.dtFun).eval t x * lpProj Λ₂ ρ.eval x * h t +
      (lpProjSpacetime Λ₁ a).eval t x * lpProj Λ₂ ρ.eval x * deriv h t := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [SmoothSpacetimeFun.dt_coe]
    have hda : HasDerivAt (fun s : ℝ ↦ (lpProjSpacetime Λ₁ a).liftFun s r)
        ((lpProjSpacetime Λ₁ a).dt t (r : UnitCircle)) t := by
      rw [SmoothSpacetimeFun.dt_coe]; exact (diffAt_liftFun_t (lpProjSpacetime Λ₁ a) t r).hasDerivAt
    have hprod := (hda.mul_const (lpProj Λ₂ ρ.eval (r : UnitCircle))).fun_mul
      ((hh.differentiable (by simp)).differentiableAt.hasDerivAt)
    rw [show (fun s : ℝ ↦ (buildIncrement a ρ Λ₁ Λ₂ h hh).liftFun s r) =
        fun s ↦ (lpProjSpacetime Λ₁ a).liftFun s r * lpProj Λ₂ ρ.eval (r : UnitCircle) * h s from
      funext fun s ↦ buildIncrement_liftFun a ρ Λ₁ Λ₂ h hh s r,
      hprod.deriv, lpProjSpacetime_dt, lpProjSpacetime_eval, SmoothSpacetimeFun.dtFun_eval,
      SmoothSpacetimeFun.eval_coe]

/-- Exact finite Fourier convolution formula for `buildIncrement`. -/
theorem realFourierCoeff_buildIncrement (a : SmoothSpacetimeFun) (ρ : SmoothPeriodicFun)
    (Λ₁ Λ₂ : ℝ) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (t : ℝ) (ξ : ℤ) :
    realFourierCoeff ((buildIncrement a ρ Λ₁ Λ₂ h hh).eval t) ξ =
      (h t : ℂ) * ∑ η ∈ lpCutoffSupport Λ₁,
        (lpCutoffMult Λ₁ η : ℂ) * realFourierCoeff (a.eval t) η *
          ((lpCutoffMult Λ₂ (ξ - η) : ℂ) * realFourierCoeff ρ.eval (ξ - η)) := by
  have heq : (buildIncrement a ρ Λ₁ Λ₂ h hh).eval t =
      fun x ↦ h t * (((lpProjSpacetime Λ₁ a).slice t).eval x *
        (lpProjSmooth Λ₂ ρ.eval).eval x) := funext fun x ↦ by
    rw [buildIncrement_eval, SmoothSpacetimeFun.slice_eval, lpProjSmooth_eval]; ring
  rw [heq, realFourierCoeff_smul, realFourierCoeff_mul, fourierConv_def]
  congr 1; rw [← (Equiv.subLeft ξ).tsum_eq]
  simp_rw [Equiv.subLeft_apply, sub_sub_cancel, SmoothSpacetimeFun.slice_eval,
    lpProjSpacetime_eval, lpProjSmooth_eval, realFourierCoeff_lpProj]
  exact tsum_eq_sum fun η hη ↦ by simp [lpCutoffMult_eq_zero_of_notMem_support hη]

/-- Stage increment $w_{q+1}$ for the intermittent slab $\rho_{k,\lambda_{q+1},\mu_{q+1}}$
and frequency cutoffs $\mu_{q+1}^{1/2}$, $\nu_{q+1}$. -/
def stageIncrement (k q N : ℕ) (a : SmoothSpacetimeFun) (h : ℝ → ℝ)
    (hh : ContDiff ℝ ∞ h) : SmoothSpacetimeFun :=
  buildIncrement a
    (intermittentSlab k (stageLam q N) (stageMu q N)
      (stageMu_le_stageLam q N) (one_le_stageMu q N))
    (stageMuSqrt q N : ℝ) (stageNu q N) h hh

theorem stageIncrement_def (k q N : ℕ) (a : SmoothSpacetimeFun) (h : ℝ → ℝ)
    (hh : ContDiff ℝ ∞ h) :
    stageIncrement k q N a h hh =
      buildIncrement a
        (intermittentSlab k (stageLam q N) (stageMu q N)
          (stageMu_le_stageLam q N) (one_le_stageMu q N))
        (stageMuSqrt q N : ℝ) (stageNu q N) h hh := by rfl

theorem stageIncrement_support_t (k q N : ℕ) (a : SmoothSpacetimeFun) (h : ℝ → ℝ)
    (hh : ContDiff ℝ ∞ h) {t : ℝ} (ht : h t = 0) :
    (stageIncrement k q N a h hh).eval t = 0 := buildIncrement_support_t _ _ _ _ h hh ht

/-- Frequency support annulus of `stageIncrement` (Item 3, L1274–1277): every active frequency
satisfies $\mu_{q+1} - 2\mu_{q+1}^{1/2} \le |\xi| \le 2(\nu_{q+1} + \mu_{q+1}^{1/2})$. -/
theorem stageIncrement_freq_support (k q : ℕ) {N : ℕ} (a : SmoothSpacetimeFun)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (t : ℝ) {ξ : ℤ}
    (hξ : realFourierCoeff ((stageIncrement k q N a h hh).eval t) ξ ≠ 0) :
    (stageMu q N : ℝ) - 2 * (stageMuSqrt q N : ℝ) ≤ |(ξ : ℝ)| ∧
      |(ξ : ℝ)| ≤ 2 * (stageNu q N + (stageMuSqrt q N : ℝ)) := by
  rw [stageIncrement_def, realFourierCoeff_buildIncrement] at hξ
  obtain ⟨η, _, hη⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hξ)
  have hm1 : lpCutoffMult (stageMuSqrt q N : ℝ) η ≠ 0 := fun h0 ↦ hη (by rw [h0]; simp)
  have hm2 : lpCutoffMult (stageNu q N) (ξ - η) ≠ 0 := fun h0 ↦ hη (by rw [h0]; simp)
  have hρ : realFourierCoeff (intermittentSlab k (stageLam q N) (stageMu q N)
      (stageMu_le_stageLam q N) (one_le_stageMu q N)).eval (ξ - η) ≠ 0 :=
    fun h0 ↦ hη (by rw [h0]; simp)
  have hη_le : |(η : ℝ)| ≤ 2 * (stageMuSqrt q N : ℝ) := by
    by_contra hlt; exact hm1 (lpCutoffMult_eq_zero (stageMuSqrt_pos q N) (not_le.1 hlt).le)
  have hdiff_le : |((ξ - η : ℤ) : ℝ)| ≤ 2 * stageNu q N := by
    by_contra hlt; exact hm2 (lpCutoffMult_eq_zero (stageNu_pos q N) (not_le.1 hlt).le)
  have hdiff_ne : ξ - η ≠ 0 := fun h0 ↦ by
    rw [h0, realFourierCoeff_zero_freq, intermittentSlab_integral_zero] at hρ; exact hρ (by simp)
  have hdvd : ((stageMu q N : ℕ) : ℤ) ∣ (ξ - η) := by
    by_contra hndvd
    exact hρ (realFourierCoeff_intermittentSlab_eq_zero_of_not_dvd k
      (stageMu_le_stageLam q N) (one_le_stageMu q N) hndvd)
  have hdiff_ge : (stageMu q N : ℝ) ≤ |((ξ - η : ℤ) : ℝ)| := by
    rcases hdvd with ⟨m, hm⟩
    have hm_ne : m ≠ 0 := fun h0 ↦ hdiff_ne (by rw [hm, h0, mul_zero])
    rw [hm, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos (stageMu_pos q N)]
    exact le_mul_of_one_le_right (stageMu_pos q N).le (by exact_mod_cast Int.one_le_abs hm_ne)
  have hcast : ((ξ - η : ℤ) : ℝ) = (ξ : ℝ) - (η : ℝ) := by push_cast; rfl
  constructor
  · have htri := abs_add_le (ξ : ℝ) (-(η : ℝ))
    rw [← sub_eq_add_neg, abs_neg, ← hcast] at htri; linarith
  · have htri := abs_add_le ((ξ - η : ℤ) : ℝ) (η : ℝ)
    rw [show ((ξ - η : ℤ) : ℝ) + (η : ℝ) = (ξ : ℝ) by rw [hcast]; ring] at htri; linarith

/-- Zero spatial mean of `stageIncrement` for every `N ≥ 2` (Item 2, L1160–1175). -/
theorem stageIncrement_coeff_zero (k q : ℕ) {N : ℕ} (hN : 2 ≤ N) (a : SmoothSpacetimeFun)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (t : ℝ) :
    realFourierCoeff ((stageIncrement k q N a h hh).eval t) 0 = 0 := by
  by_contra hne
  have hlow := (stageIncrement_freq_support k q a h hh t hne).1
  simp only [Int.cast_zero, abs_zero] at hlow; linarith [two_mul_stageMuSqrt_lt_stageMu q hN]

theorem stageIncrement_coeff_eq_zero_of_gt (k q N : ℕ) (a : SmoothSpacetimeFun)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (t : ℝ) {ξ : ℤ}
    (hξ : 2 * (stageNu q N + (stageMuSqrt q N : ℝ)) < |(ξ : ℝ)|) :
    realFourierCoeff ((stageIncrement k q N a h hh).eval t) ξ = 0 := by
  by_contra hne; linarith [(stageIncrement_freq_support k q a h hh t hne).2]

/-- Explicit finite frequency box containing the spatial Fourier support of `stageIncrement`. -/
def stageIncrementFreqBox (q N : ℕ) : Finset ℤ :=
  Finset.Icc (-⌈2 * (stageNu q N + (stageMuSqrt q N : ℝ))⌉)
    ⌈2 * (stageNu q N + (stageMuSqrt q N : ℝ))⌉

theorem stageIncrement_coeff_eq_zero_of_notMem_freqBox (k q N : ℕ) (a : SmoothSpacetimeFun)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (t : ℝ) {ξ : ℤ} (hξ : ξ ∉ stageIncrementFreqBox q N) :
    realFourierCoeff ((stageIncrement k q N a h hh).eval t) ξ = 0 := by
  apply stageIncrement_coeff_eq_zero_of_gt
  simp only [stageIncrementFreqBox, Finset.mem_Icc, not_and_or, not_le] at hξ
  have hint : (⌈2 * (stageNu q N + (stageMuSqrt q N : ℝ))⌉ : ℤ) < |ξ| := by
    rcases hξ with hlt | hgt
    · exact lt_of_lt_of_le (by omega) (neg_le_abs ξ)
    · exact lt_of_lt_of_le hgt (le_abs_self ξ)
  exact lt_of_le_of_lt (Int.le_ceil _) (by rw [← Int.cast_abs]; exact_mod_cast hint)

/-! ### 4b. Mean-Free Antiderivative and Relaxed Equation Step -/

private theorem volume_Ioc_ne_top' : (volume : Measure ℝ) (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
  rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top

private def stCoeffIntegrand (u : SmoothSpacetimeFun) (ξ : ℤ) (t x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * I * ((-ξ : ℤ) : ℂ) * (x : ℂ)) * (u.liftFun t x : ℂ)

private theorem contDiff_stCoeffIntegrand (u : SmoothSpacetimeFun) (ξ : ℤ) :
    ContDiff ℝ ∞ (Function.uncurry (stCoeffIntegrand u ξ)) :=
  ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp).mul
    (Complex.ofRealCLM.contDiff.comp u.smooth)

private theorem realFourierCoeff_st_integral (u : SmoothSpacetimeFun) (ξ : ℤ) (t : ℝ) :
    realFourierCoeff (u.eval t) ξ = ∫ x in Set.Ioc (0 : ℝ) 1, stCoeffIntegrand u ξ t x := by
  rw [realFourierCoeff_apply, fourierCoeff_eq_intervalIntegral _ ξ 0, div_one, one_smul, zero_add,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one, u.eval_coe]; rfl

private theorem contDiff_realFourierCoeff_st (u : SmoothSpacetimeFun) (ξ : ℤ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ realFourierCoeff (u.eval t) ξ) := by
  rw [funext (realFourierCoeff_st_integral u ξ)]
  exact ContDiff.parametric_integral (k := Set.Icc (0 : ℝ) 1) isCompact_Icc
    Set.Ioc_subset_Icc_self volume_Ioc_ne_top' (contDiff_stCoeffIntegrand u ξ)

private theorem hasDerivAt_realFourierCoeff_st' (u : SmoothSpacetimeFun) (ξ : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ realFourierCoeff (u.eval s) ξ) (realFourierCoeff (u.dt t) ξ) t := by
  have hF := contDiff_stCoeffIntegrand u ξ
  have hderiv := (hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := stCoeffIntegrand u ξ)
    (x₀ := t) (u := Set.univ) Filter.univ_mem isCompact_Icc volume_Ioc_ne_top'
    Set.Ioc_subset_Icc_self ((hF.of_le (by simp)).contDiffOn)).hasDerivAt
  rw [funext (realFourierCoeff_st_integral u ξ)]; convert hderiv using 1
  rw [ContinuousLinearMap.integral_apply]
  · rw [realFourierCoeff_apply, fourierCoeff_eq_intervalIntegral _ ξ 0, div_one, one_smul,
      zero_add, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one, u.dt_coe]
    have hFc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (diffAt_liftFun_t u t x).hasDerivAt).const_mul
        (Complex.exp (2 * Real.pi * I * ((-ξ : ℤ) : ℂ) * (x : ℂ)))
    rw [show (fun s ↦ stCoeffIntegrand u ξ s x) = fun s ↦
      Complex.exp (2 * Real.pi * I * ((-ξ : ℤ) : ℂ) * (x : ℂ)) *
        (Complex.ofRealCLM ∘ fun y ↦ u.liftFun y x) s from rfl, hFc.hasFDerivAt.fderiv]; simp
  · have h2 := (((hF.of_le (by simp)).contDiffOn
      (s := Set.univ ×ˢ Set.Icc (0 : ℝ) 1)).fderiv_left isOpen_univ (n := 0)).continuousOn
    exact ((h2.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦
      ⟨trivial, hx⟩).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

private def symmFinset (S : Finset ℤ) : Finset ℤ := S ∪ S.image Neg.neg
private theorem mem_symmFinset_neg (S : Finset ℤ) (ξ : ℤ) :
    -ξ ∈ symmFinset S ↔ ξ ∈ symmFinset S := by
  simp only [symmFinset, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨η, hη, heq⟩)
    · exact Or.inr ⟨-ξ, h, neg_neg ξ⟩
    · exact Or.inl (by rwa [← neg_inj.mp heq])
  · rintro (h | ⟨η, hη, heq⟩)
    · exact Or.inr ⟨ξ, h, rfl⟩
    · exact Or.inl (by rw [← heq, neg_neg]; exact hη)

private theorem ofReal_re_symm_sum {S : Finset ℤ} (hS : ∀ ξ, -ξ ∈ S ↔ ξ ∈ S)
    {a : ℤ → ℂ} (ha : ∀ ξ, starRingEnd ℂ (a ξ) = a (-ξ)) :
    (((∑ ξ ∈ S, a ξ).re : ℝ) : ℂ) = ∑ ξ ∈ S, a ξ := by
  rw [← Complex.conj_eq_iff_re, map_sum]
  exact Finset.sum_equiv (Equiv.neg ℤ) (fun ξ ↦ by simp [hS]) (fun ξ _ ↦ ha ξ)

private theorem antideriv_term_conj (f : UnitCircle → ℝ) (x : UnitCircle) (ξ : ℤ) :
    starRingEnd ℂ (if ξ = 0 then (0 : ℂ) else
        (realFourierCoeff f ξ / (2 * Real.pi * I * (ξ : ℂ))) * fourier ξ x) =
      if -ξ = 0 then (0 : ℂ) else
        (realFourierCoeff f (-ξ) / (2 * Real.pi * I * ((-ξ : ℤ) : ℂ))) * fourier (-ξ) x := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · simp only [hξ, neg_ne_zero.2 hξ, ↓reduceIte, map_mul, map_div₀, ← realFourierCoeff_neg,
      ← fourier_neg]
    congr 2; simp only [map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast, Int.cast_neg]
    ring

private theorem realFourierCoeff_antideriv_sum (S : Finset ℤ) (f g : UnitCircle → ℝ)
    (hg : ∀ x : UnitCircle, (g x : ℂ) = ∑ η ∈ symmFinset S,
      (if η = 0 then (0 : ℂ) else realFourierCoeff f η / (2 * Real.pi * I * (η : ℂ))) *
        fourier η x) (ξ : ℤ) :
    realFourierCoeff g ξ =
      if ξ ∈ symmFinset S then
        if ξ = 0 then 0 else realFourierCoeff f ξ / (2 * Real.pi * I * (ξ : ℂ))
      else 0 := by
  rw [realFourierCoeff_apply, show (fun x : UnitCircle ↦ (g x : ℂ)) =
      ∑ η ∈ symmFinset S, fun x ↦ (if η = 0 then (0 : ℂ) else
        realFourierCoeff f η / (2 * Real.pi * I * (η : ℂ))) * fourier η x from
      funext fun x ↦ by rw [hg x, Finset.sum_apply], fourierCoeff.sum]
  · simp only [Finset.sum_apply, fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  · exact fun η _ ↦ (continuous_const.mul (fourier η).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)

/-- Mean-free spatial antiderivative $\omega$ of a finitely-Fourier-supported `SmoothSpacetimeFun`
`w` with Fourier support contained in `S` (L894–897, L1177). -/
def meanFreeAntideriv (w : SmoothSpacetimeFun) (S : Finset ℤ) : SmoothSpacetimeFun where
  liftFun t x :=
    (∑ ξ ∈ symmFinset S, (if ξ = 0 then (0 : ℂ) else
      (realFourierCoeff (w.eval t) ξ / (2 * Real.pi * I * (ξ : ℂ))) *
        fourier ξ (x : UnitCircle) : ℂ)).re
  smooth := by
    rw [show Function.uncurry (fun t x : ℝ ↦ (∑ ξ ∈ symmFinset S, (if ξ = 0 then (0 : ℂ) else
        (realFourierCoeff (w.eval t) ξ / (2 * Real.pi * I * (ξ : ℂ))) *
          fourier ξ (x : UnitCircle) : ℂ)).re) =
      fun p : ℝ × ℝ ↦ Complex.reCLM (∑ ξ ∈ symmFinset S, (if ξ = 0 then (0 : ℂ) else
        (realFourierCoeff (w.eval p.1) ξ / (2 * Real.pi * I * (ξ : ℂ))) *
          Complex.exp (2 * Real.pi * I * (ξ : ℂ) * (p.2 : ℂ)) : ℂ)) from funext fun ⟨t, x⟩ ↦ by
      simp only [Function.uncurry, Complex.reCLM_apply]; congr 1
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      split_ifs <;> [rfl; rw [fourier_coe_apply, Complex.ofReal_one, div_one]]]
    refine Complex.reCLM.contDiff.comp (ContDiff.sum fun ξ _ ↦ ?_)
    split_ifs
    · exact contDiff_const
    · exact (((contDiff_realFourierCoeff_st w ξ).comp contDiff_fst).div_const _).mul
        ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp)
  periodic_x t x := by
    congr 1; exact Finset.sum_congr rfl fun ξ _ ↦ by
      split_ifs <;> [rfl; rw [AddCircle.coe_add_period]]

private theorem ofReal_meanFreeAntideriv_eval (w : SmoothSpacetimeFun) (S : Finset ℤ) (t : ℝ)
    (x : UnitCircle) :
    ((meanFreeAntideriv w S).eval t x : ℂ) = ∑ ξ ∈ symmFinset S,
      (if ξ = 0 then (0 : ℂ) else realFourierCoeff (w.eval t) ξ / (2 * Real.pi * I * (ξ : ℂ))) *
        fourier ξ x := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [SmoothSpacetimeFun.eval_coe]
    exact (ofReal_re_symm_sum (mem_symmFinset_neg S)
      (antideriv_term_conj (w.eval t) (r : UnitCircle))).trans
      (Finset.sum_congr rfl fun ξ _ ↦ by split_ifs <;> simp)

private theorem ofReal_meanFreeAntideriv_dt (w : SmoothSpacetimeFun) (S : Finset ℤ) (t : ℝ)
    (x : UnitCircle) :
    (((meanFreeAntideriv w S).dt t x : ℝ) : ℂ) = ∑ ξ ∈ symmFinset S,
      (if ξ = 0 then (0 : ℂ) else realFourierCoeff (w.dt t) ξ / (2 * Real.pi * I * (ξ : ℂ))) *
        fourier ξ x := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [SmoothSpacetimeFun.dt_coe]
    have hd : HasDerivAt (fun s ↦ (meanFreeAntideriv w S).liftFun s r)
        ((∑ ξ ∈ symmFinset S, (if ξ = 0 then (0 : ℂ) else
          (realFourierCoeff (w.dt t) ξ / (2 * Real.pi * I * (ξ : ℂ))) *
            fourier ξ (r : UnitCircle) : ℂ)).re) t := by
      refine Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.fun_sum fun ξ _ ↦ ?_)
      split_ifs
      · exact hasDerivAt_const t (0 : ℂ)
      · exact ((hasDerivAt_realFourierCoeff_st' w ξ t).div_const _).mul_const _
    rw [hd.deriv]
    exact (ofReal_re_symm_sum (mem_symmFinset_neg S)
      (antideriv_term_conj (w.dt t) (r : UnitCircle))).trans
      (Finset.sum_congr rfl fun ξ _ ↦ by split_ifs <;> simp)

theorem realFourierCoeff_meanFreeAntideriv_zero (w : SmoothSpacetimeFun) (S : Finset ℤ) (t : ℝ) :
    realFourierCoeff ((meanFreeAntideriv w S).eval t) 0 = 0 := by
  rw [realFourierCoeff_antideriv_sum S (w.eval t) _ (ofReal_meanFreeAntideriv_eval w S t) 0]; simp

theorem realFourierCoeff_meanFreeAntideriv_of_support (w : SmoothSpacetimeFun) (S : Finset ℤ)
    (hS : ∀ t η, η ∉ S → realFourierCoeff (w.eval t) η = 0) (t : ℝ) {ξ : ℤ} (hξ : ξ ≠ 0) :
    realFourierCoeff ((meanFreeAntideriv w S).eval t) ξ =
      realFourierCoeff (w.eval t) ξ / (2 * Real.pi * I * (ξ : ℂ)) := by
  rw [realFourierCoeff_antideriv_sum S (w.eval t) _ (ofReal_meanFreeAntideriv_eval w S t) ξ]
  split_ifs with hmem
  · rfl
  · simp [hS t ξ fun h ↦ hmem (Finset.mem_union_left _ h)]

theorem realFourierCoeff_meanFreeAntideriv_dt_zero (w : SmoothSpacetimeFun) (S : Finset ℤ)
    (t : ℝ) : realFourierCoeff ((meanFreeAntideriv w S).dt t) 0 = 0 := by
  rw [realFourierCoeff_antideriv_sum S (w.dt t) _ (ofReal_meanFreeAntideriv_dt w S t) 0]; simp

theorem realFourierCoeff_meanFreeAntideriv_dt_of_support (w : SmoothSpacetimeFun) (S : Finset ℤ)
    (hS : ∀ t η, η ∉ S → realFourierCoeff (w.eval t) η = 0) (t : ℝ) {ξ : ℤ} (hξ : ξ ≠ 0) :
    realFourierCoeff ((meanFreeAntideriv w S).dt t) ξ =
      realFourierCoeff (w.dt t) ξ / (2 * Real.pi * I * (ξ : ℂ)) := by
  rw [realFourierCoeff_antideriv_sum S (w.dt t) _ (ofReal_meanFreeAntideriv_dt w S t) ξ]
  split_ifs with hmem
  · rfl
  · have hdt0 : realFourierCoeff (w.dt t) ξ = 0 := by
      have hd := hasDerivAt_realFourierCoeff_st' w ξ t
      rw [show (fun s : ℝ ↦ realFourierCoeff (w.eval s) ξ) = fun _ ↦ (0 : ℂ) from
        funext fun s ↦ hS s ξ fun h ↦ hmem (Finset.mem_union_left _ h)] at hd
      exact hd.unique (hasDerivAt_const t (0 : ℂ))
    simp [hdt0]

private theorem dx_eq_slice_derivN' (u : SmoothSpacetimeFun) (n : ℕ) (t : ℝ) :
    u.dx n t = ((u.slice t).derivN n).eval := by
  have hlift : (u.slice t).liftFun = u.liftFun t := funext fun r ↦ by
    rw [← (u.slice t).eval_coe, u.slice_eval, u.eval_coe]
  ext x; induction x using QuotientAddGroup.induction_on with
  | H r => rw [u.dx_coe, (u.slice t).derivN_eval_coe, hlift]

theorem meanFreeAntideriv_dx_one (w : SmoothSpacetimeFun) (S : Finset ℤ)
    (h0 : ∀ t, realFourierCoeff (w.eval t) 0 = 0)
    (hS : ∀ t η, η ∉ S → realFourierCoeff (w.eval t) η = 0) (t : ℝ) :
    (meanFreeAntideriv w S).dx 1 t = w.eval t := by
  have hcont1 : Continuous ((meanFreeAntideriv w S).dx 1 t) := by
    rw [dx_eq_slice_derivN']; exact (((meanFreeAntideriv w S).slice t).derivN 1).continuous_eval
  have hfc : ∀ ξ : ℤ, realFourierCoeff ((meanFreeAntideriv w S).dx 1 t) ξ =
      realFourierCoeff (w.eval t) ξ := fun ξ ↦ by
    rw [dx_eq_slice_derivN', ((meanFreeAntideriv w S).slice t).realFourierCoeff_derivN 1 ξ,
      SmoothSpacetimeFun.slice_eval, pow_one]
    by_cases hξ : ξ = 0
    · subst hξ; simp [h0 t]
    · rw [realFourierCoeff_meanFreeAntideriv_of_support w S hS t hξ]
      exact mul_div_cancel₀ _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_ne_zero.2 hξ])
  have h0_eq : ContinuousMap.mk (fun x : UnitCircle ↦
      (((meanFreeAntideriv w S).dx 1 t x - w.eval t x : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp (hcont1.sub (continuous_st_eval w t))) = 0 :=
    ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero _ fun ξ ↦ by
      change fourierCoeff (fun x : UnitCircle ↦
        (((meanFreeAntideriv w S).dx 1 t x - w.eval t x : ℝ) : ℂ)) ξ = 0
      rw [← realFourierCoeff_apply]
      have hsub := realFourierCoeff_add
        (hcont1.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((integrable_st_eval w t).const_mul (-1)) ξ
      rw [realFourierCoeff_smul (-1)] at hsub
      simpa [sub_eq_add_neg, neg_one_mul, hfc ξ] using hsub
  ext x; simpa [sub_eq_zero] using congrArg (fun F : C(UnitCircle, ℂ) ↦ F x) h0_eq

theorem meanFreeAntideriv_eval_eq_zero_of_eq_zero (w : SmoothSpacetimeFun) (S : Finset ℤ)
    {t : ℝ} (ht : w.eval t = 0) : (meanFreeAntideriv w S).eval t = 0 := by
  ext x; apply Complex.ofReal_injective
  rw [ofReal_meanFreeAntideriv_eval, Pi.zero_apply, Complex.ofReal_zero]
  refine Finset.sum_eq_zero fun ξ _ ↦ ?_
  split_ifs <;> simp [ht, realFourierCoeff_apply, fourierCoeff]

/-- Specialized mean-free antiderivative $\omega_{q+1}$ of `stageIncrement`. -/
def stageAntideriv (k q N : ℕ) (a : SmoothSpacetimeFun) (h : ℝ → ℝ)
    (hh : ContDiff ℝ ∞ h) : SmoothSpacetimeFun :=
  meanFreeAntideriv (stageIncrement k q N a h hh) (stageIncrementFreqBox q N)

theorem stageAntideriv_def (k q N : ℕ) (a : SmoothSpacetimeFun) (h : ℝ → ℝ)
    (hh : ContDiff ℝ ∞ h) :
    stageAntideriv k q N a h hh =
      meanFreeAntideriv (stageIncrement k q N a h hh) (stageIncrementFreqBox q N) := by rfl

theorem stageAntideriv_dx_one (k q : ℕ) {N : ℕ} (hN : 2 ≤ N) (a : SmoothSpacetimeFun)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (t : ℝ) :
    (stageAntideriv k q N a h hh).dx 1 t = (stageIncrement k q N a h hh).eval t :=
  meanFreeAntideriv_dx_one _ _ (stageIncrement_coeff_zero k q hN a h hh)
    (fun s _ hξ ↦ stageIncrement_coeff_eq_zero_of_notMem_freqBox k q N a h hh s hξ) t

theorem stageAntideriv_coeff_zero (k q N : ℕ) (a : SmoothSpacetimeFun) (h : ℝ → ℝ)
    (hh : ContDiff ℝ ∞ h) (t : ℝ) :
    realFourierCoeff ((stageAntideriv k q N a h hh).eval t) 0 = 0 :=
  realFourierCoeff_meanFreeAntideriv_zero _ _ t

theorem stageAntideriv_support_t (k q N : ℕ) (a : SmoothSpacetimeFun) (h : ℝ → ℝ)
    (hh : ContDiff ℝ ∞ h) {t : ℝ} (ht : h t = 0) :
    (stageAntideriv k q N a h hh).eval t = 0 :=
  meanFreeAntideriv_eval_eq_zero_of_eq_zero _ _ (stageIncrement_support_t k q N a h hh ht)

theorem realFourierCoeff_stageAntideriv (k q N : ℕ) (a : SmoothSpacetimeFun) (h : ℝ → ℝ)
    (hh : ContDiff ℝ ∞ h) (t : ℝ) {ξ : ℤ} (hξ : ξ ≠ 0) :
    realFourierCoeff ((stageAntideriv k q N a h hh).eval t) ξ =
      realFourierCoeff ((stageIncrement k q N a h hh).eval t) ξ / (2 * Real.pi * I * (ξ : ℂ)) :=
  realFourierCoeff_meanFreeAntideriv_of_support _ _
    (fun s _ hnot ↦ stageIncrement_coeff_eq_zero_of_notMem_freqBox k q N a h hh s hnot) t hξ

theorem realFourierCoeff_stageAntideriv_dt (k q N : ℕ) (a : SmoothSpacetimeFun) (h : ℝ → ℝ)
    (hh : ContDiff ℝ ∞ h) (t : ℝ) {ξ : ℤ} (hξ : ξ ≠ 0) :
    realFourierCoeff ((stageAntideriv k q N a h hh).dt t) ξ =
      realFourierCoeff ((stageIncrement k q N a h hh).dt t) ξ / (2 * Real.pi * I * (ξ : ℂ)) :=
  realFourierCoeff_meanFreeAntideriv_dt_of_support _ _
    (fun s _ hnot ↦ stageIncrement_coeff_eq_zero_of_notMem_freqBox k q N a h hh s hnot) t hξ

/-! ### 4c. Relaxed Equation Decomposition (`eq:osc_error`–`eq:Rq+1`, Item 2 L1179–1260) -/

/-- Oscillation error $E_O = E_q + \sigma w_{q+1}^k$. -/
def oscError (k : ℕ) (σ : ℝ) (E w : SmoothSpacetimeFun) : SmoothSpacetimeFun :=
  E.add ((w.pow k).smul σ)
/-- Nash error $E_N = \sigma \sum_{n=1}^{k-1} \binom{k}{n} w_{q+1}^n u_q^{k-n}$. -/
def nashError (k : ℕ) (σ : ℝ) (u w : SmoothSpacetimeFun) : SmoothSpacetimeFun :=
  (SmoothSpacetimeFun.finsetSum (Finset.Ioo 0 k) fun n ↦
    ((w.pow n).mul (u.pow (k - n))).smul (Nat.choose k n : ℝ)).smul σ
/-- Dispersion error $E_D = \partial_{xx} w_{q+1}$. -/
def dispError (w : SmoothSpacetimeFun) : SmoothSpacetimeFun := w.dxFun 2
/-- Temporal error $E_T = \partial_t \omega_{q+1}$. -/
def tempError (v : SmoothSpacetimeFun) : SmoothSpacetimeFun := v.dtFun
/-- Combined next-stage error $E_{q+1} = E_O + E_N + E_D + E_T$. -/
def nextError (k : ℕ) (σ : ℝ) (u E w v : SmoothSpacetimeFun) : SmoothSpacetimeFun :=
  (((oscError k σ E w).add (nashError k σ u w)).add (dispError w)).add (tempError v)

theorem oscError_def (k : ℕ) (σ : ℝ) (E w : SmoothSpacetimeFun) :
    oscError k σ E w = E.add ((w.pow k).smul σ) := by rfl
theorem nashError_def (k : ℕ) (σ : ℝ) (u w : SmoothSpacetimeFun) :
    nashError k σ u w = (SmoothSpacetimeFun.finsetSum (Finset.Ioo 0 k) fun n ↦
      ((w.pow n).mul (u.pow (k - n))).smul (Nat.choose k n : ℝ)).smul σ := by rfl
theorem dispError_def (w : SmoothSpacetimeFun) : dispError w = w.dxFun 2 := by rfl
theorem tempError_def (v : SmoothSpacetimeFun) : tempError v = v.dtFun := by rfl
theorem nextError_def (k : ℕ) (σ : ℝ) (u E w v : SmoothSpacetimeFun) :
    nextError k σ u E w v =
      (((oscError k σ E w).add (nashError k σ u w)).add (dispError w)).add (tempError v) := by rfl

/-- Item 2 relaxed equation step (L1179–1192): if `(u, E)` solves `\eqref{eq:relaxed}` and
`∂_x v = w`, then `(u + w, E_O + E_N + E_D + E_T)` solves `\eqref{eq:relaxed}`. -/
theorem relaxedGKdV_step_eq {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} {u E w v : SmoothSpacetimeFun}
    (hrel : ∀ t x : ℝ,
      u.dt t (x : UnitCircle) + u.dx 3 t (x : UnitCircle) +
        σ * (k : ℝ) * (u.liftFun t x) ^ (k - 1) * u.dx 1 t (x : UnitCircle) =
      E.dx 1 t (x : UnitCircle))
    (hv : ∀ t, v.dx 1 t = w.eval t) (t x : ℝ) :
    (u.add w).dt t (x : UnitCircle) + (u.add w).dx 3 t (x : UnitCircle) +
      σ * (k : ℝ) * ((u.add w).liftFun t x) ^ (k - 1) * (u.add w).dx 1 t (x : UnitCircle) =
    (nextError k σ u E w v).dx 1 t (x : UnitCircle) := by
  have hdt_add : (u.add w).dt t (x : UnitCircle) =
      u.dt t (x : UnitCircle) + w.dt t (x : UnitCircle) := by
    rw [SmoothSpacetimeFun.dt_coe, SmoothSpacetimeFun.dt_coe, SmoothSpacetimeFun.dt_coe]
    exact ((diffAt_liftFun_t u t x).hasDerivAt.add (diffAt_liftFun_t w t x).hasDerivAt).deriv
  have hdx_add : ∀ (f g : SmoothSpacetimeFun) (n : ℕ), (f.add g).dx n t (x : UnitCircle) =
      f.dx n t (x : UnitCircle) + g.dx n t (x : UnitCircle) := fun f g n ↦ by
    rw [SmoothSpacetimeFun.dx_coe, SmoothSpacetimeFun.dx_coe, SmoothSpacetimeFun.dx_coe]
    exact iteratedDeriv_add
      ((f.smooth.comp ((contDiff_const (c := t)).prodMk contDiff_id)).of_le (by simp)).contDiffAt
      ((g.smooth.comp ((contDiff_const (c := t)).prodMk contDiff_id)).of_le (by simp)).contDiffAt
  have hET : (tempError v).dx 1 t (x : UnitCircle) = w.dt t (x : UnitCircle) := by
    rw [tempError_def, v.dtFun_dx_one t, SmoothSpacetimeFun.dt_coe, SmoothSpacetimeFun.dt_coe,
      show (fun s ↦ (v.dxFun 1).liftFun s x) = fun s ↦ w.liftFun s x from funext fun s ↦ by
        rw [← SmoothSpacetimeFun.eval_coe, SmoothSpacetimeFun.dxFun_eval, hv s,
          SmoothSpacetimeFun.eval_coe]]
  have hED : (dispError w).dx 1 t (x : UnitCircle) = w.dx 3 t (x : UnitCircle) := by
    rw [dispError_def, SmoothSpacetimeFun.dx_coe, SmoothSpacetimeFun.dx_coe, iteratedDeriv_one,
      show (w.dxFun 2).liftFun t = iteratedDeriv 2 (w.liftFun t) from
        funext fun y ↦ w.dxFun_liftFun 2 t y, ← iteratedDeriv_succ]
  have hbinom : ∀ y : ℝ, ((oscError k σ E w).add (nashError k σ u w)).liftFun t y =
      E.liftFun t y + σ * ((u.liftFun t y + w.liftFun t y) ^ k - (u.liftFun t y) ^ k) := fun y ↦ by
    have hpow_lift : ∀ (f : SmoothSpacetimeFun) (m : ℕ),
        (f.pow m).liftFun t y = f.liftFun t y ^ m := fun f m ↦ by
      rw [← SmoothSpacetimeFun.eval_coe, SmoothSpacetimeFun.pow_eval, SmoothSpacetimeFun.eval_coe]
    have hmul_lift : ∀ f g : SmoothSpacetimeFun,
        (f.mul g).liftFun t y = f.liftFun t y * g.liftFun t y := fun f g ↦ by
      rw [← SmoothSpacetimeFun.eval_coe, SmoothSpacetimeFun.mul_eval, SmoothSpacetimeFun.eval_coe,
        SmoothSpacetimeFun.eval_coe]
    simp only [oscError_def, nashError_def, SmoothSpacetimeFun.add_liftFun,
      SmoothSpacetimeFun.smul_liftFun, SmoothSpacetimeFun.finsetSum_liftFun, hmul_lift, hpow_lift]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hadd := add_pow (w.liftFun t y) (u.liftFun t y) (k' + 1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self, Nat.choose_zero_right,
      Nat.sub_self, Nat.sub_zero, pow_zero, pow_zero, mul_one, one_mul, Nat.cast_one,
      mul_one, mul_one] at hadd
    have hIoo : ∑ n ∈ Finset.Ioo 0 (k' + 1),
        (Nat.choose (k' + 1) n : ℝ) * (w.liftFun t y ^ n * u.liftFun t y ^ (k' + 1 - n)) =
        ∑ m ∈ Finset.range k', w.liftFun t y ^ (m + 1) * u.liftFun t y ^ (k' + 1 - (m + 1)) *
          (Nat.choose (k' + 1) (m + 1) : ℝ) :=
      Finset.sum_bij (fun n _ ↦ n - 1)
        (fun n hn ↦ by rw [Finset.mem_Ioo] at hn; rw [Finset.mem_range]; omega)
        (fun a ha b hb hab ↦ by rw [Finset.mem_Ioo] at ha hb; omega)
        (fun m hm ↦ ⟨m + 1, by rw [Finset.mem_range] at hm; rw [Finset.mem_Ioo]; omega, by omega⟩)
        (fun n hn ↦ by rw [Finset.mem_Ioo] at hn; rw [show n - 1 + 1 = n by omega]; ring)
    rw [hIoo, add_comm (u.liftFun t y) (w.liftFun t y), hadd]; ring
  have hON : ((oscError k σ E w).add (nashError k σ u w)).dx 1 t (x : UnitCircle) =
      E.dx 1 t (x : UnitCircle) +
        σ * ((k : ℝ) * (u.liftFun t x + w.liftFun t x) ^ (k - 1) *
            (u.dx 1 t (x : UnitCircle) + w.dx 1 t (x : UnitCircle)) -
          (k : ℝ) * (u.liftFun t x) ^ (k - 1) * u.dx 1 t (x : UnitCircle)) := by
    rw [SmoothSpacetimeFun.dx_coe, iteratedDeriv_one, funext hbinom]
    have hds : ∀ f : SmoothSpacetimeFun, HasDerivAt (f.liftFun t) (f.dx 1 t (x : UnitCircle)) x :=
      fun f ↦ by
        rw [SmoothSpacetimeFun.dx_coe, iteratedDeriv_one]
        exact ((f.smooth.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable
          (by simp)).differentiableAt.hasDerivAt
    simpa [mul_assoc] using ((hds E).fun_add
      ((((hds u).fun_add (hds w)).pow k |>.fun_sub ((hds u).pow k)).const_mul σ)).deriv
  rw [nextError_def, hdx_add _ (tempError v) 1, hdx_add _ (dispError w) 1, hON, hED, hET, hdt_add,
    hdx_add u w 3, hdx_add u w 1, SmoothSpacetimeFun.add_liftFun]
  linarith [hrel t x]

/-- Temporal support preservation for `(u_{q+1}, E_{q+1})` (Item 2, L1237–1258). -/
theorem nextError_temporal_support {k : ℕ} (hk : 1 ≤ k) (σ : ℝ) {u E w v : SmoothSpacetimeFun}
    {a b : ℝ} (hu : ∀ t ∉ Set.Ioo a b, u.eval t = 0) (hE : ∀ t ∉ Set.Ioo a b, E.eval t = 0)
    (hw : ∀ t ∉ Set.Ioo a b, w.eval t = 0) (hv : ∀ t ∉ Set.Ioo a b, v.eval t = 0)
    {t : ℝ} (ht : t ∉ Set.Ioo a b) :
    (u.add w).eval t = 0 ∧ (nextError k σ u E w v).eval t = 0 := by
  have hw_dx2 : w.dx 2 t = 0 := by
    ext x; induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [SmoothSpacetimeFun.dx_coe, Pi.zero_apply, show w.liftFun t = fun _ ↦ (0 : ℝ) from
        funext fun y ↦ by
          have h0 := congrFun (hw t ht) (y : UnitCircle)
          rwa [SmoothSpacetimeFun.eval_coe, Pi.zero_apply] at h0, iteratedDeriv_const]; simp
  refine ⟨by ext x; simp [hu t ht, hw t ht], ?_⟩
  ext x
  simp only [nextError_def, oscError_def, nashError_def, dispError_def, tempError_def,
    SmoothSpacetimeFun.add_eval, SmoothSpacetimeFun.smul_eval, SmoothSpacetimeFun.pow_eval,
    SmoothSpacetimeFun.finsetSum_eval, SmoothSpacetimeFun.mul_eval, SmoothSpacetimeFun.dxFun_eval,
    SmoothSpacetimeFun.dtFun_eval, hE t ht, hw t ht, hw_dx2,
    v.dt_eq_zero_of_eval_eq_zero_outside_Ioo hv ht, Pi.zero_apply, zero_pow (by omega : k ≠ 0),
    mul_zero, add_zero, zero_add]
  exact mul_eq_zero_of_right σ (Finset.sum_eq_zero fun n hn ↦ by
    have hn0 : n ≠ 0 := by rw [Finset.mem_Ioo] at hn; omega
    simp [zero_pow hn0])

/-! ### 5. Item 1 Geometric Series Step (`gkdv.tex`, L1132–1144) -/

private theorem rpow_neg_le_of_base_ge {B θ ε : ℝ} (hB : 0 ≤ B) (hθ : θ < 0) (hε : 0 < ε) :
    ∃ L > 0, ∀ lam : ℝ, L ≤ lam → B * lam ^ θ ≤ ε := by
  have hneg : 0 < -θ := neg_pos.2 hθ
  let L : ℝ := ((B + 1) / ε) ^ ((-θ)⁻¹)
  refine ⟨L, Real.rpow_pos_of_pos (by positivity) _, fun lam hlam ↦ ?_⟩
  have hLpos : 0 < L := Real.rpow_pos_of_pos (by positivity) _
  have hpow : (B + 1) / ε ≤ lam ^ (-θ) := by
    have h1 := Real.rpow_le_rpow hLpos.le hlam hneg.le
    rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (B + 1) / ε),
      inv_mul_cancel₀ hneg.ne', Real.rpow_one] at h1
  have hinv : lam ^ θ ≤ ε / (B + 1) := by
    rw [show θ = -(-θ) by ring, Real.rpow_neg (lt_of_lt_of_le hLpos hlam).le, ← one_div]
    exact (one_div_le_one_div_of_le (by positivity) hpow).trans_eq (one_div_div (B + 1) ε)
  exact ((mul_le_mul_of_nonneg_left hinv hB).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))).trans_eq
      (mul_div_cancel₀ ε (by linarith))

private theorem two_zpow_pred_eq (m : ℤ) : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
  have hm : m = (m - 1) + 1 := by omega
  conv_lhs => rw [hm]
  rw [zpow_add₀ two_ne_zero, zpow_one, mul_comm]

/-- Item 1 inductive step (L1132–1144): adding $\lambda_{q+1}^{-\beta}$ preserves
$\sum_{q' \le q+1} \lambda_{q'}^{-\beta} \le 1/4 - 2^{-(q+1)-100}$. -/
theorem item1_step {β S lam : ℝ} {q : ℕ} (hβ : 0 < β)
    (hS : S ≤ 1 / 4 - (2 : ℝ) ^ (-(q : ℤ) - 100))
    (hlam : (2 : ℝ) ^ (((q + 101 : ℕ) : ℝ) / β) ≤ lam) :
    S + lam ^ (-β) ≤ 1 / 4 - (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ) - 100) := by
  have hbase_pos : (0 : ℝ) < (2 : ℝ) ^ (((q + 101 : ℕ) : ℝ) / β) := by positivity
  have hpow : lam ^ (-β) ≤ (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ) - 100) := by
    have h1 : (2 : ℝ) ^ (q + 101) ≤ lam ^ β := by
      have hle := Real.rpow_le_rpow hbase_pos.le hlam hβ.le
      rwa [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hβ.ne', Real.rpow_natCast] at hle
    rw [Real.rpow_neg (lt_of_lt_of_le hbase_pos hlam).le,
      show (-((q + 1 : ℕ) : ℤ) - 100 : ℤ) = -((q + 101 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) h1
  have htwo := two_zpow_pred_eq (-(q : ℤ) - 100)
  rw [show (-(q : ℤ) - 100 - 1 : ℤ) = -((q + 1 : ℕ) : ℤ) - 100 by omega] at htwo; linarith

/-- Threshold `N₀` ensuring `stageLam q N > lamPrev` and `stageLam q N ^ (-β) ≤ 2^{-(q+1)-100}`. -/
theorem exists_N_item1_step (q : ℕ) {β : ℝ} (hβ : 0 < β) (lamPrev : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      lamPrev < stageLam q N ∧
      stageLam q N ^ (-β) ≤ (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ) - 100) := by
  obtain ⟨N₀, hN₀⟩ := exists_N_stageLam_gt q (max lamPrev ((2 : ℝ) ^ (((q + 101 : ℕ) : ℝ) / β)))
  refine ⟨N₀, fun N hN ↦ ⟨lt_of_le_of_lt (le_max_left _ _) (hN₀ N hN), ?_⟩⟩
  have hstep := item1_step (S := 1 / 4 - (2 : ℝ) ^ (-(q : ℤ) - 100)) hβ le_rfl
    ((le_max_right _ _).trans (hN₀ N hN).le)
  have htwo := two_zpow_pred_eq (-(q : ℤ) - 100)
  rw [show (-(q : ℤ) - 100 - 1 : ℤ) = -((q + 1 : ℕ) : ℤ) - 100 by omega] at htwo; linarith

/-! ### 6. Lemma 5.2 (`lem:wq+1_est`) and Item 3 $L^p$ Decay (L1114–1124, L1284–1293) -/

/-- Uniform $L^p$ bound on `buildIncrement` in terms of `Ma`, `|h t|`, and `eLpNorm ρ.eval p`. -/
theorem buildIncrement_eLpNorm_le {a : SmoothSpacetimeFun} {ρ : SmoothPeriodicFun}
    {Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {t Ma : ℝ} (hMa : 0 ≤ Ma) (ha : ∀ x, |a.eval t x| ≤ Ma) :
    eLpNorm ((buildIncrement a ρ Λ₁ Λ₂ h hh).eval t) p circleMeasure ≤
      ENNReal.ofReal (lpKernelBound ^ 2 * Ma * |h t|) * eLpNorm ρ.eval p circleMeasure := by
  have hK : 0 < lpKernelBound := lpKernelBound_pos
  have hpt : ∀ x : UnitCircle, ‖(buildIncrement a ρ Λ₁ Λ₂ h hh).eval t x‖ₑ ≤
      ‖((lpKernelBound * Ma * |h t|) • lpProj Λ₂ ρ.eval) x‖ₑ := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [buildIncrement_eval, lpProjSpacetime_eval, Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul,
      abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hK.le hMa) (abs_nonneg _))]
    have hsup := lpProj_sup_le hΛ₁ (integrable_st_eval a t) hMa ha x
    rw [show |lpProj Λ₁ (a.eval t) x| * |lpProj Λ₂ ρ.eval x| * |h t| =
      |lpProj Λ₁ (a.eval t) x| * |h t| * |lpProj Λ₂ ρ.eval x| by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsup (abs_nonneg _)) (abs_nonneg _)
  have h1 : eLpNorm ((buildIncrement a ρ Λ₁ Λ₂ h hh).eval t) p circleMeasure ≤
      ENNReal.ofReal (lpKernelBound * Ma * |h t|) * eLpNorm (lpProj Λ₂ ρ.eval) p circleMeasure := by
    refine (eLpNorm_mono_eNorm (continuous_st_eval _ t).aestronglyMeasurable hpt).trans_eq ?_
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
  have h2 := lpProj_eLpNorm_le_bound hΛ₂ hp ρ.continuous_eval.aestronglyMeasurable
  exact (h1.trans (mul_le_mul_right h2 _)).trans_eq (by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring)

/-- **Lemma 5.2 (`\label{lem:wq+1_est}`, L1114–1124):** uniform $C_t^0 L_x^p$ bound on
`stageIncrement` for all $1 \le p \le \infty$ with universal constant `C > 0` depending only on `k`.
-/
theorem stageIncrement_eLpNorm_le (k : ℕ) :
    ∃ C > 0, ∀ (q N : ℕ) (a : SmoothSpacetimeFun) {Ma : ℝ}, 0 ≤ Ma →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |a.eval t x| ≤ Ma) →
      ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) {Mh : ℝ}, 0 ≤ Mh →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ Mh) →
      ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        eLpNorm ((stageIncrement k q N a h hh).eval t) p circleMeasure ≤
          ENNReal.ofReal (C * Ma * Mh *
            stageLam q N ^ ((1 - epsParam (q + 1)) * ((1 : ℝ) / (k : ℝ) - 1 / p.toReal))) := by
  have hK : 0 < lpKernelBound := lpKernelBound_pos
  obtain ⟨C₀, hC₀, hslab⟩ := intermittentSlab_eLpNorm_le k
  refine ⟨lpKernelBound ^ 2 * C₀, by positivity, fun q N a Ma hMa ha h hh Mh hMh hhM p hp t ht ↦ ?_⟩
  rw [stageIncrement_def]
  have hbi := buildIncrement_eLpNorm_le
    (ρ := intermittentSlab k (stageLam q N) (stageMu q N)
      (stageMu_le_stageLam q N) (one_le_stageMu q N))
    (stageMuSqrt_pos q N) (stageNu_pos q N) hh hp hMa (ha t ht)
  have hsl := hslab (stageMu_le_stageLam q N) (one_le_stageMu q N) hp
  rw [stageLam_div_stageMu q N, ← Real.rpow_mul (stageLam_pos q N).le] at hsl
  refine (hbi.trans (mul_le_mul_right hsl _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show lpKernelBound ^ 2 * Ma * |h t| *
      (C₀ * stageLam q N ^ ((1 - epsParam (q + 1)) * ((1 : ℝ) / (k : ℝ) - 1 / p.toReal))) =
      lpKernelBound ^ 2 * C₀ * Ma * |h t| *
      stageLam q N ^ ((1 - epsParam (q + 1)) * ((1 : ℝ) / (k : ℝ) - 1 / p.toReal)) by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hhM t ht) (by positivity))
    (Real.rpow_nonneg (stageLam_pos q N).le _)

/-- Specialization of `stageIncrement_eLpNorm_le` to the spatial $L^1(\mathbb{T})$ integral. -/
theorem stageIncrement_L1_le (k : ℕ) :
    ∃ C > 0, ∀ (q N : ℕ) (a : SmoothSpacetimeFun) {Ma : ℝ}, 0 ≤ Ma →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |a.eval t x| ≤ Ma) →
      ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) {Mh : ℝ}, 0 ≤ Mh →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ Mh) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∫ x : UnitCircle, |(stageIncrement k q N a h hh).eval t x| ∂circleMeasure ≤
          C * Ma * Mh * stageLam q N ^ ((1 - epsParam (q + 1)) * ((1 : ℝ) / (k : ℝ) - 1)) := by
  obtain ⟨C, hC, hbound⟩ := stageIncrement_eLpNorm_le k
  refine ⟨C, hC, fun q N a Ma hMa ha h hh Mh hMh hhM t ht ↦ ?_⟩
  have h1 := hbound q N a hMa ha h hh hMh hhM (p := 1) le_rfl t ht
  have hint := integrable_st_eval (stageIncrement k q N a h hh) t
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint, ENNReal.toReal_one, div_one] at h1
  simpa only [Real.norm_eq_abs] using (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg (mul_nonneg hC.le hMa) hMh)
      (Real.rpow_nonneg (stageLam_pos q N).le _))).1 h1

/-- Diagonal Lebesgue target exponent $p_q = k - 1 / (q + 2) \in [1, k)$ for $k \ge 2$. -/
def lpTargetExp (k q : ℕ) : ℝ := (k : ℝ) - 1 / ((q : ℝ) + 2)
theorem lpTargetExp_def (k q : ℕ) : lpTargetExp k q = (k : ℝ) - 1 / ((q : ℝ) + 2) := by rfl
theorem one_le_lpTargetExp {k : ℕ} (hk : 2 ≤ k) (q : ℕ) : 1 ≤ lpTargetExp k q := by
  rw [lpTargetExp_def]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdiv : 1 / ((q : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) q])
    (by positivity)
  linarith
theorem lpTargetExp_lt_k (k q : ℕ) : lpTargetExp k q < (k : ℝ) := by
  rw [lpTargetExp_def]; linarith [show (0 : ℝ) < 1 / ((q : ℝ) + 2) by positivity]
theorem exists_q0_lpTargetExp_ge {k : ℕ} {p : ℝ} (hp : p < (k : ℝ)) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, p ≤ lpTargetExp k q := by
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (1 / ((k : ℝ) - p))
  refine ⟨q₀, fun q hq ↦ ?_⟩; rw [lpTargetExp_def]
  have hpos : 0 < (k : ℝ) - p := sub_pos.2 hp
  have hlt : 1 / ((k : ℝ) - p) < (q : ℝ) + 2 :=
    hq₀.trans_le ((by exact_mod_cast hq : (q₀ : ℝ) ≤ (q : ℝ)).trans (by linarith))
  have hinv : 1 / ((q : ℝ) + 2) ≤ (k : ℝ) - p :=
    (one_div_le_one_div_of_le (by positivity) hlt.le).trans_eq (by
      rw [one_div_div (1 : ℝ) ((k : ℝ) - p), div_one])
  linarith

/-- Item 3 single-stage $L^p$ threshold (L1284–1293): for any `1 ≤ p_top < k` and `ε > 0`, choosing
`N` large enough forces `eLpNorm (stageIncrement ... t) p ≤ ENNReal.ofReal ε` simultaneously for
every `1 ≤ p ≤ ENNReal.ofReal p_top` and every `t ∈ [0, 1]`. -/
theorem exists_N_stageIncrement_Lp_le {k : ℕ} (q : ℕ) (a : SmoothSpacetimeFun)
    {Ma : ℝ} (hMa : 0 ≤ Ma) (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |a.eval t x| ≤ Ma)
    {Mh : ℝ} (hMh : 0 ≤ Mh) {p_top ε : ℝ} (hp1 : 1 ≤ p_top) (hpk : p_top < (k : ℝ)) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ Mh) →
      ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≤ ENNReal.ofReal p_top → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        eLpNorm ((stageIncrement k q N a h hh).eval t) p circleMeasure ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, hbound⟩ := stageIncrement_eLpNorm_le k
  have hp_pos : 0 < p_top := lt_of_lt_of_le zero_lt_one hp1
  have hθ : (1 - epsParam (q + 1)) * ((1 : ℝ) / (k : ℝ) - 1 / p_top) < 0 :=
    mul_neg_of_pos_of_neg (one_sub_epsParam_succ_pos q)
      (sub_neg.2 (one_div_lt_one_div_of_lt hp_pos hpk))
  obtain ⟨L, _, hL⟩ := rpow_neg_le_of_base_ge (B := C * Ma * Mh) (by positivity) hθ hε
  obtain ⟨N₀, hN₀⟩ := exists_N_stageLam_gt q L
  refine ⟨N₀, fun N hN h hh hhM p _ hp_le t ht ↦ ?_⟩
  have htop := hbound q N a hMa ha h hh hMh hhM (p := ENNReal.ofReal p_top)
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1) t ht
  rw [ENNReal.toReal_ofReal hp_pos.le] at htop
  exact ((MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le hp_le).trans htop).trans
    (ENNReal.ofReal_le_ofReal (hL (stageLam q N) (hN₀ N hN).le))

/-! ### 7. Item 3 $\dot{H}^\alpha$ Bernstein/Decay and $C_t^0 L_x^1$ Lower Bound (L1294–1366) -/

/-- Parseval identity for continuous real periodic functions:
$\sum_{\xi \in \mathbb{Z}} |\hat{f}(\xi)|^2 = \|f\|_{L^2(\mathbb{T})}^2$. -/
theorem tsum_sq_realFourierCoeff_eq_eLpNorm_two_sq {f : UnitCircle → ℝ} (hf : Continuous f) :
    Summable (fun ξ : ℤ ↦ ‖realFourierCoeff f ξ‖ ^ 2) ∧
      (∑' ξ : ℤ, ‖realFourierCoeff f ξ‖ ^ 2) = (eLpNorm f 2 circleMeasure).toReal ^ 2 := by
  have hmem : MemLp (fun x : UnitCircle ↦ (f x : ℂ)) 2 circleMeasure :=
    (Complex.continuous_ofReal.comp hf).memLp_of_hasCompactSupport (.of_compactSpace _)
  let fc : Lp ℂ 2 circleMeasure := hmem.toLp (fun x : UnitCircle ↦ (f x : ℂ))
  have hae : (fc : UnitCircle → ℂ) =ᵐ[circleMeasure] fun x ↦ (f x : ℂ) := hmem.coeFn_toLp
  have hfc : ∀ ξ : ℤ, fourierCoeff (fc : UnitCircle → ℂ) ξ = realFourierCoeff f ξ := fun ξ ↦ by
    rw [realFourierCoeff_apply, fourierCoeff, fourierCoeff]
    exact integral_congr_ae (by filter_upwards [hae] with x hx; simp [hx])
  have hhs := hasSum_sq_fourierCoeff (T := (1 : ℝ)) fc; simp_rw [hfc] at hhs
  have hint_eq : ∫ x : UnitCircle, ‖(fc : UnitCircle → ℂ) x‖ ^ 2 ∂circleMeasure =
      (eLpNorm f 2 circleMeasure).toReal ^ 2 := by
    have hcongr : ∫ x : UnitCircle, ‖(fc : UnitCircle → ℂ) x‖ ^ 2 ∂circleMeasure =
        ∫ x : UnitCircle, |f x| ^ 2 ∂circleMeasure :=
      integral_congr_ae (by filter_upwards [hae] with x hx; simp [hx])
    have hint2 : Integrable (fun x : UnitCircle ↦ |f x| ^ 2) circleMeasure :=
      (hf.abs.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hlint : (∫⁻ x : UnitCircle, ‖f x‖ₑ ^ (2 : ℝ) ∂circleMeasure) =
        ENNReal.ofReal (∫ x : UnitCircle, |f x| ^ 2 ∂circleMeasure) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          Real.rpow_two]
    rw [hcongr, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hf.aestronglyMeasurable, show (2 : ℝ≥0∞).toReal = 2 by norm_num, hlint,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
      ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
  exact ⟨hhs.summable, hhs.tsum_eq.trans hint_eq⟩

/-- Bernstein inequality on $\mathbb{T}$: a continuous function with Fourier support inside
$\{|\xi| \le R\}$ satisfies $\|f\|_{\dot{H}^\alpha} \le R^\alpha \|f\|_{L^2}$ for $\alpha \ge 0$.
-/
theorem dotSobolevNorm_le_of_freq_bound {f : UnitCircle → ℝ} (hf : Continuous f)
    {R α : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α)
    (hsupp : ∀ ξ : ℤ, R < |(ξ : ℝ)| → realFourierCoeff f ξ = 0) :
    MemDotSobolev α (realFourierCoeff f) ∧
      dotSobolevNorm α (realFourierCoeff f) ≤ R ^ α * (eLpNorm f 2 circleMeasure).toReal := by
  obtain ⟨hsum2, htsum2⟩ := tsum_sq_realFourierCoeff_eq_eLpNorm_two_sq hf
  have hle : ∀ ξ : ℤ,
      (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (2 * α) * ‖realFourierCoeff f ξ‖ ^ 2) ≤
      R ^ (2 * α) * ‖realFourierCoeff f ξ‖ ^ 2 := fun ξ ↦ by
    split_ifs with hξ
    · positivity
    · by_cases hlt : R < |(ξ : ℝ)|
      · rw [hsupp ξ hlt]; simp
      · exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (not_lt.1 hlt) (by linarith)) (sq_nonneg _)
  have hsum : Summable fun ξ : ℤ ↦
      if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (2 * α) * ‖realFourierCoeff f ξ‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hle (hsum2.mul_left _)
  refine ⟨(memDotSobolev_def α (realFourierCoeff f)).2 hsum, ?_⟩
  rw [dotSobolevNorm_def,
    ← Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hR α) ENNReal.toReal_nonneg)]
  refine Real.sqrt_le_sqrt ?_
  calc dotSobolevNormSq α (realFourierCoeff f)
      ≤ ∑' ξ : ℤ, R ^ (2 * α) * ‖realFourierCoeff f ξ‖ ^ 2 := by
        rw [dotSobolevNormSq_def]; exact Summable.tsum_le_tsum hle hsum (hsum2.mul_left _)
    _ = R ^ (2 * α) * (eLpNorm f 2 circleMeasure).toReal ^ 2 := by rw [tsum_mul_left, htsum2]
    _ = (R ^ α * (eLpNorm f 2 circleMeasure).toReal) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (R ^ α), ← Real.rpow_mul hR, Nat.cast_ofNat, mul_comm α]

/-- Bernstein $\dot{H}^\alpha$ bound for `stageIncrement` (Item 3, L1318–1321). -/
theorem stageIncrement_dotSobolev_le (k : ℕ) :
    ∃ C > 0, ∀ (q N : ℕ) (a : SmoothSpacetimeFun) {Ma : ℝ}, 0 ≤ Ma →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |a.eval t x| ≤ Ma) →
      ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) {Mh : ℝ}, 0 ≤ Mh →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ Mh) →
      ∀ {α : ℝ}, 0 ≤ α → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        MemDotSobolev α (realFourierCoeff ((stageIncrement k q N a h hh).eval t)) ∧
        dotSobolevNorm α (realFourierCoeff ((stageIncrement k q N a h hh).eval t)) ≤
          C * Ma * Mh * (4 : ℝ) ^ α *
            stageLam q N ^ ((1 + epsParam (q + 1)) * α -
              (1 - epsParam (q + 1)) * ((1 : ℝ) / 2 - 1 / (k : ℝ))) := by
  obtain ⟨C, hC, hLp⟩ := stageIncrement_eLpNorm_le k
  refine ⟨C, hC, fun q N a Ma hMa ha h hh Mh hMh hhM α hα t ht ↦ ?_⟩
  have hlamP : 0 < stageLam q N := stageLam_pos q N
  have hnuP : 0 < stageNu q N := stageNu_pos q N
  have hsupp : ∀ ξ : ℤ, 4 * stageNu q N < |(ξ : ℝ)| →
      realFourierCoeff ((stageIncrement k q N a h hh).eval t) ξ = 0 := fun ξ hξ ↦
    stageIncrement_coeff_eq_zero_of_gt k q N a h hh t
      ((two_mul_nu_add_muSqrt_le_four_nu q N).trans_lt hξ)
  obtain ⟨hmem, hbern⟩ := dotSobolevNorm_le_of_freq_bound
    (continuous_st_eval _ t) (by positivity) hα hsupp
  refine ⟨hmem, hbern.trans ?_⟩
  have hL2 : (eLpNorm ((stageIncrement k q N a h hh).eval t) 2 circleMeasure).toReal ≤
      C * Ma * Mh * stageLam q N ^ ((1 - epsParam (q + 1)) * ((1 : ℝ) / (k : ℝ) - 1 / 2)) := by
    have h2' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hLp q N a hMa ha h hh hMh hhM (p := 2) (by norm_num) t ht)
    rwa [ENNReal.toReal_ofReal (by positivity), show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h2'
  refine (mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg (by positivity) α)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hnuP.le, ← stageLam_rpow_gammaParam q N,
    ← Real.rpow_mul hlamP.le, gammaParam_def]
  have hcomb : stageLam q N ^ ((1 + epsParam (q + 1)) * α) *
      stageLam q N ^ ((1 - epsParam (q + 1)) * ((1 : ℝ) / (k : ℝ) - 1 / 2)) =
      stageLam q N ^ ((1 + epsParam (q + 1)) * α -
        (1 - epsParam (q + 1)) * ((1 : ℝ) / 2 - 1 / (k : ℝ))) := by
    rw [← Real.rpow_add hlamP]; congr 1; ring
  linear_combination C * Ma * Mh * (4 : ℝ) ^ α * hcomb

/-- Diagonal Sobolev target exponent
$\alpha_q = \frac{1 - 2\epsilon_{q+1}}{1 + \epsilon_{q+1}}(\frac{1}{2} - \frac{1}{k})$,
strictly positive for $k \ge 3$ and $q \ge 1$ and tending to $\frac{1}{2} - \frac{1}{k}$. -/
def sobolevTargetExp (k q : ℕ) : ℝ :=
  ((1 - 2 * epsParam (q + 1)) / (1 + epsParam (q + 1))) * ((1 : ℝ) / 2 - 1 / (k : ℝ))
theorem sobolevTargetExp_def (k q : ℕ) :
    sobolevTargetExp k q =
      ((1 - 2 * epsParam (q + 1)) / (1 + epsParam (q + 1))) * ((1 : ℝ) / 2 - 1 / (k : ℝ)) := by rfl

theorem sobolevTargetExp_pos {k q : ℕ} (hk : 3 ≤ k) (hq : 1 ≤ q) : 0 < sobolevTargetExp k q := by
  rw [sobolevTargetExp_def]
  have hs : (0 : ℝ) < (1 : ℝ) / 2 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
    linarith
  exact mul_pos (div_pos (by linarith [epsParam_succ_le_quarter hq])
    (by linarith [epsParam_pos (q + 1)])) hs

theorem tendsto_sobolevTargetExp (k : ℕ) :
    Tendsto (sobolevTargetExp k) atTop (𝓝 ((1 : ℝ) / 2 - 1 / (k : ℝ))) := by
  have heps : Tendsto (fun q : ℕ ↦ epsParam (q + 1)) atTop (𝓝 0) :=
    tendsto_epsParam.comp (tendsto_add_atTop_nat 1)
  have hnum : Tendsto (fun q : ℕ ↦ 1 - 2 * epsParam (q + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (heps.const_mul 2)
  have hden : Tendsto (fun q : ℕ ↦ 1 + epsParam (q + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add heps
  rw [show sobolevTargetExp k = fun q : ℕ ↦
    ((1 - 2 * epsParam (q + 1)) / (1 + epsParam (q + 1))) * ((1 : ℝ) / 2 - 1 / (k : ℝ)) from rfl]
  simpa using (hnum.div hden one_ne_zero).mul_const ((1 : ℝ) / 2 - 1 / (k : ℝ))

theorem exists_q0_sobolevTargetExp_ge {k : ℕ} {α : ℝ} (hα : α < (1 : ℝ) / 2 - 1 / (k : ℝ)) :
    ∃ q₀ ≥ 1, ∀ q ≥ q₀, α ≤ sobolevTargetExp k q := by
  obtain ⟨q₀, hq₀⟩ := Filter.eventually_atTop.1
    ((eventually_ge_atTop 1).and ((tendsto_sobolevTargetExp k).eventually (Ioi_mem_nhds hα)))
  exact ⟨max q₀ 1, le_max_right _ _, fun q hq ↦ (hq₀ q ((le_max_left _ _).trans hq)).2.le⟩

/-- Item 3 single-stage $\dot{H}^\alpha$ threshold (L1294–1330): for $k \ge 3$, $q \ge 1$, and
$\varepsilon > 0$, choosing `N` large enough forces
$\|w_{q+1}(t)\|_{\dot{H}^\alpha} \le \varepsilon$ simultaneously for all
$\alpha \in [0, \alpha_q]$ and all $t \in [0, 1]$. -/
theorem exists_N_stageIncrement_dotSobolev_le {k q : ℕ} (hk : 3 ≤ k) (hq : 1 ≤ q)
    (a : SmoothSpacetimeFun) {Ma : ℝ} (hMa : 0 ≤ Ma)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |a.eval t x| ≤ Ma)
    {Mh : ℝ} (hMh : 0 ≤ Mh) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ Mh) →
      ∀ α ∈ Set.Icc (0 : ℝ) (sobolevTargetExp k q), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dotSobolevNorm α (realFourierCoeff ((stageIncrement k q N a h hh).eval t)) ≤ ε := by
  obtain ⟨C, hC, hsob⟩ := stageIncrement_dotSobolev_le k
  have hs : (0 : ℝ) < (1 : ℝ) / 2 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
    linarith
  have hden : 0 < 1 + epsParam (q + 1) := by linarith [epsParam_pos (q + 1)]
  have hexp_eq : (1 + epsParam (q + 1)) * sobolevTargetExp k q -
      (1 - epsParam (q + 1)) * ((1 : ℝ) / 2 - 1 / (k : ℝ)) =
      -epsParam (q + 1) * ((1 : ℝ) / 2 - 1 / (k : ℝ)) := by
    rw [sobolevTargetExp_def]; field_simp [hden.ne']; ring
  obtain ⟨L, _, hL⟩ := rpow_neg_le_of_base_ge
    (B := C * Ma * Mh * (4 : ℝ) ^ (sobolevTargetExp k q)) (by positivity)
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (epsParam_pos (q + 1))) hs) hε
  obtain ⟨N₀, hN₀⟩ := exists_N_stageLam_gt q L
  refine ⟨N₀, fun N hN h hh hhM α hα t ht ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := hsob q N a hMa ha h hh hMh hhM (sobolevTargetExp_pos hk hq).le t ht
  rw [hexp_eq] at hle
  exact (dotSobolevNorm_mono hα.2 hmem).trans (hle.trans (hL (stageLam q N) (hN₀ N hN).le))

/-- Item 3 $C_t^0 L_x^1$ lower bound step (L1333–1365). -/
theorem item3_L1_lower_step {u w : SmoothSpacetimeFun} {δ : ℝ} {q : ℕ}
    (hu : ∃ t ∈ Set.Icc (0 : ℝ) 1,
      δ * (1 + (2 : ℝ) ^ (-(q : ℤ))) < ∫ x : UnitCircle, |u.eval t x| ∂circleMeasure)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ x : UnitCircle, |w.eval t x| ∂circleMeasure ≤ δ * (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ))) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      δ * (1 + (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ))) <
        ∫ x : UnitCircle, |(u.add w).eval t x| ∂circleMeasure := by
  obtain ⟨t, ht, hut⟩ := hu
  refine ⟨t, ht, ?_⟩
  have hint_abs : ∀ f : SmoothSpacetimeFun,
      Integrable (fun x : UnitCircle ↦ |f.eval t x|) circleMeasure := fun f ↦
    (continuous_st_eval f t).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  have htri : ∫ x : UnitCircle, |u.eval t x| ∂circleMeasure ≤
      (∫ x : UnitCircle, |(u.add w).eval t x| ∂circleMeasure) +
        ∫ x : UnitCircle, |w.eval t x| ∂circleMeasure := by
    rw [← integral_add (hint_abs (u.add w)) (hint_abs w)]
    refine integral_mono (hint_abs u) ((hint_abs (u.add w)).add (hint_abs w)) fun x ↦ ?_
    simpa [SmoothSpacetimeFun.add_eval, abs_neg] using
      abs_add_le ((u.add w).eval t x) (-(w.eval t x))
  have htwo := two_zpow_pred_eq (-(q : ℤ))
  rw [show (-(q : ℤ) - 1 : ℤ) = -((q + 1 : ℕ) : ℤ) by omega] at htwo
  rw [htwo] at hut; linarith [hw t ht]

/-- `eLpNorm` version of `item3_L1_lower_step` (Item 3, L1333–1365). -/
theorem item3_eLpNorm_one_lower_step {u w : SmoothSpacetimeFun} {δ : ℝ} {q : ℕ}
    (hu : ∃ t ∈ Set.Icc (0 : ℝ) 1,
      δ * (1 + (2 : ℝ) ^ (-(q : ℤ))) < (eLpNorm (u.eval t) 1 circleMeasure).toReal)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (eLpNorm (w.eval t) 1 circleMeasure).toReal ≤ δ * (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ))) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      δ * (1 + (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ))) <
        (eLpNorm ((u.add w).eval t) 1 circleMeasure).toReal := by
  have hL1 : ∀ (f : SmoothSpacetimeFun) (t : ℝ),
      (eLpNorm (f.eval t) 1 circleMeasure).toReal =
        ∫ x : UnitCircle, |f.eval t x| ∂circleMeasure := fun f t ↦ by
    have hint := integrable_st_eval f t
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [Real.norm_eq_abs]
  simp_rw [hL1] at hu hw ⊢; exact item3_L1_lower_step hu hw

end Papers.arxiv_2606_06916
