module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-En Tsai, Ilyas Fatkhullin, Liang
   Zhang, Niao He, "Lower Bounds for Anytime Acceleration of Gradient Descent",
   arXiv:2607.02053, https://arxiv.org/abs/2607.02053. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02053.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2607_02053.AsymmetricHuber
import Papers.arxiv_2607_02053.HelperLemmas
import Papers.arxiv_2607_02053.Quadratic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Section 5: Necessary Conditions and Chebyshev Tightness

Formalization under standard Lean axioms of Sections 5.1--5.3
(`discussion.tex`) of arXiv:2607.02053:
1. **Section 5.1**: For any positive schedule $\eta$ with $R_n(\eta) = O(n^{-4/3})$, the
   record-stepsize set $\mathcal{N} = \{n \ge 1 : \eta_n = \max_{k \in [n]} \eta_k\}$ is infinite,
   $\eta_{1:n} = \Omega(n^{4/3})$ for all $n \ge 1$, and $\eta_n = \Theta_{\mathcal{N}}(n^{2/3})$
   and $\eta_{1:n} = \Theta_{\mathcal{N}}(n^{4/3})$ along $\mathcal{N}$.
2. **Section 5.2**: Chebyshev stepsizes $\gamma_{n,k} = (\sin(\frac{n-k+1}{2n+1}\pi))^{-2}$ satisfy
   $1 < \gamma_{n,k}$, strict monotonicity in $k$, exact rate $Q_n(\eta) = (2n+1)^{-2}$ under
   set-equality on $[1,n]$, repaired bound $N_n(t) \ge \frac{2n+1}{\pi\sqrt{t}} - 1$ for
   $t \ge 1$, and a counterexample at $n = 1, t = 1/100$ for $0 < t < 1$.
3. **Section 5.3**: Alternating permutation schedules `altChebyshevSchedule` (positive tail `1`)
   and `altChebyshevScheduleZeroTail` (zero tail `0`), achieving
   $Q_n(\eta^{(n)}) = (2n+1)^{-2} = O(n^{-2})$.

## Main declarations

- **5.1**: `exists_const_mul_rpow_le_stepSum_of_fnRate_isBigO`,
  `exists_const_mul_rpow_le_step_of_fnRate_isBigO`,
  `exists_step_le_const_mul_rpow_of_fnRate_isBigO`,
  `exists_stepSum_le_const_mul_rpow_of_fnRate_isBigO`, `infinite_maxStep_indices_of_fnRate_isBigO`,
  `neBot_atTop_inf_principal_maxStep_of_fnRate_isBigO`, `step_isTheta_rpow_of_fnRate_isBigO`,
  `stepSum_isTheta_rpow_of_fnRate_isBigO`, `necessary_conditions_of_fnRate_isBigO`.
- **5.2**: `chebyshevStep`, `chebyshevStep_def`, `chebyshevStep_eq_zpow`, `one_lt_chebyshevStep`,
  `chebyshevStep_pos`, `chebyshevStep_strictMonoOn`, `chebyshevStep_injOn`,
  `quadPolyFun_eq_of_image_eq`, `quadRate_eq_of_image_eq`, `largeStepCount_eq_of_image_eq`,
  `quadRate_chebyshevStep`, `quadRate_eq_of_image_eq_chebyshevStep`,
  `largeStepCount_eq_self_of_image_eq_chebyshevStep_of_le_one`,
  `largeStepCount_ge_of_image_eq_chebyshevStep`, `not_forall_pos_largeStepCount_ge_chebyshevStep`.
- **5.3**: `altChebyshevIndex`, `altChebyshevIndex_def`, `altChebyshevIndex_bijOn`,
  `altChebyshevIndex_mid`, `altChebyshevIndex_four_values`, `altChebyshevIndex_five_values`,
  `altChebyshevSchedule`, `altChebyshevSchedule_def`, `isPosSchedule_altChebyshevSchedule`,
  `altChebyshevSchedule_image_eq`, `altChebyshevSchedule_mid_eq_stepMax`,
  `quadRate_altChebyshevSchedule`, `quadRate_altChebyshevSchedule_isBigO`,
  `altChebyshevScheduleZeroTail`, `altChebyshevScheduleZeroTail_def`,
  `altChebyshevScheduleZeroTail_image_eq`, `quadRate_altChebyshevScheduleZeroTail`,
  `quadRate_altChebyshevScheduleZeroTail_isBigO`.

## Source correspondence

Read against `discussion.tex`: Section 5.1 (lines 6--27),
`\label{sec:tightness_of_number_bound}` / `\label{eq:chebyshev_stepsizes}` (lines 29--62), and
`\label{sec:non_anytime_rate}` / `\label{eq:permutation}` (lines 66--98).

## Formalization Notes

1. `discussion.tex` l. 58 (`sec:tightness_of_number_bound`) states
   $N_n(t) \ge \frac{2n+1}{\pi\sqrt{t}} - 1$ for all $t > 0$, whereas the $\arcsin(1/\sqrt{t})$ step
   on l. 52 requires $t \ge 1$; for $0 < t < 1$, $N_n(t) = n$ is bounded while the RHS diverges as
   $t \to 0^+$ (refuted at $n = 1, t = 1/100$ in `not_forall_pos_largeStepCount_ge_chebyshevStep`;
   repaired for $t \ge 1$ in `largeStepCount_ge_of_image_eq_chebyshevStep`).
2. `discussion.tex` ll. 87--90 transpose the "for odd $n$" and
   "for even $n$" labels relative to l. 83 and endpoint parities
   ($1, \dots, n-1, n, n-2, \dots, 2$ requires $n$ even; $2, \dots, n-1, n, n-2, \dots, 1$
   requires $n$ odd). Line 85 writes $\schedule^{(n)} \in (0, \infty)^{\N}$ while l. 92 sets tail
   terms past $n$ to $0$; both `altChebyshevSchedule` (positive tail `1`) and
   `altChebyshevScheduleZeroTail` (zero tail `0`) satisfy $Q_n(\eta^{(n)}) = (2n+1)^{-2}$.
-/

public section

open Set
open scoped BigOperators Polynomial

namespace Papers.arxiv_2607_02053

/-! ### 1. Necessary conditions for `fnRate η n = O(n^{-4/3})` (Section 5.1) -/

section NecessaryConditions

private lemma log_le_three_rpow {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ 3 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ))
  rw [Real.log_rpow hn_pos] at hlog; linarith

private lemma sqrt_rpow_two_thirds {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt ((n : ℝ) ^ (2 / 3 : ℝ)) = (n : ℝ) ^ (1 / 3 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num

private lemma mul_rpow_one_third {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (4 / 3 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; norm_num

private lemma rpow_cube_root_le {K : ℝ} {n N : ℕ} (hK : 0 ≤ K) (hN : K ^ 3 ≤ (N : ℝ))
    (hge : N ≤ n) : K ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
  have h := Real.rpow_le_rpow (by positivity)
    (hN.trans (by exact_mod_cast hge : (N : ℝ) ≤ n)) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rwa [show (K ^ 3) ^ (1 / 3 : ℝ) = K by
    rw [← Real.rpow_natCast K 3, ← Real.rpow_mul hK]; norm_num] at h

private lemma fnRate_le_const_mul_rpow {η : ℕ → ℝ}
    (hR : (fun n : ℕ ↦ fnRate η n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ)))) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → fnRate η n ≤ B * (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
  obtain ⟨B₀, hB₀⟩ := hR.bound; rw [Filter.eventually_atTop] at hB₀; obtain ⟨N₀, hN₀⟩ := hB₀
  let N₁ : ℕ := max 1 N₀
  have hne : (Finset.Icc 1 N₁).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, le_max_left 1 N₀⟩⟩
  let B : ℝ := max 1 (max B₀ ((Finset.Icc 1 N₁).sup' hne
    fun k ↦ fnRate η k * (k : ℝ) ^ (4 / 3 : ℝ)))
  refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr_nn : 0 ≤ (n : ℝ) ^ (-(4 / 3 : ℝ)) := Real.rpow_nonneg hn_pos.le _
  rcases le_or_gt N₁ n with hge | hlt
  · have hb := hN₀ n ((le_max_right 1 N₀).trans hge)
    rw [Real.norm_of_nonneg (fnRate_nonneg η n), Real.norm_of_nonneg hr_nn] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hr_nn)
  · have hB_ge : fnRate η n * (n : ℝ) ^ (4 / 3 : ℝ) ≤ B :=
      (Finset.le_sup' (fun k ↦ fnRate η k * (k : ℝ) ^ (4 / 3 : ℝ))
        (Finset.mem_Icc.2 ⟨hn, hlt.le⟩)).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hmul := mul_le_mul_of_nonneg_right hB_ge hr_nn
    rwa [mul_assoc, show (n : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ)) = 1 by
      rw [← Real.rpow_add hn_pos]; norm_num, mul_one] at hmul

private lemma quadRate_isBigO_one {η : ℕ → ℝ}
    (hR : (fun n : ℕ ↦ fnRate η n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ)))) :
    (fun n : ℕ ↦ quadRate η n) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨B, hB_pos, hB⟩ := fnRate_le_const_mul_rpow hR
  refine Asymptotics.isBigO_iff.2 ⟨B, Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
  have hr_le : (n : ℝ) ^ (-(4 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
  have hq : quadRate η n ≤ B * 1 := by
    have h1 := (quadRate_le_fnRate η n).trans (hB n hn); nlinarith [h1, hB_pos]
  rwa [Real.norm_of_nonneg (quadRate_nonneg η n), norm_one]

/-- Lower bound on the prefix sum of stepsizes: if `η` is positive and `fnRate η n = O(n^{-4/3})`,
then there exists `c₁ > 0` such that `c₁ * n ^ (4 / 3) ≤ stepSum η 1 n` for all `n ≥ 1`. -/
theorem exists_const_mul_rpow_le_stepSum_of_fnRate_isBigO {η : ℕ → ℝ} (hη : IsPosSchedule η)
    (hR : (fun n : ℕ ↦ fnRate η n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ)))) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ^ (4 / 3 : ℝ) ≤ stepSum η 1 n := by
  obtain ⟨B, hB_pos, hB⟩ := fnRate_le_const_mul_rpow hR
  let N₂ : ℕ := max 1 (Nat.ceil (8 * B))
  have hN₂_ge : 8 * B ≤ (N₂ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hne : (Finset.Icc 1 N₂).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, le_max_left 1 _⟩⟩
  let cfin : ℝ := (Finset.Icc 1 N₂).inf' hne (fun k ↦ stepSum η 1 k / (k : ℝ) ^ (4 / 3 : ℝ))
  have hcfin_pos : 0 < cfin := (Finset.lt_inf'_iff _).2 fun k hk ↦ div_pos
    (stepSum_pos hη le_rfl (Finset.mem_Icc.1 hk).1)
    (Real.rpow_pos_of_pos (by exact_mod_cast (Finset.mem_Icc.1 hk).1) _)
  let c₁ : ℝ := min (1 / (16 * B)) cfin
  refine ⟨c₁, lt_min (by positivity) hcfin_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr_pos : 0 < (n : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  rcases le_or_gt N₂ n with hge | hlt
  · have hn_le : (n : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hn) (by norm_num : (1 : ℝ) ≤ 4 / 3)
    have h8B_le : 8 * B ≤ (n : ℝ) ^ (4 / 3 : ℝ) :=
      hN₂_ge.trans ((by exact_mod_cast hge : (N₂ : ℝ) ≤ n).trans hn_le)
    have hcomb := (one_div_four_mul_stepSum_le_quadRate hη n).trans
      ((quadRate_le_fnRate η n).trans (hB n hn))
    have hden : 0 < 4 * (1 + 2 * stepSum η 1 n) := by linarith [stepSum_nonneg hη le_rfl n]
    rw [Real.rpow_neg hn_pos.le, one_div, inv_le_iff_one_le_mul₀ hden] at hcomb
    have hmul := mul_le_mul_of_nonneg_left hcomb hr_pos.le
    rw [mul_one, show (n : ℝ) ^ (4 / 3 : ℝ) * (B * ((n : ℝ) ^ (4 / 3 : ℝ))⁻¹ *
        (4 * (1 + 2 * stepSum η 1 n))) = 4 * B * (1 + 2 * stepSum η 1 n) by
      field_simp [hr_pos.ne']] at hmul
    have hdiv : (n : ℝ) ^ (4 / 3 : ℝ) / (4 * B) ≤ 1 + 2 * stepSum η 1 n := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hge2 : 2 ≤ (n : ℝ) ^ (4 / 3 : ℝ) / (4 * B) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hS_lb : (1 / (16 * B)) * (n : ℝ) ^ (4 / 3 : ℝ) ≤ stepSum η 1 n := by
      linarith [show (n : ℝ) ^ (4 / 3 : ℝ) / (8 * B) = (n : ℝ) ^ (4 / 3 : ℝ) / (4 * B) / 2 by ring,
        show (n : ℝ) ^ (4 / 3 : ℝ) / (8 * B) =
          2 * ((1 / (16 * B)) * (n : ℝ) ^ (4 / 3 : ℝ)) by ring]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hr_pos.le).trans hS_lb
  · exact (le_div_iff₀ hr_pos).1
      ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_Icc.2 ⟨hn, hlt.le⟩)))

/-- Lower bound on record-index stepsizes: if `η` is positive and `fnRate η n = O(n^{-4/3})`,
then there exists `c₂ > 0` such that `c₂ * n ^ (2 / 3) ≤ η n` whenever `1 ≤ n` and
`η n = stepMax η n`. -/
theorem exists_const_mul_rpow_le_step_of_fnRate_isBigO {η : ℕ → ℝ} (hη : IsPosSchedule η)
    (hR : (fun n : ℕ ↦ fnRate η n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ)))) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n : ℕ, 1 ≤ n → η n = stepMax η n → c₂ * (n : ℝ) ^ (2 / 3 : ℝ) ≤ η n := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_const_mul_rpow_le_stepSum_of_fnRate_isBigO hη hR
  obtain ⟨c₀, hc₀_pos, hc₀⟩ :=
    exists_const_stepSum_le_of_quadRate_isBigO hη (quadRate_isBigO_one hR)
  let ε : ℝ := (c₁ / (4 * c₀)) ^ 2
  have hε_pos : 0 < ε := by positivity
  have hsqrtε : c₀ * Real.sqrt ε = c₁ / 4 := by
    dsimp only [ε]; rw [Real.sqrt_sq (by positivity)]; field_simp [hc₀_pos.ne']
  let K : ℝ := max (12 * c₀ * ε / c₁) (4 * c₀ / c₁)
  let N₃ : ℕ := max 1 (Nat.ceil (K ^ 3))
  have hN₃_ge : K ^ 3 ≤ (N₃ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hne : (Finset.Icc 1 N₃).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, le_max_left 1 _⟩⟩
  let cfin : ℝ := (Finset.Icc 1 N₃).inf' hne (fun k ↦ η k / (k : ℝ) ^ (2 / 3 : ℝ))
  have hcfin_pos : 0 < cfin := (Finset.lt_inf'_iff _).2 fun k hk ↦ div_pos
    (hη k (Finset.mem_Icc.1 hk).1)
    (Real.rpow_pos_of_pos (by exact_mod_cast (Finset.mem_Icc.1 hk).1) _)
  let c₂ : ℝ := min ε cfin
  refine ⟨c₂, lt_min hε_pos hcfin_pos, fun n hn hmax ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr23_pos : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  rcases le_or_gt N₃ n with hge | hlt
  · have hstep_lb := hc₁ n hn
    have hstep_ub : stepSum η 1 n ≤
        c₀ * ((n : ℝ) * Real.sqrt (η n) + η n * Real.log (n : ℝ) + (n : ℝ)) := by
      have h := hc₀ n hn; rwa [← hmax] at h
    have hK_le := rpow_cube_root_le (le_max_of_le_right (by positivity) : 0 ≤ K) hN₃_ge hge
    have hr13_pos : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hlog_le := log_le_three_rpow hn
    have hr43_1 := mul_rpow_one_third hn
    have hr43_2 : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) =
        (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
    have hε_le : ε * (n : ℝ) ^ (2 / 3 : ℝ) ≤ η n := by
      by_contra! hlt_step
      have hsqrt_le : Real.sqrt (η n) ≤ Real.sqrt ε * (n : ℝ) ^ (1 / 3 : ℝ) := by
        have hs := Real.sqrt_le_sqrt hlt_step.le
        rwa [Real.sqrt_mul hε_pos.le, sqrt_rpow_two_thirds hn] at hs
      have hterm1 : c₀ * ((n : ℝ) * Real.sqrt (η n)) ≤ (c₁ / 4) * (n : ℝ) ^ (4 / 3 : ℝ) := by
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsqrt_le hn_pos.le) hc₀_pos.le
        linarith [show c₀ * ((n : ℝ) * (Real.sqrt ε * (n : ℝ) ^ (1 / 3 : ℝ))) =
          (c₁ / 4) * (n : ℝ) ^ (4 / 3 : ℝ) by rw [← hsqrtε, ← hr43_1]; ring]
      have hterm2 : c₀ * (η n * Real.log (n : ℝ)) ≤ (c₁ / 4) * (n : ℝ) ^ (4 / 3 : ℝ) := by
        have hη_pos := hη n hn
        have h12 := (le_max_left _ _).trans hK_le; rw [div_le_iff₀ hc₁_pos] at h12
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hlt_step.le hlog_le
          (Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)) (by positivity)) hc₀_pos.le
        have h2 := mul_le_mul_of_nonneg_right (show 3 * c₀ * ε ≤ (c₁ / 4) * (n : ℝ) ^ (1 / 3 : ℝ)
          by linarith) (mul_pos hr23_pos hr13_pos).le
        linarith [show c₀ * (ε * (n : ℝ) ^ (2 / 3 : ℝ) * (3 * (n : ℝ) ^ (1 / 3 : ℝ))) =
          3 * c₀ * ε * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) by ring,
          show (c₁ / 4) * (n : ℝ) ^ (1 / 3 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) =
            (c₁ / 4) * (n : ℝ) ^ (4 / 3 : ℝ) by rw [← hr43_2]; ring]
      have hterm3 : c₀ * (n : ℝ) ≤ (c₁ / 4) * (n : ℝ) ^ (4 / 3 : ℝ) := by
        have h4 := (le_max_right _ _).trans hK_le; rw [div_le_iff₀ hc₁_pos] at h4
        have h := mul_le_mul_of_nonneg_right (show c₀ ≤ (c₁ / 4) * (n : ℝ) ^ (1 / 3 : ℝ) by
          linarith) hn_pos.le
        linarith [show (c₁ / 4) * (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) =
          (c₁ / 4) * (n : ℝ) ^ (4 / 3 : ℝ) by rw [← hr43_1]; ring]
      have hr43_pos : 0 < c₁ * (n : ℝ) ^ (4 / 3 : ℝ) :=
        mul_pos hc₁_pos (Real.rpow_pos_of_pos hn_pos _)
      rw [mul_add, mul_add] at hstep_ub; linarith
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hr23_pos.le).trans hε_le
  · exact (le_div_iff₀ hr23_pos).1
      ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_Icc.2 ⟨hn, hlt.le⟩)))

/-- Upper bound on record-index stepsizes: if `η` is positive and `fnRate η n = O(n^{-4/3})`,
then there exists `C₂ > 0` such that `η n ≤ C₂ * n ^ (2 / 3)` whenever `1 ≤ n` and
`η n = stepMax η n`. -/
theorem exists_step_le_const_mul_rpow_of_fnRate_isBigO {η : ℕ → ℝ} (hη : IsPosSchedule η)
    (hR : (fun n : ℕ ↦ fnRate η n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ)))) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ n : ℕ, 1 ≤ n → η n = stepMax η n → η n ≤ C₂ * (n : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨B, hB_pos, hB⟩ := fnRate_le_const_mul_rpow hR
  obtain ⟨c₀, hc₀_pos, hc₀⟩ :=
    exists_const_stepSum_le_of_quadRate_isBigO hη (quadRate_isBigO_one hR)
  let K₁ : ℝ := c₀ * Real.sqrt B
  let K₂ : ℝ := 1 + Real.sqrt B + c₀ * Real.sqrt B
  let M : ℝ := 4 * (K₁ ^ 2 + K₂)
  have hK₁_pos : 0 < K₁ := mul_pos hc₀_pos (Real.sqrt_pos.2 hB_pos)
  let N₄ : ℕ := max 1 (Nat.ceil ((6 * K₁) ^ 3))
  have hN₄_ge : (6 * K₁) ^ 3 ≤ (N₄ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hne : (Finset.Icc 1 N₄).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, le_max_left 1 _⟩⟩
  let C₂ : ℝ := max M ((Finset.Icc 1 N₄).sup' hne fun k ↦ η k / (k : ℝ) ^ (2 / 3 : ℝ))
  refine ⟨C₂, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun n hn hmax ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr23_pos : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  rcases le_or_gt N₄ n with hge | hlt
  · have hη_pos := hη n hn
    have hsqrt_fn : Real.sqrt (fnRate η n) ≤ Real.sqrt B * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
      have hs := Real.sqrt_le_sqrt (hB n hn)
      have hsq : Real.sqrt ((n : ℝ) ^ (-(4 / 3 : ℝ))) = (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
      rwa [Real.sqrt_mul hB_pos.le, hsq] at hs
    have hsum_ub : stepSum η 1 n ≤
        c₀ * ((n : ℝ) * Real.sqrt (η n) + η n * Real.log (n : ℝ) + (n : ℝ)) := by
      have h := hc₀ n hn; rwa [← hmax] at h
    have hS_nn := stepSum_nonneg hη le_rfl (n - 1)
    have hsum_mono := stepSum_mono_right hη le_rfl (Nat.sub_le n 1)
    have h1S_nn : 0 ≤ 1 + stepSum η 1 n := by linarith
    have hmag1 : η n ≤ 1 + (1 + stepSum η 1 n) * (Real.sqrt B * (n : ℝ) ^ (-(2 / 3 : ℝ))) := by
      have h1 : 1 + stepSum η 1 (n - 1) ≤ 1 + stepSum η 1 n := by linarith
      exact (step_le_one_add_mul_sqrt_fnRate hη hn).trans (by gcongr)
    have hmag2 : η n ≤ 1 + Real.sqrt B * (n : ℝ) ^ (-(2 / 3 : ℝ)) +
        K₁ * ((n : ℝ) * Real.sqrt (η n) * (n : ℝ) ^ (-(2 / 3 : ℝ)) +
          η n * Real.log (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) +
          (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))) := by
      have hm := mul_le_mul_of_nonneg_right hsum_ub
        (show 0 ≤ Real.sqrt B * (n : ℝ) ^ (-(2 / 3 : ℝ)) by positivity)
      dsimp only [K₁] at *; linarith
    have hr13_eq : (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = (n : ℝ) ^ (1 / 3 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; norm_num
    have h1_le_13 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow h1n (by norm_num)
    have h13_le_23 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1n (by norm_num)
    have hK₁_le : 6 * K₁ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := rpow_cube_root_le (by positivity) hN₄_ge hge
    have hlog_prod :
        K₁ * (η n * Real.log (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))) ≤ (1 / 2 : ℝ) * η n := by
      have hrneg13 : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) =
          ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]; norm_num
      have h1 : Real.log (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 3 * ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
        calc Real.log (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))
            ≤ (3 * (n : ℝ) ^ (1 / 3 : ℝ)) * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
              gcongr; exact log_le_three_rpow hn
          _ = 3 * ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by rw [mul_assoc, hrneg13]
      have h2 : 3 * K₁ * ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]; linarith
      calc K₁ * (η n * Real.log (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)))
          = K₁ * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))) * η n := by ring
        _ ≤ K₁ * (3 * ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹) * η n := by gcongr
        _ = (3 * K₁ * ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹) * η n := by ring
        _ ≤ (1 / 2 : ℝ) * η n := by gcongr
    have hamgm : K₁ * ((n : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt (η n)) ≤
        K₁ ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) + (1 / 4 : ℝ) * η n := by
      have hsq_rpow : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num
      nlinarith [Real.sq_sqrt hη_pos.le,
        sq_nonneg (K₁ * (n : ℝ) ^ (1 / 3 : ℝ) - (1 / 2 : ℝ) * Real.sqrt (η n))]
    have hconst_le : 1 + Real.sqrt B * (n : ℝ) ^ (-(2 / 3 : ℝ)) + K₁ * (n : ℝ) ^ (1 / 3 : ℝ) ≤
        K₂ * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have h1 : 1 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := h1_le_13.trans h13_le_23
      have h2 : Real.sqrt B * (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤ Real.sqrt B * (n : ℝ) ^ (2 / 3 : ℝ) := by
        gcongr; norm_num
      have h3 : K₁ * (n : ℝ) ^ (1 / 3 : ℝ) ≤ K₁ * (n : ℝ) ^ (2 / 3 : ℝ) := by gcongr
      dsimp only [K₂]; linarith
    rw [show (n : ℝ) * Real.sqrt (η n) * (n : ℝ) ^ (-(2 / 3 : ℝ)) =
      (n : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt (η n) by rw [mul_right_comm, hr13_eq], hr13_eq] at hmag2
    have hη_le_M : η n ≤ M * (n : ℝ) ^ (2 / 3 : ℝ) := by dsimp only [M]; linarith
    exact hη_le_M.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr23_pos.le)
  · exact (div_le_iff₀ hr23_pos).1
      ((Finset.le_sup' (fun k ↦ η k / (k : ℝ) ^ (2 / 3 : ℝ))
        (Finset.mem_Icc.2 ⟨hn, hlt.le⟩)).trans (le_max_right _ _))

/-- Upper bound on prefix sums at record indices: if `η` is positive and `fnRate η n = O(n^{-4/3})`,
then there exists `C₁ > 0` such that `stepSum η 1 n ≤ C₁ * n ^ (4 / 3)` whenever `1 ≤ n` and
`η n = stepMax η n`. -/
theorem exists_stepSum_le_const_mul_rpow_of_fnRate_isBigO {η : ℕ → ℝ} (hη : IsPosSchedule η)
    (hR : (fun n : ℕ ↦ fnRate η n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ)))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ n : ℕ, 1 ≤ n → η n = stepMax η n → stepSum η 1 n ≤ C₁ * (n : ℝ) ^ (4 / 3 : ℝ) := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ :=
    exists_const_stepSum_le_of_quadRate_isBigO hη (quadRate_isBigO_one hR)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_step_le_const_mul_rpow_of_fnRate_isBigO hη hR
  let C₁ : ℝ := c₀ * (Real.sqrt C₂ + 3 * C₂ + 1)
  refine ⟨C₁, by positivity, fun n hn hmax ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum_ub : stepSum η 1 n ≤
      c₀ * ((n : ℝ) * Real.sqrt (η n) + η n * Real.log (n : ℝ) + (n : ℝ)) := by
    have h := hc₀ n hn; rwa [← hmax] at h
  have hsqrt_ub : Real.sqrt (η n) ≤ Real.sqrt C₂ * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hs := Real.sqrt_le_sqrt (hC₂ n hn hmax)
    rwa [Real.sqrt_mul hC₂_pos.le, sqrt_rpow_two_thirds hn] at hs
  have hr1_eq : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have h1_le_43 : (n : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1n (by norm_num : (1 : ℝ) ≤ 4 / 3)
  have hterm1 : (n : ℝ) * Real.sqrt (η n) ≤ Real.sqrt C₂ * (n : ℝ) ^ (4 / 3 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hsqrt_ub hn_pos.le
    linarith [show (n : ℝ) * (Real.sqrt C₂ * (n : ℝ) ^ (1 / 3 : ℝ)) =
      Real.sqrt C₂ * (n : ℝ) ^ (4 / 3 : ℝ) by rw [← mul_rpow_one_third hn]; ring]
  have hterm2 : η n * Real.log (n : ℝ) ≤ 3 * C₂ * (n : ℝ) ^ (4 / 3 : ℝ) := by
    have h := mul_le_mul (hC₂ n hn hmax) (log_le_three_rpow hn)
      (Real.log_nonneg h1n) (mul_pos hC₂_pos (Real.rpow_pos_of_pos hn_pos _)).le
    have h2 : 3 * C₂ * (n : ℝ) ≤ 3 * C₂ * (n : ℝ) ^ (4 / 3 : ℝ) := by gcongr
    have h3 : C₂ * (n : ℝ) ^ (2 / 3 : ℝ) * (3 * (n : ℝ) ^ (1 / 3 : ℝ)) =
        3 * C₂ * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
    rw [hr1_eq] at h3; linarith
  have hsum_inner : (n : ℝ) * Real.sqrt (η n) + η n * Real.log (n : ℝ) + (n : ℝ) ≤
      (Real.sqrt C₂ + 3 * C₂ + 1) * (n : ℝ) ^ (4 / 3 : ℝ) := by linarith
  calc stepSum η 1 n
      ≤ c₀ * ((n : ℝ) * Real.sqrt (η n) + η n * Real.log (n : ℝ) + (n : ℝ)) := hsum_ub
    _ ≤ c₀ * ((Real.sqrt C₂ + 3 * C₂ + 1) * (n : ℝ) ^ (4 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_inner hc₀_pos.le
    _ = C₁ * (n : ℝ) ^ (4 / 3 : ℝ) := by dsimp only [C₁]; ring

/-- If `η` is positive and `fnRate η n = O(n^{-4/3})`, then the record-stepsize index set
`{n : ℕ | 1 ≤ n ∧ η n = stepMax η n}` is infinite. -/
theorem infinite_maxStep_indices_of_fnRate_isBigO {η : ℕ → ℝ} (hη : IsPosSchedule η)
    (hR : (fun n : ℕ ↦ fnRate η n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ)))) :
    {n : ℕ | 1 ≤ n ∧ η n = stepMax η n}.Infinite := by
  obtain ⟨B, hB_pos, hB⟩ := fnRate_le_const_mul_rpow hR
  have ho : (fun n : ℕ ↦ quadRate η n) =o[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹)) := by
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ Filter.eventually_atTop.2
      ⟨max 1 (Nat.ceil ((B / c) ^ 3)), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hr_le := rpow_cube_root_le (by positivity) (Nat.le_ceil _) ((le_max_right 1 _).trans hn)
    have hB_le : B * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ c := by
      rw [Real.rpow_neg hn_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      have hmul := mul_le_mul_of_nonneg_left hr_le hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at hmul
    have hr43_eq : (n : ℝ) ^ (-(4 / 3 : ℝ)) = (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
    rw [Real.norm_of_nonneg (quadRate_nonneg η n), Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    calc quadRate η n ≤ B * (n : ℝ) ^ (-(4 / 3 : ℝ)) := (quadRate_le_fnRate η n).trans (hB n hn1)
      _ = B * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ)⁻¹ := by rw [hr43_eq]; ring
      _ ≤ c * (n : ℝ)⁻¹ := by gcongr
  rw [Set.infinite_iff_exists_gt]; intro N₀
  let M : ℝ := stepMax η (max 1 N₀)
  obtain ⟨n, hn_gt, hn_ge⟩ := ((frequently_lt_of_quadRate_isLittleO_inv hη ho M).and_eventually
    (Filter.eventually_ge_atTop (max 1 N₀))).exists
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn_ge
  obtain ⟨k, hk_mem, hk_eq⟩ := exists_eq_stepMax η hn1
  have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk_mem).1
  have hk_gt : max 1 N₀ < k := by
    by_contra! hk_le
    have h1 : η k ≤ M := le_stepMax (Finset.mem_Icc.2 ⟨hk1, hk_le⟩)
    have h2 : η n ≤ η k := hk_eq ▸ le_stepMax (Finset.mem_Icc.2 ⟨hn1, le_rfl⟩)
    linarith
  exact ⟨k, ⟨hk1, le_antisymm (le_stepMax (Finset.mem_Icc.2 ⟨hk1, le_rfl⟩))
    (hk_eq ▸ stepMax_mono η hk1 (Finset.mem_Icc.1 hk_mem).2)⟩,
    (le_max_right 1 N₀).trans_lt hk_gt⟩

/-- The filter `atTop` restricted to record-stepsize indices is nontrivial whenever `η` is
positive and `fnRate η n = O(n^{-4/3})`. -/
theorem neBot_atTop_inf_principal_maxStep_of_fnRate_isBigO {η : ℕ → ℝ} (hη : IsPosSchedule η)
    (hR : (fun n : ℕ ↦ fnRate η n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ)))) :
    Filter.NeBot (Filter.atTop ⊓ Filter.principal {n : ℕ | 1 ≤ n ∧ η n = stepMax η n}) := by
  rw [Filter.inf_principal_neBot_iff]; intro s hs
  rw [Filter.mem_atTop_sets] at hs; obtain ⟨N₀, hN₀⟩ := hs
  obtain ⟨n, hn_mem, hn_gt⟩ := (infinite_maxStep_indices_of_fnRate_isBigO hη hR).exists_gt N₀
  exact ⟨n, hN₀ n hn_gt.le, hn_mem⟩

private lemma isTheta_of_bounds_on_maxStep {η f : ℕ → ℝ} {p c C : ℝ}
    (hc : 0 < c) (hf_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n)
    (hlb : ∀ n : ℕ, 1 ≤ n → η n = stepMax η n → c * (n : ℝ) ^ p ≤ f n)
    (hub : ∀ n : ℕ, 1 ≤ n → η n = stepMax η n → f n ≤ C * (n : ℝ) ^ p) :
    f =Θ[Filter.atTop ⊓ Filter.principal {n : ℕ | 1 ≤ n ∧ η n = stepMax η n}]
      (fun n : ℕ ↦ (n : ℝ) ^ p) := by
  refine Asymptotics.IsBigO.antisymm (Asymptotics.isBigO_iff.2 ⟨C, ?_⟩)
    (Asymptotics.isBigO_iff.2 ⟨c⁻¹, ?_⟩)
  · filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with n ⟨hn1, hmax⟩
    rw [Real.norm_of_nonneg (hf_nn n hn1), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact hub n hn1 hmax
  · filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with n ⟨hn1, hmax⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_of_nonneg (hf_nn n hn1)]
    have hle := hlb n hn1 hmax
    have h1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h1

/-- Along the record-stepsize index set, `η n = Θ(n^{2/3})` whenever `η` is positive and
`fnRate η n = O(n^{-4/3})`. -/
theorem step_isTheta_rpow_of_fnRate_isBigO {η : ℕ → ℝ} (hη : IsPosSchedule η)
    (hR : (fun n : ℕ ↦ fnRate η n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ)))) :
    η =Θ[Filter.atTop ⊓ Filter.principal {n : ℕ | 1 ≤ n ∧ η n = stepMax η n}]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ)) := by
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := exists_const_mul_rpow_le_step_of_fnRate_isBigO hη hR
  obtain ⟨C₂, _, hC₂⟩ := exists_step_le_const_mul_rpow_of_fnRate_isBigO hη hR
  exact isTheta_of_bounds_on_maxStep hc₂_pos (fun n hn ↦ (hη n hn).le) hc₂ hC₂

/-- Along the record-stepsize index set, `stepSum η 1 n = Θ(n^{4/3})` whenever `η` is positive
and `fnRate η n = O(n^{-4/3})`. -/
theorem stepSum_isTheta_rpow_of_fnRate_isBigO {η : ℕ → ℝ} (hη : IsPosSchedule η)
    (hR : (fun n : ℕ ↦ fnRate η n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ)))) :
    (fun n : ℕ ↦ stepSum η 1 n) =Θ[Filter.atTop ⊓
        Filter.principal {n : ℕ | 1 ≤ n ∧ η n = stepMax η n}]
      (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ)) := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_const_mul_rpow_le_stepSum_of_fnRate_isBigO hη hR
  obtain ⟨C₁, _, hC₁⟩ := exists_stepSum_le_const_mul_rpow_of_fnRate_isBigO hη hR
  exact isTheta_of_bounds_on_maxStep hc₁_pos (fun n _ ↦ stepSum_nonneg hη le_rfl n)
    (fun n hn _ ↦ hc₁ n hn) hC₁

/-- Combined necessary conditions: if `η` is positive and `fnRate η n = O(n^{-4/3})`, then the
record-stepsize index set `{n : ℕ | 1 ≤ n ∧ η n = stepMax η n}` is infinite and there exist
positive constants witnessing `c₂ * n^(2/3) ≤ η n ≤ C₂ * n^(2/3)` and
`c₁ * n^(4/3) ≤ stepSum η 1 n ≤ C₁ * n^(4/3)` for every `n` in that set. -/
theorem necessary_conditions_of_fnRate_isBigO {η : ℕ → ℝ} (hη : IsPosSchedule η)
    (hR : (fun n : ℕ ↦ fnRate η n) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 3 : ℝ)))) :
    {n : ℕ | 1 ≤ n ∧ η n = stepMax η n}.Infinite ∧
      ∃ c₂ C₂ c₁ C₁ : ℝ, 0 < c₂ ∧ 0 < C₂ ∧ 0 < c₁ ∧ 0 < C₁ ∧
        ∀ n : ℕ, 1 ≤ n → η n = stepMax η n →
          c₂ * (n : ℝ) ^ (2 / 3 : ℝ) ≤ η n ∧ η n ≤ C₂ * (n : ℝ) ^ (2 / 3 : ℝ) ∧
          c₁ * (n : ℝ) ^ (4 / 3 : ℝ) ≤ stepSum η 1 n ∧
          stepSum η 1 n ≤ C₁ * (n : ℝ) ^ (4 / 3 : ℝ) := by
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := exists_const_mul_rpow_le_step_of_fnRate_isBigO hη hR
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_step_le_const_mul_rpow_of_fnRate_isBigO hη hR
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_const_mul_rpow_le_stepSum_of_fnRate_isBigO hη hR
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_stepSum_le_const_mul_rpow_of_fnRate_isBigO hη hR
  exact ⟨infinite_maxStep_indices_of_fnRate_isBigO hη hR, c₂, C₂, c₁, C₁, hc₂_pos, hC₂_pos,
    hc₁_pos, hC₁_pos, fun n hn hmax ↦ ⟨hc₂ n hn hmax, hC₂ n hn hmax, hc₁ n hn, hC₁ n hn hmax⟩⟩

end NecessaryConditions

/-! ### 2. Tightness of Lemma 2.2 via Chebyshev stepsizes (Section 5.2) -/

section ChebyshevTightness

/-- Chebyshev stepsize `(sin ((n - k + 1) / (2 * n + 1) * π))⁻¹ ^ 2`. -/
@[expose] noncomputable def chebyshevStep (n k : ℕ) : ℝ :=
  ((Real.sin (((n : ℝ) - (k : ℝ) + 1) / (2 * (n : ℝ) + 1) * Real.pi)) ^ 2)⁻¹

/-- Unfolding identity for `chebyshevStep`. -/
theorem chebyshevStep_def (n k : ℕ) : chebyshevStep n k =
    ((Real.sin (((n : ℝ) - (k : ℝ) + 1) / (2 * (n : ℝ) + 1) * Real.pi)) ^ 2)⁻¹ := rfl

/-- Integer-power `(-2 : ℤ)` form of `chebyshevStep n k` for `k ≤ n`. -/
theorem chebyshevStep_eq_zpow {n k : ℕ} (hk : k ≤ n) : chebyshevStep n k =
    (Real.sin (((n - k + 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1) * Real.pi)) ^ (-2 : ℤ) := by
  have hcast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_one]
  rw [chebyshevStep_def, zpow_neg, zpow_two, sq, hcast]

private lemma frac_pi_mem_Ioo {a n : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) :
    (a : ℝ) / (2 * (n : ℝ) + 1) * Real.pi ∈ Set.Ioo 0 (Real.pi / 2) := by
  have ha_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have han_r : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast han
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hfrac : (a : ℝ) / (2 * (n : ℝ) + 1) < 1 / 2 := by
    rw [div_lt_div_iff₀ hden_pos zero_lt_two]; linarith
  exact ⟨mul_pos (div_pos (by linarith) hden_pos) Real.pi_pos,
    by linarith [mul_lt_mul_of_pos_right hfrac Real.pi_pos]⟩

private lemma chebAngle_mem_Ioo {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    ((n : ℝ) - (k : ℝ) + 1) / (2 * (n : ℝ) + 1) * Real.pi ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
  have hkn : k ≤ n := (Finset.mem_Icc.1 hk).2
  simpa [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one] using
    frac_pi_mem_Ioo (by omega : 1 ≤ n - k + 1) (by omega : n - k + 1 ≤ n)

private lemma sin_mem_Ioo_of_angle_mem {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.sin θ ∧ Real.sin θ < 1 :=
  ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos])),
    (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2).trans_eq Real.sin_pi_div_two⟩

/-- For every `k ∈ [1, n]`, `1 < chebyshevStep n k`. -/
theorem one_lt_chebyshevStep {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) : 1 < chebyshevStep n k := by
  obtain ⟨hpos, hlt⟩ := sin_mem_Ioo_of_angle_mem (chebAngle_mem_Ioo hk)
  rw [chebyshevStep_def]; exact one_lt_inv_iff₀.2 ⟨sq_pos_of_pos hpos, by nlinarith⟩

/-- For every `k ∈ [1, n]`, `0 < chebyshevStep n k`. -/
theorem chebyshevStep_pos {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) : 0 < chebyshevStep n k :=
  zero_lt_one.trans (one_lt_chebyshevStep hk)

/-- The Chebyshev stepsizes `k ↦ chebyshevStep n k` are strictly increasing on `[1, n]`. -/
theorem chebyshevStep_strictMonoOn (n : ℕ) : StrictMonoOn (chebyshevStep n) (Set.Icc 1 n) := by
  intro k₁ hk₁ k₂ hk₂ hklt
  have h1 := chebAngle_mem_Ioo (Finset.mem_Icc.2 hk₁)
  have h2 := chebAngle_mem_Ioo (Finset.mem_Icc.2 hk₂)
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hklt_r : (k₁ : ℝ) < (k₂ : ℝ) := by exact_mod_cast hklt
  have hang_lt : ((n : ℝ) - (k₂ : ℝ) + 1) / (2 * (n : ℝ) + 1) * Real.pi <
      ((n : ℝ) - (k₁ : ℝ) + 1) / (2 * (n : ℝ) + 1) * Real.pi := by gcongr
  have hsin₂_pos := (sin_mem_Ioo_of_angle_mem h2).1
  have hsin_lt := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, h2.1], h2.2.le⟩
    ⟨by linarith [Real.pi_pos, h1.1], h1.2.le⟩ hang_lt
  rw [chebyshevStep_def, chebyshevStep_def]
  exact inv_strictAnti₀ (sq_pos_of_pos hsin₂_pos) (by nlinarith)

/-- Injectivity of `k ↦ chebyshevStep n k` on `[1, n]`. -/
theorem chebyshevStep_injOn (n : ℕ) : Set.InjOn (chebyshevStep n) (Set.Icc 1 n) :=
  (chebyshevStep_strictMonoOn n).injOn

private lemma finset_image_eq_and_injOn_of_set_image_eq {η₁ η₂ : ℕ → ℝ} {n : ℕ}
    (hinj : Set.InjOn η₂ (Set.Icc 1 n)) (himg : η₁ '' Set.Icc 1 n = η₂ '' Set.Icc 1 n) :
    (Finset.Icc 1 n).image η₁ = (Finset.Icc 1 n).image η₂ ∧
      Set.InjOn η₁ (Finset.Icc 1 n) := by
  have hfin : (Finset.Icc 1 n).image η₁ = (Finset.Icc 1 n).image η₂ := by
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image, Finset.coe_Icc]; exact himg
  have hcard : ((Finset.Icc 1 n).image η₁).card = (Finset.Icc 1 n).card := by
    rw [hfin, Finset.card_image_of_injOn (by simpa [Finset.coe_Icc] using hinj)]
  exact ⟨hfin, by simpa [Finset.coe_Icc] using (Finset.card_image_iff.1 hcard)⟩

/-- Permutation invariance of `quadPolyFun` whenever two schedules have the same image on
`Set.Icc 1 n` and `η₂` is injective on `Set.Icc 1 n`. -/
theorem quadPolyFun_eq_of_image_eq {η₁ η₂ : ℕ → ℝ} {n : ℕ}
    (hinj : Set.InjOn η₂ (Set.Icc 1 n)) (himg : η₁ '' Set.Icc 1 n = η₂ '' Set.Icc 1 n) :
    quadPolyFun η₁ n = quadPolyFun η₂ n := by
  obtain ⟨hfin, hinj₁⟩ := finset_image_eq_and_injOn_of_set_image_eq hinj himg
  have hinj₂ : Set.InjOn η₂ (Finset.Icc 1 n) := by simpa [Finset.coe_Icc] using hinj
  ext lam; rw [quadPolyFun_def, quadPolyFun_def]; congr 1
  calc ∏ k ∈ Finset.Icc 1 n, (1 - η₁ k * lam) ^ 2
      = ∏ x ∈ (Finset.Icc 1 n).image η₁, (1 - x * lam) ^ 2 :=
        (Finset.prod_image (f := fun x ↦ (1 - x * lam) ^ 2)
          fun _ hx _ hy h ↦ hinj₁ hx hy h).symm
    _ = ∏ x ∈ (Finset.Icc 1 n).image η₂, (1 - x * lam) ^ 2 := by rw [hfin]
    _ = ∏ k ∈ Finset.Icc 1 n, (1 - η₂ k * lam) ^ 2 :=
        Finset.prod_image fun _ hx _ hy h ↦ hinj₂ hx hy h

/-- Permutation invariance of `quadRate` whenever two schedules have the same image on
`Set.Icc 1 n` and `η₂` is injective on `Set.Icc 1 n`. -/
theorem quadRate_eq_of_image_eq {η₁ η₂ : ℕ → ℝ} {n : ℕ}
    (hinj : Set.InjOn η₂ (Set.Icc 1 n)) (himg : η₁ '' Set.Icc 1 n = η₂ '' Set.Icc 1 n) :
    quadRate η₁ n = quadRate η₂ n := by
  rw [quadRate_def, quadRate_def, quadPolyFun_eq_of_image_eq hinj himg]

/-- Permutation invariance of `largeStepCount` whenever two schedules have the same image on
`Set.Icc 1 n` and `η₂` is injective on `Set.Icc 1 n`. -/
theorem largeStepCount_eq_of_image_eq {η₁ η₂ : ℕ → ℝ} {n : ℕ}
    (hinj : Set.InjOn η₂ (Set.Icc 1 n)) (himg : η₁ '' Set.Icc 1 n = η₂ '' Set.Icc 1 n) (t : ℝ) :
    largeStepCount η₁ n t = largeStepCount η₂ n t := by
  obtain ⟨hfin, hinj₁⟩ := finset_image_eq_and_injOn_of_set_image_eq hinj himg
  have hcard : ∀ (η : ℕ → ℝ), Set.InjOn η (Finset.Icc 1 n) →
      ((Finset.Icc 1 n).filter (fun k ↦ t < η k)).card =
        (((Finset.Icc 1 n).image η).filter (fun x ↦ t < x)).card := fun η hη ↦ by
    have heq : ((Finset.Icc 1 n).filter (fun k ↦ t < η k)).image η =
        ((Finset.Icc 1 n).image η).filter (fun x ↦ t < x) := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨k, ⟨a, b⟩, h⟩ ↦ ⟨⟨k, a, h⟩, h ▸ b⟩, fun ⟨⟨k, a, h⟩, b⟩ ↦ ⟨k, ⟨a, h ▸ b⟩, h⟩⟩
    rw [← heq, Finset.card_image_of_injOn
      (fun a ha b hb h ↦ hη (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 h)]
  rw [largeStepCount_def, largeStepCount_def, hcard η₁ hinj₁,
    hcard η₂ (by simpa [Finset.coe_Icc] using hinj), hfin]

private noncomputable def chebRoot (n k : ℕ) : ℝ :=
  Real.sin ((k : ℝ) / (2 * (n : ℝ) + 1) * Real.pi)

private lemma chebRoot_mem_Ioo {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    0 < chebRoot n k ∧ chebRoot n k < 1 :=
  sin_mem_Ioo_of_angle_mem (frac_pi_mem_Ioo (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2)

private lemma chebRoot_injOn (n : ℕ) : Set.InjOn (chebRoot n) (Finset.Icc 1 n) := by
  intro k₁ hk₁ k₂ hk₂ heq
  have hmem : ∀ k ∈ Finset.Icc 1 n,
      (k : ℝ) / (2 * (n : ℝ) + 1) * Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro k hk
    have h := frac_pi_mem_Ioo (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
    exact ⟨by linarith [Real.pi_pos, h.1], h.2.le⟩
  have h1 := mul_right_cancel₀ Real.pi_pos.ne' (Real.injOn_sin (hmem k₁ hk₁) (hmem k₂ hk₂) heq)
  exact_mod_cast (show (k₁ : ℝ) = (k₂ : ℝ) by
    simpa [div_mul_cancel₀ _ (show (2 * (n : ℝ) + 1) ≠ 0 by positivity)] using
      congr_arg (· * (2 * (n : ℝ) + 1)) h1)

private lemma chebyshevStep_rev_eq {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    chebyshevStep n (n + 1 - k) = ((chebRoot n k) ^ 2)⁻¹ := by
  have hkn : k ≤ n := (Finset.mem_Icc.1 hk).2
  have hcast : (n : ℝ) - ((n + 1 - k : ℕ) : ℝ) + 1 = (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
  rw [chebyshevStep_def, hcast, chebRoot]

private lemma chebyshev_T_eval_chebRoot (n k : ℕ) :
    (Polynomial.Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)).eval (chebRoot n k) = 0 := by
  rw [chebRoot, ← Real.cos_pi_div_two_sub, Polynomial.Chebyshev.T_real_cos]
  have hang : ((2 * n + 1 : ℕ) : ℤ) * (Real.pi / 2 - (k : ℝ) / (2 * (n : ℝ) + 1) * Real.pi) =
      (((n : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2 := by
    push_cast; field_simp [show (2 * (n : ℝ) + 1) ≠ 0 by positivity]; ring
  rw [hang, Real.cos_add, Real.cos_pi_div_two, Real.sin_int_mul_pi, mul_zero, zero_mul, sub_zero]

private lemma prod_X_sub_C_dvd_of_forall_isRoot {s : Finset ℝ} {p : ℝ[X]}
    (hp : ∀ r ∈ s, p.IsRoot r) : (∏ r ∈ s, (Polynomial.X - Polynomial.C r)) ∣ p := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert a s has ih =>
    obtain ⟨q, hq⟩ := ih (fun r hr ↦ hp r (Finset.mem_insert_of_mem hr))
    have ha : p.IsRoot a := hp a (Finset.mem_insert_self a s)
    rw [Polynomial.IsRoot, hq, Polynomial.eval_mul, Polynomial.eval_prod] at ha
    have hne : ∏ r ∈ s, (Polynomial.X - Polynomial.C r).eval a ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro r hr
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      rintro rfl; exact has hr
    obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.2 ((mul_eq_zero.1 ha).resolve_left hne)
    exact ⟨q', by rw [Finset.prod_insert has, hq, hq']; ring⟩

private lemma monic_and_natDegree_prod_X_sub_C (s : Finset ℝ) :
    (∏ r ∈ s, (Polynomial.X - Polynomial.C r)).Monic ∧
      (∏ r ∈ s, (Polynomial.X - Polynomial.C r)).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
    have hlin : (Polynomial.X - Polynomial.C a : ℝ[X]).Monic := Polynomial.monic_X_sub_C a
    exact ⟨hlin.mul ih.1,
      by rw [hlin.natDegree_mul' ih.1.ne_zero, Polynomial.natDegree_X_sub_C, ih.2, add_comm]⟩

private lemma natDegree_prod_one_sub_C_mul_X_sq_le (s : Finset ℕ) (f : ℕ → ℝ) :
    (∏ k ∈ s, (1 - Polynomial.C (f k) * Polynomial.X ^ 2)).natDegree ≤ 2 * s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
    have hfac : (1 - Polynomial.C (f a) * Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
    exact (Polynomial.natDegree_mul_le).trans (by omega)

private lemma chebyshev_T_odd_eq_mul_prod (n : ℕ) :
    Polynomial.Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ) =
      Polynomial.C (((n : ℤ).negOnePow : ℝ) * (2 * (n : ℝ) + 1)) *
        (Polynomial.X * ∏ k ∈ Finset.Icc 1 n,
          (1 - Polynomial.C (chebyshevStep n k) * Polynomial.X ^ 2)) := by
  classical
  let P := Polynomial.Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)
  let Q : ℝ[X] := ∏ k ∈ Finset.Icc 1 n, (1 - Polynomial.C (chebyshevStep n k) * Polynomial.X ^ 2)
  let R : ℝ[X] := Polynomial.X * Q
  let c : ℝ := ((n : ℤ).negOnePow : ℝ) * (2 * (n : ℝ) + 1)
  let D : ℝ[X] := P - Polynomial.C c * R
  let sPos : Finset ℝ := (Finset.Icc 1 n).image (chebRoot n)
  let sNeg : Finset ℝ := (Finset.Icc 1 n).image (fun k ↦ -chebRoot n k)
  let roots : Finset ℝ := insert 0 (sPos ∪ sNeg)
  have hsPos_card : sPos.card = n := by
    rw [Finset.card_image_of_injOn (chebRoot_injOn n), Nat.card_Icc]; omega
  have hsNeg_card : sNeg.card = n := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h ↦ chebRoot_injOn n ha hb (neg_inj.1 h)),
      Nat.card_Icc]; omega
  have hdisj : Disjoint sPos sNeg := Finset.disjoint_left.2 fun x hx1 hx2 ↦ by
    rw [Finset.mem_image] at hx1 hx2; obtain ⟨k₁, hk₁, rfl⟩ := hx1; obtain ⟨k₂, hk₂, _⟩ := hx2
    linarith [(chebRoot_mem_Ioo hk₁).1, (chebRoot_mem_Ioo hk₂).1]
  have hzero_notMem : (0 : ℝ) ∉ sPos ∪ sNeg := fun h ↦ by
    rw [Finset.mem_union] at h; rcases h with hx | hx <;> rw [Finset.mem_image] at hx <;>
      obtain ⟨k, hk, _⟩ := hx <;> linarith [(chebRoot_mem_Ioo hk).1]
  have hroots_card : roots.card = 2 * n + 1 := by
    rw [Finset.card_insert_of_notMem hzero_notMem, Finset.card_union_of_disjoint hdisj,
      hsPos_card, hsNeg_card]; omega
  have hP_roots : ∀ r ∈ roots, P.IsRoot r := fun r hr ↦ by
    rw [Finset.mem_insert, Finset.mem_union] at hr; rcases hr with rfl | (hr | hr)
    · exact Polynomial.Chebyshev.T_eval_zero_of_odd ℝ ⟨n, by push_cast; ring⟩
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hr; exact chebyshev_T_eval_chebRoot n k
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hr
      rw [Polynomial.IsRoot, Polynomial.Chebyshev.T_eval_neg, chebyshev_T_eval_chebRoot, mul_zero]
  have hR_root_of_sq : ∀ {r : ℝ} {k : ℕ}, k ∈ Finset.Icc 1 n →
      r ^ 2 = (chebRoot n k) ^ 2 → R.IsRoot r := fun {r k} hk hrsq ↦ by
    have hrev : n + 1 - k ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc] at hk ⊢; omega
    have hfac : (1 - Polynomial.C (chebyshevStep n (n + 1 - k)) * Polynomial.X ^ 2).eval r =
        0 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [hrsq, chebyshevStep_rev_eq hk,
        inv_mul_cancel₀ (pow_ne_zero 2 (chebRoot_mem_Ioo hk).1.ne'), sub_self]
    rw [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_prod,
      Finset.prod_eq_zero hrev hfac, mul_zero]
  have hR_roots : ∀ r ∈ roots, R.IsRoot r := fun r hr ↦ by
    rw [Finset.mem_insert, Finset.mem_union] at hr; rcases hr with rfl | (hr | hr)
    · simp [R]
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hr; exact hR_root_of_sq hk rfl
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hr; exact hR_root_of_sq hk (neg_sq _)
  have hD_roots : ∀ r ∈ roots, D.IsRoot r := fun r hr ↦ by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      hP_roots r hr, hR_roots r hr, mul_zero, sub_zero]
  let W : ℝ[X] := ∏ r ∈ roots, (Polynomial.X - Polynomial.C r)
  obtain ⟨hW_monic, hW_deg⟩ := monic_and_natDegree_prod_X_sub_C roots
  have hW_deg' : W.natDegree = 2 * n + 1 := hW_deg.trans hroots_card
  have hD_deg : D.natDegree ≤ 2 * n + 1 := by
    have hP_deg : P.natDegree = 2 * n + 1 := by
      dsimp only [P]; rw [Polynomial.Chebyshev.natDegree_T]; omega
    have hQ_deg : Q.natDegree ≤ 2 * n := by
      simpa [Nat.card_Icc] using
        natDegree_prod_one_sub_C_mul_X_sq_le (Finset.Icc 1 n) (chebyshevStep n)
    have hR_deg : R.natDegree ≤ 2 * n + 1 := (Polynomial.natDegree_mul_le).trans (by simp; omega)
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le hP_deg.le ((Polynomial.natDegree_C_mul_le c R).trans hR_deg))
  have hD_deriv : D.derivative.eval 0 = 0 := by
    have hP_deriv : P.derivative.eval 0 = c := by
      dsimp only [P, c]; rw [Polynomial.Chebyshev.T_derivative_eq_U,
        show ((2 * n + 1 : ℕ) : ℤ) - 1 = 2 * (n : ℤ) by push_cast; ring,
        Polynomial.eval_mul, Polynomial.eval_intCast, Polynomial.Chebyshev.U_eval_two_mul_zero]
      push_cast; ring
    have hQ0 : Q.eval 0 = 1 := by
      dsimp only [Q]; rw [Polynomial.eval_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp
    have hR_deriv : R.derivative.eval 0 = 1 := by
      dsimp only [R]; rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero, hQ0]
    dsimp only [D]; rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, hP_deriv, hR_deriv, mul_one, sub_self]
  have hD_zero : D = 0 := by
    by_contra hD_ne
    have hW_dvd : W ∣ D := prod_X_sub_C_dvd_of_forall_isRoot hD_roots
    obtain ⟨A, hA⟩ := hW_dvd
    have hA_ne : A ≠ 0 := by rintro rfl; simp [hA] at hD_ne
    have hdeg_sum : W.natDegree + A.natDegree = D.natDegree :=
      hA ▸ (hW_monic.natDegree_mul' hA_ne).symm
    let a : ℝ := A.coeff 0
    have hA_eq : A = Polynomial.C a := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    let W' : ℝ[X] := ∏ r ∈ roots.erase 0, (Polynomial.X - Polynomial.C r)
    have hW_fac : W = Polynomial.X * W' := by
      dsimp only [W, W']
      rw [← Finset.mul_prod_erase roots _ (Finset.mem_insert_self 0 _), Polynomial.C_0, sub_zero]
    have hderiv_fac : D.derivative.eval 0 = W'.eval 0 * a := by
      rw [hA, hW_fac, hA_eq, mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X, zero_mul,
        add_zero, Polynomial.eval_C]
    have hW'_ne : W'.eval 0 ≠ 0 := by
      dsimp only [W']; rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]; intro r hr
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact (Finset.ne_of_mem_erase hr).symm
    have ha_zero : a = 0 := by
      rw [hD_deriv] at hderiv_fac; exact (mul_eq_zero.1 hderiv_fac.symm).resolve_left hW'_ne
    exact hA_ne (by rw [hA_eq, ha_zero, Polynomial.C_0])
  exact sub_eq_zero.1 hD_zero

/-- Exact quadratic convergence rate of the Chebyshev stepsizes:
`quadRate (chebyshevStep n) n = ((2 * n + 1) ^ 2)⁻¹`. -/
theorem quadRate_chebyshevStep (n : ℕ) :
    quadRate (chebyshevStep n) n = ((2 * (n : ℝ) + 1) ^ 2)⁻¹ := by
  have hpoly_id : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      quadPolyFun (chebyshevStep n) n lam =
        ((Polynomial.Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)).eval (Real.sqrt lam)) ^ 2 /
          (2 * (n : ℝ) + 1) ^ 2 := by
    intro lam hlam
    have hid := congr_arg (fun p : ℝ[X] ↦ p.eval (Real.sqrt lam)) (chebyshev_T_odd_eq_mul_prod n)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow] at hid
    have hsq_eq := congr_arg (fun x : ℝ ↦ x ^ 2) hid
    have hc_sq : (((n : ℤ).negOnePow : ℝ) * (2 * (n : ℝ) + 1)) ^ 2 = (2 * (n : ℝ) + 1) ^ 2 := by
      rcases Int.units_eq_one_or (n : ℤ).negOnePow with h | h <;> [simp [h]; (simp [h]; ring)]
    have hprod_sq : (Real.sqrt lam * ∏ k ∈ Finset.Icc 1 n,
        (1 - chebyshevStep n k * Real.sqrt lam ^ 2)) ^ 2 = quadPolyFun (chebyshevStep n) n lam := by
      rw [mul_pow, ← Finset.prod_pow, Real.sq_sqrt hlam.1, quadPolyFun_def]
    rw [mul_pow, hc_sq, hprod_sq] at hsq_eq
    field_simp [show (2 * (n : ℝ) + 1) ^ 2 ≠ 0 by positivity]; linarith [hsq_eq]
  refine le_antisymm ?_ ?_
  · rw [quadRate_def]
    refine csSup_le ((Set.nonempty_Icc.2 zero_le_one).image _) ?_
    rintro _ ⟨lam, hlam, rfl⟩; rw [hpoly_id lam hlam]
    have hsqrt_le : |Real.sqrt lam| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg lam), ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam.2
    have hT_le : |(Polynomial.Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)).eval (Real.sqrt lam)| ≤ 1 := by
      rw [show ((2 * n + 1 : ℕ) : ℤ) = ↑(2 * n + 1) from rfl,
        chebyshev_T_eval_of_abs_le_one (2 * n + 1) hsqrt_le]
      exact Real.abs_cos_le_one _
    have hT_sq := pow_le_pow_left₀ (abs_nonneg _) hT_le 2; rw [sq_abs, one_pow] at hT_sq
    rw [div_le_iff₀ (by positivity)]
    linarith [hT_sq, inv_mul_cancel₀ (show (2 * (n : ℝ) + 1) ^ 2 ≠ 0 by positivity)]
  · have h1 := quadPolyFun_le_quadRate (η := chebyshevStep n) (n := n)
      (Set.right_mem_Icc.2 zero_le_one)
    rwa [hpoly_id 1 (Set.right_mem_Icc.2 zero_le_one), Real.sqrt_one,
      Polynomial.Chebyshev.T_eval_one, one_pow, one_div] at h1

/-- Any schedule whose first `n` stepsizes equal `{chebyshevStep n k : k ∈ [1, n]}` as a set
achieves quadratic rate `Q_n(η) = (2n + 1)^{-2}`. -/
theorem quadRate_eq_of_image_eq_chebyshevStep {η : ℕ → ℝ} (n : ℕ)
    (himg : η '' Set.Icc 1 n = chebyshevStep n '' Set.Icc 1 n) : quadRate η n =
      ((2 * (n : ℝ) + 1) ^ 2)⁻¹ := by
  rw [quadRate_eq_of_image_eq (chebyshevStep_injOn n) himg, quadRate_chebyshevStep]

/-- For `t ≤ 1`, every schedule sharing the Chebyshev stepsize image on `[1, n]` has
`largeStepCount η n t = n`. -/
theorem largeStepCount_eq_self_of_image_eq_chebyshevStep_of_le_one {η : ℕ → ℝ} (n : ℕ)
    {t : ℝ} (ht : t ≤ 1) (himg : η '' Set.Icc 1 n = chebyshevStep n '' Set.Icc 1 n) :
    largeStepCount η n t = n := by
  rw [largeStepCount_eq_of_image_eq (chebyshevStep_injOn n) himg, largeStepCount_def,
    Finset.filter_true_of_mem (fun k hk ↦ ht.trans_lt (one_lt_chebyshevStep hk))]; simp

/-- Lower bound on large stepsizes (`1 ≤ t`): if
`η '' Set.Icc 1 n = chebyshevStep n '' Set.Icc 1 n` and `1 ≤ t`, then
`(2 * n + 1) / (π * √t) - 1 ≤ largeStepCount η n t`. -/
theorem largeStepCount_ge_of_image_eq_chebyshevStep {η : ℕ → ℝ} (n : ℕ) {t : ℝ} (ht : 1 ≤ t)
    (himg : η '' Set.Icc 1 n = chebyshevStep n '' Set.Icc 1 n) :
    (2 * (n : ℝ) + 1) / (Real.pi * Real.sqrt t) - 1 ≤ (largeStepCount η n t : ℝ) := by
  rw [largeStepCount_eq_of_image_eq (chebyshevStep_injOn n) himg]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsqrt : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht
    have hden : 3 ≤ Real.pi * Real.sqrt t := by nlinarith [Real.pi_gt_three]
    have hdiv : (1 : ℝ) / (Real.pi * Real.sqrt t) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith)
    simp only [mul_zero, zero_add, CharP.cast_eq_zero]; linarith
  · have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hsqrt_ge : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht
    have hsqrt_pos : 0 < Real.sqrt t := zero_lt_one.trans_le hsqrt_ge
    let x : ℝ := 1 / Real.sqrt t
    have hx_le : x ≤ 1 := div_le_one_of_le₀ hsqrt_ge hsqrt_pos.le
    have harcsin_pos : 0 < Real.arcsin x := Real.arcsin_pos.2 (one_div_pos.2 hsqrt_pos)
    have harcsin_le : Real.arcsin x ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two x
    have hx_le_arcsin : x ≤ Real.arcsin x := by
      have h1 := Real.sin_le harcsin_pos.le
      rwa [Real.sin_arcsin (by linarith [one_div_pos.2 hsqrt_pos]) hx_le] at h1
    let α : ℝ := (2 * (n : ℝ) + 1) / Real.pi * Real.arcsin x
    have hα_le : α ≤ (n : ℝ) + 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left harcsin_le
        (show 0 ≤ (2 * (n : ℝ) + 1) / Real.pi by positivity)
      linarith [show (2 * (n : ℝ) + 1) / Real.pi * (Real.pi / 2) = (n : ℝ) + 1 / 2 by
        field_simp [Real.pi_pos.ne']]
    have hα_lb : (2 * (n : ℝ) + 1) / (Real.pi * Real.sqrt t) ≤ α := by
      have h1 := mul_le_mul_of_nonneg_left hx_le_arcsin
        (show 0 ≤ (2 * (n : ℝ) + 1) / Real.pi by positivity)
      linarith [show (2 * (n : ℝ) + 1) / Real.pi * x =
        (2 * (n : ℝ) + 1) / (Real.pi * Real.sqrt t) by dsimp only [x]; ring]
    let m : ℕ := Nat.floor ((n : ℝ) + 1 - α)
    have hm_lt_r : (n : ℝ) + 1 - α < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_le : m ≤ n := by
      have hm_le_r := Nat.floor_le (by linarith : 0 ≤ (n : ℝ) + 1 - α)
      have hα_pos : 0 < α := mul_pos (div_pos (by positivity) Real.pi_pos) harcsin_pos
      exact Nat.le_of_lt_succ (by exact_mod_cast (by linarith : (m : ℝ) < (n : ℝ) + 1))
    have hsub : Finset.Icc (m + 1) n ⊆ (Finset.Icc 1 n).filter (fun k ↦ t < chebyshevStep n k) := by
      intro k hk; have hk_mem := Finset.mem_Icc.1 hk
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hk_mem.2⟩, ?_⟩
      have hk_gt : (n : ℝ) + 1 - α < (k : ℝ) := hm_lt_r.trans_le (by exact_mod_cast hk_mem.1)
      have hden_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
      have hang_mem := chebAngle_mem_Ioo (Finset.mem_Icc.2 ⟨by omega, hk_mem.2⟩)
      have hang_lt : ((n : ℝ) - (k : ℝ) + 1) / (2 * (n : ℝ) + 1) * Real.pi < Real.arcsin x := by
        have h2 : ((n : ℝ) - (k : ℝ) + 1) / (2 * (n : ℝ) + 1) * Real.pi <
            α / (2 * (n : ℝ) + 1) * Real.pi := by gcongr; linarith
        linarith [show α / (2 * (n : ℝ) + 1) * Real.pi = Real.arcsin x by
          dsimp only [α]; field_simp [Real.pi_pos.ne', hden_pos.ne']]
      have hsin_pos : 0 < Real.sin (((n : ℝ) - (k : ℝ) + 1) / (2 * (n : ℝ) + 1) * Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi hang_mem.1 (hang_mem.2.trans (by linarith [Real.pi_pos]))
      have hsin_lt : Real.sin (((n : ℝ) - (k : ℝ) + 1) / (2 * (n : ℝ) + 1) * Real.pi) < x := by
        have hmono := Real.strictMonoOn_sin
          ⟨by linarith [Real.pi_pos, hang_mem.1], hang_mem.2.le⟩
          ⟨by linarith [Real.pi_pos, harcsin_pos], harcsin_le⟩ hang_lt
        rwa [Real.sin_arcsin (by linarith [one_div_pos.2 hsqrt_pos]) hx_le] at hmono
      have hsq_lt :
          (Real.sin (((n : ℝ) - (k : ℝ) + 1) / (2 * (n : ℝ) + 1) * Real.pi)) ^ 2 < 1 / t := by
        rw [← show x ^ 2 = 1 / t by dsimp only [x]; rw [div_pow, one_pow, Real.sq_sqrt ht_pos.le]]
        nlinarith
      have hprod_lt := (lt_div_iff₀ ht_pos).1 hsq_lt
      rw [chebyshevStep_def, inv_eq_one_div, lt_div_iff₀ (sq_pos_of_pos hsin_pos)]; linarith
    have hcard : (n - m : ℝ) ≤ (largeStepCount (chebyshevStep n) n t : ℝ) := by
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Icc, show n + 1 - (m + 1) = n - m by omega] at hc
      rw [largeStepCount_def]; exact_mod_cast hc
    have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm_le
    linarith [Nat.floor_le (by linarith : 0 ≤ (n : ℝ) + 1 - α)]

/-- Counterexample for `0 < t < 1`: the lower bound
`(2 * n + 1) / (π * √t) - 1 ≤ largeStepCount η n t` fails for `0 < t < 1` (even for positive
schedules sharing the Chebyshev stepsize image on `[1, n]`), witnessed at `n = 1` and
`t = 1 / 100`. -/
theorem not_forall_pos_largeStepCount_ge_chebyshevStep :
    (∃ (η : ℕ → ℝ), IsPosSchedule η ∧
        η '' Set.Icc 1 1 = chebyshevStep 1 '' Set.Icc 1 1 ∧
        ∃ t : ℝ, 0 < t ∧
          (largeStepCount η 1 t : ℝ) < (2 * (1 : ℝ) + 1) / (Real.pi * Real.sqrt t) - 1) ∧
      ¬ (∀ (n : ℕ) (η : ℕ → ℝ), 1 ≤ n → IsPosSchedule η →
        η '' Set.Icc 1 n = chebyshevStep n '' Set.Icc 1 n →
        ∀ t : ℝ, 0 < t →
          (2 * (n : ℝ) + 1) / (Real.pi * Real.sqrt t) - 1 ≤ (largeStepCount η n t : ℝ)) := by
  let η : ℕ → ℝ := fun k ↦ if k = 1 then chebyshevStep 1 1 else 1
  have hη_pos : IsPosSchedule η := fun k _ ↦ by
    dsimp only [η]; split_ifs
    · exact chebyshevStep_pos (Finset.mem_Icc.2 ⟨le_rfl, le_rfl⟩)
    · exact zero_lt_one
  have himg : η '' Set.Icc 1 1 = chebyshevStep 1 '' Set.Icc 1 1 := by
    rw [Set.Icc_self, Set.image_singleton, Set.image_singleton]; simp [η]
  have hlt : (largeStepCount η 1 (1 / 100 : ℝ) : ℝ) <
      (2 * (1 : ℝ) + 1) / (Real.pi * Real.sqrt (1 / 100 : ℝ)) - 1 := by
    have hN_le : (largeStepCount η 1 (1 / 100 : ℝ) : ℝ) ≤ 1 := by
      exact_mod_cast largeStepCount_le η 1 (1 / 100 : ℝ)
    have hsqrt : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
      rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrhs : (30 / 4 : ℝ) < 3 / (Real.pi * (1 / 10 : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]; linarith [Real.pi_lt_four]
    rw [hsqrt]; linarith
  refine ⟨⟨η, hη_pos, himg, 1 / 100, by norm_num, hlt⟩, fun hforall ↦ ?_⟩
  linarith [hforall 1 η le_rfl hη_pos himg (1 / 100) (by norm_num)]

end ChebyshevTightness

/-! ### 3. Alternating Chebyshev permutation schedule (Section 5.3) -/

section AlternatingChebyshev

/-- Permutation of `Finset.Icc 1 n` placing `n` in the middle (`n / 2 + 1`) and distributing the
remaining indices alternately left and right: left half (`1 ≤ i ≤ n / 2`) is
`2 * i + n % 2 - 1`; middle (`i = n / 2 + 1`) is `n`; right half (`n / 2 + 1 < i ≤ n`) is
`n - 2 * (i - (n / 2 + 1))`. -/
@[expose] def altChebyshevIndex (n i : ℕ) : ℕ :=
  if i ≤ n / 2 then 2 * i + n % 2 - 1
  else if i = n / 2 + 1 then n
  else n - 2 * (i - (n / 2 + 1))

/-- Unfolding identity for `altChebyshevIndex`. -/
theorem altChebyshevIndex_def (n i : ℕ) :
    altChebyshevIndex n i =
      if i ≤ n / 2 then 2 * i + n % 2 - 1
      else if i = n / 2 + 1 then n else n - 2 * (i - (n / 2 + 1)) := rfl

/-- At `n / 2 + 1`, `altChebyshevIndex n` equals `n`. -/
theorem altChebyshevIndex_mid (n : ℕ) : altChebyshevIndex n (n / 2 + 1) = n := by
  rw [altChebyshevIndex_def]; split_ifs with h1 h2 <;> [omega; rfl; exact absurd rfl h2]

/-- Concrete check for even `n = 4`: `[1, 2, 3, 4]` maps to `[1, 3, 4, 2]`. -/
theorem altChebyshevIndex_four_values : [1, 2, 3, 4].map (altChebyshevIndex 4) = [1, 3, 4, 2] := by
  decide

/-- Concrete check for odd `n = 5`: `[1, 2, 3, 4, 5]` maps to `[2, 4, 5, 3, 1]`. -/
theorem altChebyshevIndex_five_values :
    [1, 2, 3, 4, 5].map (altChebyshevIndex 5) = [2, 4, 5, 3, 1] := by decide

/-- `altChebyshevIndex n` is a bijection from `Set.Icc 1 n` onto `Set.Icc 1 n`. -/
theorem altChebyshevIndex_bijOn (n : ℕ) :
    Set.BijOn (altChebyshevIndex n) (Set.Icc 1 n) (Set.Icc 1 n) := by
  have hmaps : Set.MapsTo (altChebyshevIndex n) (Set.Icc 1 n) (Set.Icc 1 n) := fun i ⟨_, _⟩ ↦ by
    rw [altChebyshevIndex_def, Set.mem_Icc]; split_ifs <;> omega
  have hinj : Set.InjOn (altChebyshevIndex n) (Set.Icc 1 n) := fun i₁ ⟨_, _⟩ i₂ ⟨_, _⟩ h ↦ by
    rw [altChebyshevIndex_def, altChebyshevIndex_def] at h; split_ifs at h <;> omega
  have hfin_eq : (Finset.Icc 1 n).image (altChebyshevIndex n) = Finset.Icc 1 n :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun i hi ↦ Finset.mem_Icc.2 (hmaps (Finset.mem_Icc.1 hi)))
      (by rw [Finset.card_image_of_injOn (by simpa [Finset.coe_Icc] using hinj)])
  refine ⟨hmaps, hinj, fun k hk ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hfin_eq.symm ▸ Finset.mem_Icc.2 hk)
  exact ⟨i, Finset.mem_Icc.1 hi, rfl⟩

private lemma image_Icc_eq_chebyshev_of_eq_on {η : ℕ → ℝ} {n : ℕ}
    (h : ∀ k ∈ Set.Icc 1 n, η k = chebyshevStep n (altChebyshevIndex n k)) :
    η '' Set.Icc 1 n = chebyshevStep n '' Set.Icc 1 n := by
  ext x; simp only [Set.mem_image]; constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨altChebyshevIndex n k, (altChebyshevIndex_bijOn n).mapsTo hk, (h k hk).symm⟩
  · rintro ⟨j, hj, rfl⟩; obtain ⟨k, hk, rfl⟩ := (altChebyshevIndex_bijOn n).surjOn hj
    exact ⟨k, hk, h k hk⟩

/-- Positive-tail alternating Chebyshev schedule `η^{(n)}` (equal to
`chebyshevStep n (altChebyshevIndex n k)` on `[1, n]` and `1` for `k > n`). -/
@[expose] noncomputable def altChebyshevSchedule (n k : ℕ) : ℝ :=
  if k ∈ Finset.Icc 1 n then chebyshevStep n (altChebyshevIndex n k) else 1

/-- Unfolding identity for `altChebyshevSchedule`. -/
theorem altChebyshevSchedule_def (n k : ℕ) : altChebyshevSchedule n k =
    if k ∈ Finset.Icc 1 n then chebyshevStep n (altChebyshevIndex n k) else 1 := rfl

/-- `altChebyshevSchedule n` is a positive stepsize schedule (`IsPosSchedule`). -/
theorem isPosSchedule_altChebyshevSchedule (n : ℕ) : IsPosSchedule (altChebyshevSchedule n) := by
  intro k _; rw [altChebyshevSchedule_def]; split_ifs with hk
  · exact chebyshevStep_pos
      (Finset.mem_Icc.2 ((altChebyshevIndex_bijOn n).mapsTo (Finset.mem_Icc.1 hk)))
  · exact zero_lt_one

/-- `altChebyshevSchedule n` has the same image as `chebyshevStep n` on `[1, n]`. -/
theorem altChebyshevSchedule_image_eq (n : ℕ) : altChebyshevSchedule n '' Set.Icc 1 n =
    chebyshevStep n '' Set.Icc 1 n := image_Icc_eq_chebyshev_of_eq_on fun _ hk ↦ by
  rw [altChebyshevSchedule_def, ite_eq_left (Finset.mem_Icc.2 hk)]

/-- At `n / 2 + 1` (`1 ≤ n`), `altChebyshevSchedule n` attains `chebyshevStep n n` and
`stepMax (altChebyshevSchedule n) n`. -/
theorem altChebyshevSchedule_mid_eq_stepMax {n : ℕ} (hn : 1 ≤ n) :
    altChebyshevSchedule n (n / 2 + 1) = chebyshevStep n n ∧
      stepMax (altChebyshevSchedule n) n = chebyshevStep n n := by
  have hmid : n / 2 + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hval : altChebyshevSchedule n (n / 2 + 1) = chebyshevStep n n := by
    rw [altChebyshevSchedule_def, ite_eq_left hmid, altChebyshevIndex_mid n]
  refine ⟨hval, le_antisymm ?_ (hval ▸ le_stepMax hmid)⟩
  rw [stepMax_le_iff _ hn]; intro k hk; rw [altChebyshevSchedule_def, ite_eq_left hk]
  have hmem := (altChebyshevIndex_bijOn n).mapsTo (Finset.mem_Icc.1 hk)
  exact (chebyshevStep_strictMonoOn n).monotoneOn hmem ⟨hn, le_rfl⟩ hmem.2

/-- Exact quadratic rate `quadRate (altChebyshevSchedule n) n = ((2 * n + 1) ^ 2)⁻¹`. -/
theorem quadRate_altChebyshevSchedule (n : ℕ) : quadRate (altChebyshevSchedule n) n =
    ((2 * (n : ℝ) + 1) ^ 2)⁻¹ :=
  quadRate_eq_of_image_eq_chebyshevStep n (altChebyshevSchedule_image_eq n)

/-- Asymptotic `O(n^{-2})` quadratic rate for `altChebyshevSchedule n`. -/
theorem quadRate_altChebyshevSchedule_isBigO : (fun n : ℕ ↦ quadRate (altChebyshevSchedule n) n)
    =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) := by
  refine Asymptotics.isBigO_iff.2 ⟨1, Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [quadRate_altChebyshevSchedule n, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), one_mul,
    show (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ by rw [Real.rpow_neg hn_pos.le, Real.rpow_two]]
  exact inv_anti₀ (sq_pos_of_pos hn_pos) (by nlinarith)

/-- Zero-tail alternating Chebyshev schedule equal to `chebyshevStep n (altChebyshevIndex n k)`
on `[1, n]` and `0` for `k > n`. -/
@[expose] noncomputable def altChebyshevScheduleZeroTail (n k : ℕ) : ℝ :=
  if k ∈ Finset.Icc 1 n then chebyshevStep n (altChebyshevIndex n k) else 0

/-- Unfolding identity for `altChebyshevScheduleZeroTail`. -/
theorem altChebyshevScheduleZeroTail_def (n k : ℕ) : altChebyshevScheduleZeroTail n k =
    if k ∈ Finset.Icc 1 n then chebyshevStep n (altChebyshevIndex n k) else 0 := rfl

/-- `altChebyshevScheduleZeroTail n` also has the same image as `chebyshevStep n` on `[1, n]`. -/
theorem altChebyshevScheduleZeroTail_image_eq (n : ℕ) : altChebyshevScheduleZeroTail n ''
    Set.Icc 1 n = chebyshevStep n '' Set.Icc 1 n := image_Icc_eq_chebyshev_of_eq_on fun _ hk ↦ by
  rw [altChebyshevScheduleZeroTail_def, ite_eq_left (Finset.mem_Icc.2 hk)]

/-- Exact quadratic rate `quadRate (altChebyshevScheduleZeroTail n) n = ((2 * n + 1) ^ 2)⁻¹`. -/
theorem quadRate_altChebyshevScheduleZeroTail (n : ℕ) :
    quadRate (altChebyshevScheduleZeroTail n) n = ((2 * (n : ℝ) + 1) ^ 2)⁻¹ :=
  quadRate_eq_of_image_eq_chebyshevStep n (altChebyshevScheduleZeroTail_image_eq n)

/-- Asymptotic `O(n^{-2})` quadratic rate for `altChebyshevScheduleZeroTail n`. -/
theorem quadRate_altChebyshevScheduleZeroTail_isBigO :
    (fun n : ℕ ↦ quadRate (altChebyshevScheduleZeroTail n) n) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) := by
  simpa only [quadRate_altChebyshevScheduleZeroTail, ← quadRate_altChebyshevSchedule] using
    quadRate_altChebyshevSchedule_isBigO

end AlternatingChebyshev

end Papers.arxiv_2607_02053
