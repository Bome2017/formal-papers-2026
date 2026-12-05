module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengquan Xiang, Yu Xiao, Can Zhang,
   "Quantitative rapid boundary stabilization via modal decomposition and its application to the
   Allen-Cahn equation", arXiv:2607.03031, https://arxiv.org/abs/2607.03031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03031.Defs
public import Papers.arxiv_2607_03031.LinearHeat
public import Papers.arxiv_2607_03031.WellPosednessL2
public import Papers.arxiv_2607_03031.EnergyEstimate
public import Papers.arxiv_2607_03031.RapidStabilization

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Null Controllability with Explicit Control Costs for 1D Allen–Cahn

This module formalizes Appendix B and Corollary 1.3 of the
paper under standard Lean axioms (`arXiv:2607.03031`):

1. **Dyadic schedule and piecewise modal feedback (`dyadicTime`, `dyadicDecayRate`,
   `dyadicIndex`, `nullControlFeedback`)**: given `T ∈ (0, 1)`, `p > 1`, and constant `D_p ≥ 1`
   from Remark 4.1 (`exists_quantitative_rapid_stabilization_rpow`), we partition `(0, T)` at the
   dyadic times `T_n = T (1 - 2^{-n})` and apply the sub-exponential modal feedback
   `\mathcal{K}_{\ell_n}` on `(T_n, T_{n+1}]` with `\ell_n = Q^{p+1} 2^{(p+1)n} / T^{p+1}`.
2. **Inductive contraction and endpoint extension (`nullControlFeedback_null_controllability`)**:
   iterating `exists_quantitative_rapid_stabilization_rpow` over `[T_n, T_{n+1}]` yields coherent
   closed-loop mild solutions on `[0, T_n]` satisfying `‖(y(T_n), a(T_n))‖_{\mathcal{H}} ≤
   exp(-Q_p (2^{pn} - 1) / T^p) ‖(y_0, a_0)‖_{\mathcal{H}}`, `y(t) → 0` as `t → T^-`, uniform
   `L^2(0, T_n; H^1_0)` bounds via `shiftedMildSolOn_uniform_energy_bound_of_boundedControl` and
   monotone convergence (`lintegral_iSup'`), and mild-solution extension to `[0, T]` with
   `y(T) = 0`, uniqueness on `[0, T]`, and `L^\infty(0, T)` control bound `\eqref{new-2-1}`.
3. **Corollary 1.3 (`exists_null_controllability_with_cost`)**: existential formulation matching
   `\label{main-th-null-control}`.

## Source correspondence

Corresponds to `quantitative-rapid-stabilization-s.tex`:
- Section 1.2 (`\label{main-th-null-control}`, `\eqref{new-2-1}`):
  `exists_null_controllability_with_cost`.
- Appendix B (`\eqref{c-1}`, `\eqref{yt69000}`, `\eqref{yt690002}`):
  `dyadicTime`, `dyadicDecayRate`, `dyadicIndex`, `nullControlFeedback`,
  `nullControlFeedback_null_controllability`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2607_03031

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

public section

noncomputable section

/-! ### Section 1: Dyadic Schedule, Decay Rates, and Piecewise Feedback Law -/

/-- Dyadic partition points `T_n = T (1 - 2^{-n})` on `[0, T)`. -/
def dyadicTime (T : ℝ) (n : ℕ) : ℝ := T * (1 - (1 / 2 : ℝ) ^ n)

/-- Definitional unfolding of `dyadicTime`. -/
theorem dyadicTime_def (T : ℝ) (n : ℕ) :
    dyadicTime T n = T * (1 - (1 / 2 : ℝ) ^ n) := by rfl

@[simp, grind =]
theorem dyadicTime_zero (T : ℝ) : dyadicTime T 0 = 0 := by
  simp [dyadicTime_def]

/-- One-step dyadic increment `T_{n+1} = T_n + T / 2^{n+1}`. -/
theorem dyadicTime_succ (T : ℝ) (n : ℕ) :
    dyadicTime T (n + 1) = dyadicTime T n + T / (2 : ℝ) ^ (n + 1) := by
  rw [dyadicTime_def, dyadicTime_def, one_div_pow, one_div_pow, pow_succ]
  field_simp
  ring

/-- Base multiplier `Q = 2^{p+2} D_p` in the Appendix B dyadic schedule. -/
def nullControlBaseConst (D_p p : ℝ) : ℝ := (2 : ℝ) ^ (p + 2) * D_p

/-- Definitional unfolding of `nullControlBaseConst`. -/
theorem nullControlBaseConst_def (D_p p : ℝ) :
    nullControlBaseConst D_p p = (2 : ℝ) ^ (p + 2) * D_p := by rfl

/-- Null-controllability cost exponent `Q_p = Q^{p+1} (2^{p+1} - 1) / (2^{p+2} (2^p - 1))`. -/
def nullControlExponentConst (D_p p : ℝ) : ℝ :=
  nullControlBaseConst D_p p ^ (p + 1) * ((2 : ℝ) ^ (p + 1) - 1) /
    ((2 : ℝ) ^ (p + 2) * ((2 : ℝ) ^ p - 1))

/-- Definitional unfolding of `nullControlExponentConst`. -/
theorem nullControlExponentConst_def (D_p p : ℝ) :
    nullControlExponentConst D_p p =
      nullControlBaseConst D_p p ^ (p + 1) * ((2 : ℝ) ^ (p + 1) - 1) /
        ((2 : ℝ) ^ (p + 2) * ((2 : ℝ) ^ p - 1)) := by rfl

/-- Dyadic stabilization decay rate `\ell_n = Q^{p+1} 2^{(p+1)n} / T^{p+1}` on `(T_n, T_{n+1}]`. -/
def dyadicDecayRate (D_p T p : ℝ) (n : ℕ) : ℝ :=
  nullControlBaseConst D_p p ^ (p + 1) * (2 : ℝ) ^ ((p + 1) * (n : ℝ)) / T ^ (p + 1)

/-- Definitional unfolding of `dyadicDecayRate`. -/
theorem dyadicDecayRate_def (D_p T p : ℝ) (n : ℕ) :
    dyadicDecayRate D_p T p n =
      nullControlBaseConst D_p p ^ (p + 1) * (2 : ℝ) ^ ((p + 1) * (n : ℝ)) / T ^ (p + 1) := by rfl

/-- Unique dyadic interval index `n` with `T_n < t ≤ T_{n+1}` for `t ∈ (0, T)`. -/
def dyadicIndex (T t : ℝ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, t ≤ dyadicTime T (n + 1) then Nat.find h else 0

/-- Piecewise modal feedback law `U_p(t, (y, a)) = \mathcal{K}_{\ell_n}(y, a)` on `(T_n, T_{n+1}]`
and `0` outside `(0, T)`. -/
def nullControlFeedback (D_p T p : ℝ) (t : ℝ) (ya : StateSpaceH) : ℝ := by
  classical
  exact if t ∈ Ioo 0 T then modalFeedbackLaw (dyadicDecayRate D_p T p (dyadicIndex T t)) ya
    else 0

private lemma dyadicTime_nonneg {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : 0 ≤ dyadicTime T n := by
  rw [dyadicTime_def]
  have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact mul_nonneg hT (sub_nonneg.mpr hpow)

private lemma dyadicTime_lt {T : ℝ} (hT : 0 < T) (n : ℕ) : dyadicTime T n < T := by
  rw [dyadicTime_def]
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  nlinarith

private lemma dyadicTime_strictMono {T : ℝ} (hT : 0 < T) : StrictMono (dyadicTime T) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [dyadicTime_succ]
  have hpos : 0 < T / (2 : ℝ) ^ (n + 1) := div_pos hT (by positivity)
  linarith

private lemma tendsto_dyadicTime (T : ℝ) : Tendsto (dyadicTime T) atTop (𝓝 T) := by
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsub : Tendsto (fun n : ℕ ↦ T * (1 - (1 / 2 : ℝ) ^ n)) atTop (𝓝 (T * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow)
  change Tendsto (fun n ↦ dyadicTime T n) atTop (𝓝 T)
  simp_rw [dyadicTime_def]
  simpa only [sub_zero, mul_one] using hsub

private lemma exists_dyadicTime_ge {T t : ℝ} (ht : t < T) :
    ∃ n : ℕ, t ≤ dyadicTime T (n + 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ dyadicTime T (n + 1)) atTop (𝓝 T) :=
    (tendsto_dyadicTime T).comp (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn⟩ := (hlim.eventually (Ioi_mem_nhds ht)).exists
  exact ⟨n, hn.le⟩

/-- Enclosure `T_n < t ≤ T_{n+1}` for `n = dyadicIndex T t` when `t ∈ (0, T)`. -/
theorem dyadicIndex_mem_Ioc {T t : ℝ} (ht0 : 0 < t) (htT : t < T) :
    dyadicTime T (dyadicIndex T t) < t ∧ t ≤ dyadicTime T (dyadicIndex T t + 1) := by
  have hex : ∃ n : ℕ, t ≤ dyadicTime T (n + 1) := exists_dyadicTime_ge htT
  have hidx : dyadicIndex T t = Nat.find hex := by
    dsimp only [dyadicIndex]
    exact dite_eq_left hex
  rw [hidx]
  refine ⟨?_, Nat.find_spec hex⟩
  cases hn : Nat.find hex with
  | zero =>
    simpa only [dyadicTime_zero] using ht0
  | succ m =>
    have hnot := Nat.find_min hex (by rw [hn]; exact Nat.lt_succ_self m)
    exact lt_of_not_ge hnot

/-- Characterization `dyadicIndex T t = k` for `t ∈ (T_k, T_{k+1}]`. -/
theorem dyadicIndex_eq_of_mem_Ioc {T t : ℝ} (hT : 0 < T) {k : ℕ}
    (ht1 : dyadicTime T k < t) (ht2 : t ≤ dyadicTime T (k + 1)) : dyadicIndex T t = k := by
  have ht0 : 0 < t := lt_of_le_of_lt (dyadicTime_nonneg hT.le k) ht1
  have htT : t < T := lt_of_le_of_lt ht2 (dyadicTime_lt hT (k + 1))
  obtain ⟨h1, h2⟩ := dyadicIndex_mem_Ioc ht0 htT
  rcases lt_trichotomy (dyadicIndex T t) k with hlt | heq | hgt
  · have hle : dyadicTime T (dyadicIndex T t + 1) ≤ dyadicTime T k :=
      (dyadicTime_strictMono hT).monotone (Nat.succ_le_of_lt hlt)
    linarith
  · exact heq
  · have hle : dyadicTime T (k + 1) ≤ dyadicTime T (dyadicIndex T t) :=
      (dyadicTime_strictMono hT).monotone (Nat.succ_le_of_lt hgt)
    linarith

/-- Evaluation of `nullControlFeedback` inside `(0, T)`. -/
theorem nullControlFeedback_apply_mem_Ioo {D_p T p : ℝ} {t : ℝ} (ht : t ∈ Ioo 0 T)
    (ya : StateSpaceH) :
    nullControlFeedback D_p T p t ya =
      modalFeedbackLaw (dyadicDecayRate D_p T p (dyadicIndex T t)) ya := by
  dsimp only [nullControlFeedback]
  exact ite_eq_left ht

/-- Evaluation of `nullControlFeedback` on `(T_n, T_{n+1}]`. -/
theorem nullControlFeedback_eq_of_mem_Ioc {D_p T p : ℝ} (hT : 0 < T) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (dyadicTime T n) (dyadicTime T (n + 1))) (ya : StateSpaceH) :
    nullControlFeedback D_p T p t ya = modalFeedbackLaw (dyadicDecayRate D_p T p n) ya := by
  have ht_ioo : t ∈ Ioo 0 T :=
    ⟨lt_of_le_of_lt (dyadicTime_nonneg hT.le n) ht.1,
      lt_of_le_of_lt ht.2 (dyadicTime_lt hT (n + 1))⟩
  rw [nullControlFeedback_apply_mem_Ioo ht_ioo, dyadicIndex_eq_of_mem_Ioc hT ht.1 ht.2]

/-- Evaluation of `nullControlFeedback` outside `(0, T)`. -/
theorem nullControlFeedback_apply_notMem_Ioo {D_p T p : ℝ} {t : ℝ} (ht : t ∉ Ioo 0 T)
    (ya : StateSpaceH) : nullControlFeedback D_p T p t ya = 0 := by
  dsimp only [nullControlFeedback]
  exact ite_eq_right ht

/-! ### Section 2: Quantitative Constant & Exponent Inequalities -/

private lemma eight_lt_nullControlBaseConst {D_p p : ℝ} (hDp : 1 ≤ D_p) (hp : 1 < p) :
    8 < nullControlBaseConst D_p p := by
  rw [nullControlBaseConst_def]
  have h2 : (8 : ℝ) < (2 : ℝ) ^ (p + 2) := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h8]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  nlinarith

private lemma one_lt_two_rpow_sub_one {p : ℝ} (hp : 1 < p) : 1 < (2 : ℝ) ^ p - 1 := by
  have h2 : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp
  linarith

private lemma two_rpow_lt_two_rpow_succ_sub_one {p : ℝ} (hp : 1 < p) :
    (2 : ℝ) ^ p < (2 : ℝ) ^ (p + 1) - 1 := by
  have hadd : (2 : ℝ) ^ (p + 1) = (2 : ℝ) ^ p * 2 := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_one]
  have h1 : 1 < (2 : ℝ) ^ p := by linarith [one_lt_two_rpow_sub_one hp]
  linarith

private lemma nullControlBaseConst_mul_rpow_lt_exponentConst {D_p p : ℝ}
    (hDp : 1 ≤ D_p) (hp : 1 < p) :
    D_p * nullControlBaseConst D_p p ^ p < nullControlExponentConst D_p p := by
  set Q := nullControlBaseConst D_p p
  have hQ_pos : 0 < Q := lt_trans (by norm_num) (eight_lt_nullControlBaseConst hDp hp)
  have hQp_pos : 0 < Q ^ p := Real.rpow_pos_of_pos hQ_pos p
  have hDp_eq : D_p = Q / (2 : ℝ) ^ (p + 2) := by
    dsimp only [Q]; rw [nullControlBaseConst_def]; field_simp
  have hQ_succ : Q ^ (p + 1) = Q * Q ^ p := by
    rw [Real.rpow_add hQ_pos, Real.rpow_one, mul_comm]
  have hden_pos : 0 < (2 : ℝ) ^ p - 1 := by linarith [one_lt_two_rpow_sub_one hp]
  have hnum_gt : (2 : ℝ) ^ p - 1 < (2 : ℝ) ^ (p + 1) - 1 := by
    have h2 : (2 : ℝ) ^ (p + 1) = (2 : ℝ) ^ p * 2 := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    have hpos : 0 < (2 : ℝ) ^ p := by positivity
    linarith
  rw [nullControlExponentConst_def]
  change D_p * Q ^ p <
    Q ^ (p + 1) * ((2 : ℝ) ^ (p + 1) - 1) / ((2 : ℝ) ^ (p + 2) * ((2 : ℝ) ^ p - 1))
  rw [hQ_succ]
  conv_lhs => rw [hDp_eq]
  have hrew : Q / (2 : ℝ) ^ (p + 2) * Q ^ p =
      Q * Q ^ p * ((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ (p + 2) * ((2 : ℝ) ^ p - 1)) := by
    field_simp [hden_pos.ne']
  rw [hrew]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hnum_gt (mul_pos hQ_pos hQp_pos))
    (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hden_pos)

private lemma one_le_nullControlExponentConst {D_p p : ℝ} (hDp : 1 ≤ D_p) (hp : 1 < p) :
    1 ≤ nullControlExponentConst D_p p := by
  have hQ8 : 8 < nullControlBaseConst D_p p := eight_lt_nullControlBaseConst hDp hp
  have hQp : 1 ≤ nullControlBaseConst D_p p ^ p :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hmul : 1 ≤ D_p * nullControlBaseConst D_p p ^ p := one_le_mul_of_one_le_of_one_le hDp hQp
  exact hmul.trans (nullControlBaseConst_mul_rpow_lt_exponentConst hDp hp).le

private lemma two_pi_sq_lt_dyadicDecayRate {D_p T p : ℝ} (hDp : 1 ≤ D_p) (hT0 : 0 < T)
    (hT1 : T < 1) (hp : 1 < p) (n : ℕ) :
    2 * Real.pi ^ 2 < dyadicDecayRate D_p T p n := by
  set Q := nullControlBaseConst D_p p
  have hQ8 : 8 < Q := eight_lt_nullControlBaseConst hDp hp
  have hQ_pos : 0 < Q := by linarith
  have hQp1 : (64 : ℝ) < Q ^ (p + 1) := by
    have h64 : (64 : ℝ) = (8 : ℝ) ^ (2 : ℝ) := by norm_num
    have h1 : (8 : ℝ) ^ (2 : ℝ) < Q ^ (2 : ℝ) := Real.rpow_lt_rpow (by norm_num) hQ8 (by norm_num)
    have h2 : Q ^ (2 : ℝ) ≤ Q ^ (p + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith [h64 ▸ h1]
  have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ ((p + 1) * (n : ℝ)) :=
    Real.one_le_rpow one_le_two (by positivity)
  have hTp1_pos : 0 < T ^ (p + 1) := Real.rpow_pos_of_pos hT0 (p + 1)
  have hTp1_lt1 : T ^ (p + 1) < 1 := Real.rpow_lt_one hT0.le hT1 (by linarith)
  have hpi : 2 * Real.pi ^ 2 < 64 := by nlinarith [Real.pi_gt_three, Real.pi_lt_four]
  rw [dyadicDecayRate_def]
  have h64_le : 64 < Q ^ (p + 1) * (2 : ℝ) ^ ((p + 1) * (n : ℝ)) := by nlinarith
  have hdiv : 64 < Q ^ (p + 1) * (2 : ℝ) ^ ((p + 1) * (n : ℝ)) / T ^ (p + 1) := by
    rw [lt_div_iff₀ hTp1_pos]
    nlinarith
  exact hpi.trans hdiv

private lemma dyadicDecayRate_rpow {D_p T p : ℝ} (hDp : 1 ≤ D_p) (hT0 : 0 < T) (hp : 1 < p)
    (n : ℕ) :
    dyadicDecayRate D_p T p n ^ (p / (p + 1)) =
      nullControlBaseConst D_p p ^ p * (2 : ℝ) ^ (p * (n : ℝ)) / T ^ p := by
  set Q := nullControlBaseConst D_p p
  have hQ_pos : 0 < Q := lt_trans (by norm_num) (eight_lt_nullControlBaseConst hDp hp)
  have hp1_ne : p + 1 ≠ 0 := by linarith
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (n : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
  have h2_eq : (2 : ℝ) ^ ((p + 1) * (n : ℝ)) = ((2 : ℝ) ^ (n : ℝ)) ^ (p + 1) := by
    rw [← Real.rpow_mul zero_le_two, mul_comm]
  have hrate : dyadicDecayRate D_p T p n = (Q * (2 : ℝ) ^ (n : ℝ) / T) ^ (p + 1) := by
    rw [dyadicDecayRate_def, h2_eq, Real.div_rpow (mul_nonneg hQ_pos.le h2n_pos.le) hT0.le,
      Real.mul_rpow hQ_pos.le h2n_pos.le]
  rw [hrate, ← Real.rpow_mul (div_nonneg (mul_nonneg hQ_pos.le h2n_pos.le) hT0.le),
    mul_div_cancel₀ p hp1_ne, Real.div_rpow (mul_nonneg hQ_pos.le h2n_pos.le) hT0.le,
    Real.mul_rpow hQ_pos.le h2n_pos.le, ← Real.rpow_mul zero_le_two, mul_comm (n : ℝ) p]

private lemma step_exponent_eq {D_p T p : ℝ} (hDp : 1 ≤ D_p) (hT0 : 0 < T) (hp : 1 < p)
    (n : ℕ) :
    D_p * dyadicDecayRate D_p T p n ^ (p / (p + 1)) -
        dyadicDecayRate D_p T p n * (dyadicTime T (n + 1) - dyadicTime T n) =
      -(nullControlExponentConst D_p p * ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (p * (n : ℝ)) / T ^ p) := by
  set Q := nullControlBaseConst D_p p
  have hQ_pos : 0 < Q := lt_trans (by norm_num) (eight_lt_nullControlBaseConst hDp hp)
  have h2p2_pos : (0 : ℝ) < (2 : ℝ) ^ (p + 2) := Real.rpow_pos_of_pos zero_lt_two _
  have hTp_pos : 0 < T ^ p := Real.rpow_pos_of_pos hT0 p
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (n : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
  have hden_pos : 0 < (2 : ℝ) ^ p - 1 := by linarith [one_lt_two_rpow_sub_one hp]
  have hDp_eq : D_p = Q / (2 : ℝ) ^ (p + 2) := by
    dsimp only [Q]; rw [nullControlBaseConst_def]; field_simp
  have hQ_succ : Q * Q ^ p = Q ^ (p + 1) := by
    calc Q * Q ^ p = Q ^ (1 : ℝ) * Q ^ p := by rw [Real.rpow_one]
      _ = Q ^ (1 + p) := (Real.rpow_add hQ_pos 1 p).symm
      _ = Q ^ (p + 1) := by ring_nf
  have hterm1 : D_p * dyadicDecayRate D_p T p n ^ (p / (p + 1)) =
      Q ^ (p + 1) * (2 : ℝ) ^ (p * (n : ℝ)) / ((2 : ℝ) ^ (p + 2) * T ^ p) := by
    rw [dyadicDecayRate_rpow hDp hT0 hp n]
    change D_p * (Q ^ p * (2 : ℝ) ^ (p * (n : ℝ)) / T ^ p) = _
    rw [hDp_eq]
    calc Q / (2 : ℝ) ^ (p + 2) * (Q ^ p * (2 : ℝ) ^ (p * (n : ℝ)) / T ^ p)
        = (Q * Q ^ p) * (2 : ℝ) ^ (p * (n : ℝ)) / ((2 : ℝ) ^ (p + 2) * T ^ p) := by ring
      _ = Q ^ (p + 1) * (2 : ℝ) ^ (p * (n : ℝ)) / ((2 : ℝ) ^ (p + 2) * T ^ p) := by rw [hQ_succ]
  have hT_succ : T ^ (p + 1) = T ^ p * T := by
    rw [Real.rpow_add hT0, Real.rpow_one]
  have h2_nat : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n : ℝ) * 2 := by
    rw [pow_succ, ← Real.rpow_natCast (2 : ℝ) n]
  have h2_mul : (2 : ℝ) ^ ((p + 1) * (n : ℝ)) = (2 : ℝ) ^ (p * (n : ℝ)) * (2 : ℝ) ^ (n : ℝ) := by
    rw [← Real.rpow_add zero_lt_two]; congr 1; ring
  have h2_p2 : (2 : ℝ) ^ (p + 2) = (2 : ℝ) ^ (p + 1) * 2 := by
    rw [show p + 2 = (p + 1) + 1 by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
  have hdt : dyadicTime T (n + 1) - dyadicTime T n = T / (2 : ℝ) ^ (n + 1) := by
    rw [dyadicTime_succ]; ring
  have hterm2 : dyadicDecayRate D_p T p n * (dyadicTime T (n + 1) - dyadicTime T n) =
      Q ^ (p + 1) * (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (p * (n : ℝ)) / ((2 : ℝ) ^ (p + 2) * T ^ p) := by
    rw [dyadicDecayRate_def]
    change (Q ^ (p + 1) * (2 : ℝ) ^ ((p + 1) * (n : ℝ)) / T ^ (p + 1)) *
        (dyadicTime T (n + 1) - dyadicTime T n) = _
    rw [hdt, hT_succ, h2_nat, h2_mul, h2_p2]
    field_simp [hT0.ne', h2n_pos.ne']
  rw [hterm1, hterm2, nullControlExponentConst_def]
  change Q ^ (p + 1) * (2 : ℝ) ^ (p * (n : ℝ)) / ((2 : ℝ) ^ (p + 2) * T ^ p) -
      Q ^ (p + 1) * (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (p * (n : ℝ)) / ((2 : ℝ) ^ (p + 2) * T ^ p) =
    -(Q ^ (p + 1) * ((2 : ℝ) ^ (p + 1) - 1) / ((2 : ℝ) ^ (p + 2) * ((2 : ℝ) ^ p - 1)) *
      ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (p * (n : ℝ)) / T ^ p)
  field_simp [h2p2_pos.ne', hTp_pos.ne', hden_pos.ne']
  ring

private lemma exponent_telescope_eq {D_p T p : ℝ} (n : ℕ) :
    -((nullControlExponentConst D_p p * ((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (p * (n : ℝ)) / T ^ p) +
        nullControlExponentConst D_p p * ((2 : ℝ) ^ (p * (n : ℝ)) - 1) / T ^ p) =
      -(nullControlExponentConst D_p p * ((2 : ℝ) ^ (p * ((n + 1 : ℕ) : ℝ)) - 1) / T ^ p) := by
  have h2_succ : (2 : ℝ) ^ (p * ((n + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ p * (2 : ℝ) ^ (p * (n : ℝ)) := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm (p * (n : ℝ)) p,
      Real.rpow_add zero_lt_two]
  rw [h2_succ]
  ring

private lemma decay_bound_ge_one_le {D_p T p : ℝ} (hDp : 1 ≤ D_p) (hT0 : 0 < T) (hp : 1 < p)
    {n : ℕ} (hn : 1 ≤ n) :
    D_p * dyadicDecayRate D_p T p n ^ (p / (p + 1)) -
        nullControlExponentConst D_p p * ((2 : ℝ) ^ (p * (n : ℝ)) - 1) / T ^ p ≤
      -(nullControlExponentConst D_p p * ((2 : ℝ) ^ (p * ((n - 1 : ℕ) : ℝ)) - 1) / T ^ p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Nat.succ_sub_one]
  set Q := nullControlBaseConst D_p p
  set Q_p := nullControlExponentConst D_p p
  have hTp_pos : 0 < T ^ p := Real.rpow_pos_of_pos hT0 p
  have h2pm_pos : (0 : ℝ) < (2 : ℝ) ^ (p * (m : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
  have h2p_gt1 : 1 < (2 : ℝ) ^ p := by linarith [one_lt_two_rpow_sub_one hp]
  have hQp_diff : Q_p * ((2 : ℝ) ^ p - 1) = D_p * Q ^ p * ((2 : ℝ) ^ (p + 1) - 1) := by
    have hQ_pos : 0 < Q := lt_trans (by norm_num) (eight_lt_nullControlBaseConst hDp hp)
    have hDp_eq : D_p = Q / (2 : ℝ) ^ (p + 2) := by
      dsimp only [Q]; rw [nullControlBaseConst_def]; field_simp
    have hQ_succ : Q ^ (p + 1) = Q * Q ^ p := by
      rw [Real.rpow_add hQ_pos, Real.rpow_one, mul_comm]
    have hden_pos : 0 < (2 : ℝ) ^ p - 1 := by linarith
    dsimp only [Q_p]; rw [nullControlExponentConst_def]
    change Q ^ (p + 1) * ((2 : ℝ) ^ (p + 1) - 1) / ((2 : ℝ) ^ (p + 2) * ((2 : ℝ) ^ p - 1)) *
        ((2 : ℝ) ^ p - 1) = D_p * Q ^ p * ((2 : ℝ) ^ (p + 1) - 1)
    rw [hQ_succ, hDp_eq]
    field_simp [hden_pos.ne']
  have hmain_coeff : D_p * Q ^ p * (2 : ℝ) ^ p ≤ Q_p * ((2 : ℝ) ^ p - 1) := by
    have hQ_pos : 0 < Q := lt_trans (by norm_num) (eight_lt_nullControlBaseConst hDp hp)
    have hDpQ_nn : 0 ≤ D_p * Q ^ p :=
      mul_nonneg (zero_le_one.trans hDp) (Real.rpow_pos_of_pos hQ_pos p).le
    rw [hQp_diff]
    exact mul_le_mul_of_nonneg_left (two_rpow_lt_two_rpow_succ_sub_one hp).le hDpQ_nn
  have h2_succ : (2 : ℝ) ^ (p * ((m + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ p * (2 : ℝ) ^ (p * (m : ℝ)) := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm (p * (m : ℝ)) p,
      Real.rpow_add zero_lt_two]
  rw [dyadicDecayRate_rpow hDp hT0 hp (m + 1), Nat.succ_eq_add_one, h2_succ]
  have hmul := mul_le_mul_of_nonneg_right hmain_coeff (div_nonneg h2pm_pos.le hTp_pos.le)
  have hlhs : D_p * (Q ^ p * ((2 : ℝ) ^ p * (2 : ℝ) ^ (p * (m : ℝ))) / T ^ p) =
      D_p * Q ^ p * (2 : ℝ) ^ p * ((2 : ℝ) ^ (p * (m : ℝ)) / T ^ p) := by ring
  have hrhs : Q_p * ((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ (p * (m : ℝ)) / T ^ p) =
      Q_p * ((2 : ℝ) ^ p * (2 : ℝ) ^ (p * (m : ℝ)) - 1) / T ^ p -
        Q_p * ((2 : ℝ) ^ (p * (m : ℝ)) - 1) / T ^ p := by ring
  change D_p * (Q ^ p * ((2 : ℝ) ^ p * (2 : ℝ) ^ (p * (m : ℝ))) / T ^ p) -
      Q_p * ((2 : ℝ) ^ p * (2 : ℝ) ^ (p * (m : ℝ)) - 1) / T ^ p ≤
    -(Q_p * ((2 : ℝ) ^ (p * (m : ℝ)) - 1) / T ^ p)
  linarith

/-! ### Section 3: Inductive Dyadic Prefix Solutions -/

private abbrev RapidStabRpow (D_p p : ℝ) : Prop :=
  ∀ {lam : ℝ}, 2 * Real.pi ^ 2 < lam →
    ‖modalFeedbackLaw lam‖ ≤ Real.exp (D_p * lam ^ (p / (p + 1))) ∧
    ∀ (s : ℝ) (ya₀ : StateSpaceH),
      ‖ya₀‖ ≤ Real.exp (-D_p * lam ^ (p / (p + 1))) →
      ∃ ya : ℝ → StateSpaceH,
        IsAllenCahnMildSolFrom s ya₀ (fun t ↦ modalFeedbackLaw lam (ya t)) ya ∧
        (∀ ya' : ℝ → StateSpaceH,
          IsAllenCahnMildSolFrom s ya₀ (fun t ↦ modalFeedbackLaw lam (ya' t)) ya' →
          Set.EqOn ya' ya (Ici s)) ∧
        ∀ t ≥ s,
          |modalFeedbackLaw lam (ya t)| + ‖ya t‖ ≤
            Real.exp (D_p * lam ^ (p / (p + 1))) * Real.exp (-lam * (t - s)) * ‖ya₀‖

private structure DyadicPrefixSol (D_p T p : ℝ) (ya₀ : StateSpaceH) (n : ℕ) where
  traj : ℝ → StateSpaceH
  sol : IsAllenCahnMildSolOn 0 (dyadicTime T n) ya₀
    (fun t ↦ nullControlFeedback D_p T p t (traj t)) traj
  norm_end : ‖traj (dyadicTime T n)‖ ≤
    Real.exp (-(nullControlExponentConst D_p p * ((2 : ℝ) ^ (p * (n : ℝ)) - 1) / T ^ p)) *
      ‖ya₀‖
  piece_bound : ∀ k < n, ∀ t ∈ Ioc (dyadicTime T k) (dyadicTime T (k + 1)),
    |nullControlFeedback D_p T p t (traj t)| + ‖traj t‖ ≤
      Real.exp (D_p * dyadicDecayRate D_p T p k ^ (p / (p + 1))) *
        Real.exp (-(nullControlExponentConst D_p p * ((2 : ℝ) ^ (p * (k : ℝ)) - 1) / T ^ p)) *
          ‖ya₀‖

private lemma isAllenCahnMildSolOn_refl (t₁ : ℝ) (ya₀ : StateSpaceH) (u : ℝ → ℝ) :
    IsAllenCahnMildSolOn t₁ t₁ ya₀ u (fun _ ↦ ya₀) := by
  rw [isAllenCahnMildSolOn_iff_isShiftedMildSolOn le_rfl]
  refine (isShiftedMildSolOn_def _ _ _ _ _).mpr ⟨continuousOn_const, IntervalIntegrable.refl,
    fun t ht ↦ ?_, (isDirichletHeatMildSolOn_def _ _ _ _ _).mpr
      ⟨continuousOn_const, fun t ht ↦ ?_, 0, MemLp.zero, ?_⟩⟩
  · obtain rfl := le_antisymm ht.2 ht.1
    rw [intervalIntegral.integral_same, add_zero]
  · obtain rfl := le_antisymm ht.2 ht.1
    rw [sub_self, Real.toNNReal_zero, intervalIntegral.integral_same, add_zero,
      ← (TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen).toStronglyContinuousSemigroup_apply,
      (TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen).map_zero_apply]
  · simp [Measure.restrict_empty]

private lemma isAllenCahnMildSolOn_congr_sol {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) {ya₀ : StateSpaceH}
    {u : ℝ → ℝ} {ya₁ ya₂ : ℝ → StateSpaceH} (heq : Set.EqOn ya₁ ya₂ (Icc t₁ t₂))
    (hsol : IsAllenCahnMildSolOn t₁ t₂ ya₀ u ya₁) :
    IsAllenCahnMildSolOn t₁ t₂ ya₀ u ya₂ := by
  rw [isAllenCahnMildSolOn_iff_isShiftedMildSolOn hle] at hsol ⊢
  exact hsol.congr_sol fun t ht ↦ congrArg toShiftedStateH (heq ht)

private def dyadicPrefixBase (D_p T p : ℝ) (ya₀ : StateSpaceH) :
    DyadicPrefixSol D_p T p ya₀ 0 where
  traj := fun _ ↦ ya₀
  sol := by
    rw [dyadicTime_zero]
    exact isAllenCahnMildSolOn_refl 0 ya₀ _
  norm_end := by simp
  piece_bound k hk := (Nat.not_lt_zero k hk).elim

private def dyadicPrefixStep {D_p T p : ℝ} (hDp : 1 ≤ D_p) (hT0 : 0 < T) (hT1 : T < 1)
    (hp : 1 < p) (hstab : RapidStabRpow D_p p)
    {ya₀ : StateSpaceH} (hya₀ : ‖ya₀‖ ≤ Real.exp (-nullControlExponentConst D_p p / T ^ p))
    (n : ℕ) (prev : DyadicPrefixSol D_p T p ya₀ n) :
    DyadicPrefixSol D_p T p ya₀ (n + 1) := by
  set Q_p := nullControlExponentConst D_p p
  set lam := dyadicDecayRate D_p T p n
  set T_n := dyadicTime T n
  set T_next := dyadicTime T (n + 1)
  have hlam : 2 * Real.pi ^ 2 < lam := two_pi_sq_lt_dyadicDecayRate hDp hT0 hT1 hp n
  have hlam_pos : 0 < lam := by nlinarith [Real.pi_gt_three]
  have hTn_nonneg : 0 ≤ T_n := dyadicTime_nonneg hT0.le n
  have hTn_lt : T_n < T_next := (dyadicTime_strictMono hT0) (Nat.lt_succ_self n)
  have hTp_pos : 0 < T ^ p := Real.rpow_pos_of_pos hT0 p
  have h2pn_pos : (0 : ℝ) < (2 : ℝ) ^ (p * (n : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
  have hsmall : ‖prev.traj T_n‖ ≤ Real.exp (-D_p * lam ^ (p / (p + 1))) := by
    have h1 : ‖prev.traj T_n‖ ≤
        Real.exp (-(Q_p * ((2 : ℝ) ^ (p * (n : ℝ)) - 1) / T ^ p)) *
          Real.exp (-Q_p / T ^ p) :=
      prev.norm_end.trans (mul_le_mul_of_nonneg_left hya₀ (Real.exp_pos _).le)
    have hexp_comb :
        Real.exp (-(Q_p * ((2 : ℝ) ^ (p * (n : ℝ)) - 1) / T ^ p)) * Real.exp (-Q_p / T ^ p) =
          Real.exp (-(Q_p * (2 : ℝ) ^ (p * (n : ℝ)) / T ^ p)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_le :
        D_p * lam ^ (p / (p + 1)) ≤ Q_p * (2 : ℝ) ^ (p * (n : ℝ)) / T ^ p := by
      rw [dyadicDecayRate_rpow hDp hT0 hp n]
      have hconst := (nullControlBaseConst_mul_rpow_lt_exponentConst hDp hp).le
      have hmul := mul_le_mul_of_nonneg_right hconst (div_nonneg h2pn_pos.le hTp_pos.le)
      linarith [show D_p * (nullControlBaseConst D_p p ^ p * (2 : ℝ) ^ (p * (n : ℝ)) / T ^ p) =
          D_p * nullControlBaseConst D_p p ^ p * ((2 : ℝ) ^ (p * (n : ℝ)) / T ^ p) by ring,
        show Q_p * ((2 : ℝ) ^ (p * (n : ℝ)) / T ^ p) = Q_p * (2 : ℝ) ^ (p * (n : ℝ)) / T ^ p by
          ring]
    exact h1.trans (hexp_comb ▸ Real.exp_le_exp.mpr (by linarith))
  let hspec := (hstab hlam).2 T_n (prev.traj T_n) hsmall
  let y_next : ℝ → StateSpaceH := Classical.choose hspec
  have hy_spec := Classical.choose_spec hspec
  have hy_from := hy_spec.1
  have hy_decay := hy_spec.2.2
  have hy_init : y_next T_n = prev.traj T_n := hy_from.continuousOn_and_init.2
  let f_next : ℝ → StateSpaceH := fun t ↦ if t ≤ T_n then prev.traj t else y_next t
  have hf_le : ∀ t ≤ T_n, f_next t = prev.traj t := fun t ht ↦ ite_eq_left ht
  have hsol_prefix : IsAllenCahnMildSolOn 0 T_n ya₀
      (fun t ↦ nullControlFeedback D_p T p t (f_next t)) f_next := by
    have hctrl : (fun t ↦ nullControlFeedback D_p T p t (prev.traj t)) =ᵐ[volume.restrict
        (Ioo 0 T_n)] (fun t ↦ nullControlFeedback D_p T p t (f_next t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [hf_le t ht.2.le]
    exact isAllenCahnMildSolOn_congr_sol hTn_nonneg (fun t ht ↦ (hf_le t ht.2).symm)
      ((isAllenCahnMildSolOn_congr_control hTn_nonneg hctrl).mp prev.sol)
  have heq_next : Set.EqOn y_next f_next (Icc T_n T_next) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · rw [hy_init, hf_le T_n le_rfl]
    · dsimp only [f_next]; exact (ite_eq_right hgt.not_ge).symm
  have hsol_step : IsAllenCahnMildSolOn T_n T_next (f_next T_n)
      (fun t ↦ nullControlFeedback D_p T p t (f_next t)) f_next := by
    have hraw := (isAllenCahnMildSolFrom_def _ _ _ _).mp hy_from T_next hTn_lt.le
    have hraw' := isAllenCahnMildSolOn_congr_sol hTn_lt.le heq_next hraw
    have hctrl : (fun t ↦ modalFeedbackLaw lam (y_next t)) =ᵐ[volume.restrict (Ioo T_n T_next)]
        (fun t ↦ nullControlFeedback D_p T p t (f_next t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [heq_next (Ioo_subset_Icc_self ht),
        nullControlFeedback_eq_of_mem_Ioc hT0 (Ioo_subset_Ioc_self ht)]
    have hinit' : prev.traj T_n = f_next T_n := (hf_le T_n le_rfl).symm
    rwa [← hinit', ← isAllenCahnMildSolOn_congr_control hTn_lt.le hctrl]
  have hsol_glue : IsAllenCahnMildSolOn 0 T_next ya₀
      (fun t ↦ nullControlFeedback D_p T p t (f_next t)) f_next :=
    hsol_prefix.trans hTn_nonneg hTn_lt.le hsol_step
  have hnorm_next : ‖f_next T_next‖ ≤
      Real.exp (-(Q_p * ((2 : ℝ) ^ (p * ((n + 1 : ℕ) : ℝ)) - 1) / T ^ p)) * ‖ya₀‖ := by
    have hfn : f_next T_next = y_next T_next := by
      dsimp only [f_next]; exact ite_eq_right hTn_lt.not_ge
    have hdec := hy_decay T_next hTn_lt.le
    have hnorm_y : ‖y_next T_next‖ ≤
        Real.exp (D_p * lam ^ (p / (p + 1))) * Real.exp (-lam * (T_next - T_n)) * ‖prev.traj T_n‖ :=
      le_trans (by linarith [abs_nonneg (modalFeedbackLaw lam (y_next T_next))]) hdec
    have hstep := step_exponent_eq hDp hT0 hp n
    have hexp_mul :
        Real.exp (D_p * lam ^ (p / (p + 1))) * Real.exp (-lam * (T_next - T_n)) *
            Real.exp (-(Q_p * ((2 : ℝ) ^ (p * (n : ℝ)) - 1) / T ^ p)) =
          Real.exp (-(Q_p * ((2 : ℝ) ^ (p * ((n + 1 : ℕ) : ℝ)) - 1) / T ^ p)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hlhs : D_p * dyadicDecayRate D_p T p n ^ (p / (p + 1)) +
          -dyadicDecayRate D_p T p n * (dyadicTime T (n + 1) - dyadicTime T n) +
          -(nullControlExponentConst D_p p * ((2 : ℝ) ^ (p * (n : ℝ)) - 1) / T ^ p) =
          (D_p * dyadicDecayRate D_p T p n ^ (p / (p + 1)) -
            dyadicDecayRate D_p T p n * (dyadicTime T (n + 1) - dyadicTime T n)) -
            nullControlExponentConst D_p p * ((2 : ℝ) ^ (p * (n : ℝ)) - 1) / T ^ p := by ring
      dsimp only [Q_p, lam, T_next, T_n]
      rw [hlhs, hstep, sub_eq_add_neg, ← neg_add, exponent_telescope_eq n]
    rw [hfn]
    calc ‖y_next T_next‖
        ≤ Real.exp (D_p * lam ^ (p / (p + 1))) * Real.exp (-lam * (T_next - T_n)) *
            ‖prev.traj T_n‖ := hnorm_y
      _ ≤ Real.exp (D_p * lam ^ (p / (p + 1))) * Real.exp (-lam * (T_next - T_n)) *
            (Real.exp (-(Q_p * ((2 : ℝ) ^ (p * (n : ℝ)) - 1) / T ^ p)) * ‖ya₀‖) :=
          mul_le_mul_of_nonneg_left prev.norm_end (by positivity)
      _ = Real.exp (-(Q_p * ((2 : ℝ) ^ (p * ((n + 1 : ℕ) : ℝ)) - 1) / T ^ p)) * ‖ya₀‖ := by
          rw [← mul_assoc, hexp_mul]
  have hpiece : ∀ k < n + 1, ∀ t ∈ Ioc (dyadicTime T k) (dyadicTime T (k + 1)),
      |nullControlFeedback D_p T p t (f_next t)| + ‖f_next t‖ ≤
        Real.exp (D_p * dyadicDecayRate D_p T p k ^ (p / (p + 1))) *
          Real.exp (-(Q_p * ((2 : ℝ) ^ (p * (k : ℝ)) - 1) / T ^ p)) * ‖ya₀‖ := by
    intro k hk t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · have ht_le : t ≤ T_n :=
        ht.2.trans ((dyadicTime_strictMono hT0).monotone (Nat.succ_le_of_lt hlt))
      rw [hf_le t ht_le]
      exact prev.piece_bound k hlt t ht
    · have hfn : f_next t = y_next t := by
        dsimp only [f_next]; exact ite_eq_right ht.1.not_ge
      have hdec := hy_decay t ht.1.le
      have hexp_le1 : Real.exp (-lam * (t - T_n)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have hdec1 : |modalFeedbackLaw lam (y_next t)| + ‖y_next t‖ ≤
          Real.exp (D_p * lam ^ (p / (p + 1))) * ‖prev.traj T_n‖ := by
        calc |modalFeedbackLaw lam (y_next t)| + ‖y_next t‖
            ≤ Real.exp (D_p * lam ^ (p / (p + 1))) * Real.exp (-lam * (t - T_n)) *
                ‖prev.traj T_n‖ := hdec
          _ ≤ Real.exp (D_p * lam ^ (p / (p + 1))) * 1 * ‖prev.traj T_n‖ := by gcongr
          _ = Real.exp (D_p * lam ^ (p / (p + 1))) * ‖prev.traj T_n‖ := by rw [mul_one]
      rw [hfn, nullControlFeedback_eq_of_mem_Ioc hT0 ht (y_next t)]
      calc |modalFeedbackLaw lam (y_next t)| + ‖y_next t‖
          ≤ Real.exp (D_p * lam ^ (p / (p + 1))) * ‖prev.traj T_n‖ := hdec1
        _ ≤ Real.exp (D_p * lam ^ (p / (p + 1))) *
              (Real.exp (-(Q_p * ((2 : ℝ) ^ (p * (k : ℝ)) - 1) / T ^ p)) * ‖ya₀‖) :=
            mul_le_mul_of_nonneg_left prev.norm_end (Real.exp_pos _).le
        _ = Real.exp (D_p * dyadicDecayRate D_p T p k ^ (p / (p + 1))) *
              Real.exp (-(Q_p * ((2 : ℝ) ^ (p * (k : ℝ)) - 1) / T ^ p)) * ‖ya₀‖ := by ring
  exact ⟨f_next, hsol_glue, hnorm_next, hpiece⟩

private def dyadicPrefixChain {D_p T p : ℝ} (hDp : 1 ≤ D_p) (hT0 : 0 < T) (hT1 : T < 1)
    (hp : 1 < p) (hstab : RapidStabRpow D_p p)
    {ya₀ : StateSpaceH} (hya₀ : ‖ya₀‖ ≤ Real.exp (-nullControlExponentConst D_p p / T ^ p)) :
    ∀ n : ℕ, DyadicPrefixSol D_p T p ya₀ n
  | 0 => dyadicPrefixBase D_p T p ya₀
  | n + 1 => dyadicPrefixStep hDp hT0 hT1 hp hstab hya₀ n
      (dyadicPrefixChain hDp hT0 hT1 hp hstab hya₀ n)

private lemma dyadicPrefixChain_step_eq {D_p T p : ℝ} (hDp : 1 ≤ D_p) (hT0 : 0 < T) (hT1 : T < 1)
    (hp : 1 < p) (hstab : RapidStabRpow D_p p)
    {ya₀ : StateSpaceH} (hya₀ : ‖ya₀‖ ≤ Real.exp (-nullControlExponentConst D_p p / T ^ p))
    (n : ℕ) {t : ℝ} (ht : t ≤ dyadicTime T n) :
    (dyadicPrefixChain hDp hT0 hT1 hp hstab hya₀ (n + 1)).traj t =
      (dyadicPrefixChain hDp hT0 hT1 hp hstab hya₀ n).traj t := by
  change (dyadicPrefixStep hDp hT0 hT1 hp hstab hya₀ n
    (dyadicPrefixChain hDp hT0 hT1 hp hstab hya₀ n)).traj t = _
  dsimp only [dyadicPrefixStep]
  exact ite_eq_left ht

private lemma dyadicPrefixChain_mono_eq {D_p T p : ℝ} (hDp : 1 ≤ D_p) (hT0 : 0 < T) (hT1 : T < 1)
    (hp : 1 < p) (hstab : RapidStabRpow D_p p)
    {ya₀ : StateSpaceH} (hya₀ : ‖ya₀‖ ≤ Real.exp (-nullControlExponentConst D_p p / T ^ p))
    {m n : ℕ} (hmn : m ≤ n) {t : ℝ} (ht : t ≤ dyadicTime T m) :
    (dyadicPrefixChain hDp hT0 hT1 hp hstab hya₀ n).traj t =
      (dyadicPrefixChain hDp hT0 hT1 hp hstab hya₀ m).traj t := by
  induction n with
  | zero =>
    obtain rfl := Nat.le_zero.mp hmn
    rfl
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hmn) with hlt | rfl
    · have hm_n : m ≤ n := Nat.lt_succ_iff.mp hlt
      have ht_n : t ≤ dyadicTime T n := ht.trans ((dyadicTime_strictMono hT0).monotone hm_n)
      rw [dyadicPrefixChain_step_eq hDp hT0 hT1 hp hstab hya₀ n ht_n, ih hm_n]
    · rfl

/-! ### Section 4: Extension to `t = T`, Uniqueness on `[0, T]`, and Corollary 1.3 -/

private lemma tendsto_dyadic_decay_zero {Q_p T p : ℝ} (hQp : 0 < Q_p) (hT0 : 0 < T) (hp : 1 < p)
    (ya₀ : StateSpaceH) :
    Tendsto (fun n : ℕ ↦
      Real.exp (-(Q_p * ((2 : ℝ) ^ (p * (n : ℝ)) - 1) / T ^ p)) * ‖ya₀‖) atTop (𝓝 0) := by
  have h2p : 1 < (2 : ℝ) ^ p := by linarith [one_lt_two_rpow_sub_one hp]
  have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (p * (n : ℝ))) atTop atTop := by
    have h := tendsto_pow_atTop_atTop_of_one_lt h2p
    refine h.congr fun n ↦ ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ p) n, ← Real.rpow_mul zero_le_two]
  have hsub : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (p * (n : ℝ)) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) hpow
  have hc : 0 < Q_p / T ^ p := div_pos hQp (Real.rpow_pos_of_pos hT0 p)
  have hmul : Tendsto (fun n : ℕ ↦ -(Q_p / T ^ p) * ((2 : ℝ) ^ (p * (n : ℝ)) - 1)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) hsub
  have hexp : Tendsto (fun n : ℕ ↦
      Real.exp (-(Q_p * ((2 : ℝ) ^ (p * (n : ℝ)) - 1) / T ^ p))) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp hmul).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]; congr 1; ring
  simpa only [zero_mul] using hexp.mul_const ‖ya₀‖

private lemma eq_on_Icc_of_eqOn_Ico_continuousOn {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a < b) {f g : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (heq : Set.EqOn f g (Ico a b)) : Set.EqOn f g (Icc a b) := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with ht_eq | hlt
  · rw [ht_eq]
    have hcw : ContinuousWithinAt (fun s ↦ f s - g s) (Ico a b) b :=
      ((hf.sub hg).continuousWithinAt (right_mem_Icc.mpr hab.le)).mono Ico_subset_Icc_self
    have hmem : f b - g b ∈ closure ({0} : Set E) :=
      hcw.mem_closure (by rw [closure_Ico hab.ne]; exact right_mem_Icc.mpr hab.le) fun s hs ↦ by
        simp only [mem_singleton_iff, sub_eq_zero]
        exact heq hs
    rw [isClosed_singleton.closure_eq, mem_singleton_iff, sub_eq_zero] at hmem
    exact hmem
  · exact heq ⟨ht.1, hlt⟩

private lemma null_controllability_with_explicit_feedback {D_p T p : ℝ} (hDp : 1 ≤ D_p)
    (hT0 : 0 < T) (hT1 : T < 1) (hp : 1 < p) (hstab : RapidStabRpow D_p p)
    {ya₀ : StateSpaceH} (hya₀ : ‖ya₀‖ ≤ Real.exp (-nullControlExponentConst D_p p / T ^ p)) :
    let Q_p := nullControlExponentConst D_p p
    let U_p := nullControlFeedback D_p T p
    ∃ ya : ℝ → StateSpaceH,
      IsAllenCahnMildSolOn 0 T ya₀ (fun t ↦ U_p t (ya t)) ya ∧
      (∀ ya', IsAllenCahnMildSolOn 0 T ya₀ (fun t ↦ U_p t (ya' t)) ya' →
        Set.EqOn ya' ya (Icc 0 T)) ∧
      ya T = 0 ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        |U_p t (ya t)| ≤ Real.exp (Q_p / T ^ p) * ‖ya₀‖) ∧
      eLpNorm (fun t ↦ U_p t (ya t)) ⊤ (volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal (Real.exp (Q_p / T ^ p) * ‖ya₀‖) := by
  intro Q_p U_p
  have hQp_ge1 : 1 ≤ Q_p := one_le_nullControlExponentConst hDp hp
  have hQp_pos : 0 < Q_p := zero_lt_one.trans_le hQp_ge1
  have hTp_pos : 0 < T ^ p := Real.rpow_pos_of_pos hT0 p
  let chain := dyadicPrefixChain hDp hT0 hT1 hp hstab hya₀
  let ya : ℝ → StateSpaceH := fun t ↦
    if 0 < t ∧ t < T then (chain (dyadicIndex T t + 1)).traj t
    else if t ≤ 0 then ya₀ else 0
  have hya_zero : ya 0 = ya₀ := by simp [ya]
  have hya_T : ya T = 0 := by
    have hnot2 : ¬(T ≤ 0) := not_le.mpr hT0
    simp [ya, hnot2]
  have hya_eq_chain : ∀ n : ℕ, Set.EqOn (chain n).traj ya (Icc 0 (dyadicTime T n)) := by
    intro n t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [hya_zero, (chain n).sol.init (dyadicTime_nonneg hT0.le n)]
    · have htT : t < T := lt_of_le_of_lt ht.2 (dyadicTime_lt hT0 n)
      have hya_t : ya t = (chain (dyadicIndex T t + 1)).traj t := by
        dsimp only [ya]; exact ite_eq_left (⟨ht0, htT⟩ : 0 < t ∧ t < T)
      obtain ⟨hlow, hhigh⟩ := dyadicIndex_mem_Ioc ht0 htT
      have hidx_lt : dyadicIndex T t < n := by
        by_contra hnot
        have hle := (dyadicTime_strictMono hT0).monotone (not_lt.mp hnot)
        linarith [ht.2]
      rw [hya_t]
      exact dyadicPrefixChain_mono_eq hDp hT0 hT1 hp hstab hya₀ (Nat.succ_le_of_lt hidx_lt) hhigh
  let u : ℝ → ℝ := fun t ↦ U_p t (ya t)
  have hsol_prefix : ∀ n : ℕ, IsAllenCahnMildSolOn 0 (dyadicTime T n) ya₀ u ya := by
    intro n
    have hctrl : (fun t ↦ U_p t ((chain n).traj t)) =ᵐ[volume.restrict (Ioo 0 (dyadicTime T n))]
        u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [u]
      rw [hya_eq_chain n (Ioo_subset_Icc_self ht)]
    exact isAllenCahnMildSolOn_congr_sol (dyadicTime_nonneg hT0.le n) (hya_eq_chain n)
      ((isAllenCahnMildSolOn_congr_control (dyadicTime_nonneg hT0.le n) hctrl).mp (chain n).sol)
  let L : ℝ := Real.exp (Q_p / T ^ p) * ‖ya₀‖
  have hL_nn : 0 ≤ L := mul_nonneg (Real.exp_pos _).le (norm_nonneg ya₀)
  have hbd_piece : ∀ t ∈ Ioo 0 T,
      |u t| + ‖ya t‖ ≤
        Real.exp (D_p * dyadicDecayRate D_p T p (dyadicIndex T t) ^ (p / (p + 1))) *
          Real.exp (-(Q_p * ((2 : ℝ) ^ (p * (dyadicIndex T t : ℝ)) - 1) / T ^ p)) * ‖ya₀‖ := by
    intro t ht
    set k := dyadicIndex T t
    obtain ⟨h1, h2⟩ := dyadicIndex_mem_Ioc ht.1 ht.2
    have hya_k : ya t = (chain (k + 1)).traj t := by
      dsimp only [ya]; exact ite_eq_left ht
    have hbd := (chain (k + 1)).piece_bound k (Nat.lt_succ_self k) t ⟨h1, h2⟩
    simpa only [u, ← hya_k] using hbd
  have hbd_tail : ∀ {t : ℝ} (ht : t ∈ Ioo 0 T), 1 ≤ dyadicIndex T t →
      |u t| + ‖ya t‖ ≤
        Real.exp (-(Q_p * ((2 : ℝ) ^ (p * ((dyadicIndex T t - 1 : ℕ) : ℝ)) - 1) / T ^ p)) *
          ‖ya₀‖ := by
    intro t ht hk
    set k := dyadicIndex T t
    have hbd := hbd_piece t ht
    have hexp_le := decay_bound_ge_one_le hDp hT0 hp hk
    have hmul :
        Real.exp (D_p * dyadicDecayRate D_p T p k ^ (p / (p + 1))) *
            Real.exp (-(Q_p * ((2 : ℝ) ^ (p * (k : ℝ)) - 1) / T ^ p)) ≤
          Real.exp (-(Q_p * ((2 : ℝ) ^ (p * ((k - 1 : ℕ) : ℝ)) - 1) / T ^ p)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    exact hbd.trans (mul_le_mul_of_nonneg_right hmul (norm_nonneg ya₀))
  have hbd_Ioo : ∀ t ∈ Ioo 0 T, |u t| + ‖ya t‖ ≤ L := by
    intro t ht
    by_cases hk0 : dyadicIndex T t = 0
    · have hbd := hbd_piece t ht
      rw [hk0, Nat.cast_zero, mul_zero, Real.rpow_zero, sub_self, mul_zero, zero_div, neg_zero,
        Real.exp_zero, mul_one] at hbd
      have hexp0 : D_p * dyadicDecayRate D_p T p 0 ^ (p / (p + 1)) ≤ Q_p / T ^ p := by
        rw [dyadicDecayRate_rpow hDp hT0 hp 0, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
        calc D_p * (nullControlBaseConst D_p p ^ p / T ^ p)
            = D_p * nullControlBaseConst D_p p ^ p / T ^ p := by ring
          _ ≤ Q_p / T ^ p :=
              div_le_div_of_nonneg_right (nullControlBaseConst_mul_rpow_lt_exponentConst hDp hp).le
                hTp_pos.le
      exact hbd.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp0) (norm_nonneg ya₀))
    · have hk1 : 1 ≤ dyadicIndex T t := Nat.one_le_iff_ne_zero.mpr hk0
      have hbd := hbd_tail ht hk1
      have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (p * ((dyadicIndex T t - 1 : ℕ) : ℝ)) :=
        Real.one_le_rpow one_le_two (by positivity)
      have hexp_nonpos :
          -(Q_p * ((2 : ℝ) ^ (p * ((dyadicIndex T t - 1 : ℕ) : ℝ)) - 1) / T ^ p) ≤ Q_p / T ^ p := by
        have h1 : 0 ≤ Q_p * ((2 : ℝ) ^ (p * ((dyadicIndex T t - 1 : ℕ) : ℝ)) - 1) / T ^ p := by
          positivity
        have h2 : 0 ≤ Q_p / T ^ p := div_nonneg hQp_pos.le hTp_pos.le
        linarith
      exact hbd.trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_nonpos) (norm_nonneg ya₀))
  have hya_bd_Icc : ∀ t ∈ Icc 0 T, ‖ya t‖ ≤ L := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [hya_zero]
      have h1 : 1 ≤ Real.exp (Q_p / T ^ p) := Real.one_le_exp (div_nonneg hQp_pos.le hTp_pos.le)
      exact le_mul_of_one_le_left (norm_nonneg ya₀) h1
    · rcases eq_or_lt_of_le ht.2 with rfl | htT
      · rw [hya_T, norm_zero]; exact hL_nn
      · exact le_trans (by linarith [abs_nonneg (u t)]) (hbd_Ioo t ⟨ht0, htT⟩)
  have hya_cont : ContinuousOn ya (Icc 0 T) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with ht_eq | htT
    · rw [ht_eq, continuousWithinAt_iff_continuousAt_domRestrict _ (right_mem_Icc.mpr hT0.le)]
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hlim := tendsto_dyadic_decay_zero hQp_pos hT0 hp ya₀
      obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
      have hN' : Real.exp (-(Q_p * ((2 : ℝ) ^ (p * (N : ℝ)) - 1) / T ^ p)) * ‖ya₀‖ < ε := by
        simpa using hN
      refine ⟨T - dyadicTime T (N + 1), sub_pos.mpr (dyadicTime_lt hT0 (N + 1)), fun {x} hx ↦ ?_⟩
      change dist (ya x.1) (ya T) < ε
      rw [hya_T, dist_zero_right]
      rcases eq_or_lt_of_le x.2.2 with hxeq | hxT
      · rw [hxeq, hya_T, norm_zero]; exact hε
      · have hdist : |x.1 - T| < T - dyadicTime T (N + 1) := by
          simpa only [Subtype.dist_eq, Real.dist_eq] using hx
        have hx_gt : dyadicTime T (N + 1) < x.1 := by linarith [(abs_lt.mp hdist).1]
        have hx0 : 0 < x.1 := lt_of_le_of_lt (dyadicTime_nonneg hT0.le (N + 1)) hx_gt
        have hx_ioo : x.1 ∈ Ioo 0 T := ⟨hx0, hxT⟩
        obtain ⟨_, hhigh⟩ := dyadicIndex_mem_Ioc hx0 hxT
        have hN_lt_idx : N + 1 < dyadicIndex T x.1 + 1 := by
          by_contra hnot
          have hle := (dyadicTime_strictMono hT0).monotone (not_lt.mp hnot)
          linarith
        have hk1 : 1 ≤ dyadicIndex T x.1 := by omega
        have hN_le : N ≤ dyadicIndex T x.1 - 1 := by omega
        have hbd := hbd_tail hx_ioo hk1
        have hy_le : ‖ya x.1‖ ≤
            Real.exp (-(Q_p * ((2 : ℝ) ^ (p * ((dyadicIndex T x.1 - 1 : ℕ) : ℝ)) - 1) / T ^ p)) *
              ‖ya₀‖ :=
          le_trans (by linarith [abs_nonneg (u x.1)]) hbd
        have hpow_le : (2 : ℝ) ^ (p * (N : ℝ)) ≤
            (2 : ℝ) ^ (p * ((dyadicIndex T x.1 - 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN_le) (by positivity))
        have hexp_le :
            -(Q_p * ((2 : ℝ) ^ (p * ((dyadicIndex T x.1 - 1 : ℕ) : ℝ)) - 1) / T ^ p) ≤
              -(Q_p * ((2 : ℝ) ^ (p * (N : ℝ)) - 1) / T ^ p) := by
          gcongr
        exact (hy_le.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le)
          (norm_nonneg ya₀))).trans_lt hN'
    · obtain ⟨n, hn⟩ := ((tendsto_dyadicTime T).eventually (Ioi_mem_nhds htT)).exists
      have hc_n := ((isAllenCahnMildSolOn_def _ _ _ _ _).mp (hsol_prefix n)).1
      exact (hc_n t ⟨ht.1, hn.le⟩).mono_of_mem_nhdsWithin <|
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Iio (dyadicTime T n), isOpen_Iio.mem_nhds hn, fun x hx ↦ ⟨hx.2.1, hx.1.le⟩⟩
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Ioo 0 T)) := by
    let piece : ℕ → ℝ → ℝ := fun n ↦
      (Ioc (dyadicTime T n) (dyadicTime T (n + 1))).indicator
        (fun τ ↦ modalFeedbackLaw (dyadicDecayRate D_p T p n) (ya τ))
    have hpiece_meas : ∀ n : ℕ, AEStronglyMeasurable (piece n) (volume.restrict (Ioo 0 T)) := by
      intro n
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc]
      have hsub : Ioc (dyadicTime T n) (dyadicTime T (n + 1)) ⊆ Ioo 0 T := fun τ hτ ↦
        ⟨lt_of_le_of_lt (dyadicTime_nonneg hT0.le n) hτ.1,
          lt_of_le_of_lt hτ.2 (dyadicTime_lt hT0 (n + 1))⟩
      rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
      have hsub_icc : Icc (dyadicTime T n) (dyadicTime T (n + 1)) ⊆ Icc 0 T :=
        Icc_subset_Icc (dyadicTime_nonneg hT0.le n) (dyadicTime_lt hT0 (n + 1)).le
      have hcont : ContinuousOn (fun τ ↦ modalFeedbackLaw (dyadicDecayRate D_p T p n) (ya τ))
          (Icc (dyadicTime T n) (dyadicTime T (n + 1))) :=
        (modalFeedbackLaw (dyadicDecayRate D_p T p n)).continuous.comp_continuousOn
          (hya_cont.mono hsub_icc)
      exact (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    refine aestronglyMeasurable_of_tendsto_ae (f := fun N t ↦ ∑ n ∈ Finset.range N, piece n t)
      atTop (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ hpiece_meas n) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    set k := dyadicIndex T t
    obtain ⟨h1, h2⟩ := dyadicIndex_mem_Ioc ht.1 ht.2
    refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN ↦ ?_
    rw [Finset.sum_eq_single k]
    · dsimp only [piece]
      rw [indicator_of_mem (⟨h1, h2⟩ : t ∈ Ioc (dyadicTime T k) (dyadicTime T (k + 1)))]
      exact (nullControlFeedback_eq_of_mem_Ioc hT0 ⟨h1, h2⟩ (ya t)).symm
    · intro n _ hnk
      dsimp only [piece]
      rw [indicator_of_notMem]
      intro hm
      exact hnk (dyadicIndex_eq_of_mem_Ioc hT0 hm.1 hm.2).symm
    · intro hk_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hN)) hk_not
  have hu_ae_bd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), |u t| ≤ L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact le_trans (by linarith [norm_nonneg (ya t)]) (hbd_Ioo t ht)
  have hu_int : IntervalIntegrable u volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT0.le]
    refine (integrableOn_const (C := L) (hs := by simp [Real.volume_Ioo])).mono' hu_meas ?_
    filter_upwards [hu_ae_bd] with t ht
    rwa [Real.norm_eq_abs]
  have hu_elpn : eLpNorm u ⊤ (volume.restrict (Ioo 0 T)) ≤ ENNReal.ofReal L := by
    rw [eLpNorm_exponent_top hu_meas]
    exact eLpNormEssSup_le_of_ae_bound (by simpa only [Real.norm_eq_abs] using hu_ae_bd)
  let wa₀ := toShiftedStateH ya₀
  let wa : ℝ → StateSpaceH := fun t ↦ toShiftedStateH (ya t)
  have hwa_cont : ContinuousOn wa (Icc 0 T) := toShiftedStateH.continuous.comp_continuousOn hya_cont
  have hsh_prefix : ∀ n : ℕ, IsShiftedMildSolOn 0 (dyadicTime T n) wa₀ u wa := fun n ↦
    (isAllenCahnMildSolOn_iff_isShiftedMildSolOn (dyadicTime_nonneg hT0.le n) ya₀ u ya).mp
      (hsol_prefix n)
  have hwa_ode : ∀ t ∈ Icc 0 T,
      (wa t).snd = wa₀.snd + ∫ τ in (0 : ℝ)..t, ((1 - Real.pi ^ 2 / 4) * (wa τ).snd + u τ) := by
    let rhs : ℝ → ℝ := fun τ ↦ (1 - Real.pi ^ 2 / 4) * (wa τ).snd + u τ
    have hrhs_ii : IntervalIntegrable rhs volume 0 T :=
      intervalIntegrable_ode_rhs hT0.le hwa_cont hu_int
    have hrhs_int_icc : IntegrableOn rhs (Icc 0 T) volume := by
      have hrhs_ioo : IntegrableOn rhs (Ioo 0 T) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hT0.le).mp hrhs_ii
      exact hrhs_ioo.congr_set_ae Ioo_ae_eq_Icc.symm
    have hint_cont : ContinuousOn (fun t ↦ wa₀.snd + ∫ τ in (0 : ℝ)..t, rhs τ) (Icc 0 T) := by
      have hc := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) (μ := volume)
        (by rwa [uIcc_of_le hT0.le])
      rw [uIcc_of_le hT0.le] at hc
      exact continuousOn_const.add hc
    let eqv := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
    have hsnd_cont : ContinuousOn (fun t ↦ (wa t).snd) (Icc 0 T) :=
      continuous_snd.comp_continuousOn (eqv.continuous.comp_continuousOn hwa_cont)
    have hagree_ico : Set.EqOn (fun t ↦ (wa t).snd) (fun t ↦ wa₀.snd + ∫ τ in (0 : ℝ)..t, rhs τ)
        (Ico 0 T) := by
      intro t ht
      obtain ⟨n, hn⟩ := ((tendsto_dyadicTime T).eventually (Ioi_mem_nhds ht.2)).exists
      exact ((isShiftedMildSolOn_def _ _ _ _ _).mp (hsh_prefix n)).2.2.1 t ⟨ht.1, hn.le⟩
    exact eq_on_Icc_of_eqOn_Ico_continuousOn hT0 hsnd_cont hint_cont hagree_ico
  have hw_ex : ∀ n : ℕ, ∃ wH1 : ℝ → UnitIntervalH10,
      MemLp wH1 2 (volume.restrict (Ioo 0 (dyadicTime T n))) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 (dyadicTime T n)),
        TauCeti.W1p.value (wH1 t : UnitIntervalH1) = (wa t).fst := by
    intro n
    obtain ⟨_, _, _, hh⟩ := (isShiftedMildSolOn_def _ _ _ _ _).mp (hsh_prefix n)
    exact ((isDirichletHeatMildSolOn_def _ _ _ _ _).mp hh).2.2
  let wH1_seq : ℕ → ℝ → UnitIntervalH10 := fun n ↦ Classical.choose (hw_ex n)
  let wH1 : ℝ → UnitIntervalH10 := fun t ↦
    if 0 < t ∧ t < T then wH1_seq (dyadicIndex T t + 1) t else 0
  have hwH1_val : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      TauCeti.W1p.value (wH1 t : UnitIntervalH1) = (wa t).fst := by
    have hbad_sub :
        { t : ℝ | t ∈ Ioo 0 T ∧ TauCeti.W1p.value (wH1 t : UnitIntervalH1) ≠ (wa t).fst } ⊆
          (Set.range (fun k : ℕ ↦ dyadicTime T (k + 1))) ∪
            ⋃ k : ℕ, { t : ℝ | t ∈ Ioo 0 (dyadicTime T (k + 1)) ∧
              TauCeti.W1p.value (wH1_seq (k + 1) t : UnitIntervalH1) ≠ (wa t).fst } := by
      rintro t ⟨ht_ioo, hne⟩
      set k := dyadicIndex T t
      obtain ⟨_, h2⟩ := dyadicIndex_mem_Ioc ht_ioo.1 ht_ioo.2
      rcases eq_or_lt_of_le h2 with heq | hlt
      · exact Or.inl ⟨k, heq.symm⟩
      · refine Or.inr (mem_iUnion.mpr ⟨k, ⟨ht_ioo.1, hlt⟩, ?_⟩)
        have hw_eq : wH1 t = wH1_seq (k + 1) t := by
          dsimp only [wH1]; exact ite_eq_left ht_ioo
        rwa [← hw_eq]
    have hnull_pts : volume (Set.range (fun k : ℕ ↦ dyadicTime T (k + 1))) = 0 :=
      (Set.countable_range _).measure_zero volume
    have hnull_pieces : volume (⋃ k : ℕ, { t : ℝ | t ∈ Ioo 0 (dyadicTime T (k + 1)) ∧
        TauCeti.W1p.value (wH1_seq (k + 1) t : UnitIntervalH1) ≠ (wa t).fst }) = 0 := by
      refine measure_iUnion_null fun k ↦ ?_
      have hae := (Classical.choose_spec (hw_ex (k + 1))).2
      rw [ae_restrict_iff' measurableSet_Ioo] at hae
      simpa only [ae_iff, not_imp, mem_ofPred_eq] using hae
    have hnull : volume { t : ℝ | t ∈ Ioo 0 T ∧
        TauCeti.W1p.value (wH1 t : UnitIntervalH1) ≠ (wa t).fst } = 0 :=
      measure_mono_null hbad_sub (measure_union_null hnull_pts hnull_pieces)
    rw [ae_restrict_iff' measurableSet_Ioo]
    simpa only [ae_iff, not_imp, mem_ofPred_eq] using hnull
  have hwH1_ae_eq_seq : ∀ n : ℕ,
      wH1 =ᵐ[volume.restrict (Ioo 0 (dyadicTime T n))] wH1_seq n := by
    intro n
    have hsub : Ioo 0 (dyadicTime T n) ⊆ Ioo 0 T :=
      Ioo_subset_Ioo_right (dyadicTime_lt hT0 n).le
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub hwH1_val
    have h2 := (Classical.choose_spec (hw_ex n)).2
    filter_upwards [h1, h2] with t ht1 ht2
    exact Subtype.ext (TauCeti.W1p.ext_value (ht1.trans ht2.symm))
  have hwH1_mem_prefix : ∀ n : ℕ, MemLp wH1 2 (volume.restrict (Ioo 0 (dyadicTime T n))) :=
    fun n ↦ (Classical.choose_spec (hw_ex n)).1.ae_eq (hwH1_ae_eq_seq n).symm
  have hwa_snd_bd : ∀ t ∈ Icc 0 T, |(wa t).snd| ≤ L := by
    intro t ht
    have hnorm := hya_bd_Icc t ht
    have hsnd : |(ya t).snd| ≤ ‖ya t‖ := by
      rw [norm_stateSpaceH]; exact le_add_of_nonneg_left (norm_nonneg _)
    simpa only [wa, toShiftedStateH_apply, WithLp.toLp_snd] using hsnd.trans hnorm
  let K_en : ℝ := (1 / 2 : ℝ) * L ^ 2 + (1 / 2 : ℝ) * L ^ 4
  let C_w_T : ℝ := (‖wa₀.fst‖ ^ 2 + K_en * T) * Real.exp (3 * T)
  let C_grad : ℝ := (1 / 2 : ℝ) * (‖wa₀.fst‖ ^ 2 + (3 * C_w_T + K_en) * T)
  have hK_nn : 0 ≤ K_en := by dsimp only [K_en]; positivity
  have hCw_nn : 0 ≤ C_w_T := mul_nonneg (by positivity) (Real.exp_pos _).le
  have hCgrad_nn : 0 ≤ C_grad := by dsimp only [C_grad]; positivity
  have hgrad_unif : ∀ n : ℕ,
      ∫ t in (0 : ℝ)..(dyadicTime T n),
        ‖TauCeti.W1p.gradient (wH1 t : UnitIntervalH1)‖ ^ 2 ≤ C_grad := by
    intro n
    have hTn := dyadicTime_nonneg hT0.le n
    have hTn_lt := dyadicTime_lt hT0 n
    have hsub : Ioo 0 (dyadicTime T n) ⊆ Ioo 0 T := Ioo_subset_Ioo_right hTn_lt.le
    have hsub_icc : Icc 0 (dyadicTime T n) ⊆ Icc 0 T := Icc_subset_Icc_right hTn_lt.le
    have hen := shiftedMildSolOn_uniform_energy_bound_of_boundedControl hTn (hsh_prefix n)
      (ae_restrict_of_ae_restrict_of_subset hsub hu_ae_bd)
      (fun t ht ↦ hwa_snd_bd t (hsub_icc ht)) (hwH1_mem_prefix n)
      (ae_restrict_of_ae_restrict_of_subset hsub hwH1_val)
    have hen2 := hen.2
    rw [sub_zero] at hen2
    have hCw_le : (‖wa₀.fst‖ ^ 2 + K_en * dyadicTime T n) * Real.exp (3 * dyadicTime T n) ≤
        C_w_T := by
      dsimp only [C_w_T]
      exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTn_lt.le hK_nn))
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    have h3 : (3 * ((‖wa₀.fst‖ ^ 2 + K_en * dyadicTime T n) * Real.exp (3 * dyadicTime T n)) +
        K_en) * dyadicTime T n ≤ (3 * C_w_T + K_en) * T :=
      mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hCw_le (by norm_num)) le_rfl)
        hTn_lt.le hTn (by positivity)
    have hbound : (1 / 2 : ℝ) * (‖wa₀.fst‖ ^ 2 + (3 * ((‖wa₀.fst‖ ^ 2 + K_en * dyadicTime T n) *
        Real.exp (3 * dyadicTime T n)) + K_en) * dyadicTime T n) ≤ C_grad := by
      dsimp only [C_grad]; linarith
    exact hen2.trans hbound
  let μ := volume.restrict (Ioo 0 T)
  have hwH1_meas : AEStronglyMeasurable wH1 μ := by
    refine aestronglyMeasurable_of_tendsto_ae
      (f := fun n t ↦ (Ioo 0 (dyadicTime T n)).indicator wH1 t) atTop ?_ ?_
    · intro n
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo_right (dyadicTime_lt hT0 n).le)]
      exact (hwH1_mem_prefix n).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      obtain ⟨N, hN⟩ := ((tendsto_dyadicTime T).eventually (Ioi_mem_nhds ht.2)).exists
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have ht_n : t ∈ Ioo 0 (dyadicTime T n) :=
        ⟨ht.1, hN.trans_le ((dyadicTime_strictMono hT0).monotone hn)⟩
      exact indicator_of_mem ht_n wH1
  let g_grad : ℕ → ℝ → ℝ≥0∞ := fun n ↦
    (Ioo 0 (dyadicTime T n)).indicator
      (fun t ↦ ENNReal.ofReal (‖TauCeti.W1p.gradient (wH1 t : UnitIntervalH1)‖ ^ 2))
  have hg_meas : ∀ n : ℕ, AEMeasurable (g_grad n) μ := by
    intro n
    rw [aemeasurable_indicator_iff measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right (dyadicTime_lt hT0 n).le)]
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (((memLp_gradient_of_memLp_H10
        (hwH1_mem_prefix n)).aestronglyMeasurable.norm.pow 2).aemeasurable)
  have hg_mono : Monotone g_grad := by
    intro m n hmn
    exact indicator_le_indicator_of_subset
      (Ioo_subset_Ioo_right ((dyadicTime_strictMono hT0).monotone hmn)) (fun _ ↦ bot_le)
  have hg_lint : ∀ n : ℕ, ∫⁻ t, g_grad n t ∂μ ≤ ENNReal.ofReal C_grad := by
    intro n
    dsimp only [g_grad]
    rw [lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right (dyadicTime_lt hT0 n).le)]
    have hgrad_int : Integrable (fun t ↦ ‖TauCeti.W1p.gradient (wH1 t : UnitIntervalH1)‖ ^ 2)
        (volume.restrict (Ioo 0 (dyadicTime T n))) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (memLp_gradient_of_memLp_H10 (hwH1_mem_prefix n)).integrable_norm_rpow
          (by norm_num) (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal hgrad_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (dyadicTime_nonneg hT0.le n)]
    exact hgrad_unif n
  have hsup_lint : ∫⁻ t, ⨆ n : ℕ, g_grad n t ∂μ ≤ ENNReal.ofReal C_grad :=
    (lintegral_iSup' hg_meas (Eventually.of_forall fun _ _ _ hmn ↦ hg_mono hmn _)).trans_le
      (iSup_le hg_lint)
  have hwH1_grad_lint :
      ∫⁻ t, ENNReal.ofReal (‖TauCeti.W1p.gradient (wH1 t : UnitIntervalH1)‖ ^ 2) ∂μ ≤
        ENNReal.ofReal C_grad := by
    refine (lintegral_mono_ae ?_).trans hsup_lint
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    obtain ⟨n, hn⟩ := ((tendsto_dyadicTime T).eventually (Ioi_mem_nhds ht.2)).exists
    have hval :
        ENNReal.ofReal (‖TauCeti.W1p.gradient (wH1 t : UnitIntervalH1)‖ ^ 2) = g_grad n t :=
      (indicator_of_mem (⟨ht.1, hn⟩ : t ∈ Ioo 0 (dyadicTime T n))
        (fun s ↦
          ENNReal.ofReal (‖TauCeti.W1p.gradient (wH1 s : UnitIntervalH1)‖ ^ 2))).symm
    exact hval.le.trans (le_iSup (fun m ↦ g_grad m t) n)
  have hwH1_mem : MemLp wH1 2 μ := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hwH1_meas,
      ENNReal.toReal_ofNat]
    refine (lintegral_mono fun t ↦ ?_).trans_lt <|
      (lintegral_const_mul' (ENNReal.ofReal (1 + 1 / Real.pi ^ 2)) _
        ENNReal.ofReal_ne_top).trans_lt <|
        (mul_le_mul_of_nonneg_left hwH1_grad_lint (by positivity)).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 + 1 / Real.pi ^ 2)]
    exact ENNReal.ofReal_le_ofReal (norm_unitIntervalH10_sq_le_mul_norm_gradient_sq (wH1 t))
  have hwa_bd_Ioo : ∀ᵐ t ∂μ, ‖wa t‖ ≤ 2 * L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (norm_toShiftedStateH_le (ya t)).trans
      (mul_le_mul_of_nonneg_left (hya_bd_Icc t (Ioo_subset_Icc_self ht)) zero_le_two)
  have hf_int : IntegrableOn (shiftedForcing wa u) (Ioo 0 T) :=
    integrableOn_shiftedForcing_of_bounded hT0.le (hwa_cont.aestronglyMeasurable measurableSet_Icc
      |>.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
      (mul_nonneg zero_le_two hL_nn) hwa_bd_Ioo hu_int hwH1_mem hwH1_val
  obtain ⟨z, hz_sol, _⟩ := existsUnique_dirichletHeatMildSolOn hT0 wa₀.fst hf_int
  obtain ⟨hz_cont, hz_mild, _⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hz_sol
  let eqv := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
  have hwa_fst_cont : ContinuousOn (fun t ↦ (wa t).fst) (Icc 0 T) :=
    continuous_fst.comp_continuousOn (eqv.continuous.comp_continuousOn hwa_cont)
  have hwa_fst_agree : Set.EqOn (fun t ↦ (wa t).fst) z (Ico 0 T) := by
    intro t ht
    obtain ⟨n, hn⟩ := ((tendsto_dyadicTime T).eventually (Ioi_mem_nhds ht.2)).exists
    obtain ⟨_, _, _, hh_n⟩ := (isShiftedMildSolOn_def _ _ _ _ _).mp (hsh_prefix n)
    have hm_n := ((isDirichletHeatMildSolOn_def _ _ _ _ _).mp hh_n).2.1 t ⟨ht.1, hn.le⟩
    rw [hz_mild t (Ico_subset_Icc_self ht)]
    simpa only [mildHeatCurve_def, shiftedForcing_def] using hm_n
  have hwa_fst_eq : Set.EqOn (fun t ↦ (wa t).fst) z (Icc 0 T) :=
    eq_on_Icc_of_eqOn_Ico_continuousOn hT0 hwa_fst_cont hz_cont hwa_fst_agree
  have hheat_T : IsDirichletHeatMildSolOn 0 T wa₀.fst (fun τ ↦ (wa τ).fst - boundaryLiftOp (u τ) -
      cubicNemytskiiL2 (boundaryLiftOp (wa τ).snd + (wa τ).fst)) (fun t ↦ (wa t).fst) := by
    refine (isDirichletHeatMildSolOn_def _ _ _ _ _).mpr ⟨hwa_fst_cont, fun t ht ↦ ?_,
      ⟨wH1, hwH1_mem, hwH1_val⟩⟩
    have hwa_fst_t := hwa_fst_eq ht
    dsimp only at hwa_fst_t
    rw [hwa_fst_t, hz_mild t ht]
    simp_rw [shiftedForcing_def]
  have hsol_T : IsAllenCahnMildSolOn 0 T ya₀ u ya :=
    (isAllenCahnMildSolOn_iff_isShiftedMildSolOn hT0.le ya₀ u ya).mpr
      ((isShiftedMildSolOn_def _ _ _ _ _).mpr ⟨hwa_cont, hu_int, hwa_ode, hheat_T⟩)
  have huniq : ∀ ya', IsAllenCahnMildSolOn 0 T ya₀ (fun t ↦ U_p t (ya' t)) ya' →
      Set.EqOn ya' ya (Icc 0 T) := by
    intro ya' hya'
    have huniq_prefix : ∀ n : ℕ, Set.EqOn ya' ya (Icc 0 (dyadicTime T n)) := by
      intro n
      induction n with
      | zero =>
        intro t ht
        rw [dyadicTime_zero] at ht
        obtain rfl := le_antisymm ht.2 ht.1
        rw [hya'.init hT0.le, hya_zero]
      | succ n ih =>
        intro t ht
        rcases le_or_gt t (dyadicTime T n) with hle | hgt
        · exact ih ⟨ht.1, hle⟩
        · have hTn_le_next : dyadicTime T n ≤ dyadicTime T (n + 1) :=
            ((dyadicTime_strictMono hT0) (Nat.lt_succ_self n)).le
          have hTn_nonneg : 0 ≤ dyadicTime T n := dyadicTime_nonneg hT0.le n
          have hTnext_lt : dyadicTime T (n + 1) < T := dyadicTime_lt hT0 (n + 1)
          have hsub' := hya'.mono_Icc hTn_nonneg hTn_le_next hTnext_lt.le
          have hsub := hsol_T.mono_Icc hTn_nonneg hTn_le_next hTnext_lt.le
          have hinit_eq : ya' (dyadicTime T n) = ya (dyadicTime T n) :=
            ih (right_mem_Icc.mpr hTn_nonneg)
          rw [hinit_eq] at hsub'
          set lam := dyadicDecayRate D_p T p n
          have hctrl' : (fun τ ↦ U_p τ (ya' τ)) =ᵐ[volume.restrict
              (Ioo (dyadicTime T n) (dyadicTime T (n + 1)))]
              (fun τ ↦ modalFeedbackLaw lam (ya' τ)) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
            exact nullControlFeedback_eq_of_mem_Ioc hT0 (Ioo_subset_Ioc_self hτ) (ya' τ)
          have hctrl : (fun τ ↦ U_p τ (ya τ)) =ᵐ[volume.restrict
              (Ioo (dyadicTime T n) (dyadicTime T (n + 1)))]
              (fun τ ↦ modalFeedbackLaw lam (ya τ)) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
            exact nullControlFeedback_eq_of_mem_Ioc hT0 (Ioo_subset_Ioc_self hτ) (ya τ)
          have hsub'_K := (isAllenCahnMildSolOn_congr_control hTn_le_next hctrl').mp hsub'
          have hsub_K := (isAllenCahnMildSolOn_congr_control hTn_le_next hctrl).mp hsub
          exact eqOn_allenCahnMildSolOn_lipschitzFeedback hTn_le_next
            (norm_nonneg (modalFeedbackLaw lam)) (modalFeedbackLaw lam)
            (fun y₁ y₂ ↦ by
              rw [← Real.norm_eq_abs, ← map_sub]
              exact (modalFeedbackLaw lam).le_opNorm _)
            hsub'_K hsub_K ⟨hgt.le, ht.2⟩
    have hagree_ico : Set.EqOn ya' ya (Ico 0 T) := by
      intro t ht
      obtain ⟨n, hn⟩ := ((tendsto_dyadicTime T).eventually (Ioi_mem_nhds ht.2)).exists
      exact huniq_prefix n ⟨ht.1, hn.le⟩
    exact eq_on_Icc_of_eqOn_Ico_continuousOn hT0
      ((isAllenCahnMildSolOn_def _ _ _ _ _).mp hya').1 hya_cont hagree_ico
  exact ⟨ya, hsol_T, huniq, hya_T, hu_ae_bd, hu_elpn⟩

/-- **Appendix B explicit feedback null controllability**: given `T ∈ (0, 1)`, `p > 1`, and the
constant `D_p ≥ 1` from `exists_quantitative_rapid_stabilization_rpow`, the piecewise modal
feedback `nullControlFeedback D_p T p` steers every initial datum `‖ya₀‖ ≤ exp(-Q_p / T^p)` to
`ya T = 0` with `L^∞(0, T)` control bound `exp(Q_p / T^p) ‖ya₀‖`. -/
theorem nullControlFeedback_null_controllability {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1)
    {p : ℝ} (hp : 1 < p) :
    ∃ D_p : ℝ, 1 ≤ D_p ∧
      let Q_p := nullControlExponentConst D_p p
      let U_p := nullControlFeedback D_p T p
      1 ≤ Q_p ∧
      ∀ {ya₀ : StateSpaceH}, ‖ya₀‖ ≤ Real.exp (-Q_p / T ^ p) →
        ∃ ya : ℝ → StateSpaceH,
          IsAllenCahnMildSolOn 0 T ya₀ (fun t ↦ U_p t (ya t)) ya ∧
          (∀ ya', IsAllenCahnMildSolOn 0 T ya₀ (fun t ↦ U_p t (ya' t)) ya' →
            Set.EqOn ya' ya (Icc 0 T)) ∧
          ya T = 0 ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 T),
            |U_p t (ya t)| ≤ Real.exp (Q_p / T ^ p) * ‖ya₀‖) ∧
          eLpNorm (fun t ↦ U_p t (ya t)) ⊤ (volume.restrict (Ioo 0 T)) ≤
            ENNReal.ofReal (Real.exp (Q_p / T ^ p) * ‖ya₀‖) := by
  obtain ⟨D_p, hDp, hstab⟩ := exists_quantitative_rapid_stabilization_rpow hp
  refine ⟨D_p, hDp, one_le_nullControlExponentConst hDp hp, fun {ya₀} hya₀ ↦ ?_⟩
  exact null_controllability_with_explicit_feedback hDp hT0 hT1 hp hstab hya₀

/-- **Corollary 1.3 (`\label{main-th-null-control}`, Null controllability with explicit control
costs)**: for any `T ∈ (0, 1)` and `p > 1`, there exist `Q_p ≥ 1` and a piecewise feedback law
`U_p : ℝ → \mathcal{H} → ℝ` such that for every `(y₀, a₀) ∈ \mathcal{H}` satisfying
`‖(y₀, a₀)‖_{\mathcal{H}} ≤ exp(-Q_p / T^p)`, the closed-loop system admits a unique mild
solution `ya` on `[0, T]` with `ya(T) = 0` and
`‖u‖_{L^∞(0, T)} ≤ exp(Q_p / T^p) ‖(y₀, a₀)‖_{\mathcal{H}}`. -/
theorem exists_null_controllability_with_cost {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1)
    {p : ℝ} (hp : 1 < p) :
    ∃ Q_p ≥ 1, ∃ U_p : ℝ → StateSpaceH → ℝ,
      ∀ {ya₀ : StateSpaceH}, ‖ya₀‖ ≤ Real.exp (-Q_p / T ^ p) →
        ∃ ya : ℝ → StateSpaceH,
          IsAllenCahnMildSolOn 0 T ya₀ (fun t ↦ U_p t (ya t)) ya ∧
          (∀ ya', IsAllenCahnMildSolOn 0 T ya₀ (fun t ↦ U_p t (ya' t)) ya' →
            Set.EqOn ya' ya (Icc 0 T)) ∧
          ya T = 0 ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 T),
            |U_p t (ya t)| ≤ Real.exp (Q_p / T ^ p) * ‖ya₀‖) ∧
          eLpNorm (fun t ↦ U_p t (ya t)) ⊤ (volume.restrict (Ioo 0 T)) ≤
            ENNReal.ofReal (Real.exp (Q_p / T ^ p) * ‖ya₀‖) := by
  obtain ⟨D_p, _, hQp, hmain⟩ := nullControlFeedback_null_controllability hT0 hT1 hp
  exact ⟨nullControlExponentConst D_p p, hQp, nullControlFeedback D_p T p, hmain⟩

end

end

end Papers.arxiv_2607_03031
