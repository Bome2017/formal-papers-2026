module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaimin Shah, Martina Cardone, Alex Dytso,
   "Functional Properties of the Focal-Entropy", arXiv:2603.02533 (v1),
   https://arxiv.org/abs/2603.02533v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2603_02533.FocalMinimizerBounds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Large-$\gamma$ Asymptotics of the Focal-Entropy Optimizer (`arXiv:2603.02533`, Section 4.1)

Formalization of Section 4.1 (and Appendix C.1) of Jaimin Shah, Martina Cardone, and Alex Dytso,
*Functional Properties of the Focal-Entropy* (`arXiv:2603.02533v1`), proved in Lean under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Harmonic mean on the support**: `supportHarmonicMean`, `supportHarmonicMean_def`,
  `supportHarmonicMean_pos`, `supportHarmonicMean_le_inv_card`, `supportMinProb_le_harmonicMean`,
  `supportHarmonicMean_le_supportMaxProb`.
* **Large-$\gamma$ asymptotics (Proposition 10)**: `focalOptim_sub_inv_card_isBigO`,
  `tendsto_focalOptim_inv_card`, `focalAlphaStar_asymptotics_isBigO`,
  `focalAlphaStar_eq_of_uniform`.

## Source correspondence

* `AISTATS_arXiv_v2.tex` (Section 4.1, ll. 700–749;
  Appendix C.1, ll. 1536–1578): Proposition 10 (`eq:PGmmaStar0Inft`, Eqs. (35)–(37)),
  Taylor remainder expansion (Eqs. (108)–(115)).

## Formalization Notes

Proposition 10 in `arXiv:2603.02533v1` requires $|\mathcal{S}| \ge 2$ (`P.support.Nontrivial`)
in Eq. (35) for the error term $\gamma (1 - 1/|\mathcal{S}|)^\gamma$ (for $|\mathcal{S}| = 1$,
$P_\gamma^\star = P_X$ is the point-mass distribution while $\alpha_\gamma^\star$ does not exist).
We assume `P.support.Nontrivial` for the $\alpha_\gamma^\star$ expansion while proving the
$1/|\mathcal{S}| + O(1/\gamma)$ convergence of $P_\gamma^\star$ for all finite supports.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2603_02533

/-! ### Private Helpers -/

private lemma pmf_toReal_pos_of_mem {X : Type*} {P : PMF X} {x : X} (hx : x ∈ P.support) :
    0 < (P x).toReal :=
  ENNReal.toReal_pos ((P.mem_support_iff x).mp hx) (P.apply_ne_top x)

private lemma sum_toFinset_toReal_one {X : Type*} (P : PMF X) (hS : P.support.Finite) :
    ∑ x ∈ hS.toFinset, (P x).toReal = 1 := by
  have hsum : ∑ x ∈ hS.toFinset, P x = 1 := by
    have heq : (∑' x : X, P x) = ∑ x ∈ hS.toFinset, P x :=
      tsum_eq_sum fun x hx ↦ (P.apply_eq_zero_iff x).mpr (by simpa [hS.mem_toFinset] using hx)
    exact heq.symm.trans P.tsum_coe
  simpa [ENNReal.toReal_sum (fun x _ ↦ P.apply_ne_top x)] using congrArg ENNReal.toReal hsum

/-! ### Support Harmonic Mean -/

/-- Harmonic mean of $P_X$ on its finite support:
$\mathsf{HM}(P_X) = \frac{|\mathcal{S}|}{\sum_{x \in \mathcal{S}} 1 / P_X(x)}$. -/
def supportHarmonicMean {X : Type*} (P : PMF X) (hS : P.support.Finite) : ℝ :=
  (hS.toFinset.card : ℝ) / ∑ x ∈ hS.toFinset, 1 / (P x).toReal

/-- Definitional unfolding of `supportHarmonicMean`. -/
theorem supportHarmonicMean_def {X : Type*} (P : PMF X) (hS : P.support.Finite) :
    supportHarmonicMean P hS =
      (hS.toFinset.card : ℝ) / ∑ x ∈ hS.toFinset, 1 / (P x).toReal := rfl

/-- Strict positivity of $\mathsf{HM}(P_X)$ on finite support. -/
theorem supportHarmonicMean_pos {X : Type*} (P : PMF X) (hS : P.support.Finite) :
    0 < supportHarmonicMean P hS := by
  have hne := hS.toFinset_nonempty.mpr P.support_nonempty
  have hcard : 0 < (hS.toFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hsum : 0 < ∑ x ∈ hS.toFinset, 1 / (P x).toReal :=
    Finset.sum_pos (fun x hx ↦ one_div_pos.mpr (pmf_toReal_pos_of_mem (hS.mem_toFinset.mp hx))) hne
  exact div_pos hcard hsum

/-- Lower bound $p_{\min} \le \mathsf{HM}(P_X)$ on finite support. -/
theorem supportMinProb_le_harmonicMean {X : Type*} (P : PMF X) (hS : P.support.Finite) :
    supportMinProb P hS ≤ supportHarmonicMean P hS := by
  have hne := hS.toFinset_nonempty.mpr P.support_nonempty
  have hcard : 0 < (hS.toFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hmin_pos : 0 < supportMinProb P hS := supportMinProb_pos P hS
  have hsum_pos : 0 < ∑ x ∈ hS.toFinset, 1 / (P x).toReal :=
    Finset.sum_pos (fun x hx ↦ one_div_pos.mpr (pmf_toReal_pos_of_mem (hS.mem_toFinset.mp hx))) hne
  have hsum_le : ∑ x ∈ hS.toFinset, 1 / (P x).toReal ≤
      (hS.toFinset.card : ℝ) / supportMinProb P hS := by
    calc ∑ x ∈ hS.toFinset, 1 / (P x).toReal
        ≤ ∑ _ ∈ hS.toFinset, 1 / supportMinProb P hS := Finset.sum_le_sum fun x hx ↦
          one_div_le_one_div_of_le hmin_pos (supportMinProb_le_toReal P hS (hS.mem_toFinset.mp hx))
      _ = (hS.toFinset.card : ℝ) / supportMinProb P hS := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [supportHarmonicMean_def, le_div_iff₀ hsum_pos]
  calc supportMinProb P hS * ∑ x ∈ hS.toFinset, 1 / (P x).toReal
      ≤ supportMinProb P hS * ((hS.toFinset.card : ℝ) / supportMinProb P hS) :=
        mul_le_mul_of_nonneg_left hsum_le hmin_pos.le
    _ = (hS.toFinset.card : ℝ) := mul_div_cancel₀ _ hmin_pos.ne'

/-- Upper bound $\mathsf{HM}(P_X) \le 1/|\mathcal{S}|$ on finite support (AM-HM inequality). -/
theorem supportHarmonicMean_le_inv_card {X : Type*} (P : PMF X) (hS : P.support.Finite) :
    supportHarmonicMean P hS ≤ 1 / (hS.toFinset.card : ℝ) := by
  have hne := hS.toFinset_nonempty.mpr P.support_nonempty
  have hcard : 0 < (hS.toFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hcs : (hS.toFinset.card : ℝ) ^ 2 ≤
      (∑ x ∈ hS.toFinset, (P x).toReal) * ∑ x ∈ hS.toFinset, 1 / (P x).toReal := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq hS.toFinset
      (fun x ↦ Real.sqrt (P x).toReal) (fun x ↦ 1 / Real.sqrt (P x).toReal)
    have hL : ∑ x ∈ hS.toFinset, Real.sqrt (P x).toReal * (1 / Real.sqrt (P x).toReal) =
        (hS.toFinset.card : ℝ) := by
      calc ∑ x ∈ hS.toFinset, Real.sqrt (P x).toReal * (1 / Real.sqrt (P x).toReal)
          = ∑ _ ∈ hS.toFinset, (1 : ℝ) := Finset.sum_congr rfl fun x hx ↦ by
            have hsq_pos : 0 < Real.sqrt (P x).toReal :=
              Real.sqrt_pos.mpr (pmf_toReal_pos_of_mem (hS.mem_toFinset.mp hx))
            field_simp [hsq_pos.ne']
        _ = (hS.toFinset.card : ℝ) := by simp
    have hR1 : ∑ x ∈ hS.toFinset, (Real.sqrt (P x).toReal) ^ 2 =
        ∑ x ∈ hS.toFinset, (P x).toReal := Finset.sum_congr rfl fun x _ ↦
      Real.sq_sqrt ENNReal.toReal_nonneg
    have hR2 : ∑ x ∈ hS.toFinset, (1 / Real.sqrt (P x).toReal) ^ 2 =
        ∑ x ∈ hS.toFinset, 1 / (P x).toReal := Finset.sum_congr rfl fun x _ ↦ by
      rw [div_pow, one_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [hL, hR1, hR2] at hsq; exact hsq
  rw [sum_toFinset_toReal_one P hS, one_mul] at hcs
  have hsum_pos : 0 < ∑ x ∈ hS.toFinset, 1 / (P x).toReal :=
    Finset.sum_pos (fun x hx ↦ one_div_pos.mpr (pmf_toReal_pos_of_mem (hS.mem_toFinset.mp hx))) hne
  rw [supportHarmonicMean_def, div_le_div_iff₀ hsum_pos hcard]
  nlinarith

/-- Upper bound $\mathsf{HM}(P_X) \le p_{\max}$ on finite support. -/
theorem supportHarmonicMean_le_supportMaxProb {X : Type*} (P : PMF X) (hS : P.support.Finite) :
    supportHarmonicMean P hS ≤ supportMaxProb P hS :=
  (supportHarmonicMean_le_inv_card P hS).trans (inv_card_le_supportMaxProb P hS)

/-! ### Large-$\gamma$ Asymptotic Estimates (Proposition 10) -/

private lemma exp_half_le_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (u / 2) ≤ 1 + u := by
  have h1mu2 : 0 < 1 - u / 2 := by linarith
  have hmul : Real.exp (u / 2) * (1 - u / 2) ≤ 1 := by
    have h := Real.add_one_le_exp (-(u / 2))
    rw [Real.exp_neg] at h
    calc Real.exp (u / 2) * (1 - u / 2)
        = Real.exp (u / 2) * (-(u / 2) + 1) := by ring
      _ ≤ Real.exp (u / 2) * (Real.exp (u / 2))⁻¹ :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
  have hinv : Real.exp (u / 2) ≤ 1 / (1 - u / 2) := (le_div_iff₀ h1mu2).mpr hmul
  have hdiv : 1 / (1 - u / 2) ≤ 1 + u := by
    rw [div_le_iff₀ h1mu2]; nlinarith [sq_nonneg u]
  exact hinv.trans hdiv

private lemma neg_focalLossDeriv_add_le {N R A C γ : ℝ} (hN_gt1 : 1 < N) (hR_pos : 0 < R)
    (hA : Real.log R ≤ A) (hA_pos : 0 < A) (hC : C = 4 * (1 - 1 / N) * A) (hγ_ge2 : 2 ≤ γ)
    (hCγ_1m : C / γ ≤ (1 - 1 / N) / 2) :
    -focalLossDeriv γ (1 / N + C / γ) ≤ (1 / R) * (-focalLossDeriv γ (1 / N)) := by
  have hN_pos : 0 < N := zero_lt_one.trans hN_gt1
  have h1N_oo : 1 / N ∈ Ioo 0 1 := ⟨one_div_pos.mpr hN_pos, (div_lt_one hN_pos).mpr hN_gt1⟩
  have h1m1N_pos : 0 < 1 - 1 / N := sub_pos.mpr h1N_oo.2
  have hγ_pos : 0 < γ := by linarith
  have hC_pos : 0 < C := by rw [hC]; positivity
  set qp : ℝ := 1 / N + C / γ
  have h1N_lt_qp : 1 / N < qp := by dsimp only [qp]; linarith [div_pos hC_pos hγ_pos]
  have hqp_lt1 : qp < 1 := by dsimp only [qp]; linarith [h1N_oo.2]
  have hqp_oo : qp ∈ Ioo 0 1 := ⟨h1N_oo.1.trans h1N_lt_qp, hqp_lt1⟩
  have h1mqp_pos : 0 < 1 - qp := sub_pos.mpr hqp_lt1
  have hratio_half : (1 : ℝ) / 2 ≤ (γ - 1) / γ := by rw [le_div_iff₀ hγ_pos]; linarith
  have hrpow_qp : (1 - qp) ^ (γ - 1) ≤ (1 / R) * (1 - 1 / N) ^ (γ - 1) := by
    set u : ℝ := (C / γ) / (1 - 1 / N)
    have hu_lt1 : u ≤ 1 / 2 := by dsimp only [u]; rw [div_le_iff₀ h1m1N_pos]; linarith
    have h1mu_pos : 0 < 1 - u := by linarith
    have h1mu_eq : 1 - qp = (1 - 1 / N) * (1 - u) := by
      dsimp only [qp, u]; field_simp [h1m1N_pos.ne']; ring
    have hexp_bound : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have hrpow_u : (1 - u) ^ (γ - 1) ≤ Real.exp (-(u * (γ - 1))) := by
      calc (1 - u) ^ (γ - 1) ≤ (Real.exp (-u)) ^ (γ - 1) :=
            Real.rpow_le_rpow h1mu_pos.le hexp_bound (by linarith)
        _ = Real.exp (-(u * (γ - 1))) := by rw [← Real.exp_mul]; ring_nf
    have hexp_le_R : Real.exp (-(u * (γ - 1))) ≤ 1 / R := by
      have hu_gamma : u * (γ - 1) = 4 * A * ((γ - 1) / γ) := by
        dsimp only [u]; rw [hC]; field_simp [hγ_pos.ne', h1m1N_pos.ne']
      have harg : Real.log R ≤ u * (γ - 1) := by rw [hu_gamma]; nlinarith
      calc Real.exp (-(u * (γ - 1))) ≤ Real.exp (-Real.log R) :=
            Real.exp_le_exp.mpr (neg_le_neg harg)
        _ = 1 / R := by rw [Real.exp_neg, Real.exp_log hR_pos, one_div]
    rw [h1mu_eq, Real.mul_rpow h1m1N_pos.le h1mu_pos.le, mul_comm (1 / R)]
    exact mul_le_mul_of_nonneg_left (hrpow_u.trans hexp_le_R) (Real.rpow_nonneg h1m1N_pos.le _)
  have hbr_qp_le : γ * Real.log (1 / qp) + (1 - qp) / qp ≤
      γ * Real.log (1 / (1 / N)) + (1 - 1 / N) / (1 / N) := by
    have hlog_le : Real.log (1 / qp) ≤ Real.log (1 / (1 / N)) :=
      Real.log_le_log (one_div_pos.mpr hqp_oo.1) (one_div_le_one_div_of_le h1N_oo.1 h1N_lt_qp.le)
    have hdiv_le : (1 - qp) / qp ≤ (1 - 1 / N) / (1 / N) := by
      rw [div_le_div_iff₀ hqp_oo.1 h1N_oo.1]; nlinarith [h1N_lt_qp]
    nlinarith
  have hbr_qp_pos : 0 ≤ γ * Real.log (1 / qp) + (1 - qp) / qp := by
    have hneg := neg_pos.mpr (focalLossDeriv_neg hγ_pos.le hqp_oo)
    rw [focalLossDeriv_def, neg_mul, neg_neg] at hneg
    exact (pos_of_mul_pos_right hneg (Real.rpow_nonneg h1mqp_pos.le _)).le
  rw [focalLossDeriv_def, focalLossDeriv_def, neg_mul, neg_neg, neg_mul, neg_neg]
  calc (1 - qp) ^ (γ - 1) * (γ * Real.log (1 / qp) + (1 - qp) / qp)
      ≤ ((1 / R) * (1 - 1 / N) ^ (γ - 1)) *
          (γ * Real.log (1 / (1 / N)) + (1 - 1 / N) / (1 / N)) :=
        mul_le_mul hrpow_qp hbr_qp_le hbr_qp_pos
          (mul_nonneg (one_div_nonneg.mpr hR_pos.le) (Real.rpow_nonneg h1m1N_pos.le _))
    _ = (1 / R) * ((1 - 1 / N) ^ (γ - 1) *
          (γ * Real.log (1 / (1 / N)) + (1 - 1 / N) / (1 / N))) := by ring

private lemma mul_neg_focalLossDeriv_le_sub {N R A C γ : ℝ} (hN_gt1 : 1 < N) (hR_pos : 0 < R)
    (hA : Real.log R ≤ A) (hA_pos : 0 < A) (hC : C = 4 * (1 - 1 / N) * A) (hγ_ge2 : 2 ≤ γ)
    (hCγ_1N : C / γ ≤ 1 / (2 * N)) (hCγ_1m : C / γ ≤ (1 - 1 / N) / 2) :
    R * (-focalLossDeriv γ (1 / N)) ≤ -focalLossDeriv γ (1 / N - C / γ) := by
  have hN_pos : 0 < N := zero_lt_one.trans hN_gt1
  have h1N_oo : 1 / N ∈ Ioo 0 1 := ⟨one_div_pos.mpr hN_pos, (div_lt_one hN_pos).mpr hN_gt1⟩
  have h1m1N_pos : 0 < 1 - 1 / N := sub_pos.mpr h1N_oo.2
  have hγ_pos : 0 < γ := by linarith
  have hC_pos : 0 < C := by rw [hC]; positivity
  set qm : ℝ := 1 / N - C / γ
  have hhalf_lt : 1 / (2 * N) < 1 / N := by
    rw [div_lt_div_iff₀ (by positivity) hN_pos]; linarith
  have hqm_pos : 0 < qm := by dsimp only [qm]; linarith
  have hqm_lt_1N : qm < 1 / N := by dsimp only [qm]; linarith [div_pos hC_pos hγ_pos]
  have hqm_oo : qm ∈ Ioo 0 1 := ⟨hqm_pos, hqm_lt_1N.trans h1N_oo.2⟩
  have h1mqm_pos : 0 < 1 - qm := sub_pos.mpr hqm_oo.2
  have hratio_half : (1 : ℝ) / 2 ≤ (γ - 1) / γ := by rw [le_div_iff₀ hγ_pos]; linarith
  have hrpow_qm : R * (1 - 1 / N) ^ (γ - 1) ≤ (1 - qm) ^ (γ - 1) := by
    set u : ℝ := (C / γ) / (1 - 1 / N)
    have hu_nonneg : 0 ≤ u := div_nonneg (div_nonneg hC_pos.le hγ_pos.le) h1m1N_pos.le
    have hu_le_half : u ≤ 1 / 2 := by dsimp only [u]; rw [div_le_iff₀ h1m1N_pos]; linarith
    have h1pu_pos : 0 < 1 + u := by linarith
    have h1pu_eq : 1 - qm = (1 - 1 / N) * (1 + u) := by
      dsimp only [qm, u]; field_simp [h1m1N_pos.ne']; ring
    have hrpow_u : Real.exp (u / 2 * (γ - 1)) ≤ (1 + u) ^ (γ - 1) := by
      calc Real.exp (u / 2 * (γ - 1)) = (Real.exp (u / 2)) ^ (γ - 1) := by rw [Real.exp_mul]
        _ ≤ (1 + u) ^ (γ - 1) :=
            Real.rpow_le_rpow (Real.exp_pos _).le (exp_half_le_one_add hu_nonneg hu_le_half)
              (by linarith)
    have hR_le_exp : R ≤ Real.exp (u / 2 * (γ - 1)) := by
      have hu_gamma : u / 2 * (γ - 1) = 2 * A * ((γ - 1) / γ) := by
        dsimp only [u]; rw [hC]; field_simp [hγ_pos.ne', h1m1N_pos.ne']; ring
      have harg : Real.log R ≤ u / 2 * (γ - 1) := by rw [hu_gamma]; nlinarith
      calc R = Real.exp (Real.log R) := (Real.exp_log hR_pos).symm
        _ ≤ Real.exp (u / 2 * (γ - 1)) := Real.exp_le_exp.mpr harg
    rw [h1pu_eq, Real.mul_rpow h1m1N_pos.le h1pu_pos.le, mul_comm R]
    exact mul_le_mul_of_nonneg_left (hR_le_exp.trans hrpow_u) (Real.rpow_nonneg h1m1N_pos.le _)
  have hbr_qm_ge : γ * Real.log (1 / (1 / N)) + (1 - 1 / N) / (1 / N) ≤
      γ * Real.log (1 / qm) + (1 - qm) / qm := by
    have hlog_ge : Real.log (1 / (1 / N)) ≤ Real.log (1 / qm) :=
      Real.log_le_log (one_div_pos.mpr h1N_oo.1)
        (one_div_le_one_div_of_le hqm_oo.1 hqm_lt_1N.le)
    have hdiv_ge : (1 - 1 / N) / (1 / N) ≤ (1 - qm) / qm := by
      rw [div_le_div_iff₀ h1N_oo.1 hqm_oo.1]; nlinarith [hqm_lt_1N]
    nlinarith
  have hbr_1N_pos : 0 ≤ γ * Real.log (1 / (1 / N)) + (1 - 1 / N) / (1 / N) := by
    have hneg := neg_pos.mpr (focalLossDeriv_neg hγ_pos.le h1N_oo)
    rw [focalLossDeriv_def, neg_mul, neg_neg] at hneg
    exact (pos_of_mul_pos_right hneg (Real.rpow_nonneg h1m1N_pos.le _)).le
  rw [focalLossDeriv_def, focalLossDeriv_def, neg_mul, neg_neg, neg_mul, neg_neg]
  calc R * ((1 - 1 / N) ^ (γ - 1) * (γ * Real.log (1 / (1 / N)) + (1 - 1 / N) / (1 / N)))
      = (R * (1 - 1 / N) ^ (γ - 1)) * (γ * Real.log (1 / (1 / N)) + (1 - 1 / N) / (1 / N)) := by
        ring
    _ ≤ (1 - qm) ^ (γ - 1) * (γ * Real.log (1 / qm) + (1 - qm) / qm) :=
        mul_le_mul hrpow_qm hbr_qm_ge hbr_1N_pos (Real.rpow_nonneg h1mqm_pos.le _)

private lemma focalOptim_sub_inv_card_abs_le_of_large {X : Type*} {P : PMF X}
    (hS : P.support.Finite) (hN : P.support.Nontrivial) :
    ∃ γ₁ > (1 : ℝ), ∃ C > (0 : ℝ), ∀ γ ≥ γ₁, ∀ x ∈ P.support,
      |(focalOptim γ P x).toReal - 1 / (hS.toFinset.card : ℝ)| ≤ C / γ := by
  classical
  set N : ℝ := (hS.toFinset.card : ℝ)
  have hN_gt1 : 1 < N := by
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hN
    exact Nat.one_lt_cast.mpr
      (Finset.one_lt_card.mpr ⟨x₁, hS.mem_toFinset.mpr hx₁, x₂, hS.mem_toFinset.mpr hx₂, hne⟩)
  have hN_pos : 0 < N := zero_lt_one.trans hN_gt1
  have h1N_oo : 1 / N ∈ Ioo 0 1 := ⟨one_div_pos.mpr hN_pos, (div_lt_one hN_pos).mpr hN_gt1⟩
  have h1m1N_pos : 0 < 1 - 1 / N := sub_pos.mpr h1N_oo.2
  set p_min : ℝ := supportMinProb P hS
  set p_max : ℝ := supportMaxProb P hS
  have hp_min_pos : 0 < p_min := supportMinProb_pos P hS
  have hp_min_le_inv : p_min ≤ 1 / N := supportMinProb_le_inv_card P hS
  have hinv_le_max : 1 / N ≤ p_max := inv_card_le_supportMaxProb P hS
  have hp_max_pos : 0 < p_max := hp_min_pos.trans_le (hp_min_le_inv.trans hinv_le_max)
  set R : ℝ := p_max / p_min
  have hR_pos : 0 < R := div_pos hp_max_pos hp_min_pos
  have hR_ge1 : 1 ≤ R := (one_le_div hp_min_pos).mpr (hp_min_le_inv.trans hinv_le_max)
  set A : ℝ := Real.log (2 * R) + 1
  have hA_pos : 0 < A := by
    have : 0 < Real.log (2 * R) := Real.log_pos (by linarith)
    dsimp only [A]; linarith
  have hlogR_le : Real.log R ≤ A := by
    have : Real.log R ≤ Real.log (2 * R) := Real.log_le_log hR_pos (by linarith)
    dsimp only [A]; linarith
  set C : ℝ := 4 * (1 - 1 / N) * A
  have hC_pos : 0 < C := mul_pos (mul_pos (by norm_num) h1m1N_pos) hA_pos
  set γ₁ : ℝ := max 2 (max (2 * N * C) (2 * C / (1 - 1 / N)))
  have hγ₁_gt1 : 1 < γ₁ := by linarith [le_max_left 2 (max (2 * N * C) (2 * C / (1 - 1 / N)))]
  refine ⟨γ₁, hγ₁_gt1, C, hC_pos, fun γ hγ x hx ↦ ?_⟩
  have hγ_ge2 : 2 ≤ γ := (le_max_left _ _).trans hγ
  have hγ_pos : 0 < γ := by linarith
  have hγ_ge_2NC : 2 * N * C ≤ γ := ((le_max_left _ _).trans (le_max_right _ _)).trans hγ
  have hγ_ge_2C1m : 2 * C / (1 - 1 / N) ≤ γ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hγ
  have hCγ_1N : C / γ ≤ 1 / (2 * N) := by
    rw [div_le_div_iff₀ hγ_pos (by positivity)]; nlinarith
  have hCγ_1m : C / γ ≤ (1 - 1 / N) / 2 := by
    rw [div_le_iff₀ h1m1N_pos] at hγ_ge_2C1m
    rw [div_le_div_iff₀ hγ_pos zero_lt_two]; linarith
  set qm : ℝ := 1 / N - C / γ
  set qp : ℝ := 1 / N + C / γ
  have hhalf_lt : 1 / (2 * N) < 1 / N := by
    rw [div_lt_div_iff₀ (by positivity) hN_pos]; linarith
  have hqm_oo : qm ∈ Ioo 0 1 := ⟨by dsimp only [qm]; linarith,
    (by dsimp only [qm]; linarith [div_pos hC_pos hγ_pos] : qm < 1 / N).trans h1N_oo.2⟩
  have hqp_oo : qp ∈ Ioo 0 1 :=
    ⟨h1N_oo.1.trans (by dsimp only [qp]; linarith [div_pos hC_pos hγ_pos]),
      by dsimp only [qp]; linarith [h1N_oo.2]⟩
  have hα_lb : p_min * (-focalLossDeriv γ (1 / N)) ≤ focalAlphaStar γ P :=
    supportMinProb_mul_le_focalAlphaStar hγ_pos.le hS hN
  have hα_ub : focalAlphaStar γ P ≤ p_max * (-focalLossDeriv γ (1 / N)) :=
    focalAlphaStar_le_supportMaxProb_mul hγ_pos.le hS hN
  have hpx_pos : 0 < (P x).toReal := pmf_toReal_pos_of_mem hx
  have hpx_ge_min : p_min ≤ (P x).toReal := supportMinProb_le_toReal P hS hx
  have hpx_le_max : (P x).toReal ≤ p_max := toReal_le_supportMaxProb P hS hx
  have hL_1N_pos : 0 < -focalLossDeriv γ (1 / N) :=
    neg_pos.mpr (focalLossDeriv_neg hγ_pos.le h1N_oo)
  have hL_qp_le :=
    neg_focalLossDeriv_add_le hN_gt1 hR_pos hlogR_le hA_pos rfl hγ_ge2 hCγ_1m
  have hL_qm_ge :=
    mul_neg_focalLossDeriv_le_sub hN_gt1 hR_pos hlogR_le hA_pos rfl hγ_ge2 hCγ_1N hCγ_1m
  have hderiv_qm : focalLossDeriv γ qm ≤ focalLossDeriv γ (focalOptim γ P x).toReal := by
    rw [focalLossDeriv_toReal_focalOptim hγ_pos.le hN hx]
    have h1 : focalAlphaStar γ P / (P x).toReal ≤ R * (-focalLossDeriv γ (1 / N)) := by
      rw [div_le_iff₀ hpx_pos]
      calc focalAlphaStar γ P ≤ p_max * (-focalLossDeriv γ (1 / N)) := hα_ub
        _ = (p_max / p_min * p_min) * (-focalLossDeriv γ (1 / N)) := by
            rw [div_mul_cancel₀ _ hp_min_pos.ne']
        _ ≤ (p_max / p_min * (P x).toReal) * (-focalLossDeriv γ (1 / N)) := by gcongr
        _ = R * (-focalLossDeriv γ (1 / N)) * (P x).toReal := by ring
    have h2 : focalAlphaStar γ P / (P x).toReal ≤ -focalLossDeriv γ qm := h1.trans hL_qm_ge
    linarith [show -focalAlphaStar γ P / (P x).toReal =
      -(focalAlphaStar γ P / (P x).toReal) by ring]
  have hderiv_qp : focalLossDeriv γ (focalOptim γ P x).toReal ≤ focalLossDeriv γ qp := by
    rw [focalLossDeriv_toReal_focalOptim hγ_pos.le hN hx]
    have h1 : (1 / R) * (-focalLossDeriv γ (1 / N)) ≤ focalAlphaStar γ P / (P x).toReal := by
      rw [le_div_iff₀ hpx_pos]
      calc (1 / R) * (-focalLossDeriv γ (1 / N)) * (P x).toReal
          = (p_min * ((P x).toReal / p_max)) * (-focalLossDeriv γ (1 / N)) := by
              dsimp only [R]; field_simp [hp_min_pos.ne', hp_max_pos.ne']
        _ ≤ (p_min * 1) * (-focalLossDeriv γ (1 / N)) := by
            gcongr; exact (div_le_one hp_max_pos).mpr hpx_le_max
        _ = p_min * (-focalLossDeriv γ (1 / N)) := by ring
        _ ≤ focalAlphaStar γ P := hα_lb
    have h2 : -focalLossDeriv γ qp ≤ focalAlphaStar γ P / (P x).toReal := hL_qp_le.trans h1
    linarith [show -focalAlphaStar γ P / (P x).toReal =
      -(focalAlphaStar γ P / (P x).toReal) by ring]
  have hq_oo : (focalOptim γ P x).toReal ∈ Ioo 0 1 :=
    ⟨toReal_focalOptim_pos hγ_pos.le P hx, toReal_focalOptim_lt_one hγ_pos.le hN x⟩
  have hqm_le_q : qm ≤ (focalOptim γ P x).toReal :=
    (focalLossDeriv_strictMonoOn hγ_pos.le).le_iff_le hqm_oo hq_oo |>.mp hderiv_qm
  have hq_le_qp : (focalOptim γ P x).toReal ≤ qp :=
    (focalLossDeriv_strictMonoOn hγ_pos.le).le_iff_le hq_oo hqp_oo |>.mp hderiv_qp
  rw [abs_le]; dsimp only [qm, qp] at hqm_le_q hq_le_qp; constructor <;> linarith

/-- Proposition 10 (Eq. (36)): for $|\mathcal{S}| < \infty$ and every $x \in \mathcal{S}$,
$P_\gamma^\star(x) - \frac{1}{|\mathcal{S}|} = O(1 / \gamma)$ as $\gamma \to \infty$. -/
theorem focalOptim_sub_inv_card_isBigO {X : Type*} (P : PMF X) (hS : P.support.Finite)
    {x : X} (hx : x ∈ P.support) :
    (fun γ : ℝ ↦ (focalOptim γ P x).toReal - 1 / (hS.toFinset.card : ℝ)) =O[atTop]
      (fun γ : ℝ ↦ (1 : ℝ) / γ) := by
  by_cases hN : P.support.Nontrivial
  · obtain ⟨γ₁, _, C, _, hbd⟩ := focalOptim_sub_inv_card_abs_le_of_large hS hN
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop γ₁, eventually_gt_atTop (0 : ℝ)] with γ hγ hγ0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hγ0), mul_one_div]
    exact hbd γ hγ x hx
  · have hsub : P.support.Subsingleton := Set.not_nontrivial_iff.mp hN
    have hcard1 : hS.toFinset.card = 1 := Finset.card_eq_one.mpr
      ⟨x, Finset.eq_singleton_iff_unique_mem.mpr ⟨hS.mem_toFinset.mpr hx,
        fun y hy ↦ hsub (hS.mem_toFinset.mp hy) hx⟩⟩
    have hPx1 : (P x).toReal = 1 := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
      have hxa : x = a := by simpa [ha] using hS.mem_toFinset.mpr hx
      subst hxa; simpa [ha] using sum_toFinset_toReal_one P hS
    have hzero : (fun γ : ℝ ↦ (focalOptim γ P x).toReal - 1 / (hS.toFinset.card : ℝ)) =
        fun _ ↦ 0 := by
      ext γ; rw [focalOptim_of_subsingleton γ hsub, hPx1, hcard1]; norm_num
    rw [hzero]; exact isBigO_zero _ _

/-- Proposition 10 (Eq. (36), convergence corollary): for $|\mathcal{S}| < \infty$ and
$x \in \mathcal{S}$, $P_\gamma^\star(x) \to 1 / |\mathcal{S}|$ as $\gamma \to \infty$. -/
theorem tendsto_focalOptim_inv_card {X : Type*} (P : PMF X) (hS : P.support.Finite)
    {x : X} (hx : x ∈ P.support) :
    Tendsto (fun γ : ℝ ↦ (focalOptim γ P x).toReal) atTop
      (𝓝 (1 / (hS.toFinset.card : ℝ))) := by
  have h0 : Tendsto (fun γ : ℝ ↦ (1 : ℝ) / γ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsub :
      Tendsto (fun γ : ℝ ↦ (focalOptim γ P x).toReal - 1 / (hS.toFinset.card : ℝ))
        atTop (𝓝 0) :=
    (focalOptim_sub_inv_card_isBigO P hS hx).trans_tendsto h0
  simpa using hsub.add (tendsto_const_nhds (x := 1 / (hS.toFinset.card : ℝ)))

private lemma harmonicMean_inv_sum_eq {X : Type*} (P : PMF X) (hS : P.support.Finite) :
    ∑ x ∈ hS.toFinset, 1 / (P x).toReal =
      (hS.toFinset.card : ℝ) / supportHarmonicMean P hS := by
  have hhm : supportHarmonicMean P hS ≠ 0 := (supportHarmonicMean_pos P hS).ne'
  rw [supportHarmonicMean_def]; field_simp [hhm]
  have hne := hS.toFinset_nonempty.mpr P.support_nonempty
  have hsum_pos : 0 < ∑ x ∈ hS.toFinset, 1 / (P x).toReal :=
    Finset.sum_pos
      (fun x hx ↦ one_div_pos.mpr (pmf_toReal_pos_of_mem (hS.mem_toFinset.mp hx))) hne
  field_simp [hsum_pos.ne']

private lemma focalLossSecondDeriv_abs_le_near_inv_card {N C γ ξ : ℝ} (hN_gt1 : 1 < N)
    (hC : 0 < C) (hγ2 : 2 ≤ γ) (hξ_oo : ξ ∈ Ioo 0 1) (hξ_lo : 1 / (2 * N) ≤ ξ)
    (hξ_abs : |ξ - 1 / N| ≤ C / γ) :
    |focalLossSecondDeriv γ ξ| ≤
      (Real.exp (C / (1 - 1 / N)) / ((1 - 1 / N) ^ 2 * (1 / (2 * N)) ^ 2)) *
        (Real.log (2 * N) + 2 + 1) * (γ ^ 2 * (1 - 1 / N) ^ γ) := by
  have hN_pos : 0 < N := zero_lt_one.trans hN_gt1
  have h1N_oo : 1 / N ∈ Ioo 0 1 := ⟨one_div_pos.mpr hN_pos, (div_lt_one hN_pos).mpr hN_gt1⟩
  have h1m1N_pos : 0 < 1 - 1 / N := sub_pos.mpr h1N_oo.2
  have hγ_pos : 0 < γ := by linarith
  set a_low : ℝ := 1 / (2 * N)
  have ha_pos : 0 < a_low := by positivity
  set E_exp : ℝ := Real.exp (C / (1 - 1 / N))
  set B_br : ℝ := Real.log (2 * N) + 2 + 1
  have h1mξ_pos : 0 < 1 - ξ := sub_pos.mpr hξ_oo.2
  have h1mξ_le : 1 - ξ ≤ (1 - 1 / N) * (1 + (C / (1 - 1 / N)) / γ) := by
    have := (abs_le.mp hξ_abs).1
    calc 1 - ξ ≤ 1 - 1 / N + C / γ := by linarith
      _ = (1 - 1 / N) * (1 + (C / (1 - 1 / N)) / γ) := by
          field_simp [h1m1N_pos.ne', hγ_pos.ne']
  have hrpow_le : (1 - ξ) ^ (γ - 2) ≤ E_exp * (1 - 1 / N) ^ (γ - 2) := by
    have hfac_nn : 0 ≤ 1 + (C / (1 - 1 / N)) / γ := by positivity
    have hexp_fac : (1 + (C / (1 - 1 / N)) / γ) ^ (γ - 2) ≤ E_exp := by
      have h1 : 1 + (C / (1 - 1 / N)) / γ ≤ Real.exp ((C / (1 - 1 / N)) / γ) := by
        linarith [Real.add_one_le_exp ((C / (1 - 1 / N)) / γ)]
      calc (1 + (C / (1 - 1 / N)) / γ) ^ (γ - 2)
          ≤ (Real.exp ((C / (1 - 1 / N)) / γ)) ^ (γ - 2) :=
            Real.rpow_le_rpow hfac_nn h1 (by linarith)
        _ = Real.exp (((C / (1 - 1 / N)) / γ) * (γ - 2)) := (Real.exp_mul _ _).symm
        _ ≤ E_exp := Real.exp_le_exp.mpr (by
            rw [div_mul_eq_mul_div, div_le_iff₀ hγ_pos]
            have hnn : 0 ≤ C / (1 - 1 / N) := div_nonneg hC.le h1m1N_pos.le
            nlinarith)
    calc (1 - ξ) ^ (γ - 2)
        ≤ ((1 - 1 / N) * (1 + (C / (1 - 1 / N)) / γ)) ^ (γ - 2) :=
          Real.rpow_le_rpow h1mξ_pos.le h1mξ_le (by linarith)
      _ = (1 - 1 / N) ^ (γ - 2) * (1 + (C / (1 - 1 / N)) / γ) ^ (γ - 2) :=
          Real.mul_rpow h1m1N_pos.le hfac_nn
      _ ≤ (1 - 1 / N) ^ (γ - 2) * E_exp :=
          mul_le_mul_of_nonneg_left hexp_fac (Real.rpow_nonneg h1m1N_pos.le _)
      _ = E_exp * (1 - 1 / N) ^ (γ - 2) := mul_comm _ _
  have hrpow_sq : (1 - 1 / N) ^ (γ - 2) = (1 - 1 / N) ^ γ / (1 - 1 / N) ^ 2 := by
    rw [Real.rpow_sub h1m1N_pos, Real.rpow_two]
  have hpre_le : (1 - ξ) ^ (γ - 2) / ξ ^ 2 ≤
      (E_exp / ((1 - 1 / N) ^ 2 * a_low ^ 2)) * (1 - 1 / N) ^ γ := by
    calc (1 - ξ) ^ (γ - 2) / ξ ^ 2
        ≤ (E_exp * (1 - 1 / N) ^ (γ - 2)) / a_low ^ 2 :=
          div_le_div₀ (by positivity) hrpow_le (sq_pos_of_pos ha_pos) (by nlinarith)
      _ = (E_exp / ((1 - 1 / N) ^ 2 * a_low ^ 2)) * (1 - 1 / N) ^ γ := by
          rw [hrpow_sq]; field_simp [h1m1N_pos.ne', ha_pos.ne']
  have hbr_le : |γ * (1 - γ) * ξ ^ 2 * Real.log ξ + 2 * γ * ξ * (1 - ξ) + (1 - ξ) ^ 2| ≤
      B_br * γ ^ 2 := by
    have h1 : |γ * (1 - γ) * ξ ^ 2 * Real.log ξ| ≤ Real.log (2 * N) * γ ^ 2 := by
      have hlog_abs : |Real.log ξ| ≤ Real.log (2 * N) := by
        rw [abs_of_nonpos (Real.log_nonpos hξ_oo.1.le hξ_oo.2.le), ← Real.log_inv]
        refine Real.log_le_log (inv_pos.mpr hξ_oo.1) ?_
        rw [inv_le_iff_one_le_mul₀ hξ_oo.1]
        have hlo' : 1 / (2 * N) ≤ ξ := hξ_lo
        rw [div_le_iff₀ (by positivity)] at hlo'
        linarith
      have hgam : |γ * (1 - γ)| ≤ γ ^ 2 := by
        rw [abs_mul, abs_of_pos hγ_pos, abs_of_nonpos (by linarith)]; nlinarith
      have hξ2 : |ξ ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (sq_nonneg ξ)]; nlinarith [hξ_oo.1, hξ_oo.2]
      calc |γ * (1 - γ) * ξ ^ 2 * Real.log ξ|
          = |γ * (1 - γ)| * |ξ ^ 2| * |Real.log ξ| := by simp only [abs_mul]
        _ ≤ γ ^ 2 * 1 * Real.log (2 * N) := by gcongr
        _ = Real.log (2 * N) * γ ^ 2 := by ring
    have h2 : |2 * γ * ξ * (1 - ξ)| ≤ 2 * γ ^ 2 := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hξ_oo.1.le) h1mξ_pos.le)]
      nlinarith [hξ_oo.1, hξ_oo.2]
    have h3 : |(1 - ξ) ^ 2| ≤ 1 * γ ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hξ_oo.1, hξ_oo.2]
    calc |γ * (1 - γ) * ξ ^ 2 * Real.log ξ + 2 * γ * ξ * (1 - ξ) + (1 - ξ) ^ 2|
        ≤ |γ * (1 - γ) * ξ ^ 2 * Real.log ξ + 2 * γ * ξ * (1 - ξ)| + |(1 - ξ) ^ 2| :=
          abs_add_le _ _
      _ ≤ (|γ * (1 - γ) * ξ ^ 2 * Real.log ξ| + |2 * γ * ξ * (1 - ξ)|) + |(1 - ξ) ^ 2| := by
          gcongr; exact abs_add_le _ _
      _ ≤ Real.log (2 * N) * γ ^ 2 + 2 * γ ^ 2 + 1 * γ ^ 2 := by gcongr
      _ = B_br * γ ^ 2 := by dsimp only [B_br]; ring
  rw [focalLossSecondDeriv_def, abs_mul,
    abs_of_nonneg (div_nonneg (Real.rpow_nonneg h1mξ_pos.le _) (sq_nonneg ξ))]
  calc ((1 - ξ) ^ (γ - 2) / ξ ^ 2) *
          |γ * (1 - γ) * ξ ^ 2 * Real.log ξ + 2 * γ * ξ * (1 - ξ) + (1 - ξ) ^ 2|
      ≤ ((E_exp / ((1 - 1 / N) ^ 2 * a_low ^ 2)) * (1 - 1 / N) ^ γ) * (B_br * γ ^ 2) :=
        mul_le_mul hpre_le hbr_le (abs_nonneg _)
          (mul_nonneg (div_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
            (Real.rpow_nonneg h1m1N_pos.le _))
    _ = (E_exp / ((1 - 1 / N) ^ 2 * a_low ^ 2)) * B_br * (γ ^ 2 * (1 - 1 / N) ^ γ) := by ring

/-- Proposition 10 (Eq. (35)): for $|\mathcal{S}| < \infty$ and $|\mathcal{S}| \ge 2$,
$\alpha_\gamma^\star + \mathsf{L}_\gamma'(1 / |\mathcal{S}|)\,\mathsf{HM}(P_X) =
O\bigl(\gamma (1 - 1 / |\mathcal{S}|)^\gamma\bigr)$ as $\gamma \to \infty$. -/
theorem focalAlphaStar_asymptotics_isBigO {X : Type*} {P : PMF X} (hS : P.support.Finite)
    (hN : P.support.Nontrivial) :
    (fun γ : ℝ ↦
        focalAlphaStar γ P -
          (-focalLossDeriv γ (1 / (hS.toFinset.card : ℝ))) * supportHarmonicMean P hS) =O[atTop]
      (fun γ : ℝ ↦ γ * (1 - 1 / (hS.toFinset.card : ℝ)) ^ γ) := by
  classical
  set N : ℝ := (hS.toFinset.card : ℝ)
  have hN_gt1 : 1 < N := by
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hN
    exact Nat.one_lt_cast.mpr
      (Finset.one_lt_card.mpr ⟨x₁, hS.mem_toFinset.mpr hx₁, x₂, hS.mem_toFinset.mpr hx₂, hne⟩)
  have hN_pos : 0 < N := zero_lt_one.trans hN_gt1
  have h1N_oo : 1 / N ∈ Ioo 0 1 := ⟨one_div_pos.mpr hN_pos, (div_lt_one hN_pos).mpr hN_gt1⟩
  have h1m1N_pos : 0 < 1 - 1 / N := sub_pos.mpr h1N_oo.2
  obtain ⟨γ₁, _, C, hC, hbd_q⟩ := focalOptim_sub_inv_card_abs_le_of_large hS hN
  set γ₂ : ℝ := max (max 2 γ₁) (max (2 * N * C) (2 * C / (1 - 1 / N)))
  set a_low : ℝ := 1 / (2 * N)
  set b_high : ℝ := (1 + 1 / N) / 2
  have ha_pos : 0 < a_low := by positivity
  have hb_lt1 : b_high < 1 := by dsimp only [b_high]; linarith [h1N_oo.2]
  set E_exp : ℝ := Real.exp (C / (1 - 1 / N))
  set B_br : ℝ := Real.log (2 * N) + 2 + 1
  have hB_pos : 0 < B_br := by
    have : 0 < Real.log (2 * N) := Real.log_pos (by linarith)
    dsimp only [B_br]; linarith
  set K_term : ℝ := (E_exp / ((1 - 1 / N) ^ 2 * a_low ^ 2)) * B_br
  have hK_pos : 0 < K_term := by dsimp only [K_term]; positivity
  set M_const : ℝ := K_term * C * supportHarmonicMean P hS
  refine IsBigO.of_bound M_const ?_
  filter_upwards [eventually_ge_atTop γ₂] with γ hγ
  have hγ2 : 2 ≤ γ := ((le_max_left _ _).trans (le_max_left _ _)).trans hγ
  have hγ_pos : 0 < γ := by linarith
  have hγ_ge_γ₁ : γ₁ ≤ γ := ((le_max_right _ _).trans (le_max_left _ _)).trans hγ
  have hγ_ge_2NC : 2 * N * C ≤ γ := ((le_max_left _ _).trans (le_max_right _ _)).trans hγ
  have hγ_ge_2C1m : 2 * C / (1 - 1 / N) ≤ γ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hγ
  have hCγ_1N : C / γ ≤ 1 / (2 * N) := by rw [div_le_div_iff₀ hγ_pos (by positivity)]; nlinarith
  have hCγ_1m : C / γ ≤ (1 - 1 / N) / 2 := by
    rw [div_le_iff₀ h1m1N_pos] at hγ_ge_2C1m
    rw [div_le_div_iff₀ hγ_pos zero_lt_two]; linarith
  have hsum_id :
      focalAlphaStar γ P - (-focalLossDeriv γ (1 / N)) * supportHarmonicMean P hS =
        (supportHarmonicMean P hS / N) *
          ∑ x ∈ hS.toFinset,
            (focalLossDeriv γ (1 / N) - focalLossDeriv γ (focalOptim γ P x).toReal) := by
    have hsum_alpha : ∑ x ∈ hS.toFinset, (focalAlphaStar γ P / (P x).toReal) =
        focalAlphaStar γ P * (N / supportHarmonicMean P hS) := by
      rw [← harmonicMean_inv_sum_eq P hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_eq : ∑ x ∈ hS.toFinset,
        (focalLossDeriv γ (1 / N) - focalLossDeriv γ (focalOptim γ P x).toReal) =
        N * focalLossDeriv γ (1 / N) + focalAlphaStar γ P * (N / supportHarmonicMean P hS) := by
      calc ∑ x ∈ hS.toFinset,
              (focalLossDeriv γ (1 / N) - focalLossDeriv γ (focalOptim γ P x).toReal)
          = ∑ x ∈ hS.toFinset, (focalLossDeriv γ (1 / N) + focalAlphaStar γ P / (P x).toReal) := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [focalLossDeriv_toReal_focalOptim hγ_pos.le hN (hS.mem_toFinset.mp hx)]; ring
        _ = (∑ _ ∈ hS.toFinset, focalLossDeriv γ (1 / N)) +
              ∑ x ∈ hS.toFinset, focalAlphaStar γ P / (P x).toReal := Finset.sum_add_distrib
        _ = N * focalLossDeriv γ (1 / N) + focalAlphaStar γ P * (N / supportHarmonicMean P hS) := by
              rw [Finset.sum_const, nsmul_eq_mul, hsum_alpha]
    rw [hsum_eq]
    have hhm_ne : supportHarmonicMean P hS ≠ 0 := (supportHarmonicMean_pos P hS).ne'
    field_simp [hN_pos.ne', hhm_ne]; ring
  have hterm_bd : ∀ x ∈ hS.toFinset,
      ‖focalLossDeriv γ (1 / N) - focalLossDeriv γ (focalOptim γ P x).toReal‖ ≤
        K_term * C * (γ * (1 - 1 / N) ^ γ) := by
    intro x hx
    have hxS : x ∈ P.support := hS.mem_toFinset.mp hx
    set q : ℝ := (focalOptim γ P x).toReal
    have hq_abs : |q - 1 / N| ≤ C / γ := hbd_q γ hγ_ge_γ₁ x hxS
    have hq_ge_a : a_low ≤ q := by
      have := (abs_le.mp hq_abs).1
      dsimp only [a_low]; linarith [show 1 / N - 1 / (2 * N) = 1 / (2 * N) by ring]
    have hq_le_b : q ≤ b_high := by
      have := (abs_le.mp hq_abs).2
      dsimp only [b_high]; linarith [show 1 / N + (1 - 1 / N) / 2 = (1 + 1 / N) / 2 by ring]
    rw [Real.norm_eq_abs]
    rcases lt_trichotomy q (1 / N) with hlt | heq | hgt
    · have hcont : ContinuousOn (focalLossDeriv γ) (Icc q (1 / N)) := fun ξ hξ ↦
        (hasDerivAt_focalLossDeriv γ ⟨ha_pos.trans_le (hq_ge_a.trans hξ.1),
          hξ.2.trans_lt h1N_oo.2⟩).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (focalLossDeriv γ) (Ioo q (1 / N)) := fun ξ hξ ↦
        (hasDerivAt_focalLossDeriv γ ⟨ha_pos.trans_le (hq_ge_a.trans hξ.1.le),
          hξ.2.trans h1N_oo.2⟩).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (focalLossDeriv γ) hlt hcont hdiff
      have hξ_oo : ξ ∈ Ioo 0 1 :=
        ⟨ha_pos.trans_le (hq_ge_a.trans hξ_mem.1.le), hξ_mem.2.trans h1N_oo.2⟩
      have hsub_eq : focalLossDeriv γ (1 / N) - focalLossDeriv γ q =
          focalLossSecondDeriv γ ξ * (1 / N - q) := by
        rw [← (hasDerivAt_focalLossDeriv γ hξ_oo).deriv, hξ_eq,
          div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      have hξ_abs : |ξ - 1 / N| ≤ C / γ := by
        rw [abs_le]; constructor <;> linarith [(abs_le.mp hq_abs).1, hξ_mem.1, hξ_mem.2]
      have hbd2 := focalLossSecondDeriv_abs_le_near_inv_card hN_gt1 hC hγ2 hξ_oo
        (hq_ge_a.trans hξ_mem.1.le) hξ_abs
      have hsub_abs : |1 / N - q| ≤ C / γ := by rwa [abs_sub_comm]
      rw [hsub_eq, abs_mul]
      calc |focalLossSecondDeriv γ ξ| * |1 / N - q|
          ≤ (K_term * (γ ^ 2 * (1 - 1 / N) ^ γ)) * (C / γ) :=
            mul_le_mul hbd2 hsub_abs (abs_nonneg _)
              (mul_nonneg hK_pos.le (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg h1m1N_pos.le _)))
        _ = K_term * C * (γ * (1 - 1 / N) ^ γ) := by field_simp [hγ_pos.ne']
    · rw [heq, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hK_pos.le hC.le)
        (mul_nonneg hγ_pos.le (Real.rpow_nonneg h1m1N_pos.le _))
    · have hcont : ContinuousOn (focalLossDeriv γ) (Icc (1 / N) q) := fun ξ hξ ↦
        (hasDerivAt_focalLossDeriv γ ⟨h1N_oo.1.trans_le hξ.1,
          (hξ.2.trans hq_le_b).trans_lt hb_lt1⟩).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (focalLossDeriv γ) (Ioo (1 / N) q) := fun ξ hξ ↦
        (hasDerivAt_focalLossDeriv γ ⟨h1N_oo.1.trans hξ.1,
          (hξ.2.le.trans hq_le_b).trans_lt hb_lt1⟩).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (focalLossDeriv γ) hgt hcont hdiff
      have hξ_oo : ξ ∈ Ioo 0 1 :=
        ⟨h1N_oo.1.trans hξ_mem.1, (hξ_mem.2.le.trans hq_le_b).trans_lt hb_lt1⟩
      have hsub_eq : focalLossDeriv γ (1 / N) - focalLossDeriv γ q =
          focalLossSecondDeriv γ ξ * (1 / N - q) := by
        have h1 : focalLossDeriv γ q - focalLossDeriv γ (1 / N) =
            focalLossSecondDeriv γ ξ * (q - 1 / N) := by
          rw [← (hasDerivAt_focalLossDeriv γ hξ_oo).deriv, hξ_eq,
            div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
        linarith
      have hξ_abs : |ξ - 1 / N| ≤ C / γ := by
        rw [abs_le]; constructor <;> linarith [(abs_le.mp hq_abs).2, hξ_mem.1, hξ_mem.2]
      have hξ_lo : 1 / (2 * N) ≤ ξ := by
        have : 1 / (2 * N) < 1 / N := by rw [div_lt_div_iff₀ (by positivity) hN_pos]; linarith
        linarith [hξ_mem.1]
      have hbd2 :=
        focalLossSecondDeriv_abs_le_near_inv_card hN_gt1 hC hγ2 hξ_oo hξ_lo hξ_abs
      have hsub_abs : |1 / N - q| ≤ C / γ := by rwa [abs_sub_comm]
      rw [hsub_eq, abs_mul]
      calc |focalLossSecondDeriv γ ξ| * |1 / N - q|
          ≤ (K_term * (γ ^ 2 * (1 - 1 / N) ^ γ)) * (C / γ) :=
            mul_le_mul hbd2 hsub_abs (abs_nonneg _)
              (mul_nonneg hK_pos.le (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg h1m1N_pos.le _)))
        _ = K_term * C * (γ * (1 - 1 / N) ^ γ) := by field_simp [hγ_pos.ne']
  rw [hsum_id, Real.norm_eq_abs, abs_mul,
    abs_of_pos (div_pos (supportHarmonicMean_pos P hS) hN_pos)]
  have hsum_norm : ‖∑ x ∈ hS.toFinset,
      (focalLossDeriv γ (1 / N) - focalLossDeriv γ (focalOptim γ P x).toReal)‖ ≤
      N * (K_term * C * (γ * (1 - 1 / N) ^ γ)) := by
    calc ‖∑ x ∈ hS.toFinset,
            (focalLossDeriv γ (1 / N) - focalLossDeriv γ (focalOptim γ P x).toReal)‖
        ≤ ∑ x ∈ hS.toFinset,
            ‖focalLossDeriv γ (1 / N) - focalLossDeriv γ (focalOptim γ P x).toReal‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ ∈ hS.toFinset, (K_term * C * (γ * (1 - 1 / N) ^ γ)) := Finset.sum_le_sum hterm_bd
      _ = N * (K_term * C * (γ * (1 - 1 / N) ^ γ)) := by simp [N]
  rw [Real.norm_eq_abs] at hsum_norm ⊢
  rw [abs_of_pos (mul_pos hγ_pos (Real.rpow_pos_of_pos h1m1N_pos γ))]
  calc (supportHarmonicMean P hS / N) *
        |∑ x ∈ hS.toFinset,
          (focalLossDeriv γ (1 / N) - focalLossDeriv γ (focalOptim γ P x).toReal)|
      ≤ (supportHarmonicMean P hS / N) * (N * (K_term * C * (γ * (1 - 1 / N) ^ γ))) :=
        mul_le_mul_of_nonneg_left hsum_norm (div_nonneg (supportHarmonicMean_pos P hS).le hN_pos.le)
    _ = M_const * (γ * (1 - 1 / N) ^ γ) := by
        dsimp only [M_const]; field_simp [hN_pos.ne']

/-- Corollary of Proposition 10: if $P_X$ is uniform on a finite support of size at least $2$, then
$\alpha_\gamma^\star = -\mathsf{L}_\gamma'(1 / |\mathcal{S}|) / |\mathcal{S}|$ identically for
all $\gamma \ge 0$. -/
theorem focalAlphaStar_eq_of_uniform {X : Type*} {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hS : P.support.Finite) (hN : P.support.Nontrivial)
    (hunif : ∀ x ∈ P.support, (P x).toReal = 1 / (hS.toFinset.card : ℝ)) :
    focalAlphaStar γ P =
      (-focalLossDeriv γ (1 / (hS.toFinset.card : ℝ))) / (hS.toFinset.card : ℝ) := by
  have hhm : supportHarmonicMean P hS = 1 / (hS.toFinset.card : ℝ) := by
    rw [supportHarmonicMean_def]
    have hsum : ∑ x ∈ hS.toFinset, 1 / (P x).toReal = (hS.toFinset.card : ℝ) ^ 2 := by
      calc ∑ x ∈ hS.toFinset, 1 / (P x).toReal
          = ∑ _ ∈ hS.toFinset, (hS.toFinset.card : ℝ) :=
            Finset.sum_congr rfl fun x hx ↦ by
              rw [hunif x (hS.mem_toFinset.mp hx), one_div_one_div]
        _ = (hS.toFinset.card : ℝ) ^ 2 := by simp [sq]
    rw [hsum]
    have hne : (hS.toFinset.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (hS.toFinset_nonempty.mpr P.support_nonempty))
    field_simp [hne]
  have hmin : supportMinProb P hS = 1 / (hS.toFinset.card : ℝ) := by
    refine le_antisymm (supportMinProb_le_inv_card P hS) ?_
    rw [supportMinProb_def, Finset.le_inf'_iff]
    intro x hx; rw [hunif x (hS.mem_toFinset.mp hx)]
  have hmax : supportMaxProb P hS = 1 / (hS.toFinset.card : ℝ) := by
    refine le_antisymm ?_ (inv_card_le_supportMaxProb P hS)
    rw [supportMaxProb_def, Finset.sup'_le_iff]
    intro x hx; rw [hunif x (hS.mem_toFinset.mp hx)]
  have h1 := supportMinProb_mul_le_focalAlphaStar hγ hS hN
  have h2 := focalAlphaStar_le_supportMaxProb_mul hγ hS hN
  rw [hmin] at h1; rw [hmax] at h2
  linarith [show (1 / (hS.toFinset.card : ℝ)) * (-focalLossDeriv γ (1 / (hS.toFinset.card : ℝ))) =
    (-focalLossDeriv γ (1 / (hS.toFinset.card : ℝ))) / (hS.toFinset.card : ℝ) by ring]

end Papers.arxiv_2603_02533

end

end
