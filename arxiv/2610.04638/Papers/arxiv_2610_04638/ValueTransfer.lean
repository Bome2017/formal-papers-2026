module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nianli Peng, Geoffrey J. Gordon, Kianté
   Brantley, "Policy as Data: Replay-Based Policy Dual Averaging via Advantage Regression",
   arXiv:2610.04638 (v1), https://arxiv.org/abs/2610.04638. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04638.DriftAndValueTransfer

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Direct Regularized Learned Readout Value Transfer and Coverage Bounds

Formalizes Appendix F.4 of Peng, Gordon, and Brantley (`arXiv:2610.04638v1`):

- Finite-action conditional coverage interpretation bounding `coverageCoeff` in terms of
  `stateCoverageCoeff` and the minimum conditional action exploration probability $\eta$.
- Direct statewise regularized optimality of the learned softmax readout (Lemma F.6).
- Change-of-measure $L_2(\mu_t)$ transfer under comparator state occupancy via Cauchy–Schwarz
  and `coverageCoeff`.
- Direct regularized windowed value transfer (Proposition F.7), both with per-round coverage
  coefficients $C_t^{\mathrm{cov}}(\pi^\star)$ and with a uniform bound
  $C_{\mathrm{cov}}(\pi^\star)$.

## Main declarations

- `Papers.«arxiv-2610.04638».coverageCoeff_le_inv_mul_stateCoverageCoeff`.
- `Papers.«arxiv-2610.04638».direct_regularized_readout_statewise_le`.
- `Papers.«arxiv-2610.04638».sum_stateDist_mul_l2_le_sqrt_coverageCoeff`.
- `Papers.«arxiv-2610.04638».windowed_learned_readout_value_transfer`,
  `Papers.«arxiv-2610.04638».windowed_learned_readout_value_transfer_uniform`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2610.04638v1`):
- Appendix F.4 (conditional action coverage inequality):
  `coverageCoeff_le_inv_mul_stateCoverageCoeff`.
- Lemma F.6 (Appendix F.4): `direct_regularized_readout_statewise_le`.
- Proposition F.7 (Appendix F.4): `sum_stateDist_mul_l2_le_sqrt_coverageCoeff`,
  `windowed_learned_readout_value_transfer`, `windowed_learned_readout_value_transfer_uniform`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open ProbabilityTheory

namespace Papers.arxiv_2610_04638

section CoverageAndReadoutTransfer

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Finite-action conditional coverage interpretation (Appendix F.4): if the replay
conditional action probability satisfies $\mu_t(s, a) / \mu_t^S(s) \ge \eta > 0$ whenever
$\mu_t^S(s) > 0$, then
$C_t^{\mathrm{cov}}(\pi^\star) \le \eta^{-1} \sup_s d^{\pi^\star}(s) / \mu_t^S(s)$. -/
theorem coverageCoeff_le_inv_mul_stateCoverageCoeff {dStar : S → ℝ} {μt : S × A → ℝ}
    (hμt_nn : ∀ sa, 0 ≤ μt sa) {η : ℝ} (hη : 0 < η)
    (hcond : ∀ s a, 0 < ∑ a' : A, μt (s, a') → η ≤ μt (s, a) / ∑ a' : A, μt (s, a')) :
    coverageCoeff dStar μt ≤
      (ENNReal.ofReal η)⁻¹ * stateCoverageCoeff dStar (fun s ↦ ∑ a : A, μt (s, a)) := by
  rw [coverageCoeff_def, Finset.sup_le_iff]
  intro ⟨s, a⟩ _
  set μS := ∑ a' : A, μt (s, a')
  have hμS_nn : 0 ≤ μS := Finset.sum_nonneg fun a' _ ↦ hμt_nn (s, a')
  have hstate : ENNReal.ofReal (dStar s) / ENNReal.ofReal μS ≤
      stateCoverageCoeff dStar (fun s' ↦ ∑ a' : A, μt (s', a')) := by
    rw [stateCoverageCoeff_def]
    exact Finset.le_sup
      (f := fun s' ↦ ENNReal.ofReal (dStar s') / ENNReal.ofReal (∑ a' : A, μt (s', a')))
      (Finset.mem_univ s)
  have hη_ne_zero : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.mpr hη).ne'
  have hη_inv_ne_zero : (ENNReal.ofReal η)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  by_cases hpos : 0 < μS
  · have hmul : η * μS ≤ μt (s, a) := (le_div_iff₀ hpos).mp (hcond s a hpos)
    have hmul_enn : ENNReal.ofReal η * ENNReal.ofReal μS ≤ ENNReal.ofReal (μt (s, a)) := by
      rw [← ENNReal.ofReal_mul hη.le]
      exact ENNReal.ofReal_le_ofReal hmul
    calc
      ENNReal.ofReal (dStar s) / ENNReal.ofReal (μt (s, a))
        ≤ ENNReal.ofReal (dStar s) / (ENNReal.ofReal η * ENNReal.ofReal μS) :=
            ENNReal.div_le_div_left hmul_enn _
      _ = (ENNReal.ofReal η)⁻¹ * (ENNReal.ofReal (dStar s) / ENNReal.ofReal μS) := by
            rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hη_ne_zero) (Or.inl ENNReal.ofReal_ne_top),
              div_eq_mul_inv]
            ring
      _ ≤ (ENNReal.ofReal η)⁻¹ * stateCoverageCoeff dStar (fun s' ↦ ∑ a' : A, μt (s', a')) :=
            mul_le_mul_right hstate _
  · have hμS0 : μS = 0 := le_antisymm (not_lt.mp hpos) hμS_nn
    have hμt0 : μt (s, a) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦ hμt_nn (s, a')).mp hμS0 a (Finset.mem_univ a)
    by_cases hd : dStar s ≤ 0
    · simp [ENNReal.ofReal_eq_zero.mpr hd]
    · have hdpos : 0 < dStar s := lt_of_not_ge hd
      have htop : stateCoverageCoeff dStar (fun s' ↦ ∑ a' : A, μt (s', a')) = ⊤ := by
        rw [hμS0, ENNReal.ofReal_zero,
          ENNReal.div_zero (ENNReal.ofReal_pos.mpr hdpos).ne'] at hstate
        exact top_unique hstate
      rw [htop, ENNReal.mul_top hη_inv_ne_zero]
      exact le_top

/-- Lemma F.6: direct statewise regularized
approximate optimality of the learned softmax readout $\pi_{\theta_t}$. -/
theorem direct_regularized_readout_statewise_le [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) {lam beta : ℝ} (ζ : ℝ) (hlam : 0 < lam)
    (hbeta : 0 ≤ beta) (Z : ℕ → S → A → ℝ) (πs : ℕ → S → PMF A) {t : ℕ} (ht : 2 ≤ t)
    (hread : πs t = learnedReadout lam beta Z t) (πStar : S → PMF A) (s : S) :
    (∑ a : A, ((πStar s a).toReal - (πs t s a).toReal) *
        randPolicyAdvantage P r hγ₀ hγ₁ (πs t) s a) +
      lam * (negEntropy (πs t s) - negEntropy (πStar s)) ≤
      beta / ((t - 1 : ℕ) : ℝ) * Real.log (Fintype.card A) +
        2 * ‖fun a : A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) s a -
            replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a)‖ +
        2 * Real.sqrt (∑ a : A,
            (Z (t - 1) s a - replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a)) ^ 2) := by
  have ht1 : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set α : ℝ := tempSchedule lam beta (t - 1)
  have hα : 0 < α := tempSchedule_pos hlam hbeta (t - 1)
  set p : PMF A := πs t s
  set pStar : PMF A := πStar s
  set At : A → ℝ := fun a ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) s a
  set ZtA : A → ℝ := fun a ↦ replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a)
  set Zhat : A → ℝ := Z (t - 1) s
  have hp_eq : p = gibbsPMF α Zhat := by
    change πs t s = gibbsPMF (tempSchedule lam beta (t - 1)) (Z (t - 1) s)
    rw [hread, learnedReadout_apply, softmaxPolicy_apply]
  have hopt : (∑ a : A, ((pStar a).toReal - (p a).toReal) * Zhat a) +
      α * (negEntropy p - negEntropy pStar) ≤ 0 := by
    have h1 := expectation_sub_mul_negEntropy_le_softMax hα Zhat pStar
    have h2 := (expectation_sub_mul_negEntropy_eq_softMax_iff hα Zhat p).mpr hp_eq
    have hsub : ∑ a : A, ((pStar a).toReal - (p a).toReal) * Zhat a =
        (∑ a : A, (pStar a).toReal * Zhat a) - ∑ a : A, (p a).toReal * Zhat a := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hdecomp : (∑ a : A, ((pStar a).toReal - (p a).toReal) * At a) +
      lam * (negEntropy p - negEntropy pStar) =
      ((∑ a : A, ((pStar a).toReal - (p a).toReal) * Zhat a) +
        α * (negEntropy p - negEntropy pStar)) +
      (beta / ((t - 1 : ℕ) : ℝ)) * (negEntropy pStar - negEntropy p) +
      (∑ a : A, ((pStar a).toReal - (p a).toReal) * (At a - ZtA a)) +
      (∑ a : A, ((pStar a).toReal - (p a).toReal) * (ZtA a - Zhat a)) := by
    have hα_def : α = lam + beta / ((t - 1 : ℕ) : ℝ) := tempSchedule_def lam beta (t - 1)
    have hsum_split : ∑ a : A, ((pStar a).toReal - (p a).toReal) * At a =
        (∑ a : A, ((pStar a).toReal - (p a).toReal) * Zhat a) +
        (∑ a : A, ((pStar a).toReal - (p a).toReal) * (At a - ZtA a)) +
        (∑ a : A, ((pStar a).toReal - (p a).toReal) * (ZtA a - Zhat a)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hsum_split, hα_def]
    ring
  have hterm1 : (beta / ((t - 1 : ℕ) : ℝ)) * (negEntropy pStar - negEntropy p) ≤
      beta / ((t - 1 : ℕ) : ℝ) * Real.log (Fintype.card A) :=
    mul_le_mul_of_nonneg_left (negEntropy_sub_negEntropy_le pStar p) (div_nonneg hbeta ht1.le)
  have hl1 : ∑ a : A, |(pStar a).toReal - (p a).toReal| ≤ 2 := by
    calc
      ∑ a : A, |(pStar a).toReal - (p a).toReal|
        ≤ ∑ a : A, ((pStar a).toReal + (p a).toReal) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have h1 : 0 ≤ (pStar a).toReal := ENNReal.toReal_nonneg
            have h2 : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
            exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = (∑ a : A, (pStar a).toReal) + ∑ a : A, (p a).toReal := Finset.sum_add_distrib
      _ = 2 := by rw [PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one]; norm_num
  have hterm2 : ∑ a : A, ((pStar a).toReal - (p a).toReal) * (At a - ZtA a) ≤
      2 * ‖fun a : A ↦ At a - ZtA a‖ := by
    calc
      ∑ a : A, ((pStar a).toReal - (p a).toReal) * (At a - ZtA a)
        ≤ ∑ a : A, |((pStar a).toReal - (p a).toReal) * (At a - ZtA a)| :=
            Finset.sum_le_sum fun _ _ ↦ le_abs_self _
      _ ≤ ∑ a : A, |(pStar a).toReal - (p a).toReal| * ‖fun a : A ↦ At a - ZtA a‖ := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [abs_mul]
            have hn := norm_le_pi_norm (fun a' : A ↦ At a' - ZtA a') a
            rw [Real.norm_eq_abs] at hn
            exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
      _ = (∑ a : A, |(pStar a).toReal - (p a).toReal|) * ‖fun a : A ↦ At a - ZtA a‖ := by
            rw [← Finset.sum_mul]
      _ ≤ 2 * ‖fun a : A ↦ At a - ZtA a‖ :=
            mul_le_mul_of_nonneg_right hl1 (norm_nonneg _)
  have hterm3 : ∑ a : A, ((pStar a).toReal - (p a).toReal) * (ZtA a - Zhat a) ≤
      2 * Real.sqrt (∑ a : A, (Zhat a - ZtA a) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A)
      (fun a ↦ (pStar a).toReal - (p a).toReal) (fun a ↦ ZtA a - Zhat a)
    have hl2_sq : ∑ a : A, ((pStar a).toReal - (p a).toReal) ^ 2 ≤ 4 := by
      have hle2 : ∑ a : A, ((pStar a).toReal - (p a).toReal) ^ 2 ≤
          ∑ a : A, |(pStar a).toReal - (p a).toReal| := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have h1 : 0 ≤ (pStar a).toReal := ENNReal.toReal_nonneg
        have h2 : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
        have h1le : (pStar a).toReal ≤ 1 :=
          ENNReal.toReal_mono ENNReal.one_ne_top (pStar.coe_le_one a)
        have h2le : (p a).toReal ≤ 1 :=
          ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)
        have habs_le : |(pStar a).toReal - (p a).toReal| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        calc
          ((pStar a).toReal - (p a).toReal) ^ 2
            = |(pStar a).toReal - (p a).toReal| * |(pStar a).toReal - (p a).toReal| := by
                rw [← sq, sq_abs]
          _ ≤ |(pStar a).toReal - (p a).toReal| * 1 :=
                mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
          _ = |(pStar a).toReal - (p a).toReal| := mul_one _
      linarith
    have hsq_sym : ∑ a : A, (ZtA a - Zhat a) ^ 2 = ∑ a : A, (Zhat a - ZtA a) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsq_le : (∑ a : A, ((pStar a).toReal - (p a).toReal) * (ZtA a - Zhat a)) ^ 2 ≤
        4 * ∑ a : A, (Zhat a - ZtA a) ^ 2 := by
      rw [← hsq_sym]
      exact hcs.trans (mul_le_mul_of_nonneg_right hl2_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hsqrt_le := Real.le_sqrt_of_sq_le hsq_le
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsqrt_le
    exact hsqrt_le
  linarith

/-- Change-of-measure $L_2(\mu_t)$ transfer under comparator state occupancy `dStar`:
if `coverageCoeff dStar μt ≤ ENNReal.ofReal C`, then
$\sum_s d^\star(s) \|f(s, \cdot)\|_2 \le \sqrt{C}\,\|f\|_{2, \mu_t}$. -/
theorem sum_stateDist_mul_l2_le_sqrt_coverageCoeff {dStar : S → ℝ} {μt : S × A → ℝ}
    (hd_nn : ∀ s, 0 ≤ dStar s) (hd_sum : ∑ s : S, dStar s = 1) (hμt_nn : ∀ sa, 0 ≤ μt sa)
    {C : ℝ} (hC : 0 ≤ C) (hcov : coverageCoeff dStar μt ≤ ENNReal.ofReal C) (f : S × A → ℝ) :
    ∑ s : S, dStar s * Real.sqrt (∑ a : A, f (s, a) ^ 2) ≤
      Real.sqrt C * windowL2Norm μt f := by
  have hcs : (∑ s : S, dStar s * Real.sqrt (∑ a : A, f (s, a) ^ 2)) ^ 2 ≤
      (∑ s : S, dStar s) * ∑ s : S, dStar s * ∑ a : A, f (s, a) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S)
      (fun s ↦ Real.sqrt (dStar s))
      (fun s ↦ Real.sqrt (dStar s) * Real.sqrt (∑ a : A, f (s, a) ^ 2))
    have h1 : ∑ s : S, Real.sqrt (dStar s) *
        (Real.sqrt (dStar s) * Real.sqrt (∑ a : A, f (s, a) ^ 2)) =
        ∑ s : S, dStar s * Real.sqrt (∑ a : A, f (s, a) ^ 2) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hd_nn s)]
    have h2 : ∑ s : S, Real.sqrt (dStar s) ^ 2 = ∑ s : S, dStar s :=
      Finset.sum_congr rfl fun s _ ↦ Real.sq_sqrt (hd_nn s)
    have h3 : ∑ s : S, (Real.sqrt (dStar s) * Real.sqrt (∑ a : A, f (s, a) ^ 2)) ^ 2 =
        ∑ s : S, dStar s * ∑ a : A, f (s, a) ^ 2 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hd_nn s),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rwa [h1, h2, h3] at h
  have hpt : ∀ sa : S × A, dStar sa.1 ≤ C * μt sa := by
    intro sa
    rw [coverageCoeff_def] at hcov
    have hle : ENNReal.ofReal (dStar sa.1) / ENNReal.ofReal (μt sa) ≤ ENNReal.ofReal C :=
      (Finset.le_sup (f := fun x : S × A ↦ ENNReal.ofReal (dStar x.1) / ENNReal.ofReal (μt x))
        (Finset.mem_univ sa)).trans hcov
    by_cases hd0 : dStar sa.1 = 0
    · rw [hd0]
      exact mul_nonneg hC (hμt_nn sa)
    · have hdpos : 0 < dStar sa.1 := lt_of_le_of_ne (hd_nn sa.1) (Ne.symm hd0)
      have hμ_ne : μt sa ≠ 0 := by
        intro h0
        rw [h0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hdpos).ne'] at hle
        exact ENNReal.ofReal_ne_top (top_unique hle)
      have hμ_pos : 0 < μt sa := lt_of_le_of_ne (hμt_nn sa) (Ne.symm hμ_ne)
      have hmul_enn : ENNReal.ofReal (dStar sa.1) ≤ ENNReal.ofReal (C * μt sa) := by
        rw [ENNReal.ofReal_mul hC]
        exact (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hμ_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mp hle
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (hμt_nn sa))).mp hmul_enn
  have htransfer : ∑ s : S, dStar s * ∑ a : A, f (s, a) ^ 2 ≤
      C * ∑ sa : S × A, μt sa * f sa ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    calc
      dStar s * f (s, a) ^ 2 ≤ (C * μt (s, a)) * f (s, a) ^ 2 :=
        mul_le_mul_of_nonneg_right (hpt (s, a)) (sq_nonneg _)
      _ = C * (μt (s, a) * f (s, a) ^ 2) := by ring
  rw [hd_sum, one_mul] at hcs
  have hsq : (∑ s : S, dStar s * Real.sqrt (∑ a : A, f (s, a) ^ 2)) ^ 2 ≤
      C * ∑ sa : S × A, μt sa * f sa ^ 2 := hcs.trans htransfer
  have hsqrt := Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_mul hC, ← windowL2Norm_def] at hsqrt

/-- Proposition F.7 (per-round coverage form):
direct regularized windowed value transfer for every comparator policy `πStar` and `2 ≤ T`. -/
theorem windowed_learned_readout_value_transfer [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) {lam beta ζ : ℝ} (hlam : 0 < lam)
    (hbeta : 0 ≤ beta) (Z : ℕ → S → A → ℝ) (πs : ℕ → S → PMF A)
    (hread : ∀ t : ℕ, 2 ≤ t → πs t = learnedReadout lam beta Z t) (πStar : S → PMF A)
    {T : ℕ} (hT : 2 ≤ T) (Ct : ℕ → ℝ) (hCt_nn : ∀ t ∈ Finset.Icc 2 T, 0 ≤ Ct t)
    (hcov : ∀ t ∈ Finset.Icc 2 T,
      coverageCoeff (stateDist P hγ₀ hγ₁ ρ₀ πStar)
        (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t) ≤ ENNReal.ofReal (Ct t)) :
    regularizedValueGap P r hγ₀ hγ₁ ρ₀ lam πs πStar T ≤
      (1 - γ)⁻¹ *
        ((beta * Real.log (Fintype.card A) / ((T : ℝ) - 1)) *
            ∑ t ∈ Finset.Icc 2 T, (((t - 1 : ℕ) : ℝ))⁻¹ +
          (2 / ((T : ℝ) - 1)) * ∑ t ∈ Finset.Icc 2 T,
            ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
              replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t‖ +
          (2 / ((T : ℝ) - 1)) * ∑ t ∈ Finset.Icc 2 T,
            Real.sqrt (Ct t) *
              windowL2Norm (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t)
                (fun sa : S × A ↦ Z (t - 1) sa.1 sa.2 -
                  replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t sa)) := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hround : ∀ t ∈ Finset.Icc 2 T,
      (policyReturn P r hγ₀ hγ₁ ρ₀ πStar - policyReturn P r hγ₀ hγ₁ ρ₀ (πs t)) +
        lam / (1 - γ) * ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
          (negEntropy (πs t s) - negEntropy (πStar s)) ≤
      (1 - γ)⁻¹ *
        (beta / ((t - 1 : ℕ) : ℝ) * Real.log (Fintype.card A) +
          2 * ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
              replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t‖ +
          2 * (Real.sqrt (Ct t) *
            windowL2Norm (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t)
              (fun sa : S × A ↦ Z (t - 1) sa.1 sa.2 -
                replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t sa))) := by
    intro t ht_mem
    have ht : 2 ≤ t := (Finset.mem_Icc.mp ht_mem).1
    rw [policyReturn_sub_eq_expectation_advantage P r hγ₀ hγ₁ ρ₀ (πs t) πStar]
    have hlhs : (1 - γ)⁻¹ * (∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
          ∑ a : A, ((πStar s a).toReal - (πs t s a).toReal) *
            randPolicyAdvantage P r hγ₀ hγ₁ (πs t) s a) +
        lam / (1 - γ) * ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
          (negEntropy (πs t s) - negEntropy (πStar s)) =
        (1 - γ)⁻¹ * ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
          ((∑ a : A, ((πStar s a).toReal - (πs t s a).toReal) *
              randPolicyAdvantage P r hγ₀ hγ₁ (πs t) s a) +
            lam * (negEntropy (πs t s) - negEntropy (πStar s))) := by
      rw [div_eq_inv_mul, mul_assoc, ← mul_add]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hlhs]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpos.le)
    have hsum_s : ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
        ((∑ a : A, ((πStar s a).toReal - (πs t s a).toReal) *
            randPolicyAdvantage P r hγ₀ hγ₁ (πs t) s a) +
          lam * (negEntropy (πs t s) - negEntropy (πStar s))) ≤
        ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
          (beta / ((t - 1 : ℕ) : ℝ) * Real.log (Fintype.card A) +
            2 * ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
                replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t‖ +
            2 * Real.sqrt (∑ a : A,
                (Z (t - 1) s a - replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a)) ^ 2)) := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (stateDist_nonneg P hγ₀ hγ₁ ρ₀ πStar s)
      have hst := direct_regularized_readout_statewise_le P r hγ₀ hγ₁ ρ₀ ζ hlam hbeta Z πs ht
        (hread t ht) πStar s
      have hnorm_le : ‖fun a : A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) s a -
            replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a)‖ ≤
          ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
            replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a ↦ ?_
        have hn := norm_le_pi_norm
          ((fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
            replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t) (s, a)
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using hn
      linarith
    have hsplit_s : ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
        (beta / ((t - 1 : ℕ) : ℝ) * Real.log (Fintype.card A) +
          2 * ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
              replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t‖ +
          2 * Real.sqrt (∑ a : A,
              (Z (t - 1) s a - replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a)) ^ 2)) =
        beta / ((t - 1 : ℕ) : ℝ) * Real.log (Fintype.card A) +
          2 * ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
              replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t‖ +
          2 * ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
            Real.sqrt (∑ a : A,
              (Z (t - 1) s a - replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t (s, a)) ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_stateDist_eq_one P hγ₀ hγ₁ ρ₀ πStar, one_mul]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hl2 := sum_stateDist_mul_l2_le_sqrt_coverageCoeff
      (stateDist_nonneg P hγ₀ hγ₁ ρ₀ πStar)
      (sum_stateDist_eq_one P hγ₀ hγ₁ ρ₀ πStar)
      (replayMarginal_nonneg P hγ₀ hγ₁ ρ₀ πs ζ t)
      (hCt_nn t ht_mem) (hcov t ht_mem)
      (fun sa : S × A ↦ Z (t - 1) sa.1 sa.2 - replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t sa)
    linarith
  rw [regularizedValueGap_def]
  calc
    ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
        ((policyReturn P r hγ₀ hγ₁ ρ₀ πStar - policyReturn P r hγ₀ hγ₁ ρ₀ (πs t)) +
          lam / (1 - γ) * ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
            (negEntropy (πs t s) - negEntropy (πStar s)))
      ≤ ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
          (1 - γ)⁻¹ *
            (beta / ((t - 1 : ℕ) : ℝ) * Real.log (Fintype.card A) +
              2 * ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
                  replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t‖ +
              2 * (Real.sqrt (Ct t) *
                windowL2Norm (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t)
                  (fun sa : S × A ↦ Z (t - 1) sa.1 sa.2 -
                    replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t sa))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hround) (inv_nonneg.mpr hT1_pos.le)
    _ = (1 - γ)⁻¹ *
          ((beta * Real.log (Fintype.card A) / ((T : ℝ) - 1)) *
              ∑ t ∈ Finset.Icc 2 T, (((t - 1 : ℕ) : ℝ))⁻¹ +
            (2 / ((T : ℝ) - 1)) * ∑ t ∈ Finset.Icc 2 T,
              ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
                replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t‖ +
            (2 / ((T : ℝ) - 1)) * ∑ t ∈ Finset.Icc 2 T,
              Real.sqrt (Ct t) *
                windowL2Norm (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t)
                  (fun sa : S × A ↦ Z (t - 1) sa.1 sa.2 -
                    replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t sa)) := by
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((T : ℝ) - 1)⁻¹, mul_assoc]
        congr 1
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, div_eq_mul_inv]
        have h1 : ∑ t ∈ Finset.Icc 2 T, beta * (((t - 1 : ℕ) : ℝ))⁻¹ * Real.log (Fintype.card A) =
            beta * Real.log (Fintype.card A) * ∑ t ∈ Finset.Icc 2 T, (((t - 1 : ℕ) : ℝ))⁻¹ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1]
        ring

/-- Proposition F.7 (uniform coverage form):
when $C_t^{\mathrm{cov}}(\pi^\star) \le C_{\mathrm{cov}}$ for all $t \in \{2, \dots, T\}$. -/
theorem windowed_learned_readout_value_transfer_uniform [Nonempty A] (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) {lam beta ζ : ℝ}
    (hlam : 0 < lam) (hbeta : 0 ≤ beta) (Z : ℕ → S → A → ℝ) (πs : ℕ → S → PMF A)
    (hread : ∀ t : ℕ, 2 ≤ t → πs t = learnedReadout lam beta Z t) (πStar : S → PMF A)
    {T : ℕ} (hT : 2 ≤ T) {Ccov : ℝ} (hCcov_nn : 0 ≤ Ccov)
    (hcov : ∀ t ∈ Finset.Icc 2 T,
      coverageCoeff (stateDist P hγ₀ hγ₁ ρ₀ πStar)
        (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t) ≤ ENNReal.ofReal Ccov) :
    regularizedValueGap P r hγ₀ hγ₁ ρ₀ lam πs πStar T ≤
      (1 - γ)⁻¹ *
        ((beta * Real.log (Fintype.card A) / ((T : ℝ) - 1)) *
            ∑ t ∈ Finset.Icc 2 T, (((t - 1 : ℕ) : ℝ))⁻¹ +
          (2 / ((T : ℝ) - 1)) * ∑ t ∈ Finset.Icc 2 T,
            ‖(fun sa : S × A ↦ randPolicyAdvantage P r hγ₀ hγ₁ (πs t) sa.1 sa.2) -
              replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t‖ +
          2 * Real.sqrt Ccov * (((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
            windowL2Norm (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t)
              (fun sa : S × A ↦ Z (t - 1) sa.1 sa.2 -
                replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t sa))) := by
  have h := windowed_learned_readout_value_transfer P r hγ₀ hγ₁ ρ₀ hlam hbeta Z πs hread πStar
    hT (fun _ ↦ Ccov) (fun _ _ ↦ hCcov_nn) hcov
  refine h.trans_eq ?_
  congr 1
  congr 1
  rw [← Finset.mul_sum]
  ring

end CoverageAndReadoutTransfer

end Papers.arxiv_2610_04638

end
end
