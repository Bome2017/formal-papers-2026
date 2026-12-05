module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tenghao Li, Neha Sangwan, Xiaxin Li, Arya
   Mazumdar, "The Noisy Quantitative Group Testing Problem", arXiv:2601.11797 (v2),
   https://arxiv.org/abs/2601.11797. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2601_11797.GaussianConverse

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.LatticeDither
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2601_11797.LSEAchievability
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Binomial Entropy Lower Bound and Z-Channel QGT Converse (`arXiv:2601.11797v2`)

This module formalizes the binomial Shannon entropy lower bound and the information-theoretic
converse bounds for noisy Z-channel QGT from `arXiv:2601.11797v2`, together with joint
non-vacuity and order-matching theorems pairing the canonical `lseMinimizer` achievability bounds
with the additive Gaussian and Z-channel converses, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_11797.binomial_pmf_le_div_sqrt`,
  `Papers.arxiv_2601_11797.toReal_shannonEntropy_binomial_ge`: elementary Stirling–KL upper
  bound on binomial point probabilities and resulting Shannon entropy lower bound.
* `Papers.arxiv_2601_11797.zchannel_qgt_converse_nonasymp`,
  `Papers.arxiv_2601_11797.zchannel_qgt_converse_of_tendsto`,
  `Papers.arxiv_2601_11797.zchannel_qgt_converse`,
  `Papers.arxiv_2601_11797.zchannel_qgt_converse_bernoulli`: non-asymptotic and asymptotic
  converse bounds for noisy Z-channel QGT (`thm:ZchannelQGT` item 2, §4.3.2).
* `Papers.arxiv_2601_11797.gaussian_qgt_matching_lse_and_converse`,
  `Papers.arxiv_2601_11797.zchannel_qgt_matching_lse_and_converse`: joint non-vacuity and
  tight order-matching certificates combining `lseMinimizer` achievability with the converse bounds.

## Source correspondence

* Section 3 & Section 4.3.2 (`thm:ZchannelQGT` item 2, `main.tex:396-400`, `928-996`):
  `binomial_pmf_le_div_sqrt`, `toReal_shannonEntropy_binomial_ge`,
  `zchannel_qgt_converse_nonasymp`, `zchannel_qgt_converse_of_tendsto`,
  `zchannel_qgt_converse`, `zchannel_qgt_converse_bernoulli`.
* Section 1 & Section 3 (`main.tex:44, 89-91, 362-371, 386-400`):
  `gaussian_qgt_matching_lse_and_converse`, `zchannel_qgt_matching_lse_and_converse`.
-/

public section

namespace Papers.arxiv_2601_11797

open MeasureTheory ProbabilityTheory Real InformationTheory Filter
open scoped ENNReal NNReal Matrix Topology

section BinomialEntropyLowerBound

private lemma binaryKL_nonneg_and_sq_div {u q : ℝ} (hu0 : 0 < u) (huq : u ≤ q) (hq1 : q < 1) :
    (q - u) ^ 2 / (2 * q) ≤ u * Real.log (u / q) + (1 - u) * Real.log ((1 - u) / (1 - q)) := by
  have hq0 : 0 < q := lt_of_lt_of_le hu0 huq; have h1q0 : 0 < 1 - q := sub_pos.mpr hq1
  let f : ℝ → ℝ := fun x ↦
    x * Real.log (x / q) + (1 - x) * Real.log ((1 - x) / (1 - q)) - (q - x) ^ 2 / (2 * q)
  let df : ℝ → ℝ := fun x ↦ Real.log (x / q) - Real.log ((1 - x) / (1 - q)) + (q - x) / q
  have hsub : Set.Icc u q ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hx ↦ ⟨hu0.trans_le hx.1, hx.2.trans_lt hq1⟩
  have hderivs : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (df x) x ∧ HasDerivAt df (x⁻¹ + (1 - x)⁻¹ - q⁻¹) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := hx.1.ne'; have h1x0 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have h1x : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
    have hqx : HasDerivAt (fun y : ℝ ↦ q - y) (-1) x :=
      ((hasDerivAt_const x q).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
    have hl1 := ((hasDerivAt_id' x).div_const q).log (div_ne_zero hx0 hq0.ne')
    have hl2 := (h1x.div_const (1 - q)).log (div_ne_zero h1x0 h1q0.ne')
    refine ⟨((((hasDerivAt_id' x).fun_mul hl1).fun_add (h1x.fun_mul hl2)).fun_sub
        ((hqx.pow 2).div_const (2 * q))).congr_deriv
        (by dsimp [df]; field_simp [hx0, h1x0, hq0.ne', h1q0.ne']; ring),
      ((hl1.fun_sub hl2).fun_add (hqx.div_const q)).congr_deriv
        (by field_simp [hx0, h1x0, hq0.ne', h1q0.ne']; ring)⟩
  have hdf : MonotoneOn df (Set.Icc u q) := monotoneOn_of_deriv_nonneg (convex_Icc u q)
    (fun x hx ↦ (hderivs x (hsub hx)).2.continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderivs x (hsub (interior_subset hx))).2.differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      have ho := hsub (interior_subset hx); rw [(hderivs x ho).2.deriv]
      linarith [(inv_le_inv₀ hq0 ho.1).mpr (interior_subset hx).2, inv_pos.mpr (sub_pos.mpr ho.2)]
  have hf : AntitoneOn f (Set.Icc u q) := antitoneOn_of_deriv_nonpos (convex_Icc u q)
    (fun x hx ↦ (hderivs x (hsub hx)).1.continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderivs x (hsub (interior_subset hx))).1.differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      rw [(hderivs x (hsub (interior_subset hx))).1.deriv,
        ← (show df q = 0 by simp [df, hq0.ne', h1q0.ne'])]
      exact hdf (interior_subset hx) ⟨huq, le_rfl⟩ (interior_subset hx).2
  have hle : f q ≤ f u := hf ⟨le_rfl, huq⟩ ⟨huq, le_rfl⟩ huq
  rw [show f q = 0 by simp [f, hq0.ne', h1q0.ne']] at hle; dsimp only [f] at hle; linarith

private lemma binaryKL_ge_of_Ioo {u q : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hq0 : 0 < q)
    (hq1 : q < 1) :
    0 ≤ u * Real.log (u / q) + (1 - u) * Real.log ((1 - u) / (1 - q)) ∧
      (u ≤ q → (q - u) ^ 2 / (2 * q) ≤
        u * Real.log (u / q) + (1 - u) * Real.log ((1 - u) / (1 - q))) ∧
      (q ≤ u → (u - q) ^ 2 / (2 * (1 - q)) ≤
        u * Real.log (u / q) + (1 - u) * Real.log ((1 - u) / (1 - q))) := by
  have hle : u ≤ q → _ := fun huq ↦ binaryKL_nonneg_and_sq_div hu0 huq hq1
  have hge : q ≤ u → (u - q) ^ 2 / (2 * (1 - q)) ≤
      u * Real.log (u / q) + (1 - u) * Real.log ((1 - u) / (1 - q)) := fun hqu ↦ by
    have h := binaryKL_nonneg_and_sq_div (sub_pos.mpr hu1) (sub_le_sub_left hqu 1)
      (sub_lt_self 1 hq0)
    rw [show 1 - (1 - u) = u by ring, show 1 - (1 - q) = q by ring,
      show ((1 - q) - (1 - u)) ^ 2 = (u - q) ^ 2 by ring] at h; linarith
  refine ⟨?_, hle, hge⟩
  rcases le_total u q with h | h
  · exact le_trans (div_nonneg (sq_nonneg _) (by positivity)) (hle h)
  · exact le_trans (div_nonneg (sq_nonneg _) (by have := sub_pos.mpr hq1; positivity)) (hge h)

private lemma factorial_le_stirling_upper {s : ℕ} (hs : 1 ≤ s) :
    (s.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt s * ((s : ℝ) / Real.exp 1) ^ s := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hst : Stirling.stirlingSeq s ≤ Real.exp 1 / Real.sqrt 2 := by
    have h1 := Stirling.stirlingSeq'_antitone (show 0 ≤ s - 1 by omega)
    rwa [Function.comp_apply, Function.comp_apply, show Nat.succ (s - 1) = s by omega,
      show Nat.succ 0 = 1 from rfl, Stirling.stirlingSeq_one] at h1
  have hdef : (s.factorial : ℝ) =
      Stirling.stirlingSeq s * Real.sqrt (2 * (s : ℝ)) * ((s : ℝ) / Real.exp 1) ^ s := by
    have hpos_st : 0 < Stirling.stirlingSeq s := by
      have h' := Stirling.stirlingSeq'_pos (s - 1); rwa [show s - 1 + 1 = s by omega] at h'
    have hexp := congrArg Real.exp (Stirling.log_stirlingSeq_formula s)
    rw [Real.exp_log hpos_st, Real.exp_sub, Real.exp_sub, Real.exp_log (by positivity),
      Real.exp_nat_mul, Real.exp_log (by positivity),
      show Real.exp (1 / 2 * Real.log (2 * (s : ℝ))) = Real.sqrt (2 * (s : ℝ)) by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), mul_comm]] at hexp
    rw [hexp]; field_simp [(Real.sqrt_pos.mpr (by positivity)).ne',
      (pow_pos (div_pos hs_pos (Real.exp_pos 1)) s).ne']
  rw [hdef, Real.sqrt_mul (by norm_num)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hst (by positivity))
    (by positivity)).trans_eq (by field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)])

private lemma sqrt_le_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.sqrt t ≤ Real.exp t :=
  (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩).trans (Real.add_one_le_exp t)

/-- **Elementary Binomial PMF upper bound**: for all $1 \le s$, $p \in (0, 1)$, and $r \le s$,
$\binom{s}{r} (1 - p)^r p^{s - r} \le 5 / \sqrt{s p (1 - p)}$. -/
theorem binomial_pmf_le_div_sqrt {s r : ℕ} (hs : 1 ≤ s) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hrs : r ≤ s) :
    (s.choose r : ℝ) * (1 - p) ^ r * p ^ (s - r) ≤ 5 / Real.sqrt ((s : ℝ) * p * (1 - p)) := by
  have hp0 := hp.1; have hp1 := hp.2; have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hvar_pos : 0 < (s : ℝ) * p * (1 - p) := by positivity
  by_cases hsmall : (s : ℝ) * p * (1 - p) ≤ 25
  · let qI : unitInterval := ⟨1 - p, hq0.le, sub_le_self _ hp0.le⟩
    refine le_trans ?_ ((one_le_div (Real.sqrt_pos.mpr hvar_pos)).mpr
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩))
    rw [show (s.choose r : ℝ) * (1 - p) ^ r * p ^ (s - r) = (Bin(s, qI)).real {r} by
      rw [binomial_real_singleton]; simp [qI]]
    exact measureReal_le_one
  have hbig : 25 < (s : ℝ) * p * (1 - p) := lt_of_not_ge hsmall
  have hs_ge2 : 2 ≤ s := by
    have : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    exact_mod_cast (by nlinarith : (2 : ℝ) ≤ s)
  have hpow_end : ∀ {a b : ℝ}, a ∈ Set.Ioo (0 : ℝ) 1 → b ∈ Set.Ioo (0 : ℝ) 1 →
      (1 - a) ^ s ≤ 5 / Real.sqrt ((s : ℝ) * a * b) := fun {a b} ha hb ↦ by
    have ha0 := ha.1; have hb0 := hb.1; have hb1 := hb.2
    have hle : Real.sqrt ((s : ℝ) * a * b) ≤ Real.sqrt ((s : ℝ) * a) :=
      Real.sqrt_le_sqrt (mul_le_of_le_one_right (by positivity) hb1.le)
    calc (1 - a) ^ s ≤ Real.exp (-((s : ℝ) * a)) :=
          (pow_le_pow_left₀ (sub_nonneg.mpr ha.2.le) (Real.one_sub_le_exp_neg a) s).trans_eq
            (by rw [← Real.exp_nat_mul]; ring_nf)
      _ ≤ 1 / Real.sqrt ((s : ℝ) * a) := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
            (sqrt_le_exp_of_nonneg (by positivity))
      _ ≤ 1 / Real.sqrt ((s : ℝ) * a * b) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hle
      _ ≤ 5 / Real.sqrt ((s : ℝ) * a * b) :=
          div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr0
  · simpa [sub_sub_cancel, mul_right_comm (s : ℝ) p (1 - p)] using
      hpow_end (a := 1 - p) (b := p) ⟨hq0, sub_lt_self 1 hp0⟩ hp
  rcases eq_or_lt_of_le hrs with hrs_eq | hrs_lt
  · rw [hrs_eq]; simpa using hpow_end hp ⟨hq0, sub_lt_self 1 hp0⟩
  have hr1 : 1 ≤ r := hr0; have hsr1 : 1 ≤ s - r := by omega
  let q : ℝ := 1 - p; let u : ℝ := (r : ℝ) / s
  have h1q_pos : 0 < 1 - q := by dsimp [q]; linarith
  have hs_pos : (0 : ℝ) < s := by positivity
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hsr_pos : (0 : ℝ) < (s - r : ℕ) := Nat.cast_pos.mpr hsr1
  have hu0 : 0 < u := by dsimp [u]; positivity
  have h1u_eq : 1 - u = ((s - r : ℕ) : ℝ) / s := by
    dsimp [u]; rw [Nat.cast_sub hrs, one_sub_div hs_pos.ne']
  have h1u_pos : 0 < 1 - u := by rw [h1u_eq]; positivity
  have hu1 : u < 1 := by linarith
  have hchoose_st : (s.choose r : ℝ) ≤
      (Real.exp 1 / (2 * Real.pi)) * Real.sqrt ((s : ℝ) / ((r : ℝ) * (s - r : ℕ))) *
        ((s : ℝ) ^ s / ((r : ℝ) ^ r * ((s - r : ℕ) : ℝ) ^ (s - r))) := by
    have hch : (s.choose r : ℝ) * ((r.factorial : ℝ) * ((s - r).factorial : ℝ)) =
        s.factorial := by
      exact_mod_cast (by simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hrs)
    have hdiv := div_le_div₀ (by positivity) (factorial_le_stirling_upper hs)
      (by positivity : 0 < Real.sqrt (2 * Real.pi * r) * ((r : ℝ) / Real.exp 1) ^ r *
        (Real.sqrt (2 * Real.pi * (s - r : ℕ)) * (((s - r : ℕ) : ℝ) / Real.exp 1) ^ (s - r)))
      (mul_le_mul (Stirling.le_factorial_stirling r) (Stirling.le_factorial_stirling (s - r))
        (by positivity) (by positivity))
    rw [← eq_div_of_mul_eq (by positivity) hch] at hdiv; refine hdiv.trans_eq ?_
    have hexp : (Real.exp 1) ^ r * (Real.exp 1) ^ (s - r) = (Real.exp 1) ^ s := by
      rw [← pow_add, Nat.add_sub_cancel' hrs]
    have hsqp : Real.sqrt (2 * Real.pi * r) * Real.sqrt (2 * Real.pi * (s - r : ℕ)) =
        (2 * Real.pi) * Real.sqrt ((r : ℝ) * (s - r : ℕ)) := by
      rw [← Real.sqrt_mul (by positivity), show (2 * Real.pi * r) * (2 * Real.pi * (s - r : ℕ)) =
        (2 * Real.pi) ^ 2 * ((r : ℝ) * (s - r : ℕ)) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    rw [Real.sqrt_div (by positivity), div_pow, div_pow, div_pow]
    have he1 := (Real.exp_pos 1).ne'
    have hs1 := (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * r)).ne'
    have hs2 := (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * (s - r : ℕ))).ne'
    have hs3 := (Real.sqrt_pos.mpr (by positivity : 0 < (r : ℝ) * (s - r : ℕ))).ne'
    calc _ = Real.exp 1 / (Real.sqrt (2 * Real.pi * r) * Real.sqrt (2 * Real.pi * (s - r : ℕ))) *
          Real.sqrt s * ((s : ℝ) ^ s / ((r : ℝ) ^ r * ((s - r : ℕ) : ℝ) ^ (s - r))) *
          (((Real.exp 1) ^ r * (Real.exp 1) ^ (s - r)) / (Real.exp 1) ^ s) := by
            field_simp [he1, hs1, hs2, hr_pos.ne', hsr_pos.ne']
      _ = _ := by
          rw [hsqp, hexp, div_self (pow_pos (Real.exp_pos 1) s).ne']
          field_simp [Real.pi_pos.ne', hs3, hr_pos.ne', hsr_pos.ne']
  have hconst : Real.exp 1 / (2 * Real.pi) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.exp_one_lt_three, Real.pi_gt_three]
  have hsqrt_u : Real.sqrt ((s : ℝ) / ((r : ℝ) * (s - r : ℕ))) =
      1 / Real.sqrt ((s : ℝ) * u * (1 - u)) := by
    rw [one_div, ← Real.sqrt_inv]; congr 1; rw [h1u_eq]; dsimp [u]
    field_simp [hs_pos.ne', hr_pos.ne', hsr_pos.ne']
  let kl : ℝ := u * Real.log (u / q) + (1 - u) * Real.log ((1 - u) / (1 - q))
  have hkl_exp : ((s : ℝ) ^ s / ((r : ℝ) ^ r * ((s - r : ℕ) : ℝ) ^ (s - r))) *
      q ^ r * (1 - q) ^ (s - r) = Real.exp (-((s : ℝ) * kl)) := by
    have hlhs : ((s : ℝ) ^ s / ((r : ℝ) ^ r * ((s - r : ℕ) : ℝ) ^ (s - r))) *
        q ^ r * (1 - q) ^ (s - r) = (q / u) ^ r * ((1 - q) / (1 - u)) ^ (s - r) := by
      rw [show (s : ℝ) ^ s = (s : ℝ) ^ r * (s : ℝ) ^ (s - r) by
        rw [← pow_add, Nat.add_sub_cancel' hrs], h1u_eq]; dsimp [u]
      rw [div_div_eq_mul_div, div_div_eq_mul_div, div_pow, div_pow, mul_pow, mul_pow]
      field_simp [hr_pos.ne', hsr_pos.ne', hs_pos.ne']
    rw [hlhs, ← Real.exp_log (by positivity : 0 < (q / u) ^ r * ((1 - q) / (1 - u)) ^ (s - r))]
    congr 1; dsimp [kl]
    rw [Real.log_mul (pow_pos (div_pos hq0 hu0) _).ne'
        (pow_pos (div_pos h1q_pos h1u_pos) _).ne',
      Real.log_pow, Real.log_pow, Real.log_div hq0.ne' hu0.ne',
      Real.log_div h1q_pos.ne' h1u_pos.ne', Real.log_div hu0.ne' hq0.ne',
      Real.log_div h1u_pos.ne' h1q_pos.ne',
      show (r : ℝ) = (s : ℝ) * u by dsimp [u]; field_simp [hs_pos.ne'],
      show ((s - r : ℕ) : ℝ) = (s : ℝ) * (1 - u) by rw [h1u_eq]; field_simp [hs_pos.ne']]; ring
  have hpmf : (s.choose r : ℝ) * (1 - p) ^ r * p ^ (s - r) ≤
      (1 / 2) * (1 / Real.sqrt ((s : ℝ) * u * (1 - u))) * Real.exp (-((s : ℝ) * kl)) := by
    have hqn : 0 ≤ q := hq0.le; have h1qn : 0 ≤ 1 - q := h1q_pos.le
    rw [show (s.choose r : ℝ) * (1 - p) ^ r * p ^ (s - r) =
      (s.choose r : ℝ) * q ^ r * (1 - q) ^ (s - r) by dsimp [q]; ring_nf]
    calc (s.choose r : ℝ) * q ^ r * (1 - q) ^ (s - r)
        ≤ (Real.exp 1 / (2 * Real.pi)) * Real.sqrt ((s : ℝ) / ((r : ℝ) * (s - r : ℕ))) *
            ((s : ℝ) ^ s / ((r : ℝ) ^ r * ((s - r : ℕ) : ℝ) ^ (s - r))) *
            q ^ r * (1 - q) ^ (s - r) := by gcongr
      _ = (Real.exp 1 / (2 * Real.pi)) * (1 / Real.sqrt ((s : ℝ) * u * (1 - u))) *
            Real.exp (-((s : ℝ) * kl)) := by rw [← hsqrt_u, ← hkl_exp]; ring
      _ ≤ (1 / 2) * (1 / Real.sqrt ((s : ℝ) * u * (1 - u))) * Real.exp (-((s : ℝ) * kl)) := by
          gcongr
  have hkl := binaryKL_ge_of_Ioo hu0 hu1 (q := q) hq0 (by dsimp [q]; linarith)
  by_cases hmid : (1 / 4 : ℝ) * q * (1 - q) ≤ u * (1 - u)
  · have hexp1 : Real.exp (-((s : ℝ) * kl)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [hs_pos, hkl.1])
    have hpq : (s : ℝ) * p * (1 - p) = (s : ℝ) * (q * (1 - q)) := by dsimp [q]; ring
    have h4su : (s : ℝ) * p * (1 - p) ≤ 4 * ((s : ℝ) * u * (1 - u)) := by
      rw [hpq]
      exact (mul_le_mul_of_nonneg_left (show q * (1 - q) ≤ 4 * (u * (1 - u)) by linarith)
        hs_pos.le).trans_eq (by ring)
    have hsq_le : Real.sqrt ((s : ℝ) * p * (1 - p)) ≤ 2 * Real.sqrt ((s : ℝ) * u * (1 - u)) := by
      rw [show (2 : ℝ) * Real.sqrt ((s : ℝ) * u * (1 - u)) =
        Real.sqrt (2 ^ 2 * ((s : ℝ) * u * (1 - u))) by
          symm; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith [h4su])
    calc (s.choose r : ℝ) * (1 - p) ^ r * p ^ (s - r)
        ≤ (1 / 2) * (1 / Real.sqrt ((s : ℝ) * u * (1 - u))) * Real.exp (-((s : ℝ) * kl)) := hpmf
      _ ≤ (1 / 2) * (1 / Real.sqrt ((s : ℝ) * u * (1 - u))) * 1 := by gcongr
      _ = 1 / (2 * Real.sqrt ((s : ℝ) * u * (1 - u))) := by ring
      _ ≤ 1 / Real.sqrt ((s : ℝ) * p * (1 - p)) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr hvar_pos) hsq_le
      _ ≤ 5 / Real.sqrt ((s : ℝ) * p * (1 - p)) :=
          div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  · have hlt : u * (1 - u) < (1 / 4 : ℝ) * q * (1 - q) := lt_of_not_ge hmid
    have hprod : s - 1 ≤ r * (s - r) := by
      have h1 : (0 : ℤ) ≤ ((r : ℤ) - 1) * (((s : ℤ) - r) - 1) := mul_nonneg (by omega) (by omega)
      zify [hs, hrs]; nlinarith
    have hsu : (1 / 2 : ℝ) ≤ (s : ℝ) * u * (1 - u) := by
      rw [h1u_eq]; dsimp [u]
      have hs2r : (2 : ℝ) ≤ s := by exact_mod_cast hs_ge2
      have h1 : (s : ℝ) / 2 ≤ (s : ℝ) - 1 := by linarith
      have h2 : (s : ℝ) - 1 ≤ (r : ℝ) * ((s - r : ℕ) : ℝ) := by exact_mod_cast hprod
      rw [show (s : ℝ) * ((r : ℝ) / s) * (((s - r : ℕ) : ℝ) / s) =
        (r : ℝ) * ((s - r : ℕ) : ℝ) / s by field_simp [hs_pos.ne'], le_div_iff₀ hs_pos]; linarith
    have hpre1 : (1 / 2 : ℝ) * (1 / Real.sqrt ((s : ℝ) * u * (1 - u))) ≤ 1 := by
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt ((s : ℝ) * u * (1 - u)) := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hsq]
    have hsub_or : u < q / 2 ∨ 1 - u < (1 - q) / 2 := by
      by_contra! h
      nlinarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2),
        mul_nonneg (sub_nonneg.mpr h.1) h1q_pos.le, mul_nonneg hq0.le (sub_nonneg.mpr h.2), hlt,
        show u * (1 - u) - (1 / 4 : ℝ) * q * (1 - q) = (u - q / 2) * (1 - u - (1 - q) / 2) +
          (u - q / 2) * ((1 - q) / 2) + (q / 2) * (1 - u - (1 - q) / 2) by ring]
    have hkl_lb : q * (1 - q) / 8 ≤ kl := by
      rcases hsub_or with hu_lt | h1u_lt
      · exact (show q * (1 - q) / 8 ≤ q / 8 by nlinarith only [hq0, h1q_pos]).trans
          ((by rw [le_div_iff₀ (by positivity)]
               nlinarith only [show q / 2 ≤ q - u by linarith only [hu_lt], hq0] :
               q / 8 ≤ (q - u) ^ 2 / (2 * q)).trans (hkl.2.1 (by linarith)))
      · exact (show q * (1 - q) / 8 ≤ (1 - q) / 8 by nlinarith only [hq0, h1q_pos]).trans
          ((by rw [le_div_iff₀ (by positivity)]
               nlinarith only [show (1 - q) / 2 ≤ u - q by linarith only [h1u_lt], h1q_pos] :
               (1 - q) / 8 ≤ (u - q) ^ 2 / (2 * (1 - q))).trans (hkl.2.2 (by linarith)))
    have hskl : (s : ℝ) * p * (1 - p) / 8 ≤ (s : ℝ) * kl := by
      have hspq : p * (1 - p) = q * (1 - q) := by dsimp [q]; ring
      nlinarith only [hspq, mul_le_mul_of_nonneg_left hkl_lb hs_pos.le]
    have hexp : Real.exp (-((s : ℝ) * kl)) ≤ Real.sqrt 8 / Real.sqrt ((s : ℝ) * p * (1 - p)) := by
      have hinv := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        ((sqrt_le_exp_of_nonneg (by positivity)).trans (Real.exp_le_exp.mpr hskl))
      rw [one_div, ← Real.exp_neg] at hinv
      exact hinv.trans_eq (by rw [Real.sqrt_div (by positivity), one_div_div])
    have h8 : Real.sqrt 8 ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact hpmf.trans <| (mul_le_mul hpre1 hexp (Real.exp_pos _).le (by norm_num)).trans
      (by rw [one_mul]; gcongr)

/-- **Binomial Shannon entropy lower bound**: for all $1 \le s$ and $q \in (0, 1)$,
$H(\mathrm{Bin}(s, q)) \ge \max\{0, \frac{1}{2}\log(s q (1 - q)) - \log 5\}$. -/
theorem toReal_shannonEntropy_binomial_ge {s : ℕ} (hs : 1 ≤ s) {q : unitInterval}
    (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    max 0 ((1 / 2 : ℝ) * Real.log ((s : ℝ) * (q : ℝ) * (1 - (q : ℝ))) - Real.log 5) ≤
      (shannonEntropy Bin(s, q)).toReal := by
  have hp_mem : 1 - (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩
  have hsupp : ∀ r ∉ Finset.Iic s, ENNReal.ofReal (Real.negMulLog ((Bin(s, q)).real {r})) = 0 :=
    fun r hr ↦ by simp [binomial_real_singleton,
      Nat.choose_eq_zero_of_lt (not_le.mp (Finset.mem_Iic.not.mp hr))]
  have hbin_ent : (shannonEntropy Bin(s, q)).toReal =
      ∑ r ∈ Finset.Iic s, Real.negMulLog ((Bin(s, q)).real {r}) := by
    rw [shannonEntropy_def, tsum_eq_sum hsupp,
      ← ENNReal.ofReal_sum_of_nonneg fun r _ ↦
        Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun r _ ↦
        Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one)]
  refine max_le (hbin_ent ▸ Finset.sum_nonneg fun _ _ ↦
    Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one) ?_
  rw [hbin_ent]
  let c : ℝ := (1 / 2 : ℝ) * Real.log ((s : ℝ) * (q : ℝ) * (1 - (q : ℝ))) - Real.log 5
  have hterm : ∀ r ∈ Finset.Iic s,
      (Bin(s, q)).real {r} * c ≤ Real.negMulLog ((Bin(s, q)).real {r}) := fun r hr ↦ by
    let pr : ℝ := (Bin(s, q)).real {r}
    rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ (Bin(s, q)).real {r}) with h0 | hpos
    · rw [← h0]; simp
    · have hpmf : pr ≤ 5 / Real.sqrt ((s : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
        have hb := binomial_pmf_le_div_sqrt hs hp_mem (Finset.mem_Iic.mp hr)
        rw [sub_sub_cancel, mul_right_comm (s : ℝ) (1 - (q : ℝ)) (q : ℝ)] at hb
        simpa [pr, binomial_real_singleton, mul_assoc, mul_comm ((q : ℝ) ^ r)] using hb
      have hvp : 0 < (s : ℝ) * (q : ℝ) * (1 - (q : ℝ)) := by
        have h1 := hq.1; have h2 : 0 < 1 - (q : ℝ) := sub_pos.mpr hq.2; positivity
      have hlog : Real.log pr ≤ -c := le_trans (Real.log_le_log hpos hpmf) <| le_of_eq <| by
        rw [Real.log_div (by norm_num) (Real.sqrt_pos.mpr hvp).ne',
          Real.sqrt_eq_rpow, Real.log_rpow hvp]; dsimp [c]; ring
      rw [Real.negMulLog]; nlinarith
  have hsum1 : ∑ r ∈ Finset.Iic s, (Bin(s, q)).real {r} = 1 := by
    have hint := integral_binomial (n := s) (p := q) (fun _ : ℕ ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at hint
    rw [hint]; exact Finset.sum_congr rfl fun r _ ↦ by rw [binomial_real_singleton]
  calc c = (∑ r ∈ Finset.Iic s, (Bin(s, q)).real {r}) * c := by rw [hsum1, one_mul]
    _ = ∑ r ∈ Finset.Iic s, (Bin(s, q)).real {r} * c := Finset.sum_mul _ _ _
    _ ≤ ∑ r ∈ Finset.Iic s, Real.negMulLog ((Bin(s, q)).real {r}) := Finset.sum_le_sum hterm

end BinomialEntropyLowerBound

section ZChannelConverse

private abbrev BoolMat (m n : ℕ) := Fin m → Fin n → Bool
private abbrev ZOmega (m n k : ℕ) :=
  SparseSub n k × (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ)

private noncomputable def toBoolMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : BoolMat m n :=
  fun i j ↦ decide (M i j = 1)
private noncomputable def ofBoolMat {m n : ℕ} (B : BoolMat m n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if B i j then 1 else 0

private lemma measurable_decide_eq1 {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x ↦ decide (f x = 1)) := by
  rw [show (fun x ↦ decide (f x = 1)) = fun x ↦ if f x = 1 then true else false by funext x; simp]
  exact Measurable.ite ((measurableSet_singleton (1 : ℝ)).preimage hf)
    measurable_const measurable_const

private lemma measurable_toBoolMat {m n : ℕ} : Measurable (toBoolMat (m := m) (n := n)) :=
  Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦
    measurable_decide_eq1 Matrix.measurable_apply

private def rowSuppB {m n : ℕ} (B : BoolMat m n) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ B i j = true
private def yBoolRow {m n k : ℕ} (B Z : BoolMat m n) (D : SparseSub n k) (i : Fin m) :
    Fin (k + 1) :=
  ⟨(D.1.filter fun j ↦ B i j = true ∧ Z i j = true).card,
    Nat.lt_succ_of_le <| (Finset.card_filter_le _ _).trans_eq (mem_sparseSubsets_iff.mp D.2)⟩
private def yBool {m n k : ℕ} (B Z : BoolMat m n) (D : SparseSub n k) : Fin m → Fin (k + 1) :=
  fun i ↦ yBoolRow B Z D i
private noncomputable def rowY {m n k : ℕ} (B : BoolMat m n) (D : SparseSub n k) (i : Fin m)
    (r : Fin n → ℝ) : Fin (k + 1) := yBoolRow B (fun _ j ↦ decide (r j = 1)) D i
private lemma measurable_rowY {m n k : ℕ} (B : BoolMat m n) (D : SparseSub n k) (i : Fin m) :
    Measurable (rowY B D i) :=
  (measurable_of_finite fun b : Fin n → Bool ↦ yBoolRow B (fun _ ↦ b) D i).comp
    (Measurable.of_eval fun j ↦ measurable_decide_eq1 (measurable_pi_apply j))
private noncomputable def ofFinObs {m k : ℕ} (y : Fin m → Fin (k + 1)) : Fin m → ℝ :=
  fun i ↦ ((y i : ℕ) : ℝ)

private lemma ofBoolMat_toBoolMat {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsBinaryMatrix A) : ofBoolMat (toBoolMat A) = A := by
  ext i j; simp only [ofBoolMat, Matrix.of_apply, toBoolMat, decide_eq_true_eq]
  rcases (isBinaryMatrix_iff A).mp hA i j with h | h <;> simp [h]

private lemma ofFinObs_yBool_eq {m n k : ℕ} {A Z : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsBinaryMatrix A) (hZ : IsBinaryMatrix Z) (D : SparseSub n k) :
    ofFinObs (yBool (toBoolMat A) (toBoolMat Z) D) = zChannelObs A Z D.1 := by
  funext i; simp only [ofFinObs, yBool, yBoolRow, zChannelObs_apply, Finset.card_filter,
    Nat.cast_sum, toBoolMat, decide_eq_true_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rcases (isBinaryMatrix_iff A).mp hA i j with ha | ha <;>
      rcases (isBinaryMatrix_iff Z).mp hZ i j with hz | hz <;> simp [ha, hz]

private noncomputable def zA {m n k : ℕ} (ω : ZOmega m n k) : BoolMat m n := toBoolMat ω.2.1
private noncomputable def zY {m n k : ℕ} (ω : ZOmega m n k) : Fin m → Fin (k + 1) :=
  yBool (toBoolMat ω.2.1) (toBoolMat ω.2.2) ω.1
private lemma measurable_zA {m n k : ℕ} : Measurable (zA (m := m) (n := n) (k := k)) :=
  measurable_toBoolMat.comp (measurable_fst.comp measurable_snd)
private lemma measurable_zY {m n k : ℕ} : Measurable (zY (m := m) (n := n) (k := k)) :=
  (measurable_of_finite fun q : (BoolMat m n × BoolMat m n) × SparseSub n k ↦
    yBool q.1.1 q.1.2 q.2).comp ((measurable_zA.prodMk
      (measurable_toBoolMat.comp (measurable_snd.comp measurable_snd))).prodMk measurable_fst)

private lemma sum_measureReal_singleton_univ {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] :
    ∑ x : X, μ.real {x} = 1 := by
  have h := integral_fintype (μ := μ) (f := fun _ : X ↦ (1 : ℝ)) Integrable.of_finite
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h; exact h.symm

private lemma condEntropyRVReal_eq_sum_cond {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y] {U : Ω → X} {V : Ω → Y}
    {P : Measure Ω} (hU : AEMeasurable U P) (hV : AEMeasurable V P) (ν : Y → Measure X)
    (hfac : ∀ x y, (P.map fun ω ↦ (U ω, V ω)).real {(x, y)} =
      (P.map V).real {y} * (ν y).real {x}) :
    condEntropyRVReal U V P = ∑ y : Y, (P.map V).real {y} * shannonEntropyReal (ν y) := by
  rw [condEntropyRVReal_def, condEntropyReal_def, Measure.snd_map_prodMk₀ hU hV]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : (P.map V).real {y} = 0
  · simp [hy, hfac]
  · simp_rw [hfac, shannonEntropyReal_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : (ν y).real {x} = 0
    · simp [hx]
    · rw [div_mul_eq_div_div, div_self hy, one_div, Real.log_inv, Real.negMulLog]; ring

private lemma condEntropyRVReal_pi_le_sum {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (U : Fin m → Ω → α) (V : Ω → β)
    (hU : ∀ i, Measurable (U i)) (hV : Measurable V) :
    condEntropyRVReal (fun ω i ↦ U i ω) V P ≤ ∑ i : Fin m, condEntropyRVReal (U i) V P := by
  induction m with
  | zero =>
    have h0 : shannonEntropyRVReal (fun ω (i : Fin 0) ↦ U i ω) P = 0 := by
      rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Finset.univ_unique,
        Finset.sum_singleton, show ({default} : Set (Fin 0 → α)) = Set.univ by
          ext x; simp [Unique.eq_default x], probReal_univ, Real.negMulLog_one]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    linarith [condEntropyRVReal_nonneg (fun ω (i : Fin 0) ↦ U i ω) V P,
      condEntropyRVReal_le_shannonEntropyRVReal (P := P)
        (AEMeasurable.of_eval (μ := P) fun i ↦ (hU i).aemeasurable) hV.aemeasurable]
  | succ m ih =>
    let e : (Fin (m + 1) → α) ≃ᵐ α × (Fin m → α) :=
      ⟨(Fin.snocEquiv fun _ ↦ α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have heq : (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) =
        e ∘ fun ω i ↦ U i ω := by funext ω; ext1 <;> [rfl; (funext j; rfl)]
    have hlast := (hU (Fin.last m)).aemeasurable (μ := P)
    have hpre := AEMeasurable.of_eval (μ := P) fun j : Fin m ↦ (hU j.castSucc).aemeasurable
    rw [← condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval fun i ↦ (hU i).aemeasurable)
        hV.aemeasurable, ← heq, condEntropyRVReal_prod_left hlast hpre hV.aemeasurable,
      Fin.sum_univ_castSucc]
    linarith [condEntropyRVReal_prod_right_le hlast hpre hV.aemeasurable,
      ih (fun j ↦ U j.castSucc) (fun j ↦ hU j.castSucc)]

private lemma shannonEntropyRVReal_pi_of_iIndepFun {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {m : ℕ}
    (U : Fin m → Ω → α) (hU : ∀ i, Measurable (U i)) (hindep : iIndepFun U P) :
    shannonEntropyRVReal (fun ω i ↦ U i ω) P = ∑ i : Fin m, shannonEntropyRVReal (U i) P := by
  have _ := hindep.isProbabilityMeasure
  rw [shannonEntropyRVReal_pi_fin fun i ↦ (hU i).aemeasurable]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [condEntropyRVReal_eq_shannonEntropyRVReal_iff (hU k).aemeasurable
    (AEMeasurable.of_eval fun j : Fin k.val ↦ (hU _).aemeasurable)]
  let T : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.val < k.val
  exact (hindep.indepFun_finset {k} T (Finset.disjoint_singleton_left.mpr (by simp [T])) hU).comp
    (φ := fun g : ({k} : Finset (Fin m)) → α ↦ g ⟨k, Finset.mem_singleton_self k⟩)
    (ψ := fun g : T → α ↦ fun j : Fin k.val ↦
      g ⟨⟨j.val, j.isLt.trans k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩)
    (measurable_pi_apply _) (Measurable.of_eval fun _ ↦ measurable_pi_apply _)

private lemma condEntropyRVReal_chain_rule_eq {Ω X A Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {V : Ω → A} {W : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) (hUV : U ⟂ᵢ[P] V) :
    condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P = shannonEntropyRVReal U P -
      (condEntropyRVReal W V P - condEntropyRVReal W (fun ω ↦ (V ω, U ω)) P) := by
  have hs1 := condEntropyRVReal_comp_equiv_left (P := P) (U := fun ω ↦ (U ω, W ω))
    MeasurableEquiv.prodComm (hU.prodMk hW) hV
  have hs2 := condEntropyRVReal_comp_equiv_right (P := P) (V := fun ω ↦ (V ω, W ω))
    MeasurableEquiv.prodComm hU (hV.prodMk hW)
  have hs3 := condEntropyRVReal_comp_equiv_right (P := P) (V := fun ω ↦ (V ω, U ω))
    MeasurableEquiv.prodComm hW (hV.prodMk hU)
  change condEntropyRVReal (fun ω ↦ (W ω, U ω)) V P =
    condEntropyRVReal (fun ω ↦ (U ω, W ω)) V P at hs1
  change condEntropyRVReal U (fun ω ↦ (W ω, V ω)) P =
    condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P at hs2
  change condEntropyRVReal W (fun ω ↦ (U ω, V ω)) P =
    condEntropyRVReal W (fun ω ↦ (V ω, U ω)) P at hs3
  linarith [condEntropyRVReal_prod_left hU hW hV, condEntropyRVReal_prod_left hW hU hV,
    hs1, hs2, hs3, (condEntropyRVReal_eq_shannonEntropyRVReal_iff hU hV).mpr hUV]

private lemma zChanRowCard_hasLaw_binomial {m n : ℕ} (p : unitInterval) (B : BoolMat m n)
    (D : Finset (Fin n)) (i : Fin m) :
    HasLaw (fun Z : Matrix (Fin m) (Fin n) ℝ ↦
        (D.filter fun j ↦ B i j = true ∧ toBoolMat Z i j = true).card)
      Bin((D.filter fun j ↦ B i j = true).card, unitInterval.symm p)
      (zChannelNoiseMeasure m n p) := by
  rw [zChannelNoiseMeasure_def]
  let S := D.filter fun j ↦ B i j = true
  let f : ℝ → ℕ := fun x ↦ if x = 1 then 1 else 0
  have hf : Measurable f :=
    Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_const
  have hindep := ((iIndepFun_row_entries_matrixBernoulliMeasure (m := m) (n := n)
    (unitInterval.symm p) i).comp (fun _ ↦ f) (fun _ ↦ hf)).precomp
      (Subtype.val_injective : Function.Injective (Subtype.val : S → Fin n))
  have hX : ∀ j : S, HasLaw (fun Z ↦ f (Z i j.1)) Ber((1 : ℕ), 0, unitInterval.symm p)
      (matrixBernoulliMeasure m n (unitInterval.symm p)) := fun j ↦
    (hasLaw_nat_bernoulli_of_real (unitInterval.symm p)).comp
      (hasLaw_entry_matrixBernoulliMeasure (unitInterval.symm p) i j.1)
  have hlaw := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hX
  dsimp only [Function.comp_apply] at hlaw; rw [Fintype.card_coe] at hlaw
  rwa [show (fun Z : Matrix (Fin m) (Fin n) ℝ ↦ ∑ j : S, f (Z i j.1)) = fun Z ↦
      (D.filter fun j ↦ B i j = true ∧ toBoolMat Z i j = true).card by
    funext Z; rw [Finset.sum_coe_sort S (fun j ↦ f (Z i j)), Finset.card_filter,
      Finset.sum_filter (s := D) (p := fun j ↦ B i j = true)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hB : B i j = true <;> by_cases hZ : Z i j = 1 <;> simp [f, toBoolMat, hB, hZ]]
    at hlaw

private lemma rowY_iIndepFun {m n k : ℕ} (p : unitInterval) (a : BoolMat m n)
    (D : SparseSub n k) :
    iIndepFun (fun i (Z : Matrix (Fin m) (Fin n) ℝ) ↦ rowY a D i (Z i))
      (zChannelNoiseMeasure m n p) :=
  (zChannelNoiseMeasure_def m n p).symm ▸ (iIndepFun_rows_matrixBernoulliMeasure (m := m) (n := n)
    (unitInterval.symm p)).comp (rowY a D) (measurable_rowY a D)

private lemma zChan_row_entropy_upper {m n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {p : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (B : BoolMat m n) (i : Fin m) :
    let ν_DZ := (unifSparseSub n k).prod (zChannelNoiseMeasure m n p)
    shannonEntropyReal (ν_DZ.map fun q ↦ yBoolRow B (toBoolMat q.2) q.1 i) ≤
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 *
        ((1 - (p : ℝ)) * k * (1 - (1 - (p : ℝ)) * k / n) + 1 / 12)) := by
  intro ν_DZ; have _ := isProb_unifSparseSub hkn.le
  let Yf : SparseSub n k × Matrix (Fin m) (Fin n) ℝ → Fin (k + 1) :=
    fun q ↦ yBoolRow B (toBoolMat q.2) q.1 i
  let Yr : SparseSub n k × Matrix (Fin m) (Fin n) ℝ → ℝ := fun q ↦ ((Yf q : ℕ) : ℝ)
  have hYf : Measurable Yf :=
    (measurable_of_finite fun p : SparseSub n k × BoolMat m n ↦ yBoolRow B p.2 p.1 i).comp
      (measurable_fst.prodMk (measurable_toBoolMat.comp measurable_snd))
  have hYr : Measurable Yr := (measurable_of_finite fun y : Fin (k + 1) ↦ ((y : ℕ) : ℝ)).comp hYf
  have _ := isProb_map (μ := ν_DZ) hYf.aemeasurable
  have _ := isProb_map (μ := ν_DZ) hYr.aemeasurable
  have hYm2 : MemLp Yr 2 ν_DZ :=
    MemLp.of_bound hYr.aestronglyMeasurable k <| ae_of_all _ fun q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      dsimp only [Yr]; exact_mod_cast Nat.lt_succ_iff.mp (Yf q).isLt
  let Sr : SparseSub n k → ℝ := fun D ↦ ((D.1 ∩ rowSuppB B i).card : ℝ)
  have hSl := card_inter_unifSparseSub_hasLaw (k := k) (rowSuppB B i)
  have hBl : ∀ D : SparseSub n k,
      HasLaw (fun Z ↦ Yr (D, Z)) Bin(ℝ, (D.1 ∩ rowSuppB B i).card, unitInterval.symm p)
        (zChannelNoiseMeasure m n p) := fun D ↦ by
    rw [show (D.1 ∩ rowSuppB B i).card = (D.1.filter fun j ↦ B i j = true).card by
      simp [rowSuppB, ← Finset.filter_mem_eq_inter]]
    exact (⟨(Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, _, unitInterval.symm p) Bin(_, unitInterval.symm p)).comp
      (zChanRowCard_hasLaw_binomial p B D.1 i)
  have hmean : ∫ q, Yr q ∂ν_DZ = (1 - (p : ℝ)) * ∫ D, Sr D ∂unifSparseSub n k := by
    rw [integral_prod Yr (hYm2.integrable one_le_two), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun D ↦ by
      simpa [Sr, unitInterval.coe_symm_eq] using integral_of_hasLaw_binomial (hBl D))
  have hm2 : ∫ q, (Yr q) ^ 2 ∂ν_DZ = (1 - (p : ℝ)) * (p : ℝ) * ∫ D, Sr D ∂unifSparseSub n k +
      (1 - (p : ℝ)) ^ 2 * ∫ D, (Sr D) ^ 2 ∂unifSparseSub n k := by
    rw [integral_prod _ ((memLp_two_iff_integrable_sq hYr.aestronglyMeasurable).mp hYm2)]
    simp_rw [show ∀ D : SparseSub n k, ∫ Z, (Yr (D, Z)) ^ 2 ∂zChannelNoiseMeasure m n p =
        (1 - (p : ℝ)) * (p : ℝ) * Sr D + (1 - (p : ℝ)) ^ 2 * (Sr D) ^ 2 from fun D ↦ by
      have him := integral_map (hBl D).aemeasurable
        (by fun_prop : Continuous (fun x : ℝ ↦ x ^ 2)).aestronglyMeasurable
      rw [← him, (hBl D).map_eq, TauCeti.Probability.integral_sq_id_map_cast_binomial,
        unitInterval.coe_symm_eq, sub_sub_cancel]; dsimp [Sr]; ring]
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const_mul]
  have hSm2 : MemLp Sr 2 (unifSparseSub n k) :=
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable k <| ae_of_all _ fun D ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; dsimp only [Sr]
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans_eq
        (mem_sparseSubsets_iff.mp D.2)
  have hw : (rowSuppB B i).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (rowSuppB B i)
  have hvar_eq : Var[Yr; ν_DZ] =
      (1 - (p : ℝ)) * (p : ℝ) * ((k : ℝ) * ((rowSuppB B i).card / (n : ℝ))) +
        (1 - (p : ℝ)) ^ 2 * ((k : ℝ) * ((rowSuppB B i).card / (n : ℝ)) *
          (1 - (rowSuppB B i).card / (n : ℝ)) * (((n : ℝ) - k) / ((n : ℝ) - 1))) := by
    have hv := variance_eq_sub hSm2; simp only [Pi.pow_apply] at hv
    have hSr2 : ∫ D, (Sr D) ^ 2 ∂unifSparseSub n k =
        Var[Sr; unifSparseSub n k] + (∫ D, Sr D ∂unifSparseSub n k) ^ 2 := by linarith
    rw [variance_eq_sub hYm2]; simp only [Pi.pow_apply, hmean, hm2, hSr2]; dsimp only [Sr]
    rw [hSl.integral_eq, hSl.variance_eq,
      TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure hw hkn.le,
      TauCeti.Probability.variance_id_map_cast_hypergeometricMeasure hw hkn.le]; ring
  have hvar_le : Var[Yr; ν_DZ] ≤ (1 - (p : ℝ)) * k * (1 - (1 - (p : ℝ)) * k / n) := by
    rw [hvar_eq]; have hp0 := hp.1; have h1p0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp.2
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hfac_nn : 0 ≤ 1 - (1 - (p : ℝ)) * k / n := by
      have : (k : ℝ) / n ≤ 1 := (div_le_one hn0).mpr (by exact_mod_cast hkn.le)
      rw [show (1 - (p : ℝ)) * k / n = (1 - (p : ℝ)) * ((k : ℝ) / n) by ring]; nlinarith
    rcases Nat.eq_zero_or_pos (rowSuppB B i).card with hw0 | hw1
    · simp only [hw0, Nat.cast_zero, zero_div, mul_zero, zero_mul, sub_zero, mul_one, add_zero]
      exact mul_nonneg (mul_nonneg h1p0.le hk0.le) hfac_nn
    · have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
      let q : ℝ := ((rowSuppB B i).card : ℝ) / n
      have hq1 : q ≤ 1 := (div_le_one hn0).mpr (by exact_mod_cast hw)
      have h1w : (1 - q) * (((n : ℝ) - k) / ((n : ℝ) - 1)) ≤ 1 - (k : ℝ) / n := by
        rw [show 1 - q = ((n : ℝ) - (rowSuppB B i).card) / n by
            dsimp [q]; rw [one_sub_div hn0.ne'],
          show 1 - (k : ℝ) / n = ((n : ℝ) - k) / n by rw [one_sub_div hn0.ne'],
          div_mul_div_comm, mul_comm ((n : ℝ) - _), ← div_mul_div_comm]
        refine mul_le_of_le_one_right (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hkn.le))
          hn0.le) ((div_le_one hn1).mpr ?_)
        have : (1 : ℝ) ≤ (rowSuppB B i).card := Nat.one_le_cast.mpr hw1; linarith
      have h1 : (1 - (p : ℝ)) ^ 2 * ((k : ℝ) * q * (1 - q) * (((n : ℝ) - k) / ((n : ℝ) - 1))) ≤
          (1 - (p : ℝ)) ^ 2 * ((k : ℝ) * q * (1 - (k : ℝ) / n)) := by
        rw [mul_assoc ((k : ℝ) * q)]; gcongr
      have h2 : (1 - (p : ℝ)) * (p : ℝ) * ((k : ℝ) * q) +
          (1 - (p : ℝ)) ^ 2 * ((k : ℝ) * q * (1 - (k : ℝ) / n)) ≤
          (1 - (p : ℝ)) * k * 1 * (1 - (1 - (p : ℝ)) * k / n) := by
        rw [show (1 - (p : ℝ)) * (p : ℝ) * ((k : ℝ) * q) +
            (1 - (p : ℝ)) ^ 2 * ((k : ℝ) * q * (1 - (k : ℝ) / n)) =
            (1 - (p : ℝ)) * k * q * (1 - (1 - (p : ℝ)) * k / n) by ring]; gcongr
      dsimp only [q] at h1 h2; linarith [h1, h2]
  let μ_Y := ν_DZ.map Yr
  have hlat : HasLatticeSpan μ_Y 1 := ⟨zero_lt_one, 0,
    (ae_map_iff hYr.aemeasurable (Set.countable_range _).measurableSet).mpr
      (ae_of_all _ fun q ↦ ⟨(Yf q : ℤ), by simp [Yr]⟩)⟩
  have hmassey := toReal_shannonEntropy_add_log_le hlat
    ((memLp_map_measure_iff aestronglyMeasurable_id hYr.aemeasurable).mpr hYm2)
  simp only [Real.log_one, add_zero, one_pow, one_div] at hmassey
  rw [← (⟨hYr.aemeasurable, rfl⟩ : HasLaw Yr μ_Y ν_DZ).variance_eq] at hmassey
  rw [show shannonEntropyReal (ν_DZ.map Yf) = (shannonEntropy μ_Y).toReal by
    rw [show μ_Y = (ν_DZ.map Yf).map (fun y : Fin (k + 1) ↦ ((y : ℕ) : ℝ)) from
        (Measure.map_map (measurable_of_finite fun y : Fin (k + 1) ↦ ((y : ℕ) : ℝ)) hYf).symm,
      shannonEntropy_map_of_injective _ (measurable_of_finite _)
        (fun _ _ h ↦ Fin.ext (Nat.cast_injective h)),
      shannonEntropy_eq_ofReal_shannonEntropyReal,
      ENNReal.toReal_ofReal (shannonEntropyReal_nonneg _)]]
  have hvar_nn : 0 ≤ Var[Yr; ν_DZ] := variance_nonneg _ _
  refine hmassey.trans ?_; simp only [one_div]; gcongr

private lemma toReal_shannonEntropy_binomial_uncond (s : ℕ) {p : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (1 / 2 : ℝ) * Real.log ((p : ℝ) * (1 - (p : ℝ)) / 25) -
      (1 / 2 : ℝ) * Real.log ((max (s : ℝ) 1)⁻¹) ≤
      (shannonEntropy Bin(s, unitInterval.symm p)).toReal := by
  have hp0 := hp.1; have h1p0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp.2
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hlt : (p : ℝ) * (1 - (p : ℝ)) / 25 < 1 := by nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
    have hlog := Real.log_neg (by positivity : 0 < (p : ℝ) * (1 - (p : ℝ)) / 25) hlt
    have hnn : 0 ≤ (shannonEntropy Bin(0, unitInterval.symm p)).toReal := ENNReal.toReal_nonneg
    simp only [Nat.cast_zero, max_eq_right zero_le_one, inv_one, Real.log_one, mul_zero, sub_zero]
    linarith
  · have hge := (le_max_right _ _).trans (toReal_shannonEntropy_binomial_ge hs
      ⟨unitInterval.coe_symm_eq p ▸ h1p0, unitInterval.coe_symm_eq p ▸ sub_lt_self 1 hp0⟩)
    rw [unitInterval.coe_symm_eq, sub_sub_cancel] at hge
    rw [max_eq_left (Nat.one_le_cast.mpr hs), Real.log_inv]
    have hs0 : (0 : ℝ) < s := by positivity
    rw [show (s : ℝ) * (1 - (p : ℝ)) * (p : ℝ) = (s : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) by ring,
      Real.log_mul hs0.ne' (mul_pos hp0 h1p0).ne', show Real.log 5 = (1 / 2 : ℝ) * Real.log 25 by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; ring] at hge
    rw [Real.log_div (mul_pos hp0 h1p0).ne' (by norm_num)] at *; linarith

private lemma zChan_condEntropy_HYA_le {m n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {p : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {μ_A : Measure (Matrix (Fin m) (Fin n) ℝ)} [IsProbabilityMeasure μ_A] :
    let P : Measure (ZOmega m n k) :=
      (unifSparseSub n k).prod (μ_A.prod (zChannelNoiseMeasure m n p))
    condEntropyRVReal zY zA P ≤
      (m : ℝ) * ((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 *
        ((1 - (p : ℝ)) * k * (1 - (1 - (p : ℝ)) * k / n) + 1 / 12))) := by
  intro P; have _ := isProb_unifSparseSub hkn.le
  have hYi : ∀ i : Fin m, Measurable (fun ω : ZOmega m n k ↦ zY ω i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_zY
  have hrow : ∀ i : Fin m, condEntropyRVReal (fun ω ↦ zY ω i) zA P ≤
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 *
        ((1 - (p : ℝ)) * k * (1 - (1 - (p : ℝ)) * k / n) + 1 / 12)) := fun i ↦ by
    let ν_DZ := (unifSparseSub n k).prod (zChannelNoiseMeasure m n p)
    have hm_row : ∀ a : BoolMat m n, Measurable (fun q : SparseSub n k × Matrix (Fin m) (Fin n) ℝ
        ↦ yBoolRow a (toBoolMat q.2) q.1 i) := fun a ↦
      (measurable_of_finite fun p : SparseSub n k × BoolMat m n ↦ yBoolRow a p.2 p.1 i).comp
        (measurable_fst.prodMk (measurable_toBoolMat.comp measurable_snd))
    have hfac : ∀ (y : Fin (k + 1)) (a : BoolMat m n),
        (P.map fun ω ↦ (zY ω i, zA ω)).real {(y, a)} =
          (P.map zA).real {a} * (ν_DZ.map fun q ↦ yBoolRow a (toBoolMat q.2) q.1 i).real {y} := by
      intro y a; simp only [Measure.real, ← ENNReal.toReal_mul]; congr 1
      rw [Measure.map_apply ((hYi i).prodMk measurable_zA) (measurableSet_singleton _),
        Measure.map_apply measurable_zA (measurableSet_singleton _),
        Measure.map_apply (hm_row a) (measurableSet_singleton _),
        show zA ⁻¹' {a} = Set.univ ×ˢ ((toBoolMat ⁻¹' {a}) ×ˢ Set.univ) by ext ω; simp [zA],
        Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one,
        Measure.prod_apply (((hYi i).prodMk measurable_zA) (measurableSet_singleton _)),
        Measure.prod_apply ((hm_row a) (measurableSet_singleton _))]
      have hfib : ∀ D : SparseSub n k, (μ_A.prod (zChannelNoiseMeasure m n p))
          (Prod.mk D ⁻¹' ((fun ω ↦ (zY ω i, zA ω)) ⁻¹' {(y, a)})) =
          μ_A (toBoolMat ⁻¹' {a}) * (zChannelNoiseMeasure m n p)
            (Prod.mk D ⁻¹' ((fun q ↦ yBoolRow a (toBoolMat q.2) q.1 i) ⁻¹' {y})) := fun D ↦ by
        rw [show Prod.mk D ⁻¹' ((fun ω ↦ (zY ω i, zA ω)) ⁻¹' {(y, a)}) = (toBoolMat ⁻¹' {a}) ×ˢ
            (Prod.mk D ⁻¹' ((fun q ↦ yBoolRow a (toBoolMat q.2) q.1 i) ⁻¹' {y})) by
          ext ⟨A, Z⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod, zA,
            zY, yBool]
          exact ⟨fun ⟨hy, ha⟩ ↦ ⟨ha, ha ▸ hy⟩, fun ⟨ha, hy⟩ ↦ ⟨ha ▸ hy, ha⟩⟩, Measure.prod_prod]
      simp_rw [hfib]; exact lintegral_const_mul _ (measurable_of_finite _)
    rw [condEntropyRVReal_eq_sum_cond (hYi i).aemeasurable measurable_zA.aemeasurable _ hfac]
    calc ∑ a : BoolMat m n, (P.map zA).real {a} *
          shannonEntropyReal (ν_DZ.map fun q ↦ yBoolRow a (toBoolMat q.2) q.1 i)
        ≤ ∑ a : BoolMat m n, (P.map zA).real {a} * ((1 / 2 : ℝ) * Real.log (2 * Real.pi *
            Real.exp 1 * ((1 - (p : ℝ)) * k * (1 - (1 - (p : ℝ)) * k / n) + 1 / 12))) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (zChan_row_entropy_upper hk hkn hp a i) measureReal_nonneg
      _ = _ := by rw [← Finset.sum_mul, sum_measureReal_singleton_univ (P.map zA), one_mul]
  exact (condEntropyRVReal_pi_le_sum (fun i ω ↦ zY ω i) zA hYi measurable_zA).trans
    ((Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (by simp))

private lemma zChan_row_split {m n k : ℕ} (p : unitInterval) (a : BoolMat m n)
    (D : SparseSub n k) :
    shannonEntropyReal ((zChannelNoiseMeasure m n p).map fun Z ↦ yBool a (toBoolMat Z) D) =
      ∑ i : Fin m, (shannonEntropy
        Bin((D.1.filter fun j ↦ a i j = true).card, unitInterval.symm p)).toReal := by
  have hm_row : ∀ i : Fin m,
      Measurable (fun Z : Matrix (Fin m) (Fin n) ℝ ↦ rowY a D i (Z i)) :=
    fun i ↦ (measurable_rowY a D i).comp (Measurable.of_eval fun _ ↦ Matrix.measurable_apply)
  have hsp := shannonEntropyRVReal_pi_of_iIndepFun
    (fun i (Z : Matrix (Fin m) (Fin n) ℝ) ↦ rowY a D i (Z i)) hm_row (rowY_iIndepFun p a D)
  rw [shannonEntropyRVReal_def, show (fun Z : Matrix (Fin m) (Fin n) ℝ ↦ fun i : Fin m ↦
      rowY a D i (Z i)) = fun Z ↦ yBool a (toBoolMat Z) D by
    funext Z i; simp [yBool, yBoolRow, rowY, toBoolMat]] at hsp
  rw [hsp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm : Measurable (fun Z : Matrix (Fin m) (Fin n) ℝ ↦ yBoolRow a (toBoolMat Z) D i) :=
    (measurable_of_finite fun Zb ↦ yBoolRow a Zb D i).comp measurable_toBoolMat
  have _ := isProb_map (μ := zChannelNoiseMeasure m n p) hm.aemeasurable
  rw [shannonEntropyRVReal_def, show (fun Z : Matrix (Fin m) (Fin n) ℝ ↦ rowY a D i (Z i)) =
      fun Z ↦ yBoolRow a (toBoolMat Z) D i by funext Z; simp [rowY, yBoolRow, toBoolMat],
    ← ENNReal.toReal_ofReal (shannonEntropyReal_nonneg _),
    ← shannonEntropy_eq_ofReal_shannonEntropyReal,
    ← shannonEntropy_map_of_injective _ (measurable_of_finite Fin.val) Fin.val_injective,
    Measure.map_map (measurable_of_finite Fin.val) hm,
    show (Fin.val ∘ fun Z : Matrix (Fin m) (Fin n) ℝ ↦ yBoolRow a (toBoolMat Z) D i) =
      fun Z ↦ (D.1.filter fun j ↦ a i j = true ∧ toBoolMat Z i j = true).card from rfl,
    (zChanRowCard_hasLaw_binomial p a D.1 i).map_eq]

private lemma zChan_condEntropy_HYAX_eq {m n k : ℕ} (hkn : k ≤ n) (p : unitInterval)
    {μ_A : Measure (Matrix (Fin m) (Fin n) ℝ)} [IsProbabilityMeasure μ_A] :
    let P : Measure (ZOmega m n k) :=
      (unifSparseSub n k).prod (μ_A.prod (zChannelNoiseMeasure m n p))
    condEntropyRVReal zY (fun ω ↦ (zA ω, ω.1)) P =
      ∑ i : Fin m, ∑ p_ad : BoolMat m n × SparseSub n k,
        ((μ_A.map toBoolMat).real {p_ad.1} * (unifSparseSub n k).real {p_ad.2}) *
          (shannonEntropy Bin((p_ad.2.1.filter fun j ↦ p_ad.1 i j = true).card,
            unitInterval.symm p)).toReal := by
  intro P; have _ := isProb_unifSparseSub hkn
  have _ := isProb_map (μ := μ_A) measurable_toBoolMat.aemeasurable
  have hAX : ∀ q : BoolMat m n × SparseSub n k, (P.map fun ω ↦ (zA ω, ω.1)).real {q} =
      (μ_A.map toBoolMat).real {q.1} * (unifSparseSub n k).real {q.2} := by
    rintro ⟨a, D⟩; simp only [Measure.real, ← ENNReal.toReal_mul]; congr 1
    rw [Measure.map_apply (measurable_zA.prodMk measurable_fst) (measurableSet_singleton _),
      Measure.map_apply measurable_toBoolMat (measurableSet_singleton _),
      show (fun ω : ZOmega m n k ↦ (zA ω, ω.1)) ⁻¹' {(a, D)} =
        {D} ×ˢ ((toBoolMat ⁻¹' {a}) ×ˢ Set.univ) by ext ω; simp [zA, and_comm],
      Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, mul_comm]
  have hfac : ∀ (y : Fin m → Fin (k + 1)) (q : BoolMat m n × SparseSub n k),
      (P.map fun ω ↦ (zY ω, (zA ω, ω.1))).real {(y, q)} =
        (P.map fun ω ↦ (zA ω, ω.1)).real {q} *
          ((zChannelNoiseMeasure m n p).map fun Z ↦ yBool q.1 (toBoolMat Z) q.2).real {y} := by
    rintro y ⟨a, D⟩; dsimp only
    have hm3 : Measurable (fun Z : Matrix (Fin m) (Fin n) ℝ ↦ yBool a (toBoolMat Z) D) :=
      (measurable_of_finite fun Zb ↦ yBool a Zb D).comp measurable_toBoolMat
    have hset : (fun ω : ZOmega m n k ↦ (zY ω, (zA ω, ω.1))) ⁻¹' {(y, (a, D))} =
        {D} ×ˢ ((toBoolMat ⁻¹' {a}) ×ˢ ((fun Z ↦ yBool a (toBoolMat Z) D) ⁻¹' {y})) := by
      ext ⟨D', A', Z'⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
        Set.mem_prod]; refine ⟨fun ⟨hy, ha, hD⟩ ↦ ⟨hD, ha, ?_⟩, fun ⟨hD, ha, hy⟩ ↦ ⟨?_, ha, hD⟩⟩
      · dsimp [zY, zA] at hy ha hD ⊢; rw [← ha, ← hD]; exact hy
      · dsimp [zY, zA] at hy ha hD ⊢; rw [ha, hD]; exact hy
    simp only [Measure.real, ← ENNReal.toReal_mul]; congr 1
    rw [Measure.map_apply (measurable_zY.prodMk (measurable_zA.prodMk measurable_fst))
        (measurableSet_singleton _),
      Measure.map_apply (measurable_zA.prodMk measurable_fst) (measurableSet_singleton _),
      Measure.map_apply hm3 (measurableSet_singleton _), hset,
      show (fun ω : ZOmega m n k ↦ (zA ω, ω.1)) ⁻¹' {(a, D)} =
        {D} ×ˢ ((toBoolMat ⁻¹' {a}) ×ˢ Set.univ) by ext ω; simp [zA, and_comm],
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, mul_one, mul_assoc]
  rw [condEntropyRVReal_eq_sum_cond measurable_zY.aemeasurable
    (measurable_zA.prodMk measurable_fst).aemeasurable _ hfac]
  simp_rw [zChan_row_split p _ _, hAX, Finset.mul_sum]; exact Finset.sum_comm

private lemma zChan_condEntropy_HYAX_lb {m n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {p : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {c : ℝ} (hc : 0 < c)
    {μ_A : Measure (Matrix (Fin m) (Fin n) ℝ)} [IsProbabilityMeasure μ_A]
    (hA : ∀ᵐ A ∂μ_A, IsBinaryMatrix A)
    (hinv : ∀ i : Fin m,
      ∫ A : Matrix (Fin m) (Fin n) ℝ,
        ∫ D : Finset (Fin n), (max ((A *ᵥ supportVec D) i) 1)⁻¹
          ∂(uniformOn (sparseSubsets n k : Set (Finset (Fin n)))) ∂μ_A ≤ c / (k : ℝ)) :
    (m : ℝ) * ((1 / 2 : ℝ) * Real.log ((k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) / (25 * c))) ≤
      ∑ i : Fin m, ∑ p_ad : BoolMat m n × SparseSub n k,
        ((μ_A.map toBoolMat).real {p_ad.1} * (unifSparseSub n k).real {p_ad.2}) *
          (shannonEntropy Bin((p_ad.2.1.filter fun j ↦ p_ad.1 i j = true).card,
            unitInterval.symm p)).toReal := by
  have _ := isProb_unifSparseSub hkn
  have _ := isProb_map (μ := μ_A) measurable_toBoolMat.aemeasurable
  let μ_Ab := μ_A.map toBoolMat
  have hp0 := hp.1; have h1p0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp.2
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hrow : ∀ i : Fin m,
      (1 / 2 : ℝ) * Real.log ((k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) / (25 * c)) ≤
        ∑ p_ad : BoolMat m n × SparseSub n k,
          (μ_Ab.real {p_ad.1} * (unifSparseSub n k).real {p_ad.2}) *
            (shannonEntropy Bin((p_ad.2.1.filter fun j ↦ p_ad.1 i j = true).card,
              unitInterval.symm p)).toReal := fun i ↦ by
    have hinner : ∀ᵐ A ∂μ_A, ∫ D : Finset (Fin n), (max ((A *ᵥ supportVec D) i) 1)⁻¹
          ∂(uniformOn (sparseSubsets n k : Set (Finset (Fin n)))) =
        ∑ D : SparseSub n k, (unifSparseSub n k).real {D} *
          (max ((D.1.filter fun j ↦ toBoolMat A i j = true).card : ℝ) 1)⁻¹ := by
      filter_upwards [hA] with A hAb; rw [integral_unifSparseSub hkn]
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      congr 3; rw [mulVec_supportVec_apply, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rcases (isBinaryMatrix_iff A).mp hAb i j with h | h <;> simp [toBoolMat, h]
    have hinv_s := hinv i
    rw [integral_congr_ae hinner, ← integral_map measurable_toBoolMat.aemeasurable
      (Measurable.of_discrete.aestronglyMeasurable (f := fun a : BoolMat m n ↦
        ∑ D : SparseSub n k, (unifSparseSub n k).real {D} *
          (max ((D.1.filter fun j ↦ a i j = true).card : ℝ) 1)⁻¹)),
      integral_fintype Integrable.of_finite] at hinv_s
    simp only [smul_eq_mul, Finset.mul_sum] at hinv_s
    let w : BoolMat m n × SparseSub n k → ℝ := fun q ↦
      μ_Ab.real {q.1} * (unifSparseSub n k).real {q.2}
    let v : BoolMat m n × SparseSub n k → ℝ := fun q ↦
      (max ((q.2.1.filter fun j ↦ q.1 i j = true).card : ℝ) 1)⁻¹
    have hinv_sum : ∑ q : BoolMat m n × SparseSub n k, w q * v q ≤ c / (k : ℝ) := by
      rw [Fintype.sum_prod_type]; simp only [w, v, mul_assoc]; exact hinv_s
    have hw_nn : ∀ q, 0 ≤ w q := fun _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg
    have hw_sum : ∑ q : BoolMat m n × SparseSub n k, w q = 1 := by
      simp only [w, Fintype.sum_prod_type, ← Finset.mul_sum,
        sum_measureReal_singleton_univ (unifSparseSub n k), mul_one,
        sum_measureReal_singleton_univ μ_Ab]
    have hv_pos : ∀ q, v q ∈ Set.Ioi (0 : ℝ) := fun _ ↦
      inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (fun q _ ↦ hw_nn q) hw_sum (fun q _ ↦ hv_pos q)
    simp only [smul_eq_mul] at hjensen
    have hlog_le : ∑ q, w q * Real.log (v q) ≤ Real.log (c / (k : ℝ)) := by
      refine hjensen.trans (Real.log_le_log (Finset.sum_pos'
        (fun q _ ↦ mul_nonneg (hw_nn q) (hv_pos q).le) ?_) hinv_sum)
      obtain ⟨q₀, hq₀⟩ : ∃ q₀ : BoolMat m n × SparseSub n k, w q₀ ≠ 0 := by
        by_contra! hall; have := hw_sum; simp [hall] at this
      exact ⟨q₀, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hw_nn q₀) (Ne.symm hq₀)) (hv_pos q₀)⟩
    have hbin : (1 / 2 : ℝ) * Real.log ((p : ℝ) * (1 - (p : ℝ)) / 25) -
          (1 / 2 : ℝ) * ∑ q, w q * Real.log (v q) ≤
        ∑ q, w q * (shannonEntropy Bin((q.2.1.filter fun j ↦ q.1 i j = true).card,
          unitInterval.symm p)).toReal := by
      rw [show (1 / 2 : ℝ) * Real.log ((p : ℝ) * (1 - (p : ℝ)) / 25) -
          (1 / 2 : ℝ) * ∑ q, w q * Real.log (v q) =
          ∑ q, w q * ((1 / 2 : ℝ) * Real.log ((p : ℝ) * (1 - (p : ℝ)) / 25) -
            (1 / 2 : ℝ) * Real.log (v q)) by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul,
          mul_left_comm (w _) (1 / 2 : ℝ), ← Finset.mul_sum]]
      exact Finset.sum_le_sum fun q _ ↦
        mul_le_mul_of_nonneg_left (toReal_shannonEntropy_binomial_uncond _ hp) (hw_nn q)
    have hcomb : (1 / 2 : ℝ) * Real.log ((k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) / (25 * c)) =
        (1 / 2 : ℝ) * Real.log ((p : ℝ) * (1 - (p : ℝ)) / 25) -
          (1 / 2 : ℝ) * Real.log (c / k) := by
      rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
      congr 2; field_simp [hk0.ne', hc.ne']
    linarith
  exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq' (by simp)

/-- **Non-asymptotic noisy Z-channel QGT converse**:
for any `1 ≤ k < n`, `p ∈ (0, 1)`, `c > 0`, random binary test matrix law `μ_A` satisfying the
row inverse-moment condition `≤ c / k`, and measurable decoder, the recovery error probability
satisfies Fano's lower bound with rate `(1/2) log(50 π e c (1 - (1-p)k/n + 1/(12(1-p)k)) / p)`. -/
theorem zchannel_qgt_converse_nonasymp {m n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {c : ℝ} (hc : 0 < c)
    {μ_A : Measure (Matrix (Fin m) (Fin n) ℝ)} [IsProbabilityMeasure μ_A]
    (hA : ∀ᵐ A ∂μ_A, IsBinaryMatrix A)
    (hinv : ∀ i : Fin m,
      ∫ A : Matrix (Fin m) (Fin n) ℝ,
        ∫ D : Finset (Fin n), (max ((A *ᵥ supportVec D) i) 1)⁻¹
          ∂(uniformOn (sparseSubsets n k : Set (Finset (Fin n)))) ∂μ_A ≤ c / (k : ℝ))
    {dec : Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → Finset (Fin n)}
    (hdec : Measurable (fun q : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦ dec q.1 q.2)) :
    let μ_D : Measure (Finset (Fin n)) := uniformOn (sparseSubsets n k : Set (Finset (Fin n)))
    let err : ℝ := (μ_D.prod (μ_A.prod (zChannelNoiseMeasure m n p))).real
      {q | dec q.2.1 (zChannelObs q.2.1 q.2.2 q.1) ≠ q.1}
    Real.log (n.choose k : ℝ) -
      (m : ℝ) / 2 * Real.log (50 * Real.pi * Real.exp 1 * c *
        ((1 - (1 - (p : ℝ)) * k / n + 1 / (12 * (1 - (p : ℝ)) * k)) / (p : ℝ))) ≤
      Real.log 2 + err * Real.log ((n.choose k : ℝ) - 1) := by
  intro μ_D err; have _ := isProb_unifSparseSub hkn.le; have _ := nonempty_sparseSub hkn.le
  let P : Measure (ZOmega m n k) :=
    (unifSparseSub n k).prod (μ_A.prod (zChannelNoiseMeasure m n p))
  let D₀ := Classical.arbitrary (SparseSub n k)
  let proj : Finset (Fin n) → SparseSub n k :=
    fun S ↦ if h : S ∈ sparseSubsets n k then ⟨S, h⟩ else D₀
  let gHat : BoolMat m n × (Fin m → Fin (k + 1)) → SparseSub n k :=
    fun q ↦ proj (dec (ofBoolMat q.1) (ofFinObs q.2))
  have hgHat : Measurable gHat := (measurable_of_finite proj).comp (hdec.comp
    (((measurable_of_finite ofBoolMat).comp measurable_fst).prodMk
      ((measurable_of_finite ofFinObs).comp measurable_snd)))
  have hcard2 : 2 ≤ Fintype.card (SparseSub n k) := by
    rw [card_sparseSub, ← card_sparseSubsets]; exact two_le_card_sparseSubsets hk hkn
  have hfano := condEntropyRVReal_sub_log_two_le_mul_error (U := (Prod.fst : ZOmega m n k → _))
    (V := fun ω ↦ (zA ω, zY ω)) (P := P) hcard2 measurable_fst.aemeasurable
    (measurable_zA.prodMk measurable_zY).aemeasurable hgHat
  rw [card_sparseSub] at hfano
  have herr_le : P.real {ω | gHat (zA ω, zY ω) ≠ ω.1} ≤ err := by
    have hmap : P.map (Prod.map Subtype.val id) =
        μ_D.prod (μ_A.prod (zChannelNoiseMeasure m n p)) := by
      have hm := Measure.map_prod_map (unifSparseSub n k) (μ_A.prod (zChannelNoiseMeasure m n p))
        (measurable_of_finite Subtype.val) measurable_id
      rw [map_val_unifSparseSub, Measure.map_id] at hm; exact hm.symm
    have herr_eq : err = P.real {ω | dec ω.2.1 (zChannelObs ω.2.1 ω.2.2 ω.1.1) ≠ ω.1.1} := by
      dsimp only [err]; rw [← hmap, Measure.real, Measure.real, Measure.map_apply
        ((measurable_of_finite Subtype.val).prodMap measurable_id)
        (measurableSet_obs_ne (fun A Z S ↦ zChannelObs A Z S) measurable_zChannelObs hdec)]; rfl
    rw [herr_eq]
    have hZ_ae : ∀ᵐ ω ∂P, IsBinaryMatrix ω.2.2 :=
      (measurePreserving_snd.comp measurePreserving_snd).quasiMeasurePreserving.ae
        (zChannelNoiseMeasure_def m n p ▸
          ae_isBinaryMatrix_matrixBernoulliMeasure (m := m) (n := n) (unitInterval.symm p))
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [(measurePreserving_fst.comp measurePreserving_snd).quasiMeasurePreserving.ae
      hA, hZ_ae] with ω hωA hωZ hne heq
    simp only [Function.comp_apply] at hωA
    have hbin : dec (ofBoolMat (zA ω)) (ofFinObs (zY ω)) = ω.1.1 := by
      rw [zA, zY, ofBoolMat_toBoolMat hωA, ofFinObs_yBool_eq hωA hωZ ω.1]; exact heq
    refine hne ?_; dsimp [gHat, proj]; rw [hbin]
    split_ifs with h <;> [rfl; exact False.elim (h ω.1.2)]
  have hlog_nn : 0 ≤ Real.log ((n.choose k : ℝ) - 1) := Real.log_nonneg (by
    have : (2 : ℝ) ≤ n.choose k := by exact_mod_cast (card_sparseSub n k ▸ hcard2)
    linarith)
  have hXA : (Prod.fst : ZOmega m n k → _) ⟂ᵢ[P] zA :=
    (indepFun_prod measurable_id measurable_id :
      (Prod.fst : ZOmega m n k → _) ⟂ᵢ[P] Prod.snd).comp measurable_id
      (measurable_toBoolMat.comp measurable_fst)
  have hchain := condEntropyRVReal_chain_rule_eq (U := (Prod.fst : ZOmega m n k → _))
    measurable_fst.aemeasurable measurable_zA.aemeasurable measurable_zY.aemeasurable hXA
  have hHX := shannonEntropyRVReal_fst_unifSparseSub hkn.le
    (μ_A.prod (zChannelNoiseMeasure m n p))
  have hp0 := hp.1; have h1p0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp.2
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega : 0 < n)
  have hnum_pos : 0 < 1 - (1 - (p : ℝ)) * k / n := by
    have : (k : ℝ) / n < 1 := (div_lt_one hn0).mpr (by exact_mod_cast hkn)
    rw [mul_div_assoc]; nlinarith
  have hlog_diff :
      (m : ℝ) * ((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 *
        ((1 - (p : ℝ)) * k * (1 - (1 - (p : ℝ)) * k / n) + 1 / 12))) -
        (m : ℝ) * ((1 / 2 : ℝ) * Real.log ((k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) / (25 * c))) =
      (m : ℝ) / 2 * Real.log (50 * Real.pi * Real.exp 1 * c *
        ((1 - (1 - (p : ℝ)) * k / n + 1 / (12 * (1 - (p : ℝ)) * k)) / (p : ℝ))) := by
    rw [← mul_sub, ← mul_sub, ← Real.log_div (by positivity) (by positivity),
      show (2 * Real.pi * Real.exp 1 * ((1 - (p : ℝ)) * k * (1 - (1 - (p : ℝ)) * k / n) +
          1 / 12)) / ((k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) / (25 * c)) =
        50 * Real.pi * Real.exp 1 * c *
          ((1 - (1 - (p : ℝ)) * k / n + 1 / (12 * (1 - (p : ℝ)) * k)) / (p : ℝ)) by
      field_simp [hp0.ne', h1p0.ne', hk0.ne', hn0.ne', hc.ne']; ring]; ring
  linarith [hfano.trans (mul_le_mul_of_nonneg_right herr_le hlog_nn), hchain, hHX,
    zChan_condEntropy_HYA_le hk hkn hp (μ_A := μ_A),
    zChan_condEntropy_HYAX_eq hkn.le p (μ_A := μ_A),
    zChan_condEntropy_HYAX_lb hk hkn.le hp hc hA hinv, hlog_diff]

/-- **Asymptotic noisy Z-channel QGT converse for general sublinear/linear regimes
(`k ≤ (1-δ)n`, `k → ∞`)** under any random binary matrix law satisfying the row inverse-moment
bound `≤ c / k`. -/
theorem zchannel_qgt_converse_of_tendsto {k m : ℕ → ℕ} {p : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {c δ : ℝ} (hc : 0 < c) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hk_le : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ (k n : ℝ) ≤ (1 - δ) * n)
    (hk_top : Tendsto k atTop atTop)
    {μ_A : ∀ n, Measure (Matrix (Fin (m n)) (Fin n) ℝ)} [∀ n, IsProbabilityMeasure (μ_A n)]
    (hA : ∀ n, ∀ᵐ A ∂(μ_A n), IsBinaryMatrix A)
    (hinv : ∀ᶠ n : ℕ in atTop, ∀ i : Fin (m n),
      ∫ A : Matrix (Fin (m n)) (Fin n) ℝ,
        ∫ D : Finset (Fin n), (max ((A *ᵥ supportVec D) i) 1)⁻¹
          ∂(uniformOn (sparseSubsets n (k n) : Set (Finset (Fin n)))) ∂(μ_A n) ≤ c / (k n : ℝ))
    {dec : ∀ n, Matrix (Fin (m n)) (Fin n) ℝ → (Fin (m n) → ℝ) → Finset (Fin n)}
    (hdec : ∀ n, Measurable
      (fun q : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) ↦ dec n q.1 q.2))
    (herr : Tendsto (fun n ↦
      ((uniformOn (sparseSubsets n (k n) : Set (Finset (Fin n)))).prod
        ((μ_A n).prod (zChannelNoiseMeasure (m n) n p))).real
        {q | dec n q.2.1 (zChannelObs q.2.1 q.2.2 q.1) ≠ q.1}) atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      C * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
        Real.log ((1 - (k n : ℝ) / n + (k n : ℝ) * (p : ℝ) / n) / (p : ℝ))) ≤ (m n : ℝ) := by
  have hp0 := hp.1; have h1p0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp.2
  have hδ0 := hδ.1; have h1δ0 : 0 < 1 - δ := sub_pos.mpr hδ.2
  let r0 : ℝ := 1 + (1 - (p : ℝ)) * δ / (p : ℝ)
  have hr0 : 1 < r0 := by
    dsimp [r0]; linarith [show 0 < (1 - (p : ℝ)) * δ / (p : ℝ) by positivity]
  have hlog_r0 : 0 < Real.log r0 := Real.log_pos hr0
  let K : ℝ := max 0 (Real.log (100 * Real.pi * Real.exp 1 * c)) / Real.log r0 + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨1 / K, by positivity, ?_⟩
  have hgrow : Tendsto (fun n ↦ (k n : ℝ) * Real.log ((n : ℝ) / k n)) atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun n ↦ (k n : ℝ) * Real.log (1 / (1 - δ))) ?_
      ((tendsto_natCast_atTop_atTop.comp hk_top).atTop_mul_const
        (Real.log_pos (one_lt_one_div h1δ0 (by linarith))))
    filter_upwards [hk_le] with n ⟨hk1, hkn⟩
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      ((div_le_div_iff₀ h1δ0 hk_pos).mpr (by linarith))) hk_pos.le
  filter_upwards [hk_le, herr.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hgrow.eventually_ge_atTop (4 * Real.log 2),
    (tendsto_natCast_atTop_atTop.comp hk_top).eventually_ge_atTop
      (1 / (12 * (1 - (p : ℝ)) * (p : ℝ))), hinv] with n ⟨hk1, hkn_le⟩ herr_n hbig hk_l hinv_n
  dsimp only [Function.comp_apply] at hk_l
  have hn_pos : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ k n := Nat.one_le_cast.mpr hk1; nlinarith
  have hkn : k n < n := Nat.cast_lt.mp (lt_of_le_of_lt hkn_le (by nlinarith))
  have hstep2 := fano_err_quarter_le hk1 hkn measureReal_nonneg herr_n hbig
    (zchannel_qgt_converse_nonasymp hk1 hkn hp hc (hA n) hinv_n (hdec n))
  set R : ℝ := (1 - (k n : ℝ) / n + (k n : ℝ) * (p : ℝ) / n) / (p : ℝ)
  have hR_ge : r0 ≤ R := by
    have hkn_div : (k n : ℝ) / n ≤ 1 - δ := (div_le_iff₀ hn_pos).mpr hkn_le
    rw [show R = 1 + (1 - (p : ℝ)) * (1 - (k n : ℝ) / n) / (p : ℝ) by
      dsimp [R]; field_simp [hp0.ne', hn_pos.ne']; ring]
    dsimp [r0]; gcongr; linarith
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_ge
  have hlogR : 0 < Real.log R := lt_of_lt_of_le hlog_r0 (Real.log_le_log (by linarith) hR_ge)
  have hslack : 1 / (12 * (1 - (p : ℝ)) * k n) ≤ 1 - (1 - (p : ℝ)) * k n / n := by
    have h12 : 1 / (12 * (1 - (p : ℝ)) * k n) ≤ (p : ℝ) := (div_le_iff₀ (by positivity)).mpr <| by
      linarith [(div_le_iff₀ (by positivity : 0 < 12 * (1 - (p : ℝ)) * (p : ℝ))).mp hk_l]
    have : (k n : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn.le)
    rw [show (1 - (p : ℝ)) * k n / n = (1 - (p : ℝ)) * ((k n : ℝ) / n) by ring] at *; nlinarith
  have hpos_num : 0 < 1 - (1 - (p : ℝ)) * k n / n := by
    have : (k n : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hkn)
    rw [mul_div_assoc]; nlinarith
  have harg : 50 * Real.pi * Real.exp 1 * c *
      ((1 - (1 - (p : ℝ)) * k n / n + 1 / (12 * (1 - (p : ℝ)) * k n)) / (p : ℝ)) ≤
      (100 * Real.pi * Real.exp 1 * c) * R := by
    have hsub : (1 - (1 - (p : ℝ)) * k n / n + 1 / (12 * (1 - (p : ℝ)) * k n)) / (p : ℝ) ≤
        2 * R := by
      rw [show R = (1 - (1 - (p : ℝ)) * k n / n) / (p : ℝ) by dsimp [R]; ring, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hp0.le
    nlinarith [show (0 : ℝ) ≤ 50 * Real.pi * Real.exp 1 * c by positivity]
  have hlog_ub : Real.log (50 * Real.pi * Real.exp 1 * c *
      ((1 - (1 - (p : ℝ)) * k n / n + 1 / (12 * (1 - (p : ℝ)) * k n)) / (p : ℝ))) ≤
      K * Real.log R := by
    have h1 := (Real.log_le_log (by positivity) harg).trans_eq (Real.log_mul (by positivity)
      hR_pos.ne')
    have h2 : Real.log (100 * Real.pi * Real.exp 1 * c) ≤
        (max 0 (Real.log (100 * Real.pi * Real.exp 1 * c)) / Real.log r0) * Real.log R :=
      (le_max_right (0 : ℝ) _).trans ((div_mul_cancel₀ _ hlog_r0.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hR_ge)
          (div_nonneg (le_max_left _ _) hlog_r0.le)))
    dsimp [K]; linarith
  have hmain : (k n : ℝ) * Real.log ((n : ℝ) / k n) ≤ (m n : ℝ) * (K * Real.log R) := by
    linarith [hstep2, mul_le_mul_of_nonneg_left hlog_ub (by positivity : 0 ≤ (m n : ℝ) / 2)]
  rw [show (1 / K) * ((k n : ℝ) * Real.log ((n : ℝ) / k n) / Real.log R) =
      ((k n : ℝ) * Real.log ((n : ℝ) / k n)) / (K * Real.log R) by
    field_simp [hK_pos.ne', hlogR.ne']]
  exact (div_le_iff₀ (mul_pos hK_pos hlogR)).mpr hmain

/-- **Asymptotic noisy Z-channel QGT converse**:
for $k_n = \lfloor n^\theta \rfloor$ ($\theta \in (0, 1)$), fixed $p \in (0, 1)$, and any sequence
of random binary test matrices satisfying the row inverse-moment condition $\le c / k_n$, any
measurable decoder achieving vanishing error probability requires
$m_n = \Omega\!\left(\frac{k_n \log(n/k_n)}{\log\bigl((1 - k_n/n + k_n p/n)/p\bigr)}\right)$. -/
theorem zchannel_qgt_converse {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {p : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {c : ℝ} (hc : 0 < c) {m : ℕ → ℕ}
    {μ_A : ∀ n, Measure (Matrix (Fin (m n)) (Fin n) ℝ)} [∀ n, IsProbabilityMeasure (μ_A n)]
    (hA : ∀ n, ∀ᵐ A ∂(μ_A n), IsBinaryMatrix A)
    (hinv : ∀ᶠ n : ℕ in atTop, ∀ i : Fin (m n),
      ∫ A : Matrix (Fin (m n)) (Fin n) ℝ,
        ∫ D : Finset (Fin n), (max ((A *ᵥ supportVec D) i) 1)⁻¹
          ∂(uniformOn (sparseSubsets n (Nat.floor ((n : ℝ) ^ θ)) : Set (Finset (Fin n))))
          ∂(μ_A n) ≤ c / (Nat.floor ((n : ℝ) ^ θ) : ℝ))
    {dec : ∀ n, Matrix (Fin (m n)) (Fin n) ℝ → (Fin (m n) → ℝ) → Finset (Fin n)}
    (hdec : ∀ n, Measurable
      (fun q : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) ↦ dec n q.1 q.2))
    (herr : Tendsto (fun n ↦
      ((uniformOn (sparseSubsets n (Nat.floor ((n : ℝ) ^ θ)) : Set (Finset (Fin n)))).prod
        ((μ_A n).prod (zChannelNoiseMeasure (m n) n p))).real
        {q | dec n q.2.1 (zChannelObs q.2.1 q.2.2 q.1) ≠ q.1}) atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      C * ((Nat.floor ((n : ℝ) ^ θ) : ℝ) * Real.log ((n : ℝ) / Nat.floor ((n : ℝ) ^ θ)) /
        Real.log ((1 - (Nat.floor ((n : ℝ) ^ θ) : ℝ) / n +
          (Nat.floor ((n : ℝ) ^ θ) : ℝ) * (p : ℝ) / n) / (p : ℝ))) ≤ (m n : ℝ) := by
  obtain ⟨hk_half, hk_top, _⟩ := pow_floor_asymptotics hθ
  refine zchannel_qgt_converse_of_tendsto hp hc (δ := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_
    hk_top hA hinv hdec herr
  filter_upwards [hk_half] with n ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

/-- **Asymptotic noisy Z-channel QGT converse for i.i.d. $\mathrm{Ber}(1/2)$ designs**:
discharges the inverse-moment assumption automatically with `c = 5` via
`bernoulliMatrixMeasure_joint_inv_max_bound`. -/
theorem zchannel_qgt_converse_bernoulli {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {p : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ → ℕ}
    {dec : ∀ n, Matrix (Fin (m n)) (Fin n) ℝ → (Fin (m n) → ℝ) → Finset (Fin n)}
    (hdec : ∀ n, Measurable
      (fun q : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) ↦ dec n q.1 q.2))
    (herr : Tendsto (fun n ↦
      ((uniformOn (sparseSubsets n (Nat.floor ((n : ℝ) ^ θ)) : Set (Finset (Fin n)))).prod
        ((bernoulliMatrixMeasure (m n) n).prod (zChannelNoiseMeasure (m n) n p))).real
        {q | dec n q.2.1 (zChannelObs q.2.1 q.2.2 q.1) ≠ q.1}) atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      C * ((Nat.floor ((n : ℝ) ^ θ) : ℝ) * Real.log ((n : ℝ) / Nat.floor ((n : ℝ) ^ θ)) /
        Real.log ((1 - (Nat.floor ((n : ℝ) ^ θ) : ℝ) / n +
          (Nat.floor ((n : ℝ) ^ θ) : ℝ) * (p : ℝ) / n) / (p : ℝ))) ≤ (m n : ℝ) := by
  obtain ⟨hk_half, _, _⟩ := pow_floor_asymptotics hθ
  refine zchannel_qgt_converse hθ hp (by norm_num : (0 : ℝ) < 5) (fun n ↦ ?_) ?_ hdec herr
  · rw [bernoulliMatrixMeasure_def]
    exact ae_isBinaryMatrix_matrixBernoulliMeasure halfUnitInterval
  · filter_upwards [hk_half] with n ⟨h1, h2⟩
    have hn_pos : (0 : ℝ) < n := by
      have : (1 : ℝ) ≤ Nat.floor ((n : ℝ) ^ θ) := Nat.one_le_cast.mpr h1; linarith
    exact fun i ↦ bernoulliMatrixMeasure_joint_inv_max_bound h1
      (Nat.cast_le.mp (h2.trans (by linarith))) i

end ZChannelConverse

section MatchingAndNonVacuity

private lemma uniformOn_prod_real_le_iSup {n k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hk : k ≤ n) (ν : Measure Ω) [IsProbabilityMeasure ν]
    {S : Set (Finset (Fin n) × Ω)} (hS : MeasurableSet S) :
    ((uniformOn (sparseSubsets n k : Set (Finset (Fin n)))).prod ν).real S ≤
      ⨆ D ∈ sparseSubsets n k, ν.real (Prod.mk D ⁻¹' S) := by
  have _ := isProb_unifSparseSub hk
  let μ_D : Measure (Finset (Fin n)) := uniformOn (sparseSubsets n k : Set (Finset (Fin n)))
  have _ : IsProbabilityMeasure μ_D := by
    dsimp only [μ_D]; rw [← map_val_unifSparseSub]
    exact isProb_map (measurable_of_finite _).aemeasurable
  have hof : ENNReal.ofReal (∫ D : Finset (Fin n), ν.real (Prod.mk D ⁻¹' S) ∂μ_D) =
      (μ_D.prod ν) S := by
    rw [ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (ae_of_all _ fun _ ↦ measureReal_nonneg), Measure.prod_apply hS]
    exact lintegral_congr fun D ↦ by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have heq : (μ_D.prod ν).real S = ∫ D : Finset (Fin n), ν.real (Prod.mk D ⁻¹' S) ∂μ_D := by
    rw [measureReal_def, ← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  rw [heq, integral_unifSparseSub hk]
  have hsup : ∀ D : SparseSub n k,
      ν.real (Prod.mk D.1 ⁻¹' S) ≤ ⨆ D' ∈ sparseSubsets n k, ν.real (Prod.mk D' ⁻¹' S) := by
    intro D
    have h1 : ν.real (Prod.mk D.1 ⁻¹' S) ≤ ⨆ (_ : D.1 ∈ sparseSubsets n k),
        ν.real (Prod.mk D.1 ⁻¹' S) := by
      simp [D.2]
    have hbd : BddAbove (Set.range fun D' : Finset (Fin n) ↦
        ⨆ (_ : D' ∈ sparseSubsets n k), ν.real (Prod.mk D' ⁻¹' S)) :=
      Set.Finite.bddAbove (Set.finite_range _)
    exact h1.trans (le_ciSup hbd D.1)
  calc ∑ D : SparseSub n k, (unifSparseSub n k).real {D} * ν.real (Prod.mk D.1 ⁻¹' S)
      ≤ ∑ D : SparseSub n k, (unifSparseSub n k).real {D} *
          (⨆ D' ∈ sparseSubsets n k, ν.real (Prod.mk D' ⁻¹' S)) :=
        Finset.sum_le_sum fun D _ ↦ mul_le_mul_of_nonneg_left (hsup D) measureReal_nonneg
    _ = ⨆ D' ∈ sparseSubsets n k, ν.real (Prod.mk D' ⁻¹' S) := by
        rw [← Finset.sum_mul, show ∑ D : SparseSub n k, (unifSparseSub n k).real {D} = 1 by
          simp [probReal_univ], one_mul]

/-- **Joint non-vacuity and order-matching for additive Gaussian QGT**:
exhibits the explicit `lseMinimizer` + `bernoulliMatrixMeasure` scheme achieving vanishing
worst-case and uniform-prior recovery error at `m_n = ⌈8 k_n log(n/k_n) / log(1 + k_n/σ²)⌉`
(`thm:gaussianQGT` item 1) and verifies it satisfies the converse bound (`thm:gaussianQGT` item 2).
-/
theorem gaussian_qgt_matching_lse_and_converse {θ σ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hσ : 0 < σ) :
    let k : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) ^ θ)
    let m : ℕ → ℕ := fun n ↦
      Nat.ceil (8 * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
        Real.log (1 + (k n : ℝ) / σ ^ 2)))
    Tendsto (fun n ↦
      ⨆ D ∈ sparseSubsets n (k n),
        ((bernoulliMatrixMeasure (m n) n).prod (gaussianNoiseMeasure (m n) σ)).real
          {p | lseMinimizer (m n) n (k n) 1 p.1 (gaussianObs p.1 p.2 D) ≠ D}) atTop (𝓝 0) ∧
    Tendsto (fun n ↦
      ((uniformOn (sparseSubsets n (k n) : Set (Finset (Fin n)))).prod
        ((bernoulliMatrixMeasure (m n) n).prod (gaussianNoiseMeasure (m n) σ))).real
        {p | lseMinimizer (m n) n (k n) 1 p.2.1 (gaussianObs p.2.1 p.2.2 p.1) ≠ p.1})
      atTop (𝓝 0) ∧
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      C * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
        Real.log (1 + (k n : ℝ) / σ ^ 2)) ≤ (m n : ℝ) := by
  intro k m
  have hworst := gaussian_qgt_lse_achievability_lseMinimizer hθ hσ
  obtain ⟨hk_half, _, _⟩ := pow_floor_asymptotics hθ
  have herr_unif : Tendsto (fun n ↦
      ((uniformOn (sparseSubsets n (k n) : Set (Finset (Fin n)))).prod
        ((bernoulliMatrixMeasure (m n) n).prod (gaussianNoiseMeasure (m n) σ))).real
        {p | lseMinimizer (m n) n (k n) 1 p.2.1 (gaussianObs p.2.1 p.2.2 p.1) ≠ p.1})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hworst
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hk_half] with n ⟨_, hk_le⟩
    have hkn : k n ≤ n :=
      Nat.cast_le.mp (hk_le.trans (by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
    have hS : MeasurableSet {p : Finset (Fin n) × (Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ)) |
        lseMinimizer (m n) n (k n) 1 p.2.1 (gaussianObs p.2.1 p.2.2 p.1) ≠ p.1} :=
      measurableSet_obs_ne (fun A N D ↦ gaussianObs A N D) measurable_gaussianObs
        (measurable_prod_lseMinimizer _ n _ 1)
    exact uniformOn_prod_real_le_iSup hkn
      ((bernoulliMatrixMeasure (m n) n).prod (gaussianNoiseMeasure (m n) σ)) hS
  have hconv := gaussian_qgt_converse hθ hσ (m := m)
    (fun n ↦ bernoulliMatrixMeasure_def (m n) n ▸
      ae_isBinaryMatrix_matrixBernoulliMeasure halfUnitInterval)
    (fun n ↦ measurable_prod_lseMinimizer _ n _ 1) herr_unif
  exact ⟨hworst, herr_unif, hconv⟩

/-- **Joint non-vacuity and order-matching for noisy Z-channel QGT**:
exhibits the explicit `lseMinimizer` + `bernoulliMatrixMeasure` scheme achieving vanishing
worst-case and uniform-prior recovery error (`thm:ZchannelQGT` item 1) and verifies it
satisfies the Bernoulli-design Z-channel converse (`thm:ZchannelQGT` item 2). -/
theorem zchannel_qgt_matching_lse_and_converse {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C_ach > 0,
      let k : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) ^ θ)
      let m : ℕ → ℕ := fun n ↦
        Nat.ceil (C_ach * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
          Real.log (1 + 2 * zChannelCp (p : ℝ))))
      Tendsto (fun n ↦
        ⨆ D ∈ sparseSubsets n (k n),
          ((bernoulliMatrixMeasure (m n) n).prod (zChannelNoiseMeasure (m n) n p)).real
            {q | lseMinimizer (m n) n (k n) (1 - (p : ℝ)) q.1
              (zChannelObs q.1 q.2 D) ≠ D}) atTop (𝓝 0) ∧
      Tendsto (fun n ↦
        ((uniformOn (sparseSubsets n (k n) : Set (Finset (Fin n)))).prod
          ((bernoulliMatrixMeasure (m n) n).prod (zChannelNoiseMeasure (m n) n p))).real
          {q | lseMinimizer (m n) n (k n) (1 - (p : ℝ)) q.2.1
            (zChannelObs q.2.1 q.2.2 q.1) ≠ q.1}) atTop (𝓝 0) ∧
      ∃ C_conv > 0, ∀ᶠ n : ℕ in atTop,
        C_conv * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
          Real.log ((1 - (k n : ℝ) / n + (k n : ℝ) * (p : ℝ) / n) / (p : ℝ))) ≤
            (m n : ℝ) := by
  obtain ⟨C_ach, hC_ach, hworst⟩ := zchannel_qgt_lse_achievability_lseMinimizer hp0 hp1 hθ
  refine ⟨C_ach, hC_ach, ?_⟩
  intro k m
  obtain ⟨hk_half, _, _⟩ := pow_floor_asymptotics hθ
  have herr_unif : Tendsto (fun n ↦
      ((uniformOn (sparseSubsets n (k n) : Set (Finset (Fin n)))).prod
        ((bernoulliMatrixMeasure (m n) n).prod (zChannelNoiseMeasure (m n) n p))).real
        {q | lseMinimizer (m n) n (k n) (1 - (p : ℝ)) q.2.1
          (zChannelObs q.2.1 q.2.2 q.1) ≠ q.1}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hworst
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hk_half] with n ⟨_, hk_le⟩
    have hkn : k n ≤ n :=
      Nat.cast_le.mp (hk_le.trans (by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
    have hS : MeasurableSet
        {q : Finset (Fin n) × (Matrix (Fin (m n)) (Fin n) ℝ × Matrix (Fin (m n)) (Fin n) ℝ) |
          lseMinimizer (m n) n (k n) (1 - (p : ℝ)) q.2.1
            (zChannelObs q.2.1 q.2.2 q.1) ≠ q.1} :=
      measurableSet_obs_ne (fun A Z D ↦ zChannelObs A Z D) measurable_zChannelObs
        (measurable_prod_lseMinimizer _ n _ (1 - (p : ℝ)))
    exact uniformOn_prod_real_le_iSup hkn
      ((bernoulliMatrixMeasure (m n) n).prod (zChannelNoiseMeasure (m n) n p)) hS
  exact ⟨hworst, herr_unif, zchannel_qgt_converse_bernoulli hθ ⟨hp0, hp1⟩ (m := m)
    (fun n ↦ measurable_prod_lseMinimizer _ n _ (1 - (p : ℝ))) herr_unif⟩

end MatchingAndNonVacuity

end Papers.arxiv_2601_11797
