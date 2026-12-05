module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahouton Norbert Hounkonnou, "Generalized
   Charlier Recurrence Coefficients: Hankel Formulas, Laguerre--Freud Dynamics, and Painlevé V
   Connections", arXiv:2609.35895 (v1), https://arxiv.org/abs/2609.35895. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35895.MarkovFunction

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Jacobi Continued Fraction and Convergence off the Real Axis

Formalization of the second half of Section 4 (`\label{sec:markov-jfraction}`) of Hounkonnou
(`arXiv:2609.35895v1`): finite Jacobi continued-fraction convergents `J_n(z) = Q_n(z) / P_n(z)`,
Padé approximation order `O(z^{-(2n+1)})`, reality of zeros of `P_n`, and convergence of the
normalized and unnormalized Jacobi continued fractions for `\mathrm{Im}\, z \ne 0`.

## Main declarations

* `Papers.«arxiv-2609.35895».jFractionTail`,
  `Papers.«arxiv-2609.35895».jFractionConvergent`,
  `Papers.«arxiv-2609.35895».jFractionConvergent_eq_div`:
  finite Jacobi continued-fraction convergents `J_n(z) = Q_n(z) / P_n(z)`.
* `Papers.«arxiv-2609.35895».normalizedMarkovFunction_sub_jFractionConvergent_isBigO`:
  Padé approximation order `O(z^{-(2n+1)})`.
* `Papers.«arxiv-2609.35895».aeval_genCharlierPoly_ne_zero_of_im_ne_zero`,
  `Papers.«arxiv-2609.35895».tendsto_jFractionConvergent`,
  `Papers.«arxiv-2609.35895».tendsto_div_genCharlierPoly`,
  `Papers.«arxiv-2609.35895».tendsto_unnormalized_jFractionConvergent`:
  non-vanishing of `P_n` off `\mathbb{R}` and convergence of the Jacobi continued fraction.

## Source correspondence

`Arxiv_Hounkonnou1_Sept_27_2026_submitted.tex`
(`arXiv:2609.35895v1`), Section 4 (`\label{sec:markov-jfraction}`):
`\label{eq:jacobi-continued-fraction}`, `\label{eq:unnormalized-jacobi-continued-fraction}`.
-/

public section

noncomputable section

open scoped Nat
open Asymptotics Complex Filter Finset Polynomial Topology

namespace Papers.arxiv_2609_35895

/-! ### Finite Jacobi continued-fraction convergents -/

/-- Backward-evaluated tail of the Jacobi continued fraction
`1 / (z - \beta_k - \gamma_{k+1} / (z - \beta_{k+1} - \cdots))` of depth `m` starting at `k`. -/
@[expose] def jFractionTail (μ : ℝ) (z : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | m + 1, k =>
      1 / (z - (betaCoeff μ k : ℂ) -
        (gammaCoeff μ (k + 1) : ℂ) * jFractionTail μ z m (k + 1))

/-- The `n`-th convergent of the Jacobi continued fraction for `\widehat{m}(z)`. -/
@[expose] def jFractionConvergent (μ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  jFractionTail μ z n 0

@[simp]
theorem jFractionConvergent_zero (μ : ℝ) (z : ℂ) : jFractionConvergent μ 0 z = 0 :=
  rfl

@[simp]
theorem jFractionConvergent_one (μ : ℝ) (z : ℂ) :
    jFractionConvergent μ 1 z = 1 / (z - (betaCoeff μ 0 : ℂ)) := by
  simp [jFractionConvergent, jFractionTail]

@[simp]
theorem jFractionConvergent_two (μ : ℝ) (z : ℂ) :
    jFractionConvergent μ 2 z =
      1 / (z - (betaCoeff μ 0 : ℂ) -
        (gammaCoeff μ 1 : ℂ) / (z - (betaCoeff μ 1 : ℂ))) := by
  simp [jFractionConvergent, jFractionTail, div_eq_mul_inv]

private lemma jFractionTail_im_mul_neg_im_pos {μ : ℝ} (hμ : 0 < μ) {z : ℂ} (hz : z.im ≠ 0) :
    ∀ m k : ℕ, 0 < (jFractionTail μ z (m + 1) k).im * (-z.im)
  | 0, k => by
      simp only [jFractionTail, mul_zero, sub_zero, one_div, inv_im, sub_im, ofReal_im]
      have hpos : 0 < Complex.normSq (z - (betaCoeff μ k : ℂ)) :=
        Complex.normSq_pos.mpr fun h ↦ hz (by simpa using congrArg Complex.im h)
      have hy2 : 0 < z.im ^ 2 := sq_pos_of_ne_zero hz
      calc
        (-z.im / Complex.normSq (z - (betaCoeff μ k : ℂ))) * (-z.im)
          = z.im ^ 2 / Complex.normSq (z - (betaCoeff μ k : ℂ)) := by ring
        _ > 0 := div_pos hy2 hpos
  | m + 1, k => by
      have ih := jFractionTail_im_mul_neg_im_pos hμ hz m (k + 1)
      have hg : 0 < gammaCoeff μ (k + 1) := gammaCoeff_pos hμ (by omega)
      let den : ℂ := z - (betaCoeff μ k : ℂ) -
        (gammaCoeff μ (k + 1) : ℂ) * jFractionTail μ z (m + 1) (k + 1)
      have hden_im : den.im * z.im =
          z.im ^ 2 + gammaCoeff μ (k + 1) *
            ((jFractionTail μ z (m + 1) (k + 1)).im * (-z.im)) := by
        simp only [den, sub_im, ofReal_im, sub_zero, mul_im, ofReal_re, zero_mul, add_zero]
        ring
      have hden_im_ne : den.im ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hden_im
        have hy2 : 0 < z.im ^ 2 := sq_pos_of_ne_zero hz
        linarith [mul_pos hg ih]
      have hden_pos : 0 < Complex.normSq den :=
        Complex.normSq_pos.mpr fun h ↦ hden_im_ne (by simpa using congrArg Complex.im h)
      have htail : jFractionTail μ z (m + 2) k = 1 / den := rfl
      rw [htail, one_div, inv_im]
      calc
        (-den.im / Complex.normSq den) * (-z.im)
          = (den.im * z.im) / Complex.normSq den := by ring
        _ > 0 := div_pos (by linarith [sq_pos_of_ne_zero hz, mul_pos hg ih]) hden_pos

private def shiftedDenomPoly (μ : ℝ) (k : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - C (betaCoeff μ k)
  | m + 2 =>
      (X - C (betaCoeff μ (k + m + 1))) * shiftedDenomPoly μ k (m + 1) -
        C (gammaCoeff μ (k + m + 1)) * shiftedDenomPoly μ k m

private def shiftedNumerPoly (μ : ℝ) (k : ℕ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | m + 2 =>
      (X - C (betaCoeff μ (k + m + 1))) * shiftedNumerPoly μ k (m + 1) -
        C (gammaCoeff μ (k + m + 1)) * shiftedNumerPoly μ k m

private lemma shiftedDenomPoly_zero_eq {μ : ℝ} (hμ : 0 < μ) :
    ∀ n : ℕ, shiftedDenomPoly μ 0 n = genCharlierPoly μ n
  | 0 => by simp [shiftedDenomPoly]
  | 1 => by
      have hrec := three_term_recurrence hμ 0
      simp only [genCharlierPoly_zero, mul_one, gammaCoeff_zero, C_0, zero_mul, add_zero] at hrec
      simp only [shiftedDenomPoly]
      exact (eq_sub_of_add_eq hrec.symm).symm
  | n + 2 => by
      rw [shiftedDenomPoly, shiftedDenomPoly_zero_eq hμ (n + 1), shiftedDenomPoly_zero_eq hμ n]
      have hrec := three_term_recurrence hμ (n + 1)
      simp only [zero_add, Nat.add_sub_cancel] at hrec ⊢
      have h1 : X * genCharlierPoly μ (n + 1) =
          genCharlierPoly μ (n + 2) + C (betaCoeff μ (n + 1)) * genCharlierPoly μ (n + 1) +
            C (gammaCoeff μ (n + 1)) * genCharlierPoly μ n := hrec
      have h2 : (X - C (betaCoeff μ (n + 1))) * genCharlierPoly μ (n + 1) -
          C (gammaCoeff μ (n + 1)) * genCharlierPoly μ n = genCharlierPoly μ (n + 2) := by
        rw [sub_mul, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
        rw [h1]
        ring
      exact h2

private lemma shiftedNumerPoly_zero_eq (μ : ℝ) :
    ∀ n : ℕ, shiftedNumerPoly μ 0 n = genCharlierSecondKindPoly μ n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      simp only [shiftedNumerPoly, genCharlierSecondKindPoly_succ_succ, zero_add]
      rw [shiftedNumerPoly_zero_eq μ (n + 1), shiftedNumerPoly_zero_eq μ n]

private lemma shifted_step_relation (μ : ℝ) (k : ℕ) :
    ∀ m : ℕ,
      shiftedDenomPoly μ k (m + 1) =
        (X - C (betaCoeff μ k)) * shiftedDenomPoly μ (k + 1) m -
          C (gammaCoeff μ (k + 1)) * shiftedNumerPoly μ (k + 1) m ∧
      shiftedNumerPoly μ k (m + 1) = shiftedDenomPoly μ (k + 1) m
  | 0 => by
      simp [shiftedDenomPoly, shiftedNumerPoly]
  | 1 => by
      simp only [shiftedDenomPoly, shiftedNumerPoly, Nat.add_zero, mul_one, mul_zero, sub_zero]
      exact ⟨by ring, trivial⟩
  | m + 2 => by
      have ih1 := shifted_step_relation μ k (m + 1)
      have ih0 := shifted_step_relation μ k m
      have hidx : k + (m + 1) + 1 = k + 1 + m + 1 := by omega
      have hD0 : shiftedDenomPoly μ k (m + 2 + 1) =
          (X - C (betaCoeff μ (k + (m + 1) + 1))) * shiftedDenomPoly μ k (m + 1 + 1) -
            C (gammaCoeff μ (k + (m + 1) + 1)) * shiftedDenomPoly μ k (m + 1) := rfl
      have hN0 : shiftedNumerPoly μ k (m + 2 + 1) =
          (X - C (betaCoeff μ (k + (m + 1) + 1))) * shiftedNumerPoly μ k (m + 1 + 1) -
            C (gammaCoeff μ (k + (m + 1) + 1)) * shiftedNumerPoly μ k (m + 1) := rfl
      have hD1 : shiftedDenomPoly μ (k + 1) (m + 2) =
          (X - C (betaCoeff μ (k + 1 + m + 1))) * shiftedDenomPoly μ (k + 1) (m + 1) -
            C (gammaCoeff μ (k + 1 + m + 1)) * shiftedDenomPoly μ (k + 1) m := rfl
      have hN1 : shiftedNumerPoly μ (k + 1) (m + 2) =
          (X - C (betaCoeff μ (k + 1 + m + 1))) * shiftedNumerPoly μ (k + 1) (m + 1) -
            C (gammaCoeff μ (k + 1 + m + 1)) * shiftedNumerPoly μ (k + 1) m := rfl
      constructor
      · rw [hD0, hidx, ih1.1, ih0.1, hD1, hN1]
        ring
      · rw [hN0, hidx, ih1.2, ih0.2, hD1]

private lemma jFractionTail_eq_shifted_div {μ : ℝ} (hμ : 0 < μ) {z : ℂ} (hz : z.im ≠ 0) :
    ∀ m k : ℕ,
      (shiftedDenomPoly μ k m).aeval z ≠ 0 ∧
      jFractionTail μ z m k =
        (shiftedNumerPoly μ k m).aeval z / (shiftedDenomPoly μ k m).aeval z
  | 0, k => by
      simp [shiftedDenomPoly, shiftedNumerPoly, jFractionTail]
  | m + 1, k => by
      obtain ⟨hden_ne, htail⟩ := jFractionTail_eq_shifted_div hμ hz m (k + 1)
      obtain ⟨hD, hN⟩ := shifted_step_relation μ k m
      have him_pos := jFractionTail_im_mul_neg_im_pos hμ hz m k
      have htail_ne : jFractionTail μ z (m + 1) k ≠ 0 := by
        intro h0
        rw [h0, zero_im, zero_mul] at him_pos
        exact lt_irrefl 0 him_pos
      have hrec_eval : (shiftedDenomPoly μ k (m + 1)).aeval z =
          (shiftedDenomPoly μ (k + 1) m).aeval z *
            (z - (betaCoeff μ k : ℂ) -
              (gammaCoeff μ (k + 1) : ℂ) * jFractionTail μ z m (k + 1)) := by
        rw [hD, htail]
        simp only [map_sub, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap]
        field_simp [hden_ne]
      have hstep_den_ne :
          z - (betaCoeff μ k : ℂ) -
            (gammaCoeff μ (k + 1) : ℂ) * jFractionTail μ z m (k + 1) ≠ 0 := by
        intro h0
        have htail_def : jFractionTail μ z (m + 1) k =
            1 / (z - (betaCoeff μ k : ℂ) -
              (gammaCoeff μ (k + 1) : ℂ) * jFractionTail μ z m (k + 1)) := rfl
        rw [h0, div_zero] at htail_def
        exact htail_ne htail_def
      refine ⟨?_, ?_⟩
      · rw [hrec_eval]
        exact mul_ne_zero hden_ne hstep_den_ne
      · rw [jFractionTail, hrec_eval, hN]
        field_simp [hden_ne, hstep_den_ne]

/-- Every monic generalized Charlier polynomial `P_n` (`\mu > 0`) has no non-real roots. -/
theorem aeval_genCharlierPoly_ne_zero_of_im_ne_zero {μ : ℝ} (hμ : 0 < μ) (n : ℕ)
    {z : ℂ} (hz : z.im ≠ 0) :
    (genCharlierPoly μ n).aeval z ≠ 0 := by
  rw [← shiftedDenomPoly_zero_eq hμ n]
  exact (jFractionTail_eq_shifted_div hμ hz n 0).1

/-- Rational convergent identity `J_n(z) = Q_n(z) / P_n(z)` for `z \notin \mathbb{R}`. -/
theorem jFractionConvergent_eq_div {μ : ℝ} (hμ : 0 < μ) (n : ℕ)
    {z : ℂ} (hz : z.im ≠ 0) :
    jFractionConvergent μ n z =
      (genCharlierSecondKindPoly μ n).aeval z / (genCharlierPoly μ n).aeval z := by
  rw [jFractionConvergent, ← shiftedNumerPoly_zero_eq μ n, ← shiftedDenomPoly_zero_eq hμ n]
  exact (jFractionTail_eq_shifted_div hμ hz n 0).2

/-- Padé approximation order `\widehat{m}(z) - J_n(z) = O(z^{-(2n+1)})` on the left half-plane. -/
theorem normalizedMarkovFunction_sub_jFractionConvergent_isBigO {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    (fun z : ℂ ↦ normalizedMarkovFunction μ z - jFractionConvergent μ n z) =O[
      cocompact ℂ ⊓ 𝓟 {z : ℂ | z.re ≤ 0 ∧ z.im ≠ 0}]
      fun z : ℂ ↦ (1 : ℝ) / ‖z‖ ^ (2 * n + 1) := by
  have hM0_pos : 0 < genCharlierMoment μ 0 := genCharlierMoment_zero_pos hμ
  let C0 : ℝ := (genCharlierMoment |μ| (2 * n) +
    genCharlierInner |μ| (genCharlierPoly μ n) (genCharlierPoly μ n)) / genCharlierMoment μ 0
  rw [isBigO_iff]
  refine ⟨2 * C0, ?_⟩
  have hev_large : ∀ᶠ z : ℂ in cocompact ℂ ⊓ 𝓟 {z : ℂ | z.re ≤ 0 ∧ z.im ≠ 0},
      2 * (∑ i ∈ Finset.range n, |(genCharlierPoly μ n).coeff i|) + 2 ≤ ‖z‖ := by
    have h1 := (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop
      (2 * (∑ i ∈ Finset.range n, |(genCharlierPoly μ n).coeff i|) + 2)
    exact h1.filter_mono inf_le_left
  have hev_cone : ∀ᶠ z : ℂ in cocompact ℂ ⊓ 𝓟 {z : ℂ | z.re ≤ 0 ∧ z.im ≠ 0},
      z.re ≤ 0 ∧ z.im ≠ 0 :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  filter_upwards [hev_large, hev_cone] with z hlarge ⟨hre, him⟩
  have hz_ge2 : 2 ≤ ‖z‖ := by
    have : 0 ≤ ∑ i ∈ Finset.range n, |(genCharlierPoly μ n).coeff i| :=
      Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hz_nat : ∀ k : ℕ, z ≠ (k : ℂ) := by
    intro k hzk
    exact him (by simpa using congrArg Complex.im hzk)
  have hP_ne : (genCharlierPoly μ n).aeval z ≠ 0 :=
    aeval_genCharlierPoly_ne_zero_of_im_ne_zero hμ n him
  have hP_lower : (1 / 2 : ℝ) * ‖z‖ ^ n ≤ ‖(genCharlierPoly μ n).aeval z‖ := by
    have hmon := genCharlierPoly_monic μ n
    have hdeg := genCharlierPoly_natDegree μ n
    have hsplit : (genCharlierPoly μ n).aeval z =
        z ^ n + ∑ i ∈ Finset.range n, ((genCharlierPoly μ n).coeff i : ℂ) * z ^ i := by
      rw [aeval_eq_sum_range' (by omega : (genCharlierPoly μ n).natDegree < n + 1),
        Finset.sum_range_succ, add_comm]
      congr 1
      have hcn : (genCharlierPoly μ n).coeff n = 1 := by
        have hc := hmon.coeff_natDegree
        rwa [hdeg] at hc
      simp [hcn]
    have htail_le : ‖∑ i ∈ Finset.range n, ((genCharlierPoly μ n).coeff i : ℂ) * z ^ i‖ ≤
        (1 / 2 : ℝ) * ‖z‖ ^ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · simp
      · have hsum_le : ‖∑ i ∈ Finset.range n, ((genCharlierPoly μ n).coeff i : ℂ) * z ^ i‖ ≤
            (∑ i ∈ Finset.range n, |(genCharlierPoly μ n).coeff i|) * ‖z‖ ^ (n - 1) := by
          calc
            ‖∑ i ∈ Finset.range n, ((genCharlierPoly μ n).coeff i : ℂ) * z ^ i‖
              ≤ ∑ i ∈ Finset.range n, ‖((genCharlierPoly μ n).coeff i : ℂ) * z ^ i‖ :=
                  norm_sum_le _ _
            _ ≤ ∑ i ∈ Finset.range n, |(genCharlierPoly μ n).coeff i| * ‖z‖ ^ (n - 1) := by
                  refine Finset.sum_le_sum fun i hi ↦ ?_
                  have hin : i ≤ n - 1 := by
                    have := Finset.mem_range.mp hi
                    omega
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
                  have hz1 : 1 ≤ ‖z‖ := by linarith
                  gcongr
            _ = (∑ i ∈ Finset.range n, |(genCharlierPoly μ n).coeff i|) * ‖z‖ ^ (n - 1) := by
                  rw [Finset.sum_mul]
        have hS : ∑ i ∈ Finset.range n, |(genCharlierPoly μ n).coeff i| ≤ (1 / 2 : ℝ) * ‖z‖ := by
          linarith
        have hpow_nn : 0 ≤ ‖z‖ ^ (n - 1) := by positivity
        calc
          ‖∑ i ∈ Finset.range n, ((genCharlierPoly μ n).coeff i : ℂ) * z ^ i‖
            ≤ (∑ i ∈ Finset.range n, |(genCharlierPoly μ n).coeff i|) * ‖z‖ ^ (n - 1) := hsum_le
          _ ≤ ((1 / 2 : ℝ) * ‖z‖) * ‖z‖ ^ (n - 1) := by gcongr
          _ = (1 / 2 : ℝ) * (‖z‖ * ‖z‖ ^ (n - 1)) := by ring
          _ = (1 / 2 : ℝ) * ‖z‖ ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn1]
    have h1 : ‖z ^ n‖ - ‖∑ i ∈ Finset.range n, ((genCharlierPoly μ n).coeff i : ℂ) * z ^ i‖ ≤
        ‖(genCharlierPoly μ n).aeval z‖ := by
      rw [hsplit]
      simpa using norm_sub_norm_le (z ^ n)
        (-∑ i ∈ Finset.range n, ((genCharlierPoly μ n).coeff i : ℂ) * z ^ i)
    rw [norm_pow] at h1
    linarith
  have hnum_le : ‖(genCharlierPoly μ n).aeval z * normalizedMarkovFunction μ z -
      (genCharlierSecondKindPoly μ n).aeval z‖ ≤ C0 / ‖z‖ ^ (n + 1) := by
    rw [aeval_genCharlierPoly_mul_normalizedMarkovFunction_sub_secondKindPoly_eq_rem
      hμ n hz0 hz_nat]
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hM0_pos.le]
    have hsum_rem :=
      summable_poly_eval_mul_pow_mul_genCharlierWeight_div_rem μ (genCharlierPoly μ n) n hz0
    have htsum_bound : ‖∑' k : ℕ, ((Polynomial.eval (k : ℝ) (genCharlierPoly μ n) : ℝ) : ℂ) *
          (k : ℂ) ^ n * (genCharlierWeight μ k : ℂ) / (z ^ n * (z - (k : ℂ)))‖ ≤
        (genCharlierMoment |μ| (2 * n) +
          genCharlierInner |μ| (genCharlierPoly μ n) (genCharlierPoly μ n)) / ‖z‖ ^ (n + 1) := by
      calc
        ‖∑' k : ℕ, ((Polynomial.eval (k : ℝ) (genCharlierPoly μ n) : ℝ) : ℂ) * (k : ℂ) ^ n *
              (genCharlierWeight μ k : ℂ) / (z ^ n * (z - (k : ℂ)))‖
          ≤ ∑' k : ℕ, ‖((Polynomial.eval (k : ℝ) (genCharlierPoly μ n) : ℝ) : ℂ) * (k : ℂ) ^ n *
              (genCharlierWeight μ k : ℂ) / (z ^ n * (z - (k : ℂ)))‖ :=
              norm_tsum_le_tsum_norm hsum_rem.norm
        _ ≤ ∑' k : ℕ, ((k : ℝ) ^ (2 * n) * genCharlierWeight |μ| k +
              (genCharlierPoly μ n).eval (k : ℝ) * (genCharlierPoly μ n).eval (k : ℝ) *
                genCharlierWeight |μ| k) / ‖z‖ ^ (n + 1) := by
              refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_rem.norm
                (((summable_pow_mul_genCharlierWeight |μ| (2 * n)).add
                  (summable_eval_mul_eval_mul_genCharlierWeight |μ|
                    (genCharlierPoly μ n) (genCharlierPoly μ n))).div_const _)
              rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_genCharlierWeight_eq, norm_pow,
                Complex.norm_natCast]
              have hw := genCharlierWeight_nonneg (abs_nonneg μ) k
              have hsub_ge := norm_le_norm_sub_natCast_of_re_nonpos hre k
              have hsq : |Polynomial.eval (k : ℝ) (genCharlierPoly μ n)| * (k : ℝ) ^ n ≤
                  (k : ℝ) ^ (2 * n) +
                    (genCharlierPoly μ n).eval (k : ℝ) * (genCharlierPoly μ n).eval (k : ℝ) := by
                have h2n : (k : ℝ) ^ (2 * n) = ((k : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
                have hsq_p : |Polynomial.eval (k : ℝ) (genCharlierPoly μ n)| ^ 2 =
                    (genCharlierPoly μ n).eval (k : ℝ) * (genCharlierPoly μ n).eval (k : ℝ) := by
                  rw [sq_abs, sq]
                nlinarith
                  [sq_nonneg (|Polynomial.eval (k : ℝ) (genCharlierPoly μ n)| - (k : ℝ) ^ n)]
              rw [norm_pow]
              calc
                |Polynomial.eval (k : ℝ) (genCharlierPoly μ n)| * (k : ℝ) ^ n *
                    genCharlierWeight |μ| k / (‖z‖ ^ n * ‖z - (k : ℂ)‖)
                  ≤ |Polynomial.eval (k : ℝ) (genCharlierPoly μ n)| * (k : ℝ) ^ n *
                      genCharlierWeight |μ| k / (‖z‖ ^ n * ‖z‖) := by gcongr
                _ ≤ ((k : ℝ) ^ (2 * n) +
                      (genCharlierPoly μ n).eval (k : ℝ) * (genCharlierPoly μ n).eval (k : ℝ)) *
                      genCharlierWeight |μ| k / ‖z‖ ^ (n + 1) := by
                      rw [pow_succ]
                      gcongr
                _ = ((k : ℝ) ^ (2 * n) * genCharlierWeight |μ| k +
                      (genCharlierPoly μ n).eval (k : ℝ) * (genCharlierPoly μ n).eval (k : ℝ) *
                        genCharlierWeight |μ| k) / ‖z‖ ^ (n + 1) := by ring
        _ = (genCharlierMoment |μ| (2 * n) +
              genCharlierInner |μ| (genCharlierPoly μ n) (genCharlierPoly μ n)) /
              ‖z‖ ^ (n + 1) := by
              rw [tsum_div_const, (summable_pow_mul_genCharlierWeight |μ| (2 * n)).tsum_add
                (summable_eval_mul_eval_mul_genCharlierWeight |μ|
                  (genCharlierPoly μ n) (genCharlierPoly μ n)),
                ← genCharlierMoment_def, ← genCharlierInner_def]
    dsimp only [C0]
    calc
      1 / genCharlierMoment μ 0 *
          ‖∑' k : ℕ, ((Polynomial.eval (k : ℝ) (genCharlierPoly μ n) : ℝ) : ℂ) * (k : ℂ) ^ n *
            (genCharlierWeight μ k : ℂ) / (z ^ n * (z - (k : ℂ)))‖
        ≤ 1 / genCharlierMoment μ 0 *
            ((genCharlierMoment |μ| (2 * n) +
              genCharlierInner |μ| (genCharlierPoly μ n) (genCharlierPoly μ n)) /
              ‖z‖ ^ (n + 1)) := by gcongr
      _ = ((genCharlierMoment |μ| (2 * n) +
            genCharlierInner |μ| (genCharlierPoly μ n) (genCharlierPoly μ n)) /
            genCharlierMoment μ 0) / ‖z‖ ^ (n + 1) := by ring
  rw [jFractionConvergent_eq_div hμ n him]
  have hdiff : normalizedMarkovFunction μ z -
      (genCharlierSecondKindPoly μ n).aeval z / (genCharlierPoly μ n).aeval z =
      ((genCharlierPoly μ n).aeval z * normalizedMarkovFunction μ z -
        (genCharlierSecondKindPoly μ n).aeval z) / (genCharlierPoly μ n).aeval z := by
    field_simp [hP_ne]
  rw [hdiff, norm_div, Real.norm_of_nonneg (by positivity)]
  have hden_pos : 0 < (1 / 2 : ℝ) * ‖z‖ ^ n := by positivity
  have hC0_nonneg : 0 ≤ C0 := by
    have hmom_nn : 0 ≤ genCharlierMoment |μ| (2 * n) :=
      (genCharlierMoment_pos (abs_pos.mpr hμ.ne') (2 * n)).le
    have hinner_nn :
        0 ≤ genCharlierInner |μ| (genCharlierPoly μ n) (genCharlierPoly μ n) :=
      (genCharlierInner_self_pos (abs_pos.mpr hμ.ne') (genCharlierPoly_monic μ n).ne_zero).le
    dsimp only [C0]
    positivity
  have hnum_bd_nn : 0 ≤ C0 / ‖z‖ ^ (n + 1) := by positivity
  calc
    ‖(genCharlierPoly μ n).aeval z * normalizedMarkovFunction μ z -
        (genCharlierSecondKindPoly μ n).aeval z‖ / ‖(genCharlierPoly μ n).aeval z‖
      ≤ (C0 / ‖z‖ ^ (n + 1)) / ((1 / 2 : ℝ) * ‖z‖ ^ n) := by gcongr
    _ = (2 * C0) * (1 / ‖z‖ ^ (2 * n + 1)) := by
          have hpow : ‖z‖ ^ (2 * n + 1) = ‖z‖ ^ (n + 1) * ‖z‖ ^ n := by
            rw [← pow_add]
            congr 1
            omega
          rw [hpow]
          ring

/-! ### Convergence of the Jacobi continued fraction off `\mathbb{R}` -/

/-- Upper bound `\gamma_n(\mu) \le \mu` for all `n \ge 1` and `\mu > 0`, obtained by comparing
`h_n` with the shifted trial polynomial `Q(x) = x P_{n-1}(x - 1)`. -/
theorem gammaCoeff_le_param {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    gammaCoeff μ n ≤ μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let Q : ℝ[X] := X * (genCharlierPoly μ m).comp (X - C (1 : ℝ))
  have hsub1_deg : (X - C (1 : ℝ)).natDegree = 1 := natDegree_X_sub_C (1 : ℝ)
  have hcomp_mon : ((genCharlierPoly μ m).comp (X - C (1 : ℝ))).Monic :=
    (genCharlierPoly_monic μ m).comp (monic_X_sub_C (1 : ℝ)) (by omega)
  have hQ_mon : Q.Monic := monic_X.mul hcomp_mon
  have hQ_deg : Q.natDegree = m + 1 := by
    have hcomp_deg : ((genCharlierPoly μ m).comp (X - C (1 : ℝ))).natDegree = m := by
      rw [natDegree_comp, genCharlierPoly_natDegree, hsub1_deg, mul_one]
    rw [natDegree_X_mul hcomp_mon.ne_zero, hcomp_deg]
  have hdiff_deg : Q - genCharlierPoly μ (m + 1) = 0 ∨
      (Q - genCharlierPoly μ (m + 1)).natDegree < m + 1 := by
    by_cases h0 : Q - genCharlierPoly μ (m + 1) = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have hdeg_le : (Q - genCharlierPoly μ (m + 1)).natDegree ≤ m + 1 :=
        (natDegree_sub_le _ _).trans (max_le hQ_deg.le (genCharlierPoly_natDegree μ (m + 1)).le)
      refine lt_of_le_of_ne hdeg_le fun heq ↦ ?_
      have hc : (Q - genCharlierPoly μ (m + 1)).coeff (m + 1) = 0 := by
        rw [coeff_sub]
        have hc1 : Q.coeff (m + 1) = 1 := by
          have h := hQ_mon.coeff_natDegree
          rwa [hQ_deg] at h
        have hc2 : (genCharlierPoly μ (m + 1)).coeff (m + 1) = 1 := by
          have h := (genCharlierPoly_monic μ (m + 1)).coeff_natDegree
          rwa [genCharlierPoly_natDegree] at h
        rw [hc1, hc2, sub_self]
      have hlc : (Q - genCharlierPoly μ (m + 1)).leadingCoeff = 0 := by
        rw [leadingCoeff, heq, hc]
      exact leadingCoeff_ne_zero.mpr h0 hlc
  have horth : genCharlierInner μ (Q - genCharlierPoly μ (m + 1)) (genCharlierPoly μ (m + 1)) = 0 :=
    genCharlierInner_eq_zero_of_natDegree_lt hμ hdiff_deg
  have hQ_inner_ge : genCharlierNormSq μ (m + 1) ≤ genCharlierInner μ Q Q := by
    have hdec : Q = (Q - genCharlierPoly μ (m + 1)) + genCharlierPoly μ (m + 1) := by ring
    have hnonneg : 0 ≤ genCharlierInner μ (Q - genCharlierPoly μ (m + 1))
        (Q - genCharlierPoly μ (m + 1)) := by
      by_cases h0 : Q - genCharlierPoly μ (m + 1) = 0
      · simp [h0]
      · exact (genCharlierInner_self_pos hμ h0).le
    have hquad_eq : genCharlierInner μ Q Q =
        genCharlierInner μ (Q - genCharlierPoly μ (m + 1)) (Q - genCharlierPoly μ (m + 1)) +
          genCharlierNormSq μ (m + 1) := by
      conv_lhs => rw [hdec]
      rw [genCharlierInner_add_left, genCharlierInner_comm μ (Q - genCharlierPoly μ (m + 1)),
        genCharlierInner_add_left,
        genCharlierInner_comm μ (genCharlierPoly μ (m + 1))
          (Q - genCharlierPoly μ (m + 1) + genCharlierPoly μ (m + 1)),
        genCharlierInner_add_left,
        genCharlierInner_comm μ (genCharlierPoly μ (m + 1)) (Q - genCharlierPoly μ (m + 1)),
        horth, genCharlierInner_genCharlierPoly_self]
      ring
    linarith
  have hQ_inner_eq : genCharlierInner μ Q Q = μ * genCharlierNormSq μ m := by
    rw [genCharlierInner_def]
    have hshift := (summable_eval_mul_eval_mul_genCharlierWeight μ Q Q).hasSum
    have h0 : Q.eval ((0 : ℕ) : ℝ) * Q.eval ((0 : ℕ) : ℝ) * genCharlierWeight μ 0 = 0 := by
      simp [Q]
    have hsucc := (hasSum_nat_add_iff' 1).mpr hshift
    rw [Finset.sum_range_one, h0, sub_zero] at hsucc
    have hterm : ∀ k : ℕ,
        Q.eval ((k + 1 : ℕ) : ℝ) * Q.eval ((k + 1 : ℕ) : ℝ) * genCharlierWeight μ (k + 1) =
          μ * ((genCharlierPoly μ m).eval (k : ℝ) * (genCharlierPoly μ m).eval (k : ℝ) *
            genCharlierWeight μ k) := by
      intro k
      have hQeval : Q.eval ((k + 1 : ℕ) : ℝ) =
          (k + 1 : ℝ) * (genCharlierPoly μ m).eval (k : ℝ) := by
        simp [Q, eval_mul, eval_comp]
      rw [hQeval]
      calc
        ((k + 1 : ℝ) * (genCharlierPoly μ m).eval (k : ℝ)) *
            ((k + 1 : ℝ) * (genCharlierPoly μ m).eval (k : ℝ)) *
            genCharlierWeight μ (k + 1)
          = ((genCharlierPoly μ m).eval (k : ℝ) * (genCharlierPoly μ m).eval (k : ℝ)) *
              (((k + 1 : ℝ) ^ 2) * genCharlierWeight μ (k + 1)) := by ring
        _ = ((genCharlierPoly μ m).eval (k : ℝ) * (genCharlierPoly μ m).eval (k : ℝ)) *
              (μ * genCharlierWeight μ k) := by rw [succ_sq_mul_genCharlierWeight_succ]
        _ = μ * ((genCharlierPoly μ m).eval (k : ℝ) * (genCharlierPoly μ m).eval (k : ℝ) *
              genCharlierWeight μ k) := by ring
    have hright : HasSum
        (fun k : ℕ ↦ μ * ((genCharlierPoly μ m).eval (k : ℝ) * (genCharlierPoly μ m).eval (k : ℝ) *
          genCharlierWeight μ k))
        (μ * genCharlierNormSq μ m) := by
      rw [genCharlierNormSq_def, genCharlierInner_def]
      exact (summable_eval_mul_eval_mul_genCharlierWeight μ
        (genCharlierPoly μ m) (genCharlierPoly μ m)).hasSum.mul_left μ
    exact hsucc.unique (hright.congr_fun hterm)
  rw [gammaCoeff_succ, div_le_iff₀ (genCharlierNormSq_pos hμ m)]
  linarith

private lemma orthonormal_wronskian {z : ℂ} {p q : ℕ → ℂ} {β sg : ℕ → ℝ}
    (hp0 : p 0 = 1) (hq0 : q 0 = 0)
    (hq1 : (sg 0 : ℂ) * q 1 = 1)
    (hrec_p : ∀ j : ℕ, (sg (j + 1) : ℂ) * p (j + 2) =
      (z - (β (j + 1) : ℂ)) * p (j + 1) - (sg j : ℂ) * p j)
    (hrec_q : ∀ j : ℕ, (sg (j + 1) : ℂ) * q (j + 2) =
      (z - (β (j + 1) : ℂ)) * q (j + 1) - (sg j : ℂ) * q j) :
    ∀ n : ℕ, (sg n : ℂ) * (p (n + 1) * q n - q (n + 1) * p n) = -1
  | 0 => by
      rw [hp0, hq0, mul_zero, zero_sub, mul_one, mul_neg, hq1]
  | n + 1 => by
      have ih := orthonormal_wronskian hp0 hq0 hq1 hrec_p hrec_q n
      have h1 := hrec_p n
      have h2 := hrec_q n
      linear_combination (q (n + 1) * h1 - p (n + 1) * h2) + ih

private lemma orthonormal_christoffel_darboux_self {z : ℂ} {p : ℕ → ℂ} {β sg : ℕ → ℝ}
    (hp0 : p 0 = 1)
    (hp1 : (sg 0 : ℂ) * p 1 = z - (β 0 : ℂ))
    (hrec_p : ∀ j : ℕ, (sg (j + 1) : ℂ) * p (j + 2) =
      (z - (β (j + 1) : ℂ)) * p (j + 1) - (sg j : ℂ) * p j) :
    ∀ n : ℕ,
      (z - star z) * ∑ j ∈ Finset.range n, star (p j) * p j =
        if n = 0 then 0
        else (sg (n - 1) : ℂ) * (p n * star (p (n - 1)) - p (n - 1) * star (p n))
  | 0 => by simp
  | 1 => by
      simp only [Finset.range_one, Finset.sum_singleton, hp0, star_one, one_mul, mul_one,
        one_ne_zero, ↓reduceIte, Nat.sub_self]
      have h1 : star (p 1) * (sg 0 : ℂ) = star z - (β 0 : ℂ) := by
        have h := congrArg star hp1
        simpa [Complex.conj_ofReal, mul_comm] using h
      calc
        z - star z = (z - (β 0 : ℂ)) - (star z - (β 0 : ℂ)) := by ring
        _ = (sg 0 : ℂ) * p 1 - star (p 1) * (sg 0 : ℂ) := by rw [hp1, h1]
        _ = (sg 0 : ℂ) * (p 1 - star (p 1)) := by ring
  | n + 2 => by
      have ih := orthonormal_christoffel_darboux_self hp0 hp1 hrec_p (n + 1)
      have hne1 : n + 1 ≠ 0 := by omega
      have hne2 : n + 2 ≠ 0 := by omega
      simp only [hne1, hne2, ↓reduceIte, Nat.add_sub_cancel] at ih ⊢
      rw [Finset.sum_range_succ, mul_add, ih]
      have hzp : z * p (n + 1) =
          (sg (n + 1) : ℂ) * p (n + 2) + (β (n + 1) : ℂ) * p (n + 1) + (sg n : ℂ) * p n := by
        linear_combination -hrec_p n
      have hzp_star : star z * star (p (n + 1)) =
          (sg (n + 1) : ℂ) * star (p (n + 2)) + (β (n + 1) : ℂ) * star (p (n + 1)) +
            (sg n : ℂ) * star (p n) := by
        have h := congrArg star hzp
        simpa [Complex.conj_ofReal] using h
      calc
        (sg n : ℂ) * (p (n + 1) * star (p n) - p n * star (p (n + 1))) +
            (z - star z) * (star (p (n + 1)) * p (n + 1))
          = (sg n : ℂ) * (p (n + 1) * star (p n) - p n * star (p (n + 1))) +
              (z * p (n + 1)) * star (p (n + 1)) -
              (star z * star (p (n + 1))) * p (n + 1) := by ring
        _ = (sg (n + 1) : ℂ) * (p (n + 2) * star (p (n + 1)) - p (n + 1) * star (p (n + 2))) := by
              rw [hzp, hzp_star]
              ring

private lemma orthonormal_christoffel_darboux_mixed {z : ℂ} {p q : ℕ → ℂ} {β sg : ℕ → ℝ}
    (hp0 : p 0 = 1) (hq0 : q 0 = 0)
    (hq1 : (sg 0 : ℂ) * q 1 = 1)
    (hrec_p : ∀ j : ℕ, (sg (j + 1) : ℂ) * p (j + 2) =
      (z - (β (j + 1) : ℂ)) * p (j + 1) - (sg j : ℂ) * p j)
    (hrec_q : ∀ j : ℕ, (sg (j + 1) : ℂ) * q (j + 2) =
      (z - (β (j + 1) : ℂ)) * q (j + 1) - (sg j : ℂ) * q j) :
    ∀ n : ℕ,
      (z - star z) * ∑ j ∈ Finset.range n, star (p j) * q j =
        if n = 0 then 0
        else (sg (n - 1) : ℂ) * (q n * star (p (n - 1)) - q (n - 1) * star (p n)) - 1
  | 0 => by simp
  | 1 => by
      simp only [Finset.range_one, Finset.sum_singleton, hp0, hq0, star_one, mul_zero,
        one_ne_zero, ↓reduceIte, Nat.sub_self, mul_one, zero_mul, sub_zero, hq1, sub_self]
  | n + 2 => by
      have ih := orthonormal_christoffel_darboux_mixed hp0 hq0 hq1 hrec_p hrec_q (n + 1)
      have hne1 : n + 1 ≠ 0 := by omega
      have hne2 : n + 2 ≠ 0 := by omega
      simp only [hne1, hne2, ↓reduceIte, Nat.add_sub_cancel] at ih ⊢
      rw [Finset.sum_range_succ, mul_add, ih]
      have hzq : z * q (n + 1) =
          (sg (n + 1) : ℂ) * q (n + 2) + (β (n + 1) : ℂ) * q (n + 1) + (sg n : ℂ) * q n := by
        linear_combination -hrec_q n
      have hzp : z * p (n + 1) =
          (sg (n + 1) : ℂ) * p (n + 2) + (β (n + 1) : ℂ) * p (n + 1) + (sg n : ℂ) * p n := by
        linear_combination -hrec_p n
      have hzp_star : star z * star (p (n + 1)) =
          (sg (n + 1) : ℂ) * star (p (n + 2)) + (β (n + 1) : ℂ) * star (p (n + 1)) +
            (sg n : ℂ) * star (p n) := by
        have h := congrArg star hzp
        simpa [Complex.conj_ofReal] using h
      calc
        ((sg n : ℂ) * (q (n + 1) * star (p n) - q n * star (p (n + 1))) - 1) +
            (z - star z) * (star (p (n + 1)) * q (n + 1))
          = (sg n : ℂ) * (q (n + 1) * star (p n) - q n * star (p (n + 1))) - 1 +
              (z * q (n + 1)) * star (p (n + 1)) -
              (star z * star (p (n + 1))) * q (n + 1) := by ring
        _ = (sg (n + 1) : ℂ) * (q (n + 2) * star (p (n + 1)) - q (n + 1) * star (p (n + 2))) -
              1 := by
              rw [hzq, hzp_star]
              ring

private lemma orthonormal_weyl_circle {z : ℂ} (hz : z.im ≠ 0) {p q : ℕ → ℂ} {β sg : ℕ → ℝ}
    (hp0 : p 0 = 1) (hq0 : q 0 = 0)
    (hp1 : (sg 0 : ℂ) * p 1 = z - (β 0 : ℂ))
    (hq1 : (sg 0 : ℂ) * q 1 = 1)
    (hrec_p : ∀ j : ℕ, (sg (j + 1) : ℂ) * p (j + 2) =
      (z - (β (j + 1) : ℂ)) * p (j + 1) - (sg j : ℂ) * p j)
    (hrec_q : ∀ j : ℕ, (sg (j + 1) : ℂ) * q (j + 2) =
      (z - (β (j + 1) : ℂ)) * q (j + 1) - (sg j : ℂ) * q j)
    {n : ℕ} (hn : 1 ≤ n) (hpn : p n ≠ 0) :
    let A : ℝ := ∑ j ∈ Finset.range n, Complex.normSq (p j)
    let B : ℂ := (∑ j ∈ Finset.range n, star (p j) * q j) - Complex.I / (2 * (z.im : ℂ))
    let w : ℂ := q n / p n
    ‖(A : ℂ) * w - B‖ = 1 / (2 * |z.im|) := by
  intro A B w
  have hz_sub_star : z - star z = 2 * Complex.I * (z.im : ℂ) := by
    apply Complex.ext
    · simp
    · simp; ring
  have hA_cast : (A : ℂ) = ∑ j ∈ Finset.range n, star (p j) * p j := by
    dsimp only [A]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.normSq_eq_conj_mul_self]
    rfl
  have hcd_p := orthonormal_christoffel_darboux_self hp0 hp1 hrec_p n
  have hcd_pq := orthonormal_christoffel_darboux_mixed hp0 hq0 hq1 hrec_p hrec_q n
  have hwr := orthonormal_wronskian hp0 hq0 hq1 hrec_p hrec_q (n - 1)
  have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hn_eq] at hwr
  simp only [Nat.ne_of_gt hn, ↓reduceIte] at hcd_p hcd_pq
  have hmain : (2 * Complex.I * (z.im : ℂ)) * p n * ((A : ℂ) * w - B) = -star (p n) := by
    have hAw : p n * ((A : ℂ) * w) = (A : ℂ) * q n := by
      dsimp only [w]
      field_simp [hpn]
    have hI : (2 * Complex.I * (z.im : ℂ)) * (Complex.I / (2 * (z.im : ℂ))) = -1 := by
      have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
      field_simp [hy]
      norm_num [Complex.I_sq]
    calc
      (2 * Complex.I * (z.im : ℂ)) * p n * ((A : ℂ) * w - B)
        = (2 * Complex.I * (z.im : ℂ)) * (p n * ((A : ℂ) * w)) -
            (2 * Complex.I * (z.im : ℂ)) * B * p n := by ring
      _ = ((z - star z) * (A : ℂ)) * q n -
            ((z - star z) * ∑ j ∈ Finset.range n, star (p j) * q j) * p n +
            ((2 * Complex.I * (z.im : ℂ)) * (Complex.I / (2 * (z.im : ℂ)))) * p n := by
            rw [hAw, ← hz_sub_star]
            dsimp only [B]
            ring
      _ = (sg (n - 1) : ℂ) * (p n * star (p (n - 1)) - p (n - 1) * star (p n)) * q n -
            ((sg (n - 1) : ℂ) * (q n * star (p (n - 1)) - q (n - 1) * star (p n)) - 1) * p n +
            (-1) * p n := by
            rw [hA_cast, hcd_p, hcd_pq, hI]
      _ = star (p n) * ((sg (n - 1) : ℂ) * (p n * q (n - 1) - q n * p (n - 1))) := by ring
      _ = -star (p n) := by rw [hwr]; ring
  have hnorm := congrArg norm hmain
  simp only [norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_ofNat, mul_one, norm_star] at hnorm
  have hpn_pos : 0 < ‖p n‖ := norm_pos_iff.mpr hpn
  have hy_pos : 0 < 2 * |z.im| := by positivity
  rw [eq_div_iff hy_pos.ne']
  calc
    ‖(A : ℂ) * w - B‖ * (2 * |z.im|)
      = (2 * |z.im| * ‖p n‖ * ‖(A : ℂ) * w - B‖) / ‖p n‖ := by field_simp [hpn_pos.ne']
    _ = ‖p n‖ / ‖p n‖ := by rw [hnorm]
    _ = 1 := div_self hpn_pos.ne'

private lemma orthonormal_weyl_zero_at_convergent {z : ℂ} (hz : z.im ≠ 0) {p q : ℕ → ℂ}
    {β sg : ℕ → ℝ} (hp0 : p 0 = 1) (hq0 : q 0 = 0)
    (hp1 : (sg 0 : ℂ) * p 1 = z - (β 0 : ℂ)) (hq1 : (sg 0 : ℂ) * q 1 = 1)
    (hrec_p : ∀ j : ℕ, (sg (j + 1) : ℂ) * p (j + 2) =
      (z - (β (j + 1) : ℂ)) * p (j + 1) - (sg j : ℂ) * p j)
    (hrec_q : ∀ j : ℕ, (sg (j + 1) : ℂ) * q (j + 2) =
      (z - (β (j + 1) : ℂ)) * q (j + 1) - (sg j : ℂ) * q j)
    {n : ℕ} (hn : 1 ≤ n) (hpn : p n ≠ 0) :
    let w : ℂ := q n / p n
    (∑ j ∈ Finset.range n, Complex.normSq (p j * w - q j)) + w.im / z.im = 0 := by
  intro w
  let u : ℕ → ℂ := fun j ↦ p j * w - q j
  have hu0 : u 0 = w := by simp [u, hp0, hq0]
  have hun : u n = 0 := by
    simp only [u, w]
    field_simp [hpn]
    ring
  have hu1 : (sg 0 : ℂ) * u 1 = (z - (β 0 : ℂ)) * u 0 - 1 := by
    dsimp only [u]
    calc
      (sg 0 : ℂ) * (p 1 * w - q 1)
        = ((sg 0 : ℂ) * p 1) * w - (sg 0 : ℂ) * q 1 := by ring
      _ = (z - (β 0 : ℂ)) * (p 0 * w - q 0) - 1 := by rw [hp1, hq1, hp0, hq0]; ring
  have hrec_u : ∀ j : ℕ, (sg (j + 1) : ℂ) * u (j + 2) =
      (z - (β (j + 1) : ℂ)) * u (j + 1) - (sg j : ℂ) * u j := by
    intro j
    dsimp only [u]
    calc
      (sg (j + 1) : ℂ) * (p (j + 2) * w - q (j + 2))
        = ((sg (j + 1) : ℂ) * p (j + 2)) * w - ((sg (j + 1) : ℂ) * q (j + 2)) := by ring
      _ = ((z - (β (j + 1) : ℂ)) * p (j + 1) - (sg j : ℂ) * p j) * w -
            ((z - (β (j + 1) : ℂ)) * q (j + 1) - (sg j : ℂ) * q j) := by rw [hrec_p j, hrec_q j]
      _ = (z - (β (j + 1) : ℂ)) * (p (j + 1) * w - q (j + 1)) -
            (sg j : ℂ) * (p j * w - q j) := by ring
  have htel : ∀ m : ℕ,
      z.im * ∑ j ∈ Finset.range (m + 1), Complex.normSq (u j) =
        -w.im + sg m * (u (m + 1) * star (u m)).im := by
    intro m
    induction m with
    | zero =>
        rw [Finset.range_one, Finset.sum_singleton]
        have hzu0 : z * u 0 = (sg 0 : ℂ) * u 1 + (β 0 : ℂ) * u 0 + 1 := by
          linear_combination -hu1
        have him0 : (z * u 0 * star (u 0)).im = z.im * Complex.normSq (u 0) := by
          rw [mul_assoc, ← starRingEnd_apply, Complex.mul_conj', ← Complex.ofReal_pow,
            mul_im, ofReal_im, mul_zero, zero_add, ofReal_re, Complex.sq_norm]
        have him1 : ((sg 0 : ℂ) * u 1 * star (u 0)).im = sg 0 * (u 1 * star (u 0)).im := by
          simp only [mul_assoc, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        have him2 : ((β 0 : ℂ) * u 0 * star (u 0)).im = 0 := by
          rw [mul_assoc, ← starRingEnd_apply, Complex.mul_conj', ← Complex.ofReal_pow,
            ← Complex.ofReal_mul, ofReal_im]
        have him3 : (1 * star (u 0)).im = -w.im := by
          rw [one_mul, hu0, ← starRingEnd_apply, conj_im]
        have hsum_im := congrArg Complex.im (congrArg (· * star (u 0)) hzu0)
        rw [add_mul, add_mul, add_im, add_im, him0, him1, him2, him3] at hsum_im
        linarith
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have hzu : z * u (m + 1) =
            (sg (m + 1) : ℂ) * u (m + 2) + (β (m + 1) : ℂ) * u (m + 1) + (sg m : ℂ) * u m := by
          linear_combination -hrec_u m
        have him0 : (z * u (m + 1) * star (u (m + 1))).im =
            z.im * Complex.normSq (u (m + 1)) := by
          rw [mul_assoc, ← starRingEnd_apply, Complex.mul_conj', ← Complex.ofReal_pow,
            mul_im, ofReal_im, mul_zero, zero_add, ofReal_re, Complex.sq_norm]
        have him1 : ((sg (m + 1) : ℂ) * u (m + 2) * star (u (m + 1))).im =
            sg (m + 1) * (u (m + 2) * star (u (m + 1))).im := by
          simp only [mul_assoc, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        have him2 : ((β (m + 1) : ℂ) * u (m + 1) * star (u (m + 1))).im = 0 := by
          rw [mul_assoc, ← starRingEnd_apply, Complex.mul_conj', ← Complex.ofReal_pow,
            ← Complex.ofReal_mul, ofReal_im]
        have him3 : ((sg m : ℂ) * u m * star (u (m + 1))).im =
            -(sg m * (u (m + 1) * star (u m)).im) := by
          have hconj : star (u (m + 1) * star (u m)) = u m * star (u (m + 1)) := by
            simp [mul_comm]
          have him_c : (u m * star (u (m + 1))).im = -(u (m + 1) * star (u m)).im := by
            rw [← hconj, ← starRingEnd_apply, conj_im]
          simp only [mul_assoc, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, him_c]
          ring
        have hsum_im := congrArg Complex.im (congrArg (· * star (u (m + 1))) hzu)
        rw [add_mul, add_mul, add_im, add_im, him0, him1, him2, him3] at hsum_im
        linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm := htel m
  rw [hun, zero_mul, zero_im, mul_zero, add_zero] at hm
  rw [Nat.succ_eq_add_one, add_eq_zero_iff_eq_neg, ← neg_div, eq_div_iff hz]
  linarith

private lemma quadratic_form_sub_at_zero_bound {A : ℝ} {B : ℂ} {C : ℝ} {z₀ z₁ : ℂ}
    (hA : 0 < A)
    (hw₀ : A * Complex.normSq z₀ - 2 * (z₀ * star B).re + C = 0)
    (hw : A * Complex.normSq z₁ - 2 * (z₁ * star B).re + C ≤ 0) :
    ‖z₁ - z₀‖ ≤ 2 * ‖(A : ℂ) * z₀ - B‖ / A := by
  have hdiff : A * Complex.normSq (z₁ - z₀) +
      2 * ((z₁ - z₀) * star ((A : ℂ) * z₀ - B)).re ≤ 0 := by
    have halg : A * Complex.normSq z₁ - 2 * (z₁ * star B).re + C -
        (A * Complex.normSq z₀ - 2 * (z₀ * star B).re + C) =
        A * Complex.normSq (z₁ - z₀) +
          2 * ((z₁ - z₀) * star ((A : ℂ) * z₀ - B)).re := by
      simp only [star_sub, star_mul, Complex.star_def, Complex.normSq_apply, sub_re, sub_im,
        mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
      ring
    linarith
  have hcs : -2 * (‖z₁ - z₀‖ * ‖(A : ℂ) * z₀ - B‖) ≤
      2 * ((z₁ - z₀) * star ((A : ℂ) * z₀ - B)).re := by
    have h1 := Complex.abs_re_le_norm ((z₁ - z₀) * star ((A : ℂ) * z₀ - B))
    rw [norm_mul, norm_star] at h1
    have h2 := (abs_le.mp h1).1
    linarith
  have hsq : A * ‖z₁ - z₀‖ ^ 2 ≤ 2 * ‖z₁ - z₀‖ * ‖(A : ℂ) * z₀ - B‖ := by
    rw [Complex.sq_norm]
    linarith
  by_cases h0 : ‖z₁ - z₀‖ = 0
  · rw [h0]
    positivity
  · have hpos : 0 < ‖z₁ - z₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [le_div_iff₀ hA]
    nlinarith

private lemma sq_sum_le_card_mul_sum_sq (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hpair : 2 * ∑ i ∈ s, ∑ j ∈ s, f i * f j ≤
      ∑ i ∈ s, ∑ j ∈ s, (f i ^ 2 + f j ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    nlinarith [sq_nonneg (f i - f j)]
  have hsq : (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, f i * f j := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hrhs : ∑ i ∈ s, ∑ j ∈ s, (f i ^ 2 + f j ^ 2) =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

/-- Convergence of the Jacobi continued fraction `J_n(z) \to \widehat{m}(z)` for every
`z \in \mathbb{C} \setminus \mathbb{R}` and `\mu > 0`. -/
theorem tendsto_jFractionConvergent {μ : ℝ} (hμ : 0 < μ) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n ↦ jFractionConvergent μ n z) atTop (𝓝 (normalizedMarkovFunction μ z)) := by
  have hz_nat : ∀ k : ℕ, z ≠ (k : ℂ) := by
    intro k hzk
    exact hz (by simpa using congrArg Complex.im hzk)
  have hM0_pos : 0 < genCharlierMoment μ 0 := genCharlierMoment_zero_pos hμ
  let s : ℕ → ℝ := fun j ↦ Real.sqrt (genCharlierNormSq μ j / genCharlierMoment μ 0)
  have hs_pos : ∀ j : ℕ, 0 < s j := fun j ↦
    Real.sqrt_pos.mpr (div_pos (genCharlierNormSq_pos hμ j) hM0_pos)
  have hs0 : s 0 = 1 := by
    have hh0 : genCharlierNormSq μ 0 = genCharlierMoment μ 0 := by
      simpa [genCharlierNormSq_def] using genCharlierInner_X_pow μ 0 0
    simp [s, hh0, hM0_pos.ne']
  let sg : ℕ → ℝ := fun j ↦ Real.sqrt (gammaCoeff μ (j + 1))
  have hsg_ratio : ∀ j : ℕ, s (j + 1) = sg j * s j := by
    intro j
    dsimp only [s, sg]
    rw [← Real.sqrt_mul (gammaCoeff_pos hμ (by omega)).le, gammaCoeff_succ]
    congr 1
    have hj : genCharlierNormSq μ j ≠ 0 := (genCharlierNormSq_pos hμ j).ne'
    field_simp [hj]
  let p : ℕ → ℂ := fun j ↦ (genCharlierPoly μ j).aeval z / (s j : ℂ)
  let q : ℕ → ℂ := fun j ↦ (genCharlierSecondKindPoly μ j).aeval z / (s j : ℂ)
  have hp0 : p 0 = 1 := by simp [p, hs0]
  have hq0 : q 0 = 0 := by simp [q]
  have hp1 : (sg 0 : ℂ) * p 1 = z - (betaCoeff μ 0 : ℂ) := by
    have hP1 : genCharlierPoly μ 1 = X - C (betaCoeff μ 0) := by
      have hrec := three_term_recurrence hμ 0
      simp only [genCharlierPoly_zero, mul_one, gammaCoeff_zero, C_0, zero_mul, add_zero] at hrec
      exact eq_sub_of_add_eq hrec.symm
    have hs1 : s 1 = sg 0 := by simpa [hs0] using hsg_ratio 0
    have hsg0_ne : (sg 0 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (gammaCoeff_pos hμ (by omega))).ne'
    simp only [p, hP1, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap, hs1]
    field_simp [hsg0_ne]
  have hq1 : (sg 0 : ℂ) * q 1 = 1 := by
    have hs1 : s 1 = sg 0 := by simpa [hs0] using hsg_ratio 0
    have hsg0_ne : (sg 0 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (gammaCoeff_pos hμ (by omega))).ne'
    simp only [q, genCharlierSecondKindPoly_one, map_one, hs1]
    field_simp [hsg0_ne]
  have hrec_p : ∀ j : ℕ, (sg (j + 1) : ℂ) * p (j + 2) =
      (z - (betaCoeff μ (j + 1) : ℂ)) * p (j + 1) - (sg j : ℂ) * p j := by
    intro j
    have hrec := congrArg (Polynomial.aeval z) (three_term_recurrence hμ (j + 1))
    simp only [map_mul, aeval_X, map_add, aeval_C, Complex.coe_algebraMap,
      Nat.add_sub_cancel] at hrec
    have hsj_ne : (s j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos j).ne'
    have hsgj_ne : (sg j : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (gammaCoeff_pos hμ (by omega))).ne'
    have hsgj1_ne : (sg (j + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (gammaCoeff_pos hμ (by omega))).ne'
    have hsgj_sq : (sg j : ℂ) ^ 2 = (gammaCoeff μ (j + 1) : ℂ) := by
      dsimp only [sg]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (gammaCoeff_pos hμ (by omega)).le]
    dsimp only [p]
    rw [hsg_ratio (j + 1), hsg_ratio j]
    push_cast
    field_simp [hsj_ne, hsgj_ne, hsgj1_ne]
    linear_combination -hrec + (genCharlierPoly μ j).aeval z * hsgj_sq
  have hrec_q : ∀ j : ℕ, (sg (j + 1) : ℂ) * q (j + 2) =
      (z - (betaCoeff μ (j + 1) : ℂ)) * q (j + 1) - (sg j : ℂ) * q j := by
    intro j
    have hrec := congrArg (Polynomial.aeval z) (genCharlierSecondKindPoly_succ_succ μ j)
    simp only [map_sub, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap] at hrec
    have hsj_ne : (s j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos j).ne'
    have hsgj_ne : (sg j : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (gammaCoeff_pos hμ (by omega))).ne'
    have hsgj1_ne : (sg (j + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (gammaCoeff_pos hμ (by omega))).ne'
    have hsgj_sq : (sg j : ℂ) ^ 2 = (gammaCoeff μ (j + 1) : ℂ) := by
      dsimp only [sg]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (gammaCoeff_pos hμ (by omega)).le]
    dsimp only [q]
    rw [hsg_ratio (j + 1), hsg_ratio j]
    push_cast
    field_simp [hsj_ne, hsgj_ne, hsgj1_ne]
    linear_combination hrec + (genCharlierSecondKindPoly μ j).aeval z * hsgj_sq
  let c : ℕ → ℂ := fun j ↦ p j * normalizedMarkovFunction μ z - q j
  have hc_tsum : ∀ j : ℕ, c j =
      ∑' k : ℕ, (((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j : ℝ) : ℂ)) *
        (1 / (z - (k : ℂ))) * ((genCharlierWeight μ k / genCharlierMoment μ 0 : ℝ) : ℂ) := by
    intro j
    have hst := aeval_genCharlierPoly_mul_normalizedMarkovFunction_sub_secondKindPoly_eq hμ j hz_nat
    have hsj_ne : (s j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos j).ne'
    have hM0_ne : (genCharlierMoment μ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM0_pos.ne'
    have hmul : (genCharlierPoly μ j).aeval z / (s j : ℂ) * normalizedMarkovFunction μ z -
        (genCharlierSecondKindPoly μ j).aeval z / (s j : ℂ) =
      ((genCharlierPoly μ j).aeval z * normalizedMarkovFunction μ z -
        (genCharlierSecondKindPoly μ j).aeval z) / (s j : ℂ) := by ring
    dsimp only [c, p, q]
    rw [hmul, hst, div_eq_mul_inv, mul_right_comm, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    push_cast
    field_simp [hsj_ne, hM0_ne]
  have hbessel : ∀ n : ℕ,
      (∑ j ∈ Finset.range n, Complex.normSq (c j)) +
        (normalizedMarkovFunction μ z).im / z.im ≤ 0 := by
    intro n
    let ρ₀ : ℕ → ℝ := fun k ↦ genCharlierWeight μ k / genCharlierMoment μ 0
    have hρ₀_nonneg : ∀ k : ℕ, 0 ≤ ρ₀ k := fun k ↦
      div_nonneg (genCharlierWeight_nonneg hμ.le k) hM0_pos.le
    let f : ℕ → ℂ := fun k ↦ 1 / (z - (k : ℂ))
    let g : ℕ → ℂ := fun k ↦
      ∑ j ∈ Finset.range n, c j * (((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j : ℝ) : ℂ))
    have hsum_f2 : Summable fun k : ℕ ↦ Complex.normSq (f k) * ρ₀ k := by
      have hbd : ∀ k : ℕ, Complex.normSq (f k) * ρ₀ k ≤ (1 / z.im ^ 2) * ρ₀ k := by
        intro k
        have hfk : Complex.normSq (f k) ≤ 1 / z.im ^ 2 := by
          dsimp only [f]
          rw [one_div, Complex.normSq_inv, Complex.normSq_apply]
          simp only [sub_re, natCast_re, sub_im, natCast_im, sub_zero]
          have hy2 : 0 < z.im ^ 2 := sq_pos_of_ne_zero hz
          rw [one_div, inv_le_inv₀ (by nlinarith [sq_nonneg (z.re - (k : ℝ))]) hy2]
          nlinarith [sq_nonneg (z.re - (k : ℝ))]
        have := hρ₀_nonneg k
        gcongr
      exact Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (Complex.normSq_nonneg _) (hρ₀_nonneg k)) hbd
        (((summable_pow_mul_genCharlierWeight μ 0).div_const (genCharlierMoment μ 0)).mul_left
          (1 / z.im ^ 2) |>.congr fun k ↦ by
          simp only [pow_zero, one_mul, ρ₀])
    have hsum_g2 : Summable fun k : ℕ ↦ Complex.normSq (g k) * ρ₀ k := by
      have hbd : ∀ k : ℕ, Complex.normSq (g k) * ρ₀ k ≤
          (n : ℝ) * ∑ j ∈ Finset.range n,
            Complex.normSq (c j) *
              (((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j) ^ 2) * ρ₀ k) := by
        intro k
        have hsq : Complex.normSq (g k) ≤
            (n : ℝ) * ∑ j ∈ Finset.range n,
              Complex.normSq (c j) *
                ((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j) ^ 2) := by
          rw [← Complex.sq_norm]
          calc
            ‖g k‖ ^ 2 ≤ (∑ j ∈ Finset.range n,
                ‖c j * (((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j : ℝ) : ℂ))‖) ^ 2 := by
                gcongr
                exact norm_sum_le _ _
            _ ≤ (n : ℝ) * ∑ j ∈ Finset.range n,
                ‖c j * (((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j : ℝ) : ℂ))‖ ^ 2 := by
                  simpa using sq_sum_le_card_mul_sum_sq (Finset.range n) (fun j ↦
                    ‖c j * (((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j : ℝ) : ℂ))‖)
            _ = (n : ℝ) * ∑ j ∈ Finset.range n,
                Complex.normSq (c j) *
                  ((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j) ^ 2) := by
                  congr 1
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [norm_mul, mul_pow, Complex.sq_norm, Complex.norm_real, Real.norm_eq_abs,
                    sq_abs]
        have := hρ₀_nonneg k
        calc
          Complex.normSq (g k) * ρ₀ k
            ≤ ((n : ℝ) * ∑ j ∈ Finset.range n,
                Complex.normSq (c j) *
                  ((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j) ^ 2)) * ρ₀ k := by
                gcongr
          _ = (n : ℝ) * ∑ j ∈ Finset.range n,
                Complex.normSq (c j) *
                  (((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j) ^ 2) * ρ₀ k) := by
                rw [mul_assoc, Finset.sum_mul]
                congr 1
                refine Finset.sum_congr rfl fun j _ ↦ by ring
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (Complex.normSq_nonneg _) (hρ₀_nonneg k)) hbd ?_
      refine (summable_sum fun j _ ↦ ?_).mul_left _
      have hs := ((summable_eval_mul_eval_mul_genCharlierWeight μ
        (genCharlierPoly μ j) (genCharlierPoly μ j)).div_const
        (s j ^ 2 * genCharlierMoment μ 0)).mul_left (Complex.normSq (c j))
      refine hs.congr fun k ↦ ?_
      dsimp only [ρ₀]
      ring
    have horth_on : ∀ i j : ℕ,
        (∑' k : ℕ, ((Polynomial.eval (k : ℝ) (genCharlierPoly μ i) / s i) *
          ((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j)) * ρ₀ k)) =
          if i = j then 1 else 0 := by
      intro i j
      have heq : (∑' k : ℕ, ((Polynomial.eval (k : ℝ) (genCharlierPoly μ i) / s i) *
            ((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j)) * ρ₀ k)) =
          genCharlierInner μ (genCharlierPoly μ i) (genCharlierPoly μ j) /
            (s i * s j * genCharlierMoment μ 0) := by
        rw [genCharlierInner_def, ← tsum_div_const]
        congr 1 with k
        dsimp only [ρ₀]
        ring
      rw [heq, genCharlierInner_genCharlierPoly hμ i j]
      split_ifs with hij
      · subst hij
        have hsi2 : s i * s i * genCharlierMoment μ 0 = genCharlierNormSq μ i := by
          dsimp only [s]
          rw [← Real.sqrt_mul (div_nonneg (genCharlierNormSq_pos hμ i).le hM0_pos.le),
            Real.sqrt_mul_self (div_nonneg (genCharlierNormSq_pos hμ i).le hM0_pos.le)]
          field_simp [hM0_pos.ne']
        rw [hsi2, div_self (genCharlierNormSq_pos hμ i).ne']
      · simp
    have hnorm_g2 : (∑' k : ℕ, Complex.normSq (g k) * ρ₀ k) =
        ∑ j ∈ Finset.range n, Complex.normSq (c j) := by
      have hexp : ∀ k : ℕ, Complex.normSq (g k) * ρ₀ k =
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (c i * star (c j)).re *
              (((Polynomial.eval (k : ℝ) (genCharlierPoly μ i) / s i) *
                ((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j)) * ρ₀ k)) := by
        intro k
        dsimp only [g]
        have h1 : (Complex.normSq (∑ i ∈ Finset.range n,
              c i * (((Polynomial.eval (k : ℝ) (genCharlierPoly μ i) / s i : ℝ) : ℂ))) : ℂ) =
            ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
              (c i * star (c j)) *
                ((((Polynomial.eval (k : ℝ) (genCharlierPoly μ i) / s i) *
                  ((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j)) : ℝ) : ℂ)) := by
          rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul, Finset.sum_comm]
          have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r ↦ Complex.conj_ofReal r
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [starRingEnd_apply, star_mul, hstar_real]
          push_cast
          ring
        have h2 := congrArg Complex.re h1
        simp only [Complex.ofReal_re, Complex.re_sum] at h2
        rw [h2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          ring
      have hsum_ij : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
          Summable fun k : ℕ ↦ (c i * star (c j)).re *
            (((Polynomial.eval (k : ℝ) (genCharlierPoly μ i) / s i) *
              ((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j)) * ρ₀ k)) := by
        intro i _ j _
        have hs := ((summable_eval_mul_eval_mul_genCharlierWeight μ
          (genCharlierPoly μ i) (genCharlierPoly μ j)).div_const
          (s i * s j * genCharlierMoment μ 0)).mul_left ((c i * star (c j)).re)
        refine hs.congr fun k ↦ ?_
        dsimp only [ρ₀]
        ring
      simp_rw [hexp]
      rw [Summable.tsum_finsetSum fun i hi ↦ summable_sum fun j hj ↦ hsum_ij i hi j hj]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Summable.tsum_finsetSum fun j hj ↦ hsum_ij i hi j hj, Finset.sum_eq_single i]
      · rw [tsum_mul_left, horth_on i i]
        simp only [↓reduceIte, mul_one]
        have : c i * star (c i) = (Complex.normSq (c i) : ℂ) := by
          rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply, mul_comm]
        rw [this, Complex.ofReal_re]
      · intro j hj hji
        rw [tsum_mul_left, horth_on i j, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hji),
          mul_zero]
      · intro hi_not
        exact absurd hi hi_not
    have hmaj_j : ∀ j : ℕ, Summable fun k : ℕ ↦
        ‖c j‖ * ((1 / |z.im|) *
          (|Polynomial.eval (k : ℝ) (genCharlierPoly μ j)| / s j * ρ₀ k)) := by
      intro j
      have hs := summable_eval_mul_eval_mul_genCharlierWeight μ
        (genCharlierPoly μ j) (genCharlierPoly μ j)
      refine ((Summable.of_nonneg_of_le (fun k ↦ by
        have := hρ₀_nonneg k; have := hs_pos j; positivity) (fun k ↦ ?_)
        (((summable_pow_mul_genCharlierWeight μ 0).add hs).div_const
          (s j * genCharlierMoment μ 0))).mul_left _).mul_left _
      have hw := genCharlierWeight_nonneg hμ.le k
      have hsq : |Polynomial.eval (k : ℝ) (genCharlierPoly μ j)| ≤
          1 + Polynomial.eval (k : ℝ) (genCharlierPoly μ j) *
            Polynomial.eval (k : ℝ) (genCharlierPoly μ j) := by
        nlinarith [abs_nonneg (Polynomial.eval (k : ℝ) (genCharlierPoly μ j)),
          sq_abs (Polynomial.eval (k : ℝ) (genCharlierPoly μ j))]
      dsimp only [ρ₀]
      have := hs_pos j
      calc
        |Polynomial.eval (k : ℝ) (genCharlierPoly μ j)| / s j *
            (genCharlierWeight μ k / genCharlierMoment μ 0)
          ≤ (1 + Polynomial.eval (k : ℝ) (genCharlierPoly μ j) *
              Polynomial.eval (k : ℝ) (genCharlierPoly μ j)) / s j *
              (genCharlierWeight μ k / genCharlierMoment μ 0) := by gcongr
        _ = ((k : ℝ) ^ 0 * genCharlierWeight μ k +
              Polynomial.eval (k : ℝ) (genCharlierPoly μ j) *
                Polynomial.eval (k : ℝ) (genCharlierPoly μ j) *
                genCharlierWeight μ k) / (s j * genCharlierMoment μ 0) := by
              simp only [pow_zero, one_mul]
              ring
    have hbd_j : ∀ j k : ℕ,
        ‖star (c j) * (f k *
          (((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j : ℝ) : ℂ)) * (ρ₀ k : ℂ))‖ ≤
        ‖c j‖ * ((1 / |z.im|) *
          (|Polynomial.eval (k : ℝ) (genCharlierPoly μ j)| / s j * ρ₀ k)) := by
      intro j k
      have hfk : ‖f k‖ ≤ 1 / |z.im| := by
        dsimp only [f]
        rw [norm_div, norm_one]
        have hy_pos : 0 < |z.im| := abs_pos.mpr hz
        have hle : |z.im| ≤ ‖z - (k : ℂ)‖ := by
          have := Complex.abs_im_le_norm (z - (k : ℂ))
          simpa using this
        exact one_div_le_one_div_of_le hy_pos hle
      rw [norm_mul, norm_mul, norm_mul, norm_star,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (hρ₀_nonneg k), abs_div, abs_of_pos (hs_pos j), mul_assoc]
      have := hρ₀_nonneg k
      have := hs_pos j
      gcongr
    have hexp_fg_re : ∀ k : ℕ, (f k * star (g k)).re * ρ₀ k =
        ∑ j ∈ Finset.range n,
          (star (c j) * (f k *
            (((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j : ℝ) : ℂ)) *
            (ρ₀ k : ℂ))).re := by
      intro k
      dsimp only [g]
      have h1 : f k * star (∑ j ∈ Finset.range n,
            c j * (((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j : ℝ) : ℂ))) *
            (ρ₀ k : ℂ) =
          ∑ j ∈ Finset.range n,
            star (c j) * (f k *
              (((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j : ℝ) : ℂ)) *
              (ρ₀ k : ℂ)) := by
        rw [star_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
        ring
      have h2 := congrArg Complex.re h1
      simpa [Complex.mul_re, Complex.re_sum] using h2
    have hsum_j : ∀ j ∈ Finset.range n,
        Summable fun k : ℕ ↦
          (star (c j) * (f k *
            (((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j : ℝ) : ℂ)) *
            (ρ₀ k : ℂ))).re :=
      fun j _ ↦ Complex.reCLM.summable (Summable.of_norm_bounded (hmaj_j j) (hbd_j j))
    have hinner_fg : (∑' k : ℕ, (f k * star (g k)).re * ρ₀ k) =
        ∑ j ∈ Finset.range n, Complex.normSq (c j) := by
      simp_rw [hexp_fg_re]
      rw [Summable.tsum_finsetSum hsum_j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcomplex : (∑' k : ℕ, star (c j) * (f k *
            (((Polynomial.eval (k : ℝ) (genCharlierPoly μ j) / s j : ℝ) : ℂ)) * (ρ₀ k : ℂ))) =
          star (c j) * c j := by
        rw [tsum_mul_left, hc_tsum j]
        congr 1
        refine tsum_congr fun k ↦ ?_
        dsimp only [f, ρ₀]
        ring
      have hre := congrArg Complex.re hcomplex
      rw [← Complex.reCLM_apply,
        Complex.reCLM.map_tsum (Summable.of_norm_bounded (hmaj_j j) (hbd_j j))] at hre
      simp only [Complex.reCLM_apply] at hre
      rw [hre]
      have : star (c j) * c j = (Complex.normSq (c j) : ℂ) := by
        rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
      rw [this, Complex.ofReal_re]
    have hsum_fg_re : Summable fun k : ℕ ↦ (f k * star (g k)).re * ρ₀ k := by
      simp_rw [hexp_fg_re]
      exact summable_sum hsum_j
    have hnonneg : 0 ≤ ∑' k : ℕ, Complex.normSq (f k - g k) * ρ₀ k :=
      tsum_nonneg fun k ↦ mul_nonneg (Complex.normSq_nonneg _) (hρ₀_nonneg k)
    have hsplit_fg : (∑' k : ℕ, Complex.normSq (f k - g k) * ρ₀ k) =
        (∑' k : ℕ, Complex.normSq (f k) * ρ₀ k) -
          2 * (∑' k : ℕ, (f k * star (g k)).re * ρ₀ k) +
          (∑' k : ℕ, Complex.normSq (g k) * ρ₀ k) := by
      have hexp_fg : ∀ k : ℕ, Complex.normSq (f k - g k) * ρ₀ k =
          Complex.normSq (f k) * ρ₀ k - 2 * ((f k * star (g k)).re * ρ₀ k) +
            Complex.normSq (g k) * ρ₀ k := by
        intro k
        simp only [Complex.normSq_apply, sub_re, sub_im, mul_re, Complex.star_def, conj_re,
          conj_im]
        ring
      simp_rw [hexp_fg]
      rw [(hsum_f2.sub (hsum_fg_re.mul_left 2)).tsum_add hsum_g2,
        hsum_f2.tsum_sub (hsum_fg_re.mul_left 2), tsum_mul_left]
    have hm_im : (normalizedMarkovFunction μ z).im / z.im =
        -(∑' k : ℕ, Complex.normSq (f k) * ρ₀ k) := by
      rw [normalizedMarkovFunction_eq_tsum, ← Complex.imCLM_apply, Complex.imCLM.map_tsum]
      · simp only [Complex.imCLM_apply]
        have hrhs : -(∑' k : ℕ, Complex.normSq (f k) * ρ₀ k) * z.im =
            ∑' k : ℕ, -(Complex.normSq (f k) * ρ₀ k * z.im) := by
          rw [neg_mul, ← tsum_mul_right, ← tsum_neg]
        rw [div_eq_iff hz, hrhs]
        refine tsum_congr fun k ↦ ?_
        dsimp only [f, ρ₀]
        rw [div_eq_mul_inv, one_div, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
          inv_im, Complex.normSq_inv]
        simp only [sub_im, natCast_im, sub_zero]
        ring
      · refine Summable.of_norm_bounded (g := fun k : ℕ ↦ (1 / |z.im|) * ρ₀ k)
          (((summable_pow_mul_genCharlierWeight μ 0).div_const (genCharlierMoment μ 0)).mul_left
            (1 / |z.im|) |>.congr fun k ↦ by
            simp only [pow_zero, one_mul, ρ₀]) fun k ↦ ?_
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hρ₀_nonneg k)]
        have hy_pos : 0 < |z.im| := abs_pos.mpr hz
        have hle : |z.im| ≤ ‖z - (k : ℂ)‖ := by
          have := Complex.abs_im_le_norm (z - (k : ℂ))
          simpa using this
        calc
          ρ₀ k / ‖z - (k : ℂ)‖ ≤ ρ₀ k / |z.im| :=
            div_le_div_of_nonneg_left (hρ₀_nonneg k) hy_pos hle
          _ = (1 / |z.im|) * ρ₀ k := by ring
    linarith
  let A : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, Complex.normSq (p j)
  have hA_tendsto : Tendsto A atTop atTop := by
    let B₀ : ℝ := -(normalizedMarkovFunction μ z).im / z.im
    have hB₀_nonneg : 0 ≤ B₀ := by
      have hb0 := hbessel 0
      simp only [Finset.range_zero, Finset.sum_empty, zero_add] at hb0
      dsimp only [B₀]
      rw [neg_div]
      linarith
    have hwr_step : ∀ j : ℕ,
        4 ≤ (1 + μ) * (Complex.normSq (p (j + 1)) + Complex.normSq (q j) +
          Complex.normSq (q (j + 1)) + Complex.normSq (p j)) := by
      intro j
      have hwr := orthonormal_wronskian hp0 hq0 hq1 hrec_p hrec_q j
      have hsg_j : sg j ^ 2 ≤ μ := by
        dsimp only [sg]
        rw [Real.sq_sqrt (gammaCoeff_pos hμ (by omega)).le]
        exact gammaCoeff_le_param hμ (by omega)
      have hnorm_wr : 1 = |sg j| * ‖p (j + 1) * q j - q (j + 1) * p j‖ := by
        have h1 := congrArg norm hwr
        simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using h1.symm
      have hdiff_le : ‖p (j + 1) * q j - q (j + 1) * p j‖ ≤
          ‖p (j + 1)‖ * ‖q j‖ + ‖q (j + 1)‖ * ‖p j‖ := by
        calc
          ‖p (j + 1) * q j - q (j + 1) * p j‖
            ≤ ‖p (j + 1) * q j‖ + ‖q (j + 1) * p j‖ := norm_sub_le _ _
          _ = ‖p (j + 1)‖ * ‖q j‖ + ‖q (j + 1)‖ * ‖p j‖ := by rw [norm_mul, norm_mul]
      have h1 : 2 * |sg j| ≤ 1 + μ := by
        have : 2 * |sg j| ≤ 1 + sg j ^ 2 := by nlinarith [sq_abs (sg j), sq_nonneg (1 - |sg j|)]
        linarith
      have h2 : 2 * (‖p (j + 1)‖ * ‖q j‖ + ‖q (j + 1)‖ * ‖p j‖) ≤
          Complex.normSq (p (j + 1)) + Complex.normSq (q j) +
            Complex.normSq (q (j + 1)) + Complex.normSq (p j) := by
        rw [← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm]
        nlinarith [sq_nonneg (‖p (j + 1)‖ - ‖q j‖), sq_nonneg (‖q (j + 1)‖ - ‖p j‖)]
      have h3 : 2 ≤ (1 + μ) * (‖p (j + 1)‖ * ‖q j‖ + ‖q (j + 1)‖ * ‖p j‖) := by
        calc
          2 = (2 * |sg j|) * ‖p (j + 1) * q j - q (j + 1) * p j‖ := by
              conv_lhs => rw [show (2 : ℝ) = 2 * 1 by ring, hnorm_wr]
              ring
          _ ≤ (1 + μ) * (‖p (j + 1)‖ * ‖q j‖ + ‖q (j + 1)‖ * ‖p j‖) := by
              have : 0 ≤ ‖p (j + 1) * q j - q (j + 1) * p j‖ := norm_nonneg _
              have : 0 ≤ 1 + μ := by linarith
              exact mul_le_mul h1 hdiff_le (norm_nonneg _) (by linarith)
      have h1mu : 0 ≤ 1 + μ := by linarith
      nlinarith
    have hq_sq : ∀ j : ℕ, Complex.normSq (q j) ≤
        2 * (Complex.normSq (normalizedMarkovFunction μ z) * Complex.normSq (p j) +
          Complex.normSq (c j)) := by
      intro j
      have hq_eq : q j = p j * normalizedMarkovFunction μ z - c j := by
        dsimp only [c]
        ring
      have hnorm_q : ‖q j‖ ≤ ‖p j‖ * ‖normalizedMarkovFunction μ z‖ + ‖c j‖ := by
        rw [hq_eq]
        calc
          ‖p j * normalizedMarkovFunction μ z - c j‖
            ≤ ‖p j * normalizedMarkovFunction μ z‖ + ‖c j‖ := norm_sub_le _ _
          _ = ‖p j‖ * ‖normalizedMarkovFunction μ z‖ + ‖c j‖ := by rw [norm_mul]
      rw [← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm]
      have : ‖q j‖ ^ 2 ≤ (‖p j‖ * ‖normalizedMarkovFunction μ z‖ + ‖c j‖) ^ 2 := by gcongr
      nlinarith [sq_nonneg (‖p j‖ * ‖normalizedMarkovFunction μ z‖ - ‖c j‖),
        show (‖p j‖ * ‖normalizedMarkovFunction μ z‖) ^ 2 =
          ‖normalizedMarkovFunction μ z‖ ^ 2 * ‖p j‖ ^ 2 by ring]
    have hlin : ∀ N : ℕ,
        4 * (N : ℝ) ≤ (1 + μ) *
          ((2 + 4 * Complex.normSq (normalizedMarkovFunction μ z)) * A (N + 1) + 4 * B₀) := by
      intro N
      have hsum_wr : 4 * (N : ℝ) ≤ (1 + μ) *
          ∑ j ∈ Finset.range N, (Complex.normSq (p (j + 1)) + Complex.normSq (q j) +
            Complex.normSq (q (j + 1)) + Complex.normSq (p j)) := by
        have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) ↦ hwr_step j
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h
        linarith
      have hp_sum1 : ∑ j ∈ Finset.range N, Complex.normSq (p j) ≤ A (N + 1) := by
        dsimp only [A]
        rw [Finset.sum_range_succ]
        linarith [Complex.normSq_nonneg (p N)]
      have hp_sum2 : ∑ j ∈ Finset.range N, Complex.normSq (p (j + 1)) ≤ A (N + 1) := by
        dsimp only [A]
        rw [Finset.sum_range_succ']
        linarith [Complex.normSq_nonneg (p 0)]
      have hq_sum1 : ∑ j ∈ Finset.range N, Complex.normSq (q j) ≤
          ∑ j ∈ Finset.range (N + 1), Complex.normSq (q j) := by
        rw [Finset.sum_range_succ]
        linarith [Complex.normSq_nonneg (q N)]
      have hq_sum2 : ∑ j ∈ Finset.range N, Complex.normSq (q (j + 1)) ≤
          ∑ j ∈ Finset.range (N + 1), Complex.normSq (q j) := by
        rw [Finset.sum_range_succ']
        linarith [Complex.normSq_nonneg (q 0)]
      have hq_tot : ∑ j ∈ Finset.range (N + 1), Complex.normSq (q j) ≤
          2 * Complex.normSq (normalizedMarkovFunction μ z) * A (N + 1) + 2 * B₀ := by
        have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (N + 1)) ↦ hq_sq j
        simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h1
        have hb := hbessel (N + 1)
        have hc_le : ∑ j ∈ Finset.range (N + 1), Complex.normSq (c j) ≤ B₀ := by
          dsimp only [B₀]
          rw [neg_div]
          linarith
        dsimp only [A] at h1 ⊢
        linarith
      have hsplit_sum :
          ∑ j ∈ Finset.range N, (Complex.normSq (p (j + 1)) + Complex.normSq (q j) +
            Complex.normSq (q (j + 1)) + Complex.normSq (p j)) =
          (∑ j ∈ Finset.range N, Complex.normSq (p (j + 1))) +
            (∑ j ∈ Finset.range N, Complex.normSq (q j)) +
            (∑ j ∈ Finset.range N, Complex.normSq (q (j + 1))) +
            (∑ j ∈ Finset.range N, Complex.normSq (p j)) := by
        simp only [Finset.sum_add_distrib]
      have h1mu : 0 ≤ 1 + μ := by linarith
      have hinner :
          ∑ j ∈ Finset.range N, (Complex.normSq (p (j + 1)) + Complex.normSq (q j) +
            Complex.normSq (q (j + 1)) + Complex.normSq (p j)) ≤
          (2 + 4 * Complex.normSq (normalizedMarkovFunction μ z)) * A (N + 1) + 4 * B₀ := by
        rw [hsplit_sum]
        linarith
      nlinarith
    rw [tendsto_atTop_atTop]
    intro M
    let κ : ℝ := (1 + μ) * (2 + 4 * Complex.normSq (normalizedMarkovFunction μ z))
    have hκ : 0 < κ := by
      have : 0 ≤ Complex.normSq (normalizedMarkovFunction μ z) := Complex.normSq_nonneg _
      dsimp only [κ]
      positivity
    let rhs0 : ℝ := (1 + μ) * (4 * B₀)
    obtain ⟨K, hK⟩ := exists_nat_ge (max 0 ((κ * M + rhs0) / 4) : ℝ)
    refine ⟨K + 1, fun n hn ↦ ?_⟩
    have hmono : A (K + 1) ≤ A n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun _ _ _ ↦
        Complex.normSq_nonneg _
    have hK4 : κ * M + rhs0 ≤ 4 * (K : ℝ) := by
      have h1 : (κ * M + rhs0) / 4 ≤ (K : ℝ) := (le_max_right 0 _).trans hK
      linarith
    have hlinK := hlin K
    have hlinK' : 4 * (K : ℝ) ≤ κ * A (K + 1) + rhs0 := by
      dsimp only [κ, rhs0]
      linarith
    have hM_le : κ * M ≤ κ * A (K + 1) := by linarith
    have hMA : M ≤ A (K + 1) := (mul_le_mul_iff_of_pos_left hκ).mp hM_le
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hy_pos : 0 < |z.im| := abs_pos.mpr hz
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp hA_tendsto) (max 1 (2 / (|z.im| * ε)))
  refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
  have hnN₀ : N₀ ≤ n := (le_max_right 1 N₀).trans hn
  have hAn_ge : max 1 (2 / (|z.im| * ε)) ≤ A n := hN₀ n hnN₀
  have hAn_pos : 0 < A n := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hAn_ge)
  have hpn_ne : p n ≠ 0 := by
    dsimp only [p]
    exact div_ne_zero (aeval_genCharlierPoly_ne_zero_of_im_ne_zero hμ n hz)
      (Complex.ofReal_ne_zero.mpr (hs_pos n).ne')
  let B : ℂ := (∑ j ∈ Finset.range n, star (p j) * q j) - Complex.I / (2 * (z.im : ℂ))
  let C : ℝ := ∑ j ∈ Finset.range n, Complex.normSq (q j)
  let w : ℂ := q n / p n
  have hw_eq : jFractionConvergent μ n z = w := by
    rw [jFractionConvergent_eq_div hμ n hz]
    have hsn_ne : (s n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos n).ne'
    dsimp only [w, p, q]
    field_simp [hsn_ne]
  have hcircle : ‖(A n : ℂ) * w - B‖ = 1 / (2 * |z.im|) :=
    orthonormal_weyl_circle hz hp0 hq0 hp1 hq1 hrec_p hrec_q hn1 hpn_ne
  have hphi_id : ∀ u : ℂ,
      (∑ j ∈ Finset.range n, Complex.normSq (p j * u - q j)) + u.im / z.im =
        A n * Complex.normSq u - 2 * (u * star B).re + C := by
    intro u
    have hsum_expand : (∑ j ∈ Finset.range n, Complex.normSq (p j * u - q j)) =
        A n * Complex.normSq u -
          2 * (u * star (∑ j ∈ Finset.range n, star (p j) * q j)).re + C := by
      have hterm : ∀ j ∈ Finset.range n,
          Complex.normSq (p j * u - q j) =
            Complex.normSq (p j) * Complex.normSq u -
              2 * (u * star (star (p j) * q j)).re + Complex.normSq (q j) := by
        intro j _
        simp only [star_mul, Complex.star_def, Complex.normSq_apply, sub_re, sub_im,
          mul_re, mul_im, conj_re, conj_im]
        ring
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, ← Complex.re_sum, ← star_sum]
      rfl
    have hB_im : (u * star (Complex.I / (2 * (z.im : ℂ)))).re = u.im / (2 * z.im) := by
      have hconj : star (Complex.I / (2 * (z.im : ℂ))) = -Complex.I / (2 * (z.im : ℂ)) := by
        simp [star_div₀]
      rw [hconj]
      simp only [div_eq_mul_inv, mul_re, neg_re, Complex.I_re, neg_zero, neg_im, Complex.I_im,
        mul_im, ofReal_re, ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.inv_re,
        Complex.inv_im, Complex.normSq_apply]
      field_simp [hz]
      ring
    dsimp only [B]
    rw [hsum_expand, star_sub, mul_sub, Complex.sub_re, hB_im]
    ring
  have hphi_w : A n * Complex.normSq w - 2 * (w * star B).re + C = 0 := by
    rw [← hphi_id w]
    exact orthonormal_weyl_zero_at_convergent hz hp0 hq0 hp1 hq1 hrec_p hrec_q hn1 hpn_ne
  have hphi_m : A n * Complex.normSq (normalizedMarkovFunction μ z) -
      2 * (normalizedMarkovFunction μ z * star B).re + C ≤ 0 := by
    rw [← hphi_id (normalizedMarkovFunction μ z)]
    exact hbessel n
  have hquad := quadratic_form_sub_at_zero_bound (A := A n) (B := B) (C := C)
    (z₀ := w) (z₁ := normalizedMarkovFunction μ z) hAn_pos hphi_w hphi_m
  rw [hcircle] at hquad
  rw [dist_eq_norm, norm_sub_rev, hw_eq]
  have hbound : 2 * (1 / (2 * |z.im|)) / A n < ε := by
    have h1 : 2 / (|z.im| * ε) ≤ A n := (le_max_right _ _).trans hAn_ge
    have h2 : 1 / (|z.im| * A n) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (mul_pos hy_pos hAn_pos) zero_lt_two]
      rw [div_le_iff₀ (mul_pos hy_pos hε)] at h1
      linarith
    have h3 : 2 * (1 / (2 * |z.im|)) / A n = 1 / (|z.im| * A n) := by
      field_simp [hy_pos.ne', hAn_pos.ne']
    linarith
  exact hquad.trans_lt hbound

/-- Convergence of `Q_n(z) / P_n(z) \to \widehat{m}(z)` for
`z \in \mathbb{C} \setminus \mathbb{R}`. -/
theorem tendsto_div_genCharlierPoly {μ : ℝ} (hμ : 0 < μ) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n ↦ (genCharlierSecondKindPoly μ n).aeval z / (genCharlierPoly μ n).aeval z)
      atTop (𝓝 (normalizedMarkovFunction μ z)) := by
  refine (tendsto_jFractionConvergent hμ hz).congr fun n ↦ ?_
  exact jFractionConvergent_eq_div hμ n hz

/-- Convergence of the unnormalized Jacobi continued fraction `M_0(\mu) J_n(z) \to m(z)` for
`z \in \mathbb{C} \setminus \mathbb{R}`. -/
theorem tendsto_unnormalized_jFractionConvergent {μ : ℝ} (hμ : 0 < μ) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n ↦ (genCharlierMoment μ 0 : ℂ) * jFractionConvergent μ n z)
      atTop (𝓝 (markovFunction μ z)) := by
  rw [markovFunction_eq_moment_zero_mul_normalizedMarkovFunction hμ z]
  exact (tendsto_jFractionConvergent hμ hz).const_mul _

end Papers.arxiv_2609_35895
