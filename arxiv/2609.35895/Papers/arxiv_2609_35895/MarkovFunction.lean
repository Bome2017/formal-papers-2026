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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Filter
public import Papers.arxiv_2609_35895.WeightMoments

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
# Normalized Markov Function and Second-Kind Orthogonal Polynomials

Formalization of the first half of Section 4 (`\label{sec:markov-jfraction}`) of Hounkonnou
(`arXiv:2609.35895v1`): the unnormalized Markov function `m(z)`, its asymptotic moment expansion
at infinity, the normalized Markov function `\widehat{m}(z) = m(z) / M_0(\mu)`, second-kind
orthogonal polynomials `Q_n`, and the exact Stieltjes and Padé remainder identities for
`P_n(z) \widehat{m}(z) - Q_n(z)`.

## Main declarations

* `Papers.«arxiv-2609.35895».markovFunction`,
  `Papers.«arxiv-2609.35895».normalizedMarkovFunction`:
  unnormalized and normalized Markov functions `m(z)` and `\widehat{m}(z)`.
* `Papers.«arxiv-2609.35895».markovFunction_sub_partialSum_eq`,
  `Papers.«arxiv-2609.35895».markovFunction_isBigO_asymptotic`,
  `Papers.«arxiv-2609.35895».normalizedMarkovFunction_isBigO_expansion`:
  exact remainder formula and asymptotic expansions at infinity.
* `Papers.«arxiv-2609.35895».genCharlierSecondKindPoly`:
  second-kind orthogonal polynomials `Q_n`.
* `Papers.«arxiv-2609.35895».
    aeval_genCharlierPoly_mul_normalizedMarkovFunction_sub_secondKindPoly_eq`,
  `Papers.«arxiv-2609.35895».
    aeval_genCharlierPoly_mul_normalizedMarkovFunction_sub_secondKindPoly_eq_rem`:
  exact Stieltjes and Padé remainder identities.

## Source correspondence

`Arxiv_Hounkonnou1_Sept_27_2026_submitted.tex`
(`arXiv:2609.35895v1`), Section 4 (`\label{sec:markov-jfraction}`):
`\label{eq:markov-function}`, `\label{eq:markov-asymptotic-expansion}`,
`\label{eq:markov-leading-expansion}`, `\label{eq:normalized-markov-function}`,
`\label{eq:normalized-markov-expansion}`.
-/

public section

noncomputable section

open scoped Nat
open Asymptotics Complex Filter Finset Polynomial Topology

namespace Papers.arxiv_2609_35895

/-! ### Unnormalized and normalized Markov functions -/

theorem abs_genCharlierWeight_eq (μ : ℝ) (k : ℕ) :
    |genCharlierWeight μ k| = genCharlierWeight |μ| k := by
  rw [genCharlierWeight_def, genCharlierWeight_def, abs_div, abs_pow,
    abs_of_nonneg (sq_nonneg (k ! : ℝ))]

private theorem summable_abs_genCharlierWeight (μ : ℝ) :
    Summable fun k : ℕ ↦ |genCharlierWeight μ k| := by
  simpa [abs_genCharlierWeight_eq] using summable_pow_mul_genCharlierWeight |μ| 0

/-- Summability of `\rho_\mu(k) / (z - k)` for `z \in \mathbb{C}`. -/
theorem summable_genCharlierWeight_div_sub (μ : ℝ) (z : ℂ) :
    Summable fun k : ℕ ↦ (genCharlierWeight μ k : ℂ) / (z - (k : ℂ)) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (‖z‖ + 1 : ℝ)
  refine Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ ↦ |genCharlierWeight μ k|)
    (summable_abs_genCharlierWeight μ) ?_
  filter_upwards [eventually_ge_atTop K] with k hk
  have hk_ge : ‖z‖ + 1 ≤ (k : ℝ) := hK.trans (Nat.cast_le.mpr hk)
  have hsub_ge : 1 ≤ ‖z - (k : ℂ)‖ := by
    have h1 : ‖(k : ℂ)‖ - ‖z‖ ≤ ‖(k : ℂ) - z‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev, Complex.norm_natCast] at h1
    linarith
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_self (abs_nonneg _) hsub_ge

/-- The unnormalized Markov function
`m(z) = \sum_{k=0}^\infty \rho_\mu(k) / (z - k)` for `z \in \mathbb{C} \setminus \mathbb{N}_0`. -/
@[expose] def markovFunction (μ : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (genCharlierWeight μ k : ℂ) / (z - (k : ℂ))

theorem markovFunction_def (μ : ℝ) (z : ℂ) :
    markovFunction μ z = ∑' k : ℕ, (genCharlierWeight μ k : ℂ) / (z - (k : ℂ)) :=
  rfl

/-- The normalized Markov function `\widehat{m}(z) = m(z) / M_0(\mu)`. -/
@[expose] def normalizedMarkovFunction (μ : ℝ) (z : ℂ) : ℂ :=
  markovFunction μ z / (genCharlierMoment μ 0 : ℂ)

theorem normalizedMarkovFunction_def (μ : ℝ) (z : ℂ) :
    normalizedMarkovFunction μ z = markovFunction μ z / (genCharlierMoment μ 0 : ℂ) :=
  rfl

theorem markovFunction_eq_moment_zero_mul_normalizedMarkovFunction
    {μ : ℝ} (hμ : 0 < μ) (z : ℂ) :
    markovFunction μ z = (genCharlierMoment μ 0 : ℂ) * normalizedMarkovFunction μ z := by
  have hM0 : (genCharlierMoment μ 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (genCharlierMoment_zero_pos hμ).ne'
  rw [normalizedMarkovFunction_def, mul_div_cancel₀ _ hM0]

theorem normalizedMarkovFunction_eq_tsum (μ : ℝ) (z : ℂ) :
    normalizedMarkovFunction μ z =
      ∑' k : ℕ, ((genCharlierWeight μ k / genCharlierMoment μ 0 : ℝ) : ℂ) / (z - (k : ℂ)) := by
  rw [normalizedMarkovFunction_def, markovFunction_def, ← tsum_div_const]
  congr 1 with k
  push_cast
  ring

/-! ### Asymptotic moment expansion at infinity -/

private lemma geom_sum_div_sub {R : Type*} [Field R] {z w : R} (hz0 : z ≠ 0) (hzw : z ≠ w) :
    ∀ N : ℕ,
      1 / (z - w) =
        (∑ r ∈ Finset.range N, w ^ r / z ^ (r + 1)) + w ^ N / (z ^ N * (z - w))
  | 0 => by simp
  | N + 1 => by
      have ih := geom_sum_div_sub hz0 hzw N
      have hsub : z - w ≠ 0 := sub_ne_zero.mpr hzw
      have hzN : z ^ N ≠ 0 := pow_ne_zero N hz0
      rw [Finset.sum_range_succ, ih, add_assoc]
      congr 1
      field_simp [hsub, hzN, hz0]
      ring

private lemma summable_genCharlierWeight_mul_pow_div_rem (μ : ℝ) (N : ℕ)
    {z : ℂ} (hz0 : z ≠ 0) :
    Summable fun k : ℕ ↦
      (genCharlierWeight μ k : ℂ) * (k : ℂ) ^ N / (z ^ N * (z - (k : ℂ))) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (‖z‖ + 1 : ℝ)
  have hzN : 0 < ‖z ^ N‖ := norm_pos_iff.mpr (pow_ne_zero N hz0)
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun k : ℕ ↦ ((k : ℝ) ^ N * genCharlierWeight |μ| k) / ‖z ^ N‖)
    ((summable_pow_mul_genCharlierWeight |μ| N).div_const _) ?_
  filter_upwards [eventually_ge_atTop K] with k hk
  have hk_ge : ‖z‖ + 1 ≤ (k : ℝ) := hK.trans (Nat.cast_le.mpr hk)
  have hsub_ge : 1 ≤ ‖z - (k : ℂ)‖ := by
    have h1 : ‖(k : ℂ)‖ - ‖z‖ ≤ ‖(k : ℂ) - z‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev, Complex.norm_natCast] at h1
    linarith
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_genCharlierWeight_eq, norm_pow, Complex.norm_natCast]
  have hnum_nonneg : 0 ≤ genCharlierWeight |μ| k * (k : ℝ) ^ N := by
    have := genCharlierWeight_nonneg (abs_nonneg μ) k
    positivity
  calc
    genCharlierWeight |μ| k * (k : ℝ) ^ N / (‖z ^ N‖ * ‖z - (k : ℂ)‖)
      ≤ genCharlierWeight |μ| k * (k : ℝ) ^ N / (‖z ^ N‖ * 1) := by gcongr
    _ = (k : ℝ) ^ N * genCharlierWeight |μ| k / ‖z ^ N‖ := by ring

/-- Exact asymptotic expansion identity
`m(z) - \sum_{r=0}^{N-1} M_r(\mu) z^{-r-1} = \sum_{k=0}^\infty \rho_\mu(k) k^N / (z^N (z - k))`. -/
theorem markovFunction_sub_partialSum_eq (μ : ℝ) (N : ℕ)
    {z : ℂ} (hz0 : z ≠ 0) (hz : ∀ k : ℕ, z ≠ (k : ℂ)) :
    markovFunction μ z -
        ∑ r ∈ Finset.range N, (genCharlierMoment μ r : ℂ) / z ^ (r + 1) =
      ∑' k : ℕ, (genCharlierWeight μ k : ℂ) * (k : ℂ) ^ N / (z ^ N * (z - (k : ℂ))) := by
  have hsum_term : ∀ r ∈ Finset.range N,
      Summable fun k : ℕ ↦ (genCharlierWeight μ k : ℂ) * ((k : ℂ) ^ r / z ^ (r + 1)) := by
    intro r _
    have hs : Summable fun k : ℕ ↦
        (((k : ℝ) ^ r * genCharlierWeight μ k : ℝ) : ℂ) / z ^ (r + 1) :=
      ((Complex.summable_ofReal.mpr (summable_pow_mul_genCharlierWeight μ r)).div_const _)
    refine hs.congr fun k ↦ ?_
    push_cast
    ring
  have hsum_rem := summable_genCharlierWeight_mul_pow_div_rem μ N hz0
  have hdecomp : markovFunction μ z =
      (∑' k : ℕ, ∑ r ∈ Finset.range N,
        (genCharlierWeight μ k : ℂ) * ((k : ℂ) ^ r / z ^ (r + 1))) +
      ∑' k : ℕ, (genCharlierWeight μ k : ℂ) * (k : ℂ) ^ N / (z ^ N * (z - (k : ℂ))) := by
    rw [← (summable_sum hsum_term).tsum_add hsum_rem, markovFunction_def]
    congr 1 with k
    rw [← Finset.mul_sum, div_eq_mul_one_div, geom_sum_div_sub hz0 (hz k) N]
    ring
  have hpart : (∑' k : ℕ, ∑ r ∈ Finset.range N,
        (genCharlierWeight μ k : ℂ) * ((k : ℂ) ^ r / z ^ (r + 1))) =
      ∑ r ∈ Finset.range N, (genCharlierMoment μ r : ℂ) / z ^ (r + 1) := by
    rw [Summable.tsum_finsetSum hsum_term]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [genCharlierMoment_def, Complex.ofReal_tsum, ← tsum_div_const]
    congr 1 with k
    push_cast
    ring
  rw [hdecomp, hpart, add_sub_cancel_left]

/-- Uniform remainder bound on sectors `\{z \mid c \|z\| \le \|z - k\|\}` (`c > 0`). -/
theorem norm_markovFunction_sub_partialSum_le (μ : ℝ) (N : ℕ) {c : ℝ} (hc0 : 0 < c)
    {z : ℂ} (hz0 : z ≠ 0) (hc : ∀ k : ℕ, c * ‖z‖ ≤ ‖z - (k : ℂ)‖) :
    ‖markovFunction μ z -
        ∑ r ∈ Finset.range N, (genCharlierMoment μ r : ℂ) / z ^ (r + 1)‖ ≤
      (genCharlierMoment |μ| N / c) / ‖z‖ ^ (N + 1) := by
  have hz : ∀ k : ℕ, z ≠ (k : ℂ) := by
    intro k hzk
    have h1 := hc k
    have h2 : ‖z - (k : ℂ)‖ = 0 := by simp [hzk]
    have : 0 < c * ‖z‖ := mul_pos hc0 (norm_pos_iff.mpr hz0)
    linarith
  rw [markovFunction_sub_partialSum_eq μ N hz0 hz]
  have hsum_rem := summable_genCharlierWeight_mul_pow_div_rem μ N hz0
  have hmaj : Summable fun k : ℕ ↦
      ((k : ℝ) ^ N * genCharlierWeight |μ| k) / (c * ‖z‖ ^ (N + 1)) :=
    (summable_pow_mul_genCharlierWeight |μ| N).div_const _
  calc
    ‖∑' k : ℕ, (genCharlierWeight μ k : ℂ) * (k : ℂ) ^ N / (z ^ N * (z - (k : ℂ)))‖
      ≤ ∑' k : ℕ, ‖(genCharlierWeight μ k : ℂ) * (k : ℂ) ^ N / (z ^ N * (z - (k : ℂ)))‖ :=
          norm_tsum_le_tsum_norm hsum_rem.norm
    _ ≤ ∑' k : ℕ, ((k : ℝ) ^ N * genCharlierWeight |μ| k) / (c * ‖z‖ ^ (N + 1)) := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_rem.norm hmaj
          rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_genCharlierWeight_eq, norm_pow, Complex.norm_natCast]
          have hnum_nonneg : 0 ≤ genCharlierWeight |μ| k * (k : ℝ) ^ N := by
            have := genCharlierWeight_nonneg (abs_nonneg μ) k
            positivity
          have hden_pos : 0 < ‖z‖ ^ N * (c * ‖z‖) := by
            have := norm_pos_iff.mpr hz0
            positivity
          rw [norm_pow]
          calc
            genCharlierWeight |μ| k * (k : ℝ) ^ N / (‖z‖ ^ N * ‖z - (k : ℂ)‖)
              ≤ genCharlierWeight |μ| k * (k : ℝ) ^ N / (‖z‖ ^ N * (c * ‖z‖)) := by
                  gcongr
                  exact hc k
            _ = ((k : ℝ) ^ N * genCharlierWeight |μ| k) / (c * ‖z‖ ^ (N + 1)) := by
                  rw [pow_succ]
                  ring
    _ = (genCharlierMoment |μ| N / c) / ‖z‖ ^ (N + 1) := by
          rw [tsum_div_const, ← genCharlierMoment_def]
          ring

/-- Sector condition `c \|z\| \le \|z - k\|` holds with `c = 1` on the closed left half-plane. -/
theorem norm_le_norm_sub_natCast_of_re_nonpos {z : ℂ} (hz : z.re ≤ 0) (k : ℕ) :
    ‖z‖ ≤ ‖z - (k : ℂ)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, natCast_re, sub_im, natCast_im, sub_zero]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- Asymptotic expansion `m(z) - \sum_{r=0}^{N-1} M_r(\mu) z^{-r-1} = O(z^{-N-1})` on sectors
avoiding `[0, \infty)`. -/
theorem markovFunction_isBigO_asymptotic (μ : ℝ) (N : ℕ) {c : ℝ} (hc0 : 0 < c) :
    (fun z : ℂ ↦ markovFunction μ z -
        ∑ r ∈ Finset.range N, (genCharlierMoment μ r : ℂ) / z ^ (r + 1)) =O[
      cocompact ℂ ⊓ 𝓟 {z : ℂ | ∀ k : ℕ, c * ‖z‖ ≤ ‖z - (k : ℂ)‖}]
      fun z : ℂ ↦ (1 : ℝ) / ‖z‖ ^ (N + 1) := by
  rw [isBigO_iff]
  refine ⟨genCharlierMoment |μ| N / c, ?_⟩
  have hev_ne : ∀ᶠ z : ℂ in cocompact ℂ ⊓ 𝓟 {z : ℂ | ∀ k : ℕ, c * ‖z‖ ≤ ‖z - (k : ℂ)‖},
      z ≠ 0 := by
    have h1 : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 := by
      simpa using (tendsto_norm_cocompact_atTop.eventually_ne_atTop 0).mono fun z hz ↦
        norm_ne_zero_iff.mp hz
    exact h1.filter_mono inf_le_left
  have hev_sec : ∀ᶠ z : ℂ in cocompact ℂ ⊓ 𝓟 {z : ℂ | ∀ k : ℕ, c * ‖z‖ ≤ ‖z - (k : ℂ)‖},
      ∀ k : ℕ, c * ‖z‖ ≤ ‖z - (k : ℂ)‖ :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  filter_upwards [hev_ne, hev_sec] with z hz0 hsec
  have hle := norm_markovFunction_sub_partialSum_le μ N hc0 hz0 hsec
  have hnonneg : 0 ≤ (1 : ℝ) / ‖z‖ ^ (N + 1) := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  calc
    ‖markovFunction μ z -
        ∑ r ∈ Finset.range N, (genCharlierMoment μ r : ℂ) / z ^ (r + 1)‖
      ≤ (genCharlierMoment |μ| N / c) / ‖z‖ ^ (N + 1) := hle
    _ = (genCharlierMoment |μ| N / c) * (1 / ‖z‖ ^ (N + 1)) := by ring

/-- Leading two-term expansion `m(z) = M_0(\mu)/z + M_1(\mu)/z^2 + O(z^{-3})` on the left
half-plane. -/
theorem markovFunction_isBigO_leading (μ : ℝ) :
    (fun z : ℂ ↦ markovFunction μ z -
        ((genCharlierMoment μ 0 : ℂ) / z + (genCharlierMoment μ 1 : ℂ) / z ^ 2)) =O[
      cocompact ℂ ⊓ 𝓟 {z : ℂ | z.re ≤ 0}]
      fun z : ℂ ↦ (1 : ℝ) / ‖z‖ ^ 3 := by
  have hsub : cocompact ℂ ⊓ 𝓟 {z : ℂ | z.re ≤ 0} ≤
      cocompact ℂ ⊓ 𝓟 {z : ℂ | ∀ k : ℕ, 1 * ‖z‖ ≤ ‖z - (k : ℂ)‖} := by
    refine inf_le_inf_left _ (principal_mono.mpr fun z hz k ↦ ?_)
    have hzre : z.re ≤ 0 := hz
    simpa using norm_le_norm_sub_natCast_of_re_nonpos hzre k
  have h := (markovFunction_isBigO_asymptotic μ 2 zero_lt_one).mono hsub
  refine h.congr' (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_one]

/-- Moment ratio `M_1(\mu) / M_0(\mu) = \beta_0`. -/
theorem genCharlierMoment_one_div_zero (μ : ℝ) :
    genCharlierMoment μ 1 / genCharlierMoment μ 0 = betaCoeff μ 0 :=
  (betaCoeff_zero_eq_moment_div μ).symm

/-- Moment ratio `M_2(\mu) / M_0(\mu) = \beta_0^2 + \gamma_1`. -/
theorem genCharlierMoment_two_div_zero {μ : ℝ} (hμ : 0 < μ) :
    genCharlierMoment μ 2 / genCharlierMoment μ 0 = (betaCoeff μ 0) ^ 2 + gammaCoeff μ 1 := by
  rw [gammaCoeff_one_eq_sub_sq hμ, genCharlierMoment_two hμ, genCharlierMoment_zero hμ]
  have hI0 : Real.besselI 0 (2 * Real.sqrt μ) ≠ 0 := by
    rw [← genCharlierMoment_zero hμ]
    exact (genCharlierMoment_zero_pos hμ).ne'
  field_simp
  ring

/-- Normalized Markov expansion
`\widehat{m}(z) = 1/z + \beta_0/z^2 + (\beta_0^2 + \gamma_1)/z^3 + O(z^{-4})` on the left
half-plane. -/
theorem normalizedMarkovFunction_isBigO_expansion {μ : ℝ} (hμ : 0 < μ) :
    (fun z : ℂ ↦ normalizedMarkovFunction μ z -
        (1 / z + (betaCoeff μ 0 : ℂ) / z ^ 2 +
          (((betaCoeff μ 0) ^ 2 + gammaCoeff μ 1 : ℝ) : ℂ) / z ^ 3)) =O[
      cocompact ℂ ⊓ 𝓟 {z : ℂ | z.re ≤ 0}]
      fun z : ℂ ↦ (1 : ℝ) / ‖z‖ ^ 4 := by
  have hM0_ne : (genCharlierMoment μ 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (genCharlierMoment_zero_pos hμ).ne'
  have hsub : cocompact ℂ ⊓ 𝓟 {z : ℂ | z.re ≤ 0} ≤
      cocompact ℂ ⊓ 𝓟 {z : ℂ | ∀ k : ℕ, 1 * ‖z‖ ≤ ‖z - (k : ℂ)‖} := by
    refine inf_le_inf_left _ (principal_mono.mpr fun z hz k ↦ ?_)
    have hzre : z.re ≤ 0 := hz
    simpa using norm_le_norm_sub_natCast_of_re_nonpos hzre k
  have h := ((markovFunction_isBigO_asymptotic μ 3 zero_lt_one).const_mul_left
    ((genCharlierMoment μ 0 : ℂ)⁻¹)).mono hsub
  refine h.congr' (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : (genCharlierMoment μ 1 : ℂ) / (genCharlierMoment μ 0 : ℂ) = (betaCoeff μ 0 : ℂ) := by
    exact_mod_cast genCharlierMoment_one_div_zero μ
  have h2 : (genCharlierMoment μ 2 : ℂ) / (genCharlierMoment μ 0 : ℂ) =
      (((betaCoeff μ 0) ^ 2 + gammaCoeff μ 1 : ℝ) : ℂ) := by
    exact_mod_cast genCharlierMoment_two_div_zero hμ
  rw [normalizedMarkovFunction_def, mul_sub, inv_mul_eq_div, mul_add, mul_add]
  have ht0 : (genCharlierMoment μ 0 : ℂ)⁻¹ * ((genCharlierMoment μ 0 : ℂ) / z ^ (0 + 1)) =
      1 / z := by
    simp only [zero_add, pow_one]
    field_simp [hM0_ne]
  have ht1 : (genCharlierMoment μ 0 : ℂ)⁻¹ * ((genCharlierMoment μ 1 : ℂ) / z ^ (1 + 1)) =
      (betaCoeff μ 0 : ℂ) / z ^ 2 := by
    rw [← h1]
    ring
  have ht2 : (genCharlierMoment μ 0 : ℂ)⁻¹ * ((genCharlierMoment μ 2 : ℂ) / z ^ (2 + 1)) =
      (((betaCoeff μ 0) ^ 2 + gammaCoeff μ 1 : ℝ) : ℂ) / z ^ 3 := by
    rw [← h2]
    ring
  rw [ht0, ht1, ht2]

/-! ### Second-kind polynomials `Q_n` and finite Jacobi continued fractions -/

/-- Second-kind orthogonal polynomials `(Q_n)_{n \ge 0}` associated with `(\beta_n, \gamma_n)`:
`Q_0 = 0`, `Q_1 = 1`, `Q_{n+2}(x) = (x - \beta_{n+1}) Q_{n+1}(x) - \gamma_{n+1} Q_n(x)`. -/
@[expose] def genCharlierSecondKindPoly (μ : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      (X - C (betaCoeff μ (n + 1))) * genCharlierSecondKindPoly μ (n + 1) -
        C (gammaCoeff μ (n + 1)) * genCharlierSecondKindPoly μ n

@[simp]
theorem genCharlierSecondKindPoly_zero (μ : ℝ) : genCharlierSecondKindPoly μ 0 = 0 :=
  rfl

@[simp]
theorem genCharlierSecondKindPoly_one (μ : ℝ) : genCharlierSecondKindPoly μ 1 = 1 :=
  rfl

@[simp]
theorem genCharlierSecondKindPoly_succ_succ (μ : ℝ) (n : ℕ) :
    genCharlierSecondKindPoly μ (n + 2) =
      (X - C (betaCoeff μ (n + 1))) * genCharlierSecondKindPoly μ (n + 1) -
        C (gammaCoeff μ (n + 1)) * genCharlierSecondKindPoly μ n :=
  rfl

theorem genCharlierSecondKindPoly_monic_and_natDegree (μ : ℝ) :
    ∀ n : ℕ, 1 ≤ n →
      (genCharlierSecondKindPoly μ n).Monic ∧ (genCharlierSecondKindPoly μ n).natDegree = n - 1
  | 0, hn => absurd hn (by omega)
  | 1, _ => ⟨monic_one, natDegree_one⟩
  | 2, _ => by
      rw [show (2 : ℕ) = 0 + 2 from rfl, genCharlierSecondKindPoly_succ_succ]
      simp only [zero_add, genCharlierSecondKindPoly_one, genCharlierSecondKindPoly_zero,
        mul_one, mul_zero, sub_zero]
      exact ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
  | n + 3, _ => by
      have ih1 := genCharlierSecondKindPoly_monic_and_natDegree μ (n + 2) (by omega)
      have ih0 := genCharlierSecondKindPoly_monic_and_natDegree μ (n + 1) (by omega)
      rw [genCharlierSecondKindPoly_succ_succ]
      have hlead_mon :
          ((X - C (betaCoeff μ (n + 2))) * genCharlierSecondKindPoly μ (n + 2)).Monic :=
        (monic_X_sub_C _).mul ih1.1
      have hlead_deg :
          ((X - C (betaCoeff μ (n + 2))) * genCharlierSecondKindPoly μ (n + 2)).natDegree =
            n + 2 := by
        rw [(monic_X_sub_C _).natDegree_mul ih1.1, natDegree_X_sub_C, ih1.2]
        omega
      have htail_deg :
          (C (gammaCoeff μ (n + 2)) * genCharlierSecondKindPoly μ (n + 1)).degree <
            ((X - C (betaCoeff μ (n + 2))) * genCharlierSecondKindPoly μ (n + 2)).degree := by
        rw [degree_eq_natDegree hlead_mon.ne_zero, hlead_deg]
        refine (degree_mul_le _ _).trans_lt ?_
        rw [degree_eq_natDegree ih0.1.ne_zero, ih0.2]
        have hC := degree_C_le (a := gammaCoeff μ (n + 2))
        have hlt : (0 : WithBot ℕ) + (n : WithBot ℕ) < ((n + 2 : ℕ) : WithBot ℕ) := by
          rw [zero_add]
          exact Nat.cast_lt.mpr (by omega)
        exact (add_le_add_left hC _).trans_lt hlt
      refine ⟨hlead_mon.sub_of_left htail_deg, ?_⟩
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact hlead_deg
      · rw [hlead_deg]
        refine (natDegree_C_mul_le _ _).trans_lt ?_
        rw [ih0.2]
        omega

theorem genCharlierSecondKindPoly_monic {μ : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (genCharlierSecondKindPoly μ n).Monic :=
  (genCharlierSecondKindPoly_monic_and_natDegree μ n hn).1

theorem genCharlierSecondKindPoly_natDegree {μ : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (genCharlierSecondKindPoly μ n).natDegree = n - 1 :=
  (genCharlierSecondKindPoly_monic_and_natDegree μ n hn).2

/-- Divided-difference polynomial `\Delta_y P(X) = (P(X) - P(y)) / (X - y)`. -/
private def dividedDiffPoly (P : ℝ[X]) (y : ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    C (P.coeff i) * ∑ j ∈ Finset.range i, C (y ^ (i - 1 - j)) * X ^ j

private lemma X_sub_C_mul_geom (y : ℝ) :
    ∀ i : ℕ, (X - C y) * (∑ j ∈ Finset.range i, C (y ^ (i - 1 - j)) * X ^ j) = X ^ i - C (y ^ i)
  | 0 => by simp
  | i + 1 => by
      have ih := X_sub_C_mul_geom y i
      have hterm : (∑ j ∈ Finset.range (i + 1), C (y ^ (i - j)) * X ^ j) =
          X ^ i + C y * (∑ j ∈ Finset.range i, C (y ^ (i - 1 - j)) * X ^ j) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, map_one, one_mul, add_comm,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j < i := Finset.mem_range.mp hj
        have hexp : i - j = 1 + (i - 1 - j) := by omega
        rw [hexp, pow_add, pow_one, map_mul, mul_assoc]
      rw [Nat.succ_sub_one, hterm, mul_add, mul_left_comm, ih]
      simp only [map_pow]
      ring

private lemma X_sub_C_mul_dividedDiffPoly (P : ℝ[X]) (y : ℝ) :
    (X - C y) * dividedDiffPoly P y = P - C (P.eval y) := by
  rw [dividedDiffPoly, Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range (P.natDegree + 1),
      (X - C y) * (C (P.coeff i) * ∑ j ∈ Finset.range i, C (y ^ (i - 1 - j)) * X ^ j) =
        C (P.coeff i) * X ^ i - C (P.coeff i * y ^ i) := by
    intro i _
    rw [mul_left_comm, X_sub_C_mul_geom y i, mul_sub, map_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← map_sum, ← eval_eq_sum_range]
  have hP : ∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * X ^ i = P := by
    conv_rhs => rw [P.as_sum_range]
    simp [Polynomial.C_mul_X_pow_eq_monomial]
  rw [hP]

private lemma dividedDiffPoly_natDegree_lt {P : ℝ[X]} {n : ℕ} (hP : P.natDegree ≤ n) (y : ℝ) :
    dividedDiffPoly P y = 0 ∨ (dividedDiffPoly P y).natDegree < n := by
  by_cases h0 : dividedDiffPoly P y = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    have hmul := X_sub_C_mul_dividedDiffPoly P y
    have hdeg1 : ((X - C y) * dividedDiffPoly P y).natDegree =
        (dividedDiffPoly P y).natDegree + 1 := by
      rw [(monic_X_sub_C y).natDegree_mul' h0, natDegree_X_sub_C, add_comm]
    have hdeg2 : (P - C (P.eval y)).natDegree ≤ n :=
      (natDegree_sub_le _ _).trans (max_le hP ((natDegree_C _).le.trans (Nat.zero_le n)))
    rw [hmul] at hdeg1
    omega

private lemma aeval_dividedDiffPoly_complex (P : ℝ[X]) (y : ℝ) (z : ℂ) :
    (z - (y : ℂ)) * (dividedDiffPoly P y).aeval z =
      P.aeval z - ((P.eval y : ℝ) : ℂ) := by
  have h := congrArg (Polynomial.aeval z) (X_sub_C_mul_dividedDiffPoly P y)
  simpa [map_sub, map_mul] using h

private lemma eval_genCharlierSecondKindPoly_eq_inner {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    ∀ n : ℕ, (genCharlierSecondKindPoly μ n).eval y =
      (1 / genCharlierMoment μ 0) * genCharlierInner μ (dividedDiffPoly (genCharlierPoly μ n) y) 1
  | 0 => by simp [dividedDiffPoly]
  | 1 => by
      have hP1 : genCharlierPoly μ 1 = X - C (betaCoeff μ 0) := by
        have hrec := three_term_recurrence hμ 0
        simp only [genCharlierPoly_zero, mul_one, gammaCoeff_zero, C_0, zero_mul, add_zero] at hrec
        exact eq_sub_of_add_eq hrec.symm
      have hdd1 : dividedDiffPoly (genCharlierPoly μ 1) y = 1 := by
        apply mul_left_cancel₀ (monic_X_sub_C y).ne_zero
        rw [X_sub_C_mul_dividedDiffPoly, hP1]
        simp [map_sub]
      have h11 : genCharlierInner μ 1 1 = genCharlierMoment μ 0 := by
        simpa using genCharlierInner_X_pow μ 0 0
      rw [genCharlierSecondKindPoly_one, eval_one, hdd1, h11,
        one_div_mul_cancel (genCharlierMoment_zero_pos hμ).ne']
  | m + 2 => by
      simp only [genCharlierSecondKindPoly_succ_succ, eval_sub, eval_mul, eval_X, eval_C]
      rw [eval_genCharlierSecondKindPoly_eq_inner hμ y (m + 1),
        eval_genCharlierSecondKindPoly_eq_inner hμ y m]
      have hrec := three_term_recurrence hμ (m + 1)
      simp only [Nat.add_sub_cancel] at hrec
      have hX_poly : (X - C y) * dividedDiffPoly (X * genCharlierPoly μ (m + 1)) y =
          (X - C y) * (X * dividedDiffPoly (genCharlierPoly μ (m + 1)) y +
            C ((genCharlierPoly μ (m + 1)).eval y)) := by
        rw [X_sub_C_mul_dividedDiffPoly, mul_add, mul_left_comm, X_sub_C_mul_dividedDiffPoly,
          eval_mul, eval_X]
        have hC : (X - C y) * C ((genCharlierPoly μ (m + 1)).eval y) =
            X * C ((genCharlierPoly μ (m + 1)).eval y) -
              C (y * (genCharlierPoly μ (m + 1)).eval y) := by
          rw [sub_mul, map_mul]
        rw [hC]
        ring
      have hX_dd : dividedDiffPoly (X * genCharlierPoly μ (m + 1)) y =
          X * dividedDiffPoly (genCharlierPoly μ (m + 1)) y +
            C ((genCharlierPoly μ (m + 1)).eval y) :=
        mul_left_cancel₀ (monic_X_sub_C y).ne_zero hX_poly
      have hrec_dd : dividedDiffPoly (X * genCharlierPoly μ (m + 1)) y =
          dividedDiffPoly (genCharlierPoly μ (m + 2)) y +
            C (betaCoeff μ (m + 1)) * dividedDiffPoly (genCharlierPoly μ (m + 1)) y +
            C (gammaCoeff μ (m + 1)) * dividedDiffPoly (genCharlierPoly μ m) y := by
        apply mul_left_cancel₀ (monic_X_sub_C y).ne_zero
        simp only [mul_add, mul_left_comm (X - C y), X_sub_C_mul_dividedDiffPoly,
          eval_mul, map_mul]
        have h1 := congrArg (fun p : ℝ[X] ↦ p - C (p.eval y)) hrec
        simp only [eval_add, eval_mul, eval_C, map_add, map_mul] at h1
        linear_combination h1
      have horth_P : genCharlierInner μ (genCharlierPoly μ (m + 1)) 1 = 0 := by
        rw [genCharlierInner_comm]
        exact genCharlierInner_eq_zero_of_natDegree_lt hμ (Or.inr (by simp))
      have hX_sub :
          genCharlierInner μ ((X - C y) * dividedDiffPoly (genCharlierPoly μ (m + 1)) y) 1 =
            -genCharlierInner μ (C ((genCharlierPoly μ (m + 1)).eval y)) 1 := by
        rw [X_sub_C_mul_dividedDiffPoly, genCharlierInner_sub_left, horth_P, zero_sub]
      rw [sub_mul, genCharlierInner_sub_left, genCharlierInner_smul_left] at hX_sub
      have hinner_X :
          genCharlierInner μ (dividedDiffPoly (X * genCharlierPoly μ (m + 1)) y) 1 =
            y * genCharlierInner μ (dividedDiffPoly (genCharlierPoly μ (m + 1)) y) 1 := by
        rw [hX_dd, genCharlierInner_add_left]
        linarith
      have hinner_rec := congrArg (fun p ↦ genCharlierInner μ p 1) hrec_dd
      rw [hinner_X, genCharlierInner_add_left, genCharlierInner_add_left,
        genCharlierInner_smul_left, genCharlierInner_smul_left] at hinner_rec
      have hsub : genCharlierInner μ (dividedDiffPoly (genCharlierPoly μ (m + 2)) y) 1 =
          (y - betaCoeff μ (m + 1)) *
            genCharlierInner μ (dividedDiffPoly (genCharlierPoly μ (m + 1)) y) 1 -
          gammaCoeff μ (m + 1) *
            genCharlierInner μ (dividedDiffPoly (genCharlierPoly μ m) y) 1 := by
        linarith
      rw [hsub]
      ring

private lemma summable_poly_eval_mul_genCharlierWeight_div_sub (μ : ℝ) (P : ℝ[X]) (z : ℂ) :
    Summable fun k : ℕ ↦
      ((Polynomial.eval (k : ℝ) P : ℝ) : ℂ) * (genCharlierWeight μ k : ℂ) / (z - (k : ℂ)) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (‖z‖ + 1 : ℝ)
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun k : ℕ ↦ |Polynomial.eval (k : ℝ) P| * genCharlierWeight |μ| k) ?_ ?_
  · have hs := summable_eval_mul_eval_mul_genCharlierWeight |μ| P P
    refine Summable.of_nonneg_of_le (fun k ↦ by
      have := genCharlierWeight_nonneg (abs_nonneg μ) k
      positivity) (fun k ↦ ?_) ((summable_pow_mul_genCharlierWeight |μ| 0).add hs)
    have hw := genCharlierWeight_nonneg (abs_nonneg μ) k
    have hsq : |Polynomial.eval (k : ℝ) P| ≤
        1 + Polynomial.eval (k : ℝ) P * Polynomial.eval (k : ℝ) P := by
      nlinarith [abs_nonneg (Polynomial.eval (k : ℝ) P), sq_abs (Polynomial.eval (k : ℝ) P)]
    calc
      |Polynomial.eval (k : ℝ) P| * genCharlierWeight |μ| k
        ≤ (1 + Polynomial.eval (k : ℝ) P * Polynomial.eval (k : ℝ) P) *
            genCharlierWeight |μ| k := by gcongr
      _ = (k : ℝ) ^ 0 * genCharlierWeight |μ| k +
            Polynomial.eval (k : ℝ) P * Polynomial.eval (k : ℝ) P *
              genCharlierWeight |μ| k := by simp [add_mul]
  · filter_upwards [eventually_ge_atTop K] with k hk
    have hk_ge : ‖z‖ + 1 ≤ (k : ℝ) := hK.trans (Nat.cast_le.mpr hk)
    have hsub_ge : 1 ≤ ‖z - (k : ℂ)‖ := by
      have h1 : ‖(k : ℂ)‖ - ‖z‖ ≤ ‖(k : ℂ) - z‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev, Complex.norm_natCast] at h1
      linarith
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_genCharlierWeight_eq]
    have hnum : 0 ≤ |Polynomial.eval (k : ℝ) P| * genCharlierWeight |μ| k := by
      have := genCharlierWeight_nonneg (abs_nonneg μ) k
      positivity
    exact div_le_self hnum hsub_ge

private lemma dividedDiffPoly_coeff_mul_weight_summable (μ : ℝ) (P : ℝ[X]) (i : ℕ) :
    Summable fun k : ℕ ↦ (dividedDiffPoly P (k : ℝ)).coeff i * genCharlierWeight μ k := by
  simp only [dividedDiffPoly, finsetSum_coeff, Finset.sum_mul]
  refine summable_sum fun r _ ↦ ?_
  by_cases hir : i < r
  · have hcoeff : ∀ k : ℕ,
        (C (P.coeff r) * ∑ j ∈ Finset.range r, C ((k : ℝ) ^ (r - 1 - j)) * X ^ j).coeff i =
        P.coeff r * (k : ℝ) ^ (r - 1 - i) := by
      intro k
      rw [coeff_C_mul, finsetSum_coeff]
      congr 1
      rw [Finset.sum_eq_single i]
      · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
      · intro j _ hji
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hji.symm), mul_zero]
      · intro hi_not
        exact absurd (Finset.mem_range.mpr hir) hi_not
    simp_rw [hcoeff]
    exact ((summable_pow_mul_genCharlierWeight μ (r - 1 - i)).mul_left (P.coeff r)).congr
      fun k ↦ by ring
  · have hzero : ∀ k : ℕ,
        (C (P.coeff r) * ∑ j ∈ Finset.range r, C ((k : ℝ) ^ (r - 1 - j)) * X ^ j).coeff i = 0 := by
      intro k
      rw [coeff_C_mul, finsetSum_coeff]
      have : ∑ j ∈ Finset.range r, (C ((k : ℝ) ^ (r - 1 - j)) * X ^ j).coeff i = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjr : j < r := Finset.mem_range.mp hj
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
      rw [this, mul_zero]
    simp_rw [hzero, zero_mul]
    exact summable_zero

/-- Exact Stieltjes remainder identity
`P_n(z) \widehat{m}(z) - Q_n(z) = M_0(\mu)^{-1} \sum_{k=0}^\infty P_n(k) \rho_\mu(k) / (z - k)`. -/
theorem aeval_genCharlierPoly_mul_normalizedMarkovFunction_sub_secondKindPoly_eq
    {μ : ℝ} (hμ : 0 < μ) (n : ℕ) {z : ℂ} (hz : ∀ k : ℕ, z ≠ (k : ℂ)) :
    (genCharlierPoly μ n).aeval z * normalizedMarkovFunction μ z -
        (genCharlierSecondKindPoly μ n).aeval z =
      (1 / (genCharlierMoment μ 0 : ℂ)) *
        ∑' k : ℕ, ((Polynomial.eval (k : ℝ) (genCharlierPoly μ n) : ℝ) : ℂ) *
          (genCharlierWeight μ k : ℂ) / (z - (k : ℂ)) := by
  have hM0_ne : (genCharlierMoment μ 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (genCharlierMoment_zero_pos hμ).ne'
  have hsum_m := summable_genCharlierWeight_div_sub μ z
  have hsum_P := summable_poly_eval_mul_genCharlierWeight_div_sub μ (genCharlierPoly μ n) z
  have hdd_deg : ∀ y : ℝ, (dividedDiffPoly (genCharlierPoly μ n) y).natDegree < n + 1 := by
    intro y
    rcases dividedDiffPoly_natDegree_lt (genCharlierPoly_natDegree μ n).le y with h0 | hlt
    · simp [h0]
    · omega
  have hcoeff_real : ∀ i : ℕ,
      (∑' k : ℕ, (dividedDiffPoly (genCharlierPoly μ n) (k : ℝ)).coeff i *
          genCharlierWeight μ k) =
        genCharlierMoment μ 0 * (genCharlierSecondKindPoly μ n).coeff i := by
    have hpoly_eq : ∑ i' ∈ Finset.range (n + 1),
        C (∑' k : ℕ, (dividedDiffPoly (genCharlierPoly μ n) (k : ℝ)).coeff i' *
          genCharlierWeight μ k) * X ^ i' =
        C (genCharlierMoment μ 0) * genCharlierSecondKindPoly μ n := by
      refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
      refine Set.infinite_of_injective_forall_mem Nat.cast_injective fun m ↦ ?_
      simp only [Set.mem_ofPred_eq, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      have hs_m : ∀ i' ∈ Finset.range (n + 1),
          Summable fun k : ℕ ↦
            ((dividedDiffPoly (genCharlierPoly μ n) (k : ℝ)).coeff i' *
              genCharlierWeight μ k) * (m : ℝ) ^ i' :=
        fun i' _ ↦
          (dividedDiffPoly_coeff_mul_weight_summable μ (genCharlierPoly μ n) i').mul_right _
      have hswap_sym : ∀ k : ℕ,
          (dividedDiffPoly (genCharlierPoly μ n) (m : ℝ)).eval (k : ℝ) =
            (dividedDiffPoly (genCharlierPoly μ n) (k : ℝ)).eval (m : ℝ) := by
        intro k
        rcases eq_or_ne (m : ℝ) (k : ℝ) with hmk | hmk
        · rw [hmk]
        · have h1 := congrArg (eval (k : ℝ))
            (X_sub_C_mul_dividedDiffPoly (genCharlierPoly μ n) (m : ℝ))
          have h2 := congrArg (eval (m : ℝ))
            (X_sub_C_mul_dividedDiffPoly (genCharlierPoly μ n) (k : ℝ))
          simp only [eval_mul, eval_sub, eval_X, eval_C] at h1 h2
          have hsub1 : (k : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hmk)
          have hsub2 : (m : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr hmk
          have hL : (dividedDiffPoly (genCharlierPoly μ n) (m : ℝ)).eval (k : ℝ) =
              ((genCharlierPoly μ n).eval (k : ℝ) - (genCharlierPoly μ n).eval (m : ℝ)) /
                ((k : ℝ) - (m : ℝ)) := by
            rw [eq_div_iff hsub1, mul_comm, h1]
          have hR : (dividedDiffPoly (genCharlierPoly μ n) (k : ℝ)).eval (m : ℝ) =
              ((genCharlierPoly μ n).eval (m : ℝ) - (genCharlierPoly μ n).eval (k : ℝ)) /
                ((m : ℝ) - (k : ℝ)) := by
            rw [eq_div_iff hsub2, mul_comm, h2]
          rw [hL, hR]
          field_simp [hsub1, hsub2]
          ring
      have hsum_swap : (∑ i' ∈ Finset.range (n + 1),
          (∑' k : ℕ, (dividedDiffPoly (genCharlierPoly μ n) (k : ℝ)).coeff i' *
            genCharlierWeight μ k) * (m : ℝ) ^ i') =
          genCharlierInner μ (dividedDiffPoly (genCharlierPoly μ n) (m : ℝ)) 1 := by
        simp_rw [← tsum_mul_right]
        rw [← Summable.tsum_finsetSum hs_m, genCharlierInner_def]
        congr 1 with k
        rw [eval_one, mul_one, hswap_sym k, eval_eq_sum_range' (hdd_deg (k : ℝ)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_swap, eval_genCharlierSecondKindPoly_eq_inner hμ (m : ℝ) n]
      have hM0r : genCharlierMoment μ 0 ≠ 0 := (genCharlierMoment_zero_pos hμ).ne'
      field_simp [hM0r]
    intro i
    by_cases hi : i ∈ Finset.range (n + 1)
    · have hc := congrArg (fun p : ℝ[X] ↦ p.coeff i) hpoly_eq
      simp only [finsetSum_coeff, coeff_C_mul] at hc
      rw [Finset.sum_eq_single i] at hc
      · simpa [coeff_C_mul, coeff_X_pow] using hc
      · intro j _ hji
        rw [coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hji.symm), mul_zero]
      · intro hi_not
        exact absurd hi hi_not
    · have hin : n + 1 ≤ i := by simpa [Finset.mem_range] using hi
      have hzeroL : ∀ k : ℕ, (dividedDiffPoly (genCharlierPoly μ n) (k : ℝ)).coeff i = 0 :=
        fun k ↦ coeff_eq_zero_of_natDegree_lt ((hdd_deg (k : ℝ)).trans_le hin)
      have hdegQ : (genCharlierSecondKindPoly μ n).natDegree < i := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp; omega
        · rw [genCharlierSecondKindPoly_natDegree hn]; omega
      simp [hzeroL, coeff_eq_zero_of_natDegree_lt hdegQ]
  have hQ_tsum : (genCharlierSecondKindPoly μ n).aeval z =
      (1 / (genCharlierMoment μ 0 : ℂ)) *
        ∑' k : ℕ, (dividedDiffPoly (genCharlierPoly μ n) (k : ℝ)).aeval z *
          (genCharlierWeight μ k : ℂ) := by
    have hterm_sum : ∀ i ∈ Finset.range (n + 1),
        Summable fun k : ℕ ↦
          (((dividedDiffPoly (genCharlierPoly μ n) (k : ℝ)).coeff i *
            genCharlierWeight μ k : ℝ) : ℂ) * z ^ i :=
      fun i _ ↦ (Complex.summable_ofReal.mpr
        (dividedDiffPoly_coeff_mul_weight_summable μ (genCharlierPoly μ n) i)).mul_right _
    have hdd_sum : ∀ k : ℕ,
        (dividedDiffPoly (genCharlierPoly μ n) (k : ℝ)).aeval z * (genCharlierWeight μ k : ℂ) =
          ∑ i ∈ Finset.range (n + 1),
            (((dividedDiffPoly (genCharlierPoly μ n) (k : ℝ)).coeff i *
              genCharlierWeight μ k : ℝ) : ℂ) * z ^ i := by
      intro k
      rw [aeval_eq_sum_range' (hdd_deg (k : ℝ)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Algebra.smul_def, Complex.coe_algebraMap]
      push_cast
      ring
    simp_rw [hdd_sum]
    rw [Summable.tsum_finsetSum hterm_sum]
    have hdegQ : (genCharlierSecondKindPoly μ n).natDegree ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact (genCharlierSecondKindPoly_natDegree hn).le.trans (by omega)
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hdegQ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tsum_mul_right, ← Complex.ofReal_tsum, hcoeff_real i]
    simp only [Algebra.smul_def, Complex.coe_algebraMap]
    push_cast
    field_simp [hM0_ne]
  have hQ_eq : (genCharlierSecondKindPoly μ n).aeval z =
      (1 / (genCharlierMoment μ 0 : ℂ)) *
        ∑' k : ℕ, (((genCharlierPoly μ n).aeval z -
          ((Polynomial.eval (k : ℝ) (genCharlierPoly μ n) : ℝ) : ℂ)) / (z - (k : ℂ))) *
          (genCharlierWeight μ k : ℂ) := by
    rw [hQ_tsum]
    exact congrArg ((1 / (genCharlierMoment μ 0 : ℂ)) * ·) <| tsum_congr fun k ↦ by
      have hzk : z - (k : ℂ) ≠ 0 := sub_ne_zero.mpr (hz k)
      rw [div_mul_eq_mul_div, eq_div_iff hzk]
      have hdd_c := aeval_dividedDiffPoly_complex (genCharlierPoly μ n) (k : ℝ) z
      rw [Complex.ofReal_natCast] at hdd_c
      calc
        (dividedDiffPoly (genCharlierPoly μ n) (k : ℝ)).aeval z * (genCharlierWeight μ k : ℂ) *
            (z - (k : ℂ))
          = ((z - (k : ℂ)) * (dividedDiffPoly (genCharlierPoly μ n) (k : ℝ)).aeval z) *
              (genCharlierWeight μ k : ℂ) := by ring
        _ = ((genCharlierPoly μ n).aeval z -
              ((Polynomial.eval (k : ℝ) (genCharlierPoly μ n) : ℝ) : ℂ)) *
              (genCharlierWeight μ k : ℂ) := by rw [hdd_c]
  rw [hQ_eq, normalizedMarkovFunction_def, markovFunction_def]
  have h1 : (genCharlierPoly μ n).aeval z *
        ((∑' k : ℕ, (genCharlierWeight μ k : ℂ) / (z - (k : ℂ))) / (genCharlierMoment μ 0 : ℂ)) =
      (1 / (genCharlierMoment μ 0 : ℂ)) *
        ∑' k : ℕ, ((genCharlierPoly μ n).aeval z * (genCharlierWeight μ k : ℂ)) /
          (z - (k : ℂ)) := by
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm _ (genCharlierMoment μ 0 : ℂ)⁻¹,
      ← tsum_mul_left, one_div]
    exact congrArg ((genCharlierMoment μ 0 : ℂ)⁻¹ * ·) <| tsum_congr fun k ↦ by ring
  have hsum_left : Summable fun k : ℕ ↦
      ((genCharlierPoly μ n).aeval z * (genCharlierWeight μ k : ℂ)) / (z - (k : ℂ)) := by
    simpa [mul_div_assoc] using hsum_m.mul_left ((genCharlierPoly μ n).aeval z)
  have hsum_right : Summable fun k : ℕ ↦
      (((genCharlierPoly μ n).aeval z -
        ((Polynomial.eval (k : ℝ) (genCharlierPoly μ n) : ℝ) : ℂ)) / (z - (k : ℂ))) *
        (genCharlierWeight μ k : ℂ) :=
    (hsum_left.sub hsum_P).congr fun k ↦ by ring
  rw [h1, ← mul_sub, ← hsum_left.tsum_sub hsum_right]
  exact congrArg ((1 / (genCharlierMoment μ 0 : ℂ)) * ·) <| tsum_congr fun k ↦ by ring

theorem summable_poly_eval_mul_pow_mul_genCharlierWeight_div_rem
    (μ : ℝ) (P : ℝ[X]) (n : ℕ) {z : ℂ} (hz0 : z ≠ 0) :
    Summable fun k : ℕ ↦
      ((Polynomial.eval (k : ℝ) P : ℝ) : ℂ) * (k : ℂ) ^ n *
        (genCharlierWeight μ k : ℂ) / (z ^ n * (z - (k : ℂ))) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (‖z‖ + 1 : ℝ)
  have hzN : 0 < ‖z ^ n‖ := norm_pos_iff.mpr (pow_ne_zero n hz0)
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun k : ℕ ↦
      (|Polynomial.eval (k : ℝ) P| * (k : ℝ) ^ n * genCharlierWeight |μ| k) / ‖z ^ n‖) ?_ ?_
  · have hs := summable_eval_mul_eval_mul_genCharlierWeight |μ| P P
    refine (Summable.of_nonneg_of_le (fun k ↦ by
      have := genCharlierWeight_nonneg (abs_nonneg μ) k
      positivity) (fun k ↦ ?_)
      ((summable_pow_mul_genCharlierWeight |μ| (2 * n)).add hs)).div_const _
    have hw := genCharlierWeight_nonneg (abs_nonneg μ) k
    have hsq : |Polynomial.eval (k : ℝ) P| * (k : ℝ) ^ n ≤
        (k : ℝ) ^ (2 * n) + Polynomial.eval (k : ℝ) P * Polynomial.eval (k : ℝ) P := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) ^ n := by positivity
      have hp0 : 0 ≤ |Polynomial.eval (k : ℝ) P| := abs_nonneg _
      have h2n : (k : ℝ) ^ (2 * n) = ((k : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
      have hsq_p : |Polynomial.eval (k : ℝ) P| ^ 2 =
          Polynomial.eval (k : ℝ) P * Polynomial.eval (k : ℝ) P := by
        rw [sq_abs, sq]
      nlinarith [sq_nonneg (|Polynomial.eval (k : ℝ) P| - (k : ℝ) ^ n)]
    calc
      |Polynomial.eval (k : ℝ) P| * (k : ℝ) ^ n * genCharlierWeight |μ| k
        ≤ ((k : ℝ) ^ (2 * n) + Polynomial.eval (k : ℝ) P * Polynomial.eval (k : ℝ) P) *
            genCharlierWeight |μ| k := by gcongr
      _ = (k : ℝ) ^ (2 * n) * genCharlierWeight |μ| k +
            Polynomial.eval (k : ℝ) P * Polynomial.eval (k : ℝ) P *
              genCharlierWeight |μ| k := by ring
  · filter_upwards [eventually_ge_atTop K] with k hk
    have hk_ge : ‖z‖ + 1 ≤ (k : ℝ) := hK.trans (Nat.cast_le.mpr hk)
    have hsub_ge : 1 ≤ ‖z - (k : ℂ)‖ := by
      have h1 : ‖(k : ℂ)‖ - ‖z‖ ≤ ‖(k : ℂ) - z‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev, Complex.norm_natCast] at h1
      linarith
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_genCharlierWeight_eq, norm_pow, norm_pow,
      Complex.norm_natCast]
    have hnum_nonneg : 0 ≤ |Polynomial.eval (k : ℝ) P| * (k : ℝ) ^ n *
        genCharlierWeight |μ| k := by
      have := genCharlierWeight_nonneg (abs_nonneg μ) k
      positivity
    calc
      |Polynomial.eval (k : ℝ) P| * (k : ℝ) ^ n * genCharlierWeight |μ| k /
          (‖z‖ ^ n * ‖z - (k : ℂ)‖)
        ≤ |Polynomial.eval (k : ℝ) P| * (k : ℝ) ^ n * genCharlierWeight |μ| k /
            (‖z‖ ^ n * 1) := by gcongr
      _ = |Polynomial.eval (k : ℝ) P| * (k : ℝ) ^ n * genCharlierWeight |μ| k /
            ‖z‖ ^ n := by ring

/-- Padé remainder identity: `P_n(z) \widehat{m}(z) - Q_n(z)` has `O(z^{-(n+1)})` decay. -/
theorem aeval_genCharlierPoly_mul_normalizedMarkovFunction_sub_secondKindPoly_eq_rem
    {μ : ℝ} (hμ : 0 < μ) (n : ℕ) {z : ℂ} (hz0 : z ≠ 0) (hz : ∀ k : ℕ, z ≠ (k : ℂ)) :
    (genCharlierPoly μ n).aeval z * normalizedMarkovFunction μ z -
        (genCharlierSecondKindPoly μ n).aeval z =
      (1 / (genCharlierMoment μ 0 : ℂ)) *
        ∑' k : ℕ, ((Polynomial.eval (k : ℝ) (genCharlierPoly μ n) : ℝ) : ℂ) * (k : ℂ) ^ n *
          (genCharlierWeight μ k : ℂ) / (z ^ n * (z - (k : ℂ))) := by
  rw [aeval_genCharlierPoly_mul_normalizedMarkovFunction_sub_secondKindPoly_eq hμ n hz]
  congr 1
  have hterm : ∀ r ∈ Finset.range n,
      Summable fun k : ℕ ↦
        ((Polynomial.eval (k : ℝ) (genCharlierPoly μ n) : ℝ) : ℂ) * (genCharlierWeight μ k : ℂ) *
          ((k : ℂ) ^ r / z ^ (r + 1)) := by
    intro r _
    have hs : Summable fun k : ℕ ↦
        (((Polynomial.eval (k : ℝ) (genCharlierPoly μ n) * Polynomial.eval (k : ℝ) (X ^ r) *
          genCharlierWeight μ k : ℝ) : ℂ) / z ^ (r + 1)) :=
      (Complex.summable_ofReal.mpr
        (summable_eval_mul_eval_mul_genCharlierWeight μ (genCharlierPoly μ n) (X ^ r))).div_const _
    refine hs.congr fun k ↦ ?_
    simp only [eval_pow, eval_X]
    push_cast
    ring
  have hsum_rem :=
    summable_poly_eval_mul_pow_mul_genCharlierWeight_div_rem μ (genCharlierPoly μ n) n hz0
  have hsplit : (∑' k : ℕ, ((Polynomial.eval (k : ℝ) (genCharlierPoly μ n) : ℝ) : ℂ) *
        (genCharlierWeight μ k : ℂ) / (z - (k : ℂ))) =
      (∑' k : ℕ, ∑ r ∈ Finset.range n,
        ((Polynomial.eval (k : ℝ) (genCharlierPoly μ n) : ℝ) : ℂ) * (genCharlierWeight μ k : ℂ) *
          ((k : ℂ) ^ r / z ^ (r + 1))) +
      ∑' k : ℕ, ((Polynomial.eval (k : ℝ) (genCharlierPoly μ n) : ℝ) : ℂ) * (k : ℂ) ^ n *
        (genCharlierWeight μ k : ℂ) / (z ^ n * (z - (k : ℂ))) := by
    rw [← (summable_sum hterm).tsum_add hsum_rem]
    congr 1 with k
    rw [← Finset.mul_sum, div_eq_mul_one_div, geom_sum_div_sub hz0 (hz k) n]
    ring
  have horth_sum : (∑' k : ℕ, ∑ r ∈ Finset.range n,
        ((Polynomial.eval (k : ℝ) (genCharlierPoly μ n) : ℝ) : ℂ) * (genCharlierWeight μ k : ℂ) *
          ((k : ℂ) ^ r / z ^ (r + 1))) = 0 := by
    rw [Summable.tsum_finsetSum hterm]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrn : r < n := Finset.mem_range.mp hr
    have horth : genCharlierInner μ (X ^ r) (genCharlierPoly μ n) = 0 :=
      genCharlierInner_eq_zero_of_natDegree_lt hμ (Or.inr (by simp [hrn]))
    have hinner_eq : (∑' k : ℕ, ((Polynomial.eval (k : ℝ) (genCharlierPoly μ n) : ℝ) : ℂ) *
          (genCharlierWeight μ k : ℂ) * ((k : ℂ) ^ r / z ^ (r + 1))) =
        (genCharlierInner μ (X ^ r) (genCharlierPoly μ n) : ℂ) / z ^ (r + 1) := by
      rw [genCharlierInner_def, Complex.ofReal_tsum, ← tsum_div_const]
      congr 1 with k
      simp only [eval_pow, eval_X]
      push_cast
      ring
    rw [hinner_eq, horth, Complex.ofReal_zero, zero_div]
  rw [hsplit, horth_sum, zero_add]


end Papers.arxiv_2609_35895
