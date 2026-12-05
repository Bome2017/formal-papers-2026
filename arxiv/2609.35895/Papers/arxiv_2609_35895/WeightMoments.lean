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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Generalized Charlier Weight, Moments, and Monic Orthogonal Polynomials

Formalization of Section 2 (`\label{sec:weight-moments}`) of Hounkonnou (`arXiv:2609.35895v1`):
the generalized Charlier discrete weight `\rho_\mu(k) = \mu^k / (k!)^2` as the `\nu = 1`
specialization of `w_k(a, \nu) = a^k / ((\nu)_k k!)`, its discrete Pearson equation, moment
identities and modified Bessel representations `M_0(\mu), \dots, M_5(\mu)`, the Euler operator
identity `(\mu d/d\mu)^j I_0(2\sqrt{\mu}) = M_j(\mu)`, monic orthogonal polynomials `P_n`,
three-term recurrence coefficients `(\beta_n, \gamma_n)`, and initial values `\beta_0, \gamma_1`.

## Main declarations

* `Papers.«arxiv-2609.35895».genCharlierWeight`, `Papers.«arxiv-2609.35895».twoParamCharlierWeight`:
  the generalized Charlier weight `\rho_\mu(k)` and two-parameter family `w_k(a, \nu)`.
* `Papers.«arxiv-2609.35895».succ_sq_mul_genCharlierWeight_succ`,
  `Papers.«arxiv-2609.35895».forwardDiff_sq_mul_genCharlierWeight`:
  discrete Pearson equation `\Delta(k^2 \rho_\mu(k)) = (\mu - k^2) \rho_\mu(k)`.
* `Papers.«arxiv-2609.35895».genCharlierMoment`: moment sequence `M_j(\mu)`.
* `Papers.«arxiv-2609.35895».genCharlierMoment_zero`,
  `Papers.«arxiv-2609.35895».genCharlierMoment_one`,
  `Papers.«arxiv-2609.35895».genCharlierMoment_two`,
  `Papers.«arxiv-2609.35895».genCharlierMoment_three`,
  `Papers.«arxiv-2609.35895».genCharlierMoment_four`,
  `Papers.«arxiv-2609.35895».genCharlierMoment_five`:
  modified Bessel formulas for `M_0(\mu), \dots, M_5(\mu)`.
* `Papers.«arxiv-2609.35895».hasDerivAt_genCharlierMoment`,
  `Papers.«arxiv-2609.35895».genCharlierMoment_add_two`:
  Euler derivative and binomial recurrence.
* `Papers.«arxiv-2609.35895».genCharlierInner`, `Papers.«arxiv-2609.35895».genCharlierPoly`,
  `Papers.«arxiv-2609.35895».genCharlierNormSq`:
  discrete inner product, monic orthogonal polynomials `P_n`, and squared norms `h_n`.
* `Papers.«arxiv-2609.35895».betaCoeff`, `Papers.«arxiv-2609.35895».gammaCoeff`,
  `Papers.«arxiv-2609.35895».three_term_recurrence`,
  `Papers.«arxiv-2609.35895».betaCoeff_zero_eq_bessel`,
  `Papers.«arxiv-2609.35895».gammaCoeff_one_eq_sub_sq`:
  three-term recurrence and initial coefficients.

## Source correspondence

`Arxiv_Hounkonnou1_Sept_27_2026_submitted.tex`
(`arXiv:2609.35895v1`):
`\label{eq:generalized-charlier-weight}`, `\label{eq:two-parameter-charlier-weight}`,
`\label{eq:discrete-inner-product}`, `\label{eq:orthogonality}`, `\label{eq:pearson-equation}`,
`\label{eq:weight-ratio}`, `\label{eq:shifted-weight-identity}`, `\label{eq:moments-definition}`,
`\label{eq:moment-zero}`, `\label{eq:all-moments}`, `\label{eq:moment-one}`,
`\label{eq:moment-recurrence}`, `\label{eq:explicit-M0}`–`\label{eq:explicit-M5}`,
`\label{eq:beta-zero}`, `\label{eq:gamma-one-moment}`, `\label{eq:gamma-one}`.
-/

public section

noncomputable section

open Finset Filter Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2609_35895

/-! ### Weight and two-parameter specialization -/

/-- The generalized Charlier discrete weight `\rho_\mu(k) = \mu^k / (k!)^2` on `\mathbb{N}_0`. -/
@[expose] def genCharlierWeight (μ : ℝ) (k : ℕ) : ℝ :=
  μ ^ k / ((k ! : ℝ) ^ 2)

theorem genCharlierWeight_def (μ : ℝ) (k : ℕ) :
    genCharlierWeight μ k = μ ^ k / ((k ! : ℝ) ^ 2) :=
  rfl

@[simp]
theorem genCharlierWeight_zero (μ : ℝ) : genCharlierWeight μ 0 = 1 := by
  simp [genCharlierWeight_def]

theorem genCharlierWeight_pos {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    0 < genCharlierWeight μ k := by
  rw [genCharlierWeight_def]
  positivity

theorem genCharlierWeight_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    0 ≤ genCharlierWeight μ k := by
  rw [genCharlierWeight_def]
  positivity

/-- The two-parameter generalized Charlier weight `w_k(a, \nu) = a^k / ((\nu)_k k!)`. -/
@[expose] def twoParamCharlierWeight (a ν : ℝ) (k : ℕ) : ℝ :=
  a ^ k / ((ascPochhammer ℝ k).eval ν * (k ! : ℝ))

theorem twoParamCharlierWeight_def (a ν : ℝ) (k : ℕ) :
    twoParamCharlierWeight a ν k = a ^ k / ((ascPochhammer ℝ k).eval ν * (k ! : ℝ)) :=
  rfl

/-- Specialization `a = \mu`, `\nu = 1` recovers `\rho_\mu(k)`. -/
theorem twoParamCharlierWeight_one (μ : ℝ) (k : ℕ) :
    twoParamCharlierWeight μ 1 k = genCharlierWeight μ k := by
  rw [twoParamCharlierWeight_def, genCharlierWeight_def, ascPochhammer_eval_one, sq]

/-! ### Discrete Pearson equation -/

/-- Shifted weight identity `(k + 1)^2 \rho_\mu(k + 1) = \mu \rho_\mu(k)`. -/
theorem succ_sq_mul_genCharlierWeight_succ (μ : ℝ) (k : ℕ) :
    ((k + 1 : ℝ) ^ 2) * genCharlierWeight μ (k + 1) = μ * genCharlierWeight μ k := by
  rw [genCharlierWeight_def, genCharlierWeight_def, Nat.factorial_succ, pow_succ']
  push_cast
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp
  ring

/-- Weight ratio `\rho_\mu(k + 1) / \rho_\mu(k) = \mu / (k + 1)^2` for `\mu \ne 0`. -/
theorem genCharlierWeight_div_self {μ : ℝ} (hμ : μ ≠ 0) (k : ℕ) :
    genCharlierWeight μ (k + 1) / genCharlierWeight μ k = μ / ((k + 1 : ℝ) ^ 2) := by
  have hw : genCharlierWeight μ k ≠ 0 := by
    rw [genCharlierWeight_def]
    exact div_ne_zero (pow_ne_zero k hμ)
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
  have hk : ((k + 1 : ℝ) ^ 2) ≠ 0 := by positivity
  rw [div_eq_div_iff hw hk]
  linarith [succ_sq_mul_genCharlierWeight_succ μ k]

/-- Discrete Pearson equation `\Delta(k^2 \rho_\mu(k)) = (\mu - k^2) \rho_\mu(k)`. -/
theorem forwardDiff_sq_mul_genCharlierWeight (μ : ℝ) (k : ℕ) :
    ((k + 1 : ℝ) ^ 2) * genCharlierWeight μ (k + 1) - (k : ℝ) ^ 2 * genCharlierWeight μ k =
      (μ - (k : ℝ) ^ 2) * genCharlierWeight μ k := by
  rw [succ_sq_mul_genCharlierWeight_succ]
  ring

/-! ### Moments and Bessel representations -/

/-- Summability of `k^j \rho_\mu(k)` for any real `\mu` and `j \in \mathbb{N}_0`. -/
theorem summable_pow_mul_genCharlierWeight (μ : ℝ) (j : ℕ) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ j * genCharlierWeight μ k := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Finset.notMem_singleton.mp hk
    simp [genCharlierWeight_def, zero_pow hk0]
  · refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [genCharlierWeight_def]
      positivity
    · have hden : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (two_ne_zero)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim : Tendsto (fun k : ℕ ↦ ((1 + 1 / (k : ℝ)) ^ j * (|μ| / ((k : ℝ) + 1) ^ 2)))
          atTop (𝓝 ((1 + 0) ^ j * 0)) :=
        (Tendsto.pow (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat) j).mul
          (tendsto_const_nhds.div_atTop hden)
      simp only [add_zero, one_pow, mul_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hpos1 : (0 : ℝ) < (k : ℝ) ^ j := by positivity
      have hpos2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ j := by positivity
      rw [abs_mul, abs_mul, abs_of_pos hpos1, abs_of_pos hpos2, Nat.cast_succ]
      have hratio : |genCharlierWeight μ (k + 1)| / |genCharlierWeight μ k| =
          |μ| / ((k + 1 : ℝ) ^ 2) := by
        rw [genCharlierWeight_def, genCharlierWeight_def, Nat.factorial_succ, pow_succ']
        push_cast
        rw [abs_div, abs_div, abs_mul, abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℝ) * (k ! : ℝ)) ^ 2),
          abs_of_pos (by positivity : (0 : ℝ) < (k ! : ℝ) ^ 2)]
        field_simp
      calc
        ((1 + 1 / (k : ℝ)) ^ j * (|μ| / ((k : ℝ) + 1) ^ 2))
          = ((k + 1 : ℝ) ^ j / (k : ℝ) ^ j) *
              (|genCharlierWeight μ (k + 1)| / |genCharlierWeight μ k|) := by
              rw [one_add_div hk0, div_pow, hratio]
        _ = ((k + 1 : ℝ) ^ j * |genCharlierWeight μ (k + 1)|) /
              ((k : ℝ) ^ j * |genCharlierWeight μ k|) := by ring

/-- The `j`-th moment `M_j(\mu) = \sum_{k=0}^\infty k^j \rho_\mu(k)`. -/
@[expose] def genCharlierMoment (μ : ℝ) (j : ℕ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ j * genCharlierWeight μ k

theorem genCharlierMoment_def (μ : ℝ) (j : ℕ) :
    genCharlierMoment μ j = ∑' k : ℕ, (k : ℝ) ^ j * genCharlierWeight μ k :=
  rfl

/-- Strict positivity of `M_j(\mu)` for `\mu > 0`. -/
theorem genCharlierMoment_pos {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    0 < genCharlierMoment μ j := by
  rw [genCharlierMoment_def]
  have hsum := summable_pow_mul_genCharlierWeight μ j
  have h1 : (0 : ℝ) < ((1 : ℕ) : ℝ) ^ j * genCharlierWeight μ 1 := by
    have := genCharlierWeight_pos hμ 1
    positivity
  exact lt_of_lt_of_le h1 (hsum.le_tsum 1 fun k _ ↦ by
    have := genCharlierWeight_nonneg hμ.le k
    positivity)

/-- Zeroth moment `M_0(\mu) = I_0(2\sqrt{\mu})`. -/
theorem genCharlierMoment_zero {μ : ℝ} (hμ : 0 < μ) :
    genCharlierMoment μ 0 = Real.besselI 0 (2 * Real.sqrt μ) := by
  have hb := Real.hasSum_besselI_natCast 0 (2 * Real.sqrt μ)
  rw [genCharlierMoment_def]
  have h0 : Real.besselI ((0 : ℕ) : ℝ) (2 * Real.sqrt μ) = Real.besselI 0 (2 * Real.sqrt μ) := by
    simp
  rw [← h0, ← hb.tsum_eq]
  congr 1 with k
  simp only [add_zero, pow_zero, one_mul, genCharlierWeight_def,
    mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), pow_mul, Real.sq_sqrt hμ.le, sq]

theorem genCharlierMoment_zero_pos {μ : ℝ} (hμ : 0 < μ) :
    0 < genCharlierMoment μ 0 :=
  genCharlierMoment_pos hμ 0

/-- First moment `M_1(\mu) = \sqrt{\mu}\, I_1(2\sqrt{\mu})`. -/
theorem genCharlierMoment_one {μ : ℝ} (hμ : 0 < μ) :
    genCharlierMoment μ 1 = Real.sqrt μ * Real.besselI 1 (2 * Real.sqrt μ) := by
  have hb := (Real.hasSum_besselI_natCast 1 (2 * Real.sqrt μ)).mul_left (Real.sqrt μ)
  have h1 : Real.besselI ((1 : ℕ) : ℝ) (2 * Real.sqrt μ) = Real.besselI 1 (2 * Real.sqrt μ) := by
    simp
  rw [← h1]
  rw [genCharlierMoment_def]
  have hshift := (summable_pow_mul_genCharlierWeight μ 1).hasSum
  have hzero : ((0 : ℕ) : ℝ) ^ 1 * genCharlierWeight μ 0 = 0 := by simp
  have hsucc := (hasSum_nat_add_iff' 1).mpr hshift
  rw [Finset.sum_range_one, hzero, sub_zero] at hsucc
  refine hsucc.unique ?_
  refine hb.congr_fun fun k ↦ ?_
  have hs := Real.sqrt_pos.mpr hμ
  rw [genCharlierWeight_def, Nat.factorial_succ]
  push_cast
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), pow_add, pow_add,
    pow_mul (Real.sqrt μ) 2 k, Real.sq_sqrt hμ.le, pow_one, pow_one, pow_one]
  calc
    (k + 1 : ℝ) * (μ ^ k * μ / (((k + 1 : ℝ) * (k ! : ℝ)) ^ 2))
      = (k + 1 : ℝ) * (μ ^ k * (Real.sqrt μ ^ 2) / (((k + 1 : ℝ) * (k ! : ℝ)) ^ 2)) := by
          rw [Real.sq_sqrt hμ.le]
    _ = Real.sqrt μ * (μ ^ k * Real.sqrt μ / ((k ! : ℝ) * ((k + 1 : ℝ) * (k ! : ℝ)))) := by
          field_simp

/-- Termwise differentiation of moments: `\frac{d}{d\mu} M_j(\mu) = M_{j+1}(\mu) / \mu`. -/
theorem hasDerivAt_genCharlierMoment (j : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (fun t ↦ genCharlierMoment t j) (genCharlierMoment μ (j + 1) / μ) μ := by
  let R : ℝ := μ + 1
  have hR : 0 < R := by linarith
  let tSet : Set ℝ := Set.Ioo (μ / 2) R
  have hμ_mem : μ ∈ tSet := ⟨by linarith, by linarith⟩
  let f : ℕ → ℝ → ℝ := fun k t ↦ (k : ℝ) ^ j * genCharlierWeight t k
  let f' : ℕ → ℝ → ℝ := fun k t ↦ (k : ℝ) ^ (j + 1) * (t ^ (k - 1) / ((k ! : ℝ) ^ 2))
  let bound : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (j + 1) * (R ^ (k - 1) / ((k ! : ℝ) ^ 2))
  have hbound_sum : Summable bound := by
    have h1 := (summable_pow_mul_genCharlierWeight R (j + 1)).div_const R
    refine h1.congr fun k ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [bound]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simp only [bound, genCharlierWeight_def, Nat.succ_sub_one, pow_succ]
      field_simp [hR.ne']
  have hderiv : ∀ k : ℕ, ∀ t ∈ tSet, HasDerivAt (f k) (f' k t) t := by
    intro k t _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : f 0 = fun _ ↦ (0 : ℝ) ^ j := by ext x; simp [f]
      rw [h0]
      simpa [f'] using hasDerivAt_const t ((0 : ℝ) ^ j)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t :=
        hasDerivAt_pow (m + 1) t
      have hd2 := (hd.div_const (((m + 1)! : ℝ) ^ 2)).const_mul (((m + 1 : ℕ) : ℝ) ^ j)
      refine hd2.congr_deriv ?_
      simp only [f', Nat.succ_sub_one, pow_succ']
      ring
  have hle : ∀ k : ℕ, ∀ t ∈ tSet, ‖f' k t‖ ≤ bound k := by
    intro k t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have htR : t ≤ R := ht.2.le
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hfac0 : (0 : ℝ) ≤ (k ! : ℝ) := Nat.cast_nonneg k !
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp only [f', bound]
    gcongr
  have hmain := hasDerivAt_tsum_of_isPreconnected hbound_sum isOpen_Ioo isPreconnected_Ioo
    hderiv hle hμ_mem (summable_pow_mul_genCharlierWeight μ j) hμ_mem
  have hval : ∑' k : ℕ, f' k μ = genCharlierMoment μ (j + 1) / μ := by
    rw [genCharlierMoment_def, ← tsum_div_const]
    congr 1 with k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [f']
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simp only [f', genCharlierWeight_def, Nat.succ_sub_one, pow_succ]
      field_simp [hμ.ne']
  rwa [hval] at hmain

/-- Euler differential operator `\vartheta_\mu f(\mu) = \mu \frac{d}{d\mu} f(\mu)` applied to
`M_j(\mu)` yields `M_{j+1}(\mu)`. -/
theorem eulerDeriv_genCharlierMoment (j : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    μ * deriv (fun t ↦ genCharlierMoment t j) μ = genCharlierMoment μ (j + 1) := by
  rw [(hasDerivAt_genCharlierMoment j hμ).deriv, mul_div_cancel₀ _ hμ.ne']

/-- Iterated Euler operator `(\mu \frac{d}{d\mu})^j M_0(\mu) = M_j(\mu)`. -/
theorem eulerDeriv_iterate_genCharlierMoment (j : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ((fun g : ℝ → ℝ ↦ fun t ↦ t * deriv g t)^[j]) (fun t ↦ genCharlierMoment t 0) μ =
      genCharlierMoment μ j := by
  induction j generalizing μ with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have heq : (fun t ↦ ((fun g : ℝ → ℝ ↦ fun s ↦ s * deriv g s)^[j])
        (fun s ↦ genCharlierMoment s 0) t) =ᶠ[𝓝 μ] fun t ↦ genCharlierMoment t j := by
      filter_upwards [Ioi_mem_nhds hμ] with t ht using ih ht
    rw [heq.deriv_eq, eulerDeriv_genCharlierMoment j hμ]

/-- Iterated Euler operator `(\mu \frac{d}{d\mu})^j I_0(2\sqrt{\mu}) = M_j(\mu)`
(`\label{eq:all-moments}`). -/
theorem eulerDeriv_iterate_besselI_zero (j : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ((fun g : ℝ → ℝ ↦ fun t ↦ t * deriv g t)^[j])
        (fun t ↦ Real.besselI 0 (2 * Real.sqrt t)) μ =
      genCharlierMoment μ j := by
  have heq : (fun t ↦ Real.besselI 0 (2 * Real.sqrt t)) =ᶠ[𝓝 μ]
      fun t ↦ genCharlierMoment t 0 := by
    filter_upwards [Ioi_mem_nhds hμ] with t ht using (genCharlierMoment_zero ht).symm
  have hiter : ∀ k : ℕ, ∀ x : ℝ, 0 < x →
      ((fun g : ℝ → ℝ ↦ fun t ↦ t * deriv g t)^[k])
        (fun t ↦ Real.besselI 0 (2 * Real.sqrt t)) x =
      ((fun g : ℝ → ℝ ↦ fun t ↦ t * deriv g t)^[k])
        (fun t ↦ genCharlierMoment t 0) x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      exact (genCharlierMoment_zero hx).symm
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hloc : ((fun g : ℝ → ℝ ↦ fun t ↦ t * deriv g t)^[k])
            (fun t ↦ Real.besselI 0 (2 * Real.sqrt t)) =ᶠ[𝓝 x]
          ((fun g : ℝ → ℝ ↦ fun t ↦ t * deriv g t)^[k])
            (fun t ↦ genCharlierMoment t 0) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy using ih y hy
      rw [hloc.deriv_eq]
  rw [hiter j μ hμ, eulerDeriv_iterate_genCharlierMoment j hμ]

/-- Binomial recurrence `M_{j+2}(\mu) = \mu \sum_{\ell=0}^j \binom{j}{\ell} M_\ell(\mu)`. -/
theorem genCharlierMoment_add_two (μ : ℝ) (j : ℕ) :
    genCharlierMoment μ (j + 2) =
      μ * ∑ l ∈ Finset.range (j + 1), (Nat.choose j l : ℝ) * genCharlierMoment μ l := by
  rw [genCharlierMoment_def]
  have hshift := (summable_pow_mul_genCharlierWeight μ (j + 2)).hasSum
  have hzero : ((0 : ℕ) : ℝ) ^ (j + 2) * genCharlierWeight μ 0 = 0 := by simp
  have hsucc := (hasSum_nat_add_iff' 1).mpr hshift
  rw [Finset.sum_range_one, hzero, sub_zero] at hsucc
  have hterm : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (j + 2) * genCharlierWeight μ (k + 1) =
      μ * ∑ l ∈ Finset.range (j + 1),
        (Nat.choose j l : ℝ) * ((k : ℝ) ^ l * genCharlierWeight μ k) := by
    intro k
    push_cast
    rw [pow_add, mul_assoc, succ_sq_mul_genCharlierWeight_succ, add_pow]
    rw [Finset.sum_mul]
    simp only [one_pow, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hsum_inner : ∀ l ∈ Finset.range (j + 1),
      Summable fun k : ℕ ↦ (Nat.choose j l : ℝ) * ((k : ℝ) ^ l * genCharlierWeight μ k) :=
    fun l _ ↦ (summable_pow_mul_genCharlierWeight μ l).mul_left _
  have htot := ((summable_sum hsum_inner).hasSum).mul_left μ
  have htot2 : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (j + 2) * genCharlierWeight μ (k + 1))
      (μ * ∑' k : ℕ, ∑ l ∈ Finset.range (j + 1),
        (Nat.choose j l : ℝ) * ((k : ℝ) ^ l * genCharlierWeight μ k)) :=
    htot.congr_fun fun k ↦ hterm k
  rw [hsucc.unique htot2, Summable.tsum_finsetSum hsum_inner]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [tsum_mul_left, genCharlierMoment_def]

/-- Explicit second moment `M_2(\mu) = \mu I_0(2\sqrt{\mu})`. -/
theorem genCharlierMoment_two {μ : ℝ} (hμ : 0 < μ) :
    genCharlierMoment μ 2 = μ * Real.besselI 0 (2 * Real.sqrt μ) := by
  have h := genCharlierMoment_add_two μ 0
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self,
    Nat.cast_one, one_mul, genCharlierMoment_zero hμ] at h
  exact h

/-- Explicit third moment `M_3(\mu) = \mu I_0(2\sqrt{\mu}) + \mu^{3/2} I_1(2\sqrt{\mu})`. -/
theorem genCharlierMoment_three {μ : ℝ} (hμ : 0 < μ) :
    genCharlierMoment μ 3 =
      μ * Real.besselI 0 (2 * Real.sqrt μ) +
        μ ^ (3 / 2 : ℝ) * Real.besselI 1 (2 * Real.sqrt μ) := by
  have h := genCharlierMoment_add_two μ 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
    genCharlierMoment_zero hμ, genCharlierMoment_one hμ] at h
  have hpow : μ * (Real.sqrt μ * Real.besselI 1 (2 * Real.sqrt μ)) =
      μ ^ (3 / 2 : ℝ) * Real.besselI 1 (2 * Real.sqrt μ) := by
    rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_one_add' hμ.le (by norm_num)]
    norm_num
  linarith

/-- Explicit fourth moment
`M_4(\mu) = \mu(1+\mu)I_0(2\sqrt{\mu}) + 2\mu^{3/2}I_1(2\sqrt{\mu})`. -/
theorem genCharlierMoment_four {μ : ℝ} (hμ : 0 < μ) :
    genCharlierMoment μ 4 =
      μ * (1 + μ) * Real.besselI 0 (2 * Real.sqrt μ) +
        2 * μ ^ (3 / 2 : ℝ) * Real.besselI 1 (2 * Real.sqrt μ) := by
  have h := genCharlierMoment_add_two μ 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    Nat.cast_one, Nat.cast_ofNat, one_mul, genCharlierMoment_zero hμ,
    genCharlierMoment_one hμ, genCharlierMoment_two hμ] at h
  have hpow : μ * (Real.sqrt μ * Real.besselI 1 (2 * Real.sqrt μ)) =
      μ ^ (3 / 2 : ℝ) * Real.besselI 1 (2 * Real.sqrt μ) := by
    rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_one_add' hμ.le (by norm_num)]
    norm_num
  linarith

/-- Explicit fifth moment
`M_5(\mu) = \mu(1+4\mu)I_0(2\sqrt{\mu}) + \mu^{3/2}(3+\mu)I_1(2\sqrt{\mu})`. -/
theorem genCharlierMoment_five {μ : ℝ} (hμ : 0 < μ) :
    genCharlierMoment μ 5 =
      μ * (1 + 4 * μ) * Real.besselI 0 (2 * Real.sqrt μ) +
        μ ^ (3 / 2 : ℝ) * (3 + μ) * Real.besselI 1 (2 * Real.sqrt μ) := by
  have h := genCharlierMoment_add_two μ 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    show Nat.choose 3 2 = 3 by decide, Nat.cast_one, Nat.cast_ofNat, one_mul,
    genCharlierMoment_zero hμ, genCharlierMoment_one hμ,
    genCharlierMoment_two hμ, genCharlierMoment_three hμ] at h
  have hpow : μ * (Real.sqrt μ * Real.besselI 1 (2 * Real.sqrt μ)) =
      μ ^ (3 / 2 : ℝ) * Real.besselI 1 (2 * Real.sqrt μ) := by
    rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_one_add' hμ.le (by norm_num)]
    norm_num
  linarith

/-! ### Discrete inner product and monic orthogonal polynomials -/

/-- Summability of `f(k) g(k) \rho_\mu(k)` for arbitrary real polynomials `f, g`. -/
theorem summable_eval_mul_eval_mul_genCharlierWeight (μ : ℝ) (f g : ℝ[X]) :
    Summable fun k : ℕ ↦ f.eval (k : ℝ) * g.eval (k : ℝ) * genCharlierWeight μ k := by
  have hexp : ∀ k : ℕ, f.eval (k : ℝ) * g.eval (k : ℝ) * genCharlierWeight μ k =
      ∑ i ∈ Finset.range ((f * g).natDegree + 1),
        (f * g).coeff i * ((k : ℝ) ^ i * genCharlierWeight μ k) := by
    intro k
    rw [← eval_mul, eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hexp]
  exact summable_sum fun i _ ↦ (summable_pow_mul_genCharlierWeight μ i).mul_left _

/-- Discrete inner product `\langle f, g \rangle_\mu = \sum_{k=0}^\infty f(k) g(k) \rho_\mu(k)`. -/
@[expose] def genCharlierInner (μ : ℝ) (f g : ℝ[X]) : ℝ :=
  ∑' k : ℕ, f.eval (k : ℝ) * g.eval (k : ℝ) * genCharlierWeight μ k

theorem genCharlierInner_def (μ : ℝ) (f g : ℝ[X]) :
    genCharlierInner μ f g =
      ∑' k : ℕ, f.eval (k : ℝ) * g.eval (k : ℝ) * genCharlierWeight μ k :=
  rfl

theorem genCharlierInner_comm (μ : ℝ) (f g : ℝ[X]) :
    genCharlierInner μ f g = genCharlierInner μ g f := by
  simp only [genCharlierInner_def]
  congr 1 with k
  ring

@[simp]
theorem genCharlierInner_zero_left (μ : ℝ) (g : ℝ[X]) :
    genCharlierInner μ 0 g = 0 := by
  simp [genCharlierInner_def]

@[simp]
theorem genCharlierInner_zero_right (μ : ℝ) (f : ℝ[X]) :
    genCharlierInner μ f 0 = 0 := by
  simp [genCharlierInner_def]

theorem genCharlierInner_add_left (μ : ℝ) (f₁ f₂ g : ℝ[X]) :
    genCharlierInner μ (f₁ + f₂) g = genCharlierInner μ f₁ g + genCharlierInner μ f₂ g := by
  simp only [genCharlierInner_def, eval_add]
  rw [← (summable_eval_mul_eval_mul_genCharlierWeight μ f₁ g).tsum_add
    (summable_eval_mul_eval_mul_genCharlierWeight μ f₂ g)]
  congr 1 with k
  ring

theorem genCharlierInner_sub_left (μ : ℝ) (f₁ f₂ g : ℝ[X]) :
    genCharlierInner μ (f₁ - f₂) g = genCharlierInner μ f₁ g - genCharlierInner μ f₂ g := by
  simp only [genCharlierInner_def, eval_sub]
  rw [← (summable_eval_mul_eval_mul_genCharlierWeight μ f₁ g).tsum_sub
    (summable_eval_mul_eval_mul_genCharlierWeight μ f₂ g)]
  congr 1 with k
  ring

theorem genCharlierInner_smul_left (μ c : ℝ) (f g : ℝ[X]) :
    genCharlierInner μ (C c * f) g = c * genCharlierInner μ f g := by
  simp only [genCharlierInner_def, eval_mul, eval_C, ← tsum_mul_left]
  congr 1 with k
  ring

theorem genCharlierInner_X_mul_left (μ : ℝ) (f g : ℝ[X]) :
    genCharlierInner μ (X * f) g = genCharlierInner μ f (X * g) := by
  simp only [genCharlierInner_def, eval_mul, eval_X]
  congr 1 with k
  ring

theorem genCharlierInner_X_pow (μ : ℝ) (j k : ℕ) :
    genCharlierInner μ (X ^ j) (X ^ k) = genCharlierMoment μ (j + k) := by
  simp only [genCharlierInner_def, genCharlierMoment_def, eval_pow, eval_X, pow_add]

/-- Positive definiteness of `\langle \cdot, \cdot \rangle_\mu` on `ℝ[X]` for `\mu > 0`. -/
theorem genCharlierInner_self_pos {μ : ℝ} (hμ : 0 < μ) {f : ℝ[X]} (hf : f ≠ 0) :
    0 < genCharlierInner μ f f := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, f.eval (k₀ : ℝ) ≠ 0 := by
    by_contra h
    push Not at h
    have hroot : ∀ k : ℕ, (k : ℝ) ∈ f.roots := fun k ↦ (mem_roots hf).mpr (h k)
    have hsub : Set.range (Nat.cast : ℕ → ℝ) ⊆ {x : ℝ | x ∈ f.roots} := by
      rintro _ ⟨k, rfl⟩
      exact hroot k
    exact (Set.infinite_range_of_injective Nat.cast_injective).mono hsub f.roots.finite_toSet
  rw [genCharlierInner_def]
  have hsum := summable_eval_mul_eval_mul_genCharlierWeight μ f f
  have hpos : 0 < f.eval (k₀ : ℝ) * f.eval (k₀ : ℝ) * genCharlierWeight μ k₀ := by
    have hw := genCharlierWeight_pos hμ k₀
    have hsq : 0 < f.eval (k₀ : ℝ) * f.eval (k₀ : ℝ) := mul_self_pos.mpr hk₀
    positivity
  exact lt_of_lt_of_le hpos (hsum.le_tsum k₀ fun k _ ↦ by
    have hw := genCharlierWeight_nonneg hμ.le k
    have hsq : 0 ≤ f.eval (k : ℝ) * f.eval (k : ℝ) := mul_self_nonneg _
    positivity)

/-- Gram-Schmidt monic orthogonal polynomials `(P_n)_{n\ge 0}` for `\rho_\mu`. -/
def genCharlierPoly (μ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 =>
    X ^ (n + 1) -
      ∑ j ∈ (Finset.range (n + 1)).attach,
        C (genCharlierInner μ (X ^ (n + 1)) (genCharlierPoly μ j.1) /
            genCharlierInner μ (genCharlierPoly μ j.1) (genCharlierPoly μ j.1)) *
          genCharlierPoly μ j.1
termination_by n => n
decreasing_by exact Finset.mem_range.mp j.2

/-- Squared norm `h_n = \langle P_n, P_n \rangle_\mu`. -/
@[expose] def genCharlierNormSq (μ : ℝ) (n : ℕ) : ℝ :=
  genCharlierInner μ (genCharlierPoly μ n) (genCharlierPoly μ n)

theorem genCharlierNormSq_def (μ : ℝ) (n : ℕ) :
    genCharlierNormSq μ n = genCharlierInner μ (genCharlierPoly μ n) (genCharlierPoly μ n) :=
  rfl

@[simp]
theorem genCharlierPoly_zero (μ : ℝ) : genCharlierPoly μ 0 = 1 := by
  rw [genCharlierPoly]

/-- Gram--Schmidt recurrence step for `genCharlierPoly μ (n + 1)`. -/
theorem genCharlierPoly_succ (μ : ℝ) (n : ℕ) :
    genCharlierPoly μ (n + 1) =
      X ^ (n + 1) -
        ∑ j ∈ Finset.range (n + 1),
          C (genCharlierInner μ (X ^ (n + 1)) (genCharlierPoly μ j) /
              genCharlierInner μ (genCharlierPoly μ j) (genCharlierPoly μ j)) *
            genCharlierPoly μ j := by
  rw [genCharlierPoly]
  congr 1
  exact Finset.sum_attach (Finset.range (n + 1)) fun j ↦
    C (genCharlierInner μ (X ^ (n + 1)) (genCharlierPoly μ j) /
        genCharlierInner μ (genCharlierPoly μ j) (genCharlierPoly μ j)) *
      genCharlierPoly μ j

private theorem genCharlierPoly_monic_and_natDegree (μ : ℝ) :
    ∀ n : ℕ, (genCharlierPoly μ n).Monic ∧ (genCharlierPoly μ n).natDegree = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [genCharlierPoly_zero]
      exact ⟨monic_one, natDegree_one⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hsum_deg :
          (∑ j ∈ Finset.range (k + 1),
            C (genCharlierInner μ (X ^ (k + 1)) (genCharlierPoly μ j) /
                genCharlierInner μ (genCharlierPoly μ j) (genCharlierPoly μ j)) *
              genCharlierPoly μ j).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
        refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe (k + 1))).mpr
          fun j hj ↦ ?_)
        have hj' : j < k + 1 := Finset.mem_range.mp hj
        refine (degree_mul_le _ _).trans_lt ((add_le_add degree_C_le le_rfl).trans_lt ?_)
        rw [zero_add, degree_eq_natDegree (ih j hj').1.ne_zero, (ih j hj').2]
        exact WithBot.coe_lt_coe.mpr hj'
      have hsub_deg :
          (∑ j ∈ Finset.range (k + 1),
            C (genCharlierInner μ (X ^ (k + 1)) (genCharlierPoly μ j) /
                genCharlierInner μ (genCharlierPoly μ j) (genCharlierPoly μ j)) *
              genCharlierPoly μ j).degree < (X ^ (k + 1) : ℝ[X]).degree := by
        simpa [degree_X_pow] using hsum_deg
      rw [genCharlierPoly_succ]
      refine ⟨(monic_X_pow (k + 1)).sub_of_left hsub_deg, ?_⟩
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow (k + 1)
      · rw [natDegree_X_pow]
        by_cases hS0 :
            (∑ j ∈ Finset.range (k + 1),
              C (genCharlierInner μ (X ^ (k + 1)) (genCharlierPoly μ j) /
                  genCharlierInner μ (genCharlierPoly μ j) (genCharlierPoly μ j)) *
                genCharlierPoly μ j) = 0
        · simp [hS0]
        · rw [degree_eq_natDegree hS0] at hsum_deg
          exact WithBot.coe_lt_coe.mp hsum_deg

theorem genCharlierPoly_monic (μ : ℝ) (n : ℕ) : (genCharlierPoly μ n).Monic :=
  (genCharlierPoly_monic_and_natDegree μ n).1

theorem genCharlierPoly_natDegree (μ : ℝ) (n : ℕ) : (genCharlierPoly μ n).natDegree = n :=
  (genCharlierPoly_monic_and_natDegree μ n).2

theorem genCharlierPoly_ne_zero (μ : ℝ) (n : ℕ) : genCharlierPoly μ n ≠ 0 :=
  (genCharlierPoly_monic μ n).ne_zero

theorem genCharlierNormSq_pos {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    0 < genCharlierNormSq μ n :=
  genCharlierInner_self_pos hμ (genCharlierPoly_ne_zero μ n)

/-- Orthogonality `\langle P_m, P_n \rangle_\mu = 0` for `m \ne n`. -/
theorem genCharlierInner_genCharlierPoly_of_ne {μ : ℝ} (hμ : 0 < μ) :
    ∀ {m n : ℕ}, m ≠ n → genCharlierInner μ (genCharlierPoly μ m) (genCharlierPoly μ n) = 0 := by
  suffices h : ∀ n : ℕ, ∀ m < n,
      genCharlierInner μ (genCharlierPoly μ m) (genCharlierPoly μ n) = 0 by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact h n m hlt
    · rw [genCharlierInner_comm]; exact h m n hgt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro m hm; omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      intro m hm
      rw [genCharlierInner_comm, genCharlierPoly_succ, genCharlierInner_sub_left]
      have hsum_inner :
          genCharlierInner μ
            (∑ j ∈ Finset.range (k + 1),
              C (genCharlierInner μ (X ^ (k + 1)) (genCharlierPoly μ j) /
                  genCharlierInner μ (genCharlierPoly μ j) (genCharlierPoly μ j)) *
                genCharlierPoly μ j)
            (genCharlierPoly μ m) =
          genCharlierInner μ (X ^ (k + 1)) (genCharlierPoly μ m) := by
        have hlin : ∀ s : Finset ℕ, ∀ f : ℕ → ℝ[X],
            genCharlierInner μ (∑ j ∈ s, f j) (genCharlierPoly μ m) =
              ∑ j ∈ s, genCharlierInner μ (f j) (genCharlierPoly μ m) := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ihs =>
            rw [Finset.sum_insert ha, genCharlierInner_add_left, ihs, Finset.sum_insert ha]
        rw [hlin, Finset.sum_eq_single m]
        · rw [genCharlierInner_smul_left, ← genCharlierNormSq_def,
            div_mul_cancel₀ _ (genCharlierNormSq_pos hμ m).ne']
        · intro j hj hjm
          rw [genCharlierInner_smul_left]
          have horth : genCharlierInner μ (genCharlierPoly μ j) (genCharlierPoly μ m) = 0 := by
            rcases lt_or_gt_of_ne hjm with hlt | hgt
            · exact ih m hm j hlt
            · rw [genCharlierInner_comm]; exact ih j (Finset.mem_range.mp hj) m hgt
          rw [horth, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hm) hnot
      rw [hsum_inner, sub_self]

@[simp]
theorem genCharlierInner_genCharlierPoly_self (μ : ℝ) (n : ℕ) :
    genCharlierInner μ (genCharlierPoly μ n) (genCharlierPoly μ n) = genCharlierNormSq μ n :=
  rfl

/-- Orthogonality relation `\langle P_n, P_m \rangle_\mu = h_n \delta_{nm}`. -/
theorem genCharlierInner_genCharlierPoly {μ : ℝ} (hμ : 0 < μ) (m n : ℕ) :
    genCharlierInner μ (genCharlierPoly μ m) (genCharlierPoly μ n) =
      if m = n then genCharlierNormSq μ n else 0 := by
  split_ifs with h
  · subst h; rfl
  · exact genCharlierInner_genCharlierPoly_of_ne hμ h

private lemma natDegree_sub_lt_of_monic_mul {Q P : ℝ[X]} {d : ℕ}
    (hQ : Q ≠ 0) (hQd : Q.natDegree = d) (hP : P.Monic) (hPd : P.natDegree = d)
    (hsub : Q - C Q.leadingCoeff * P ≠ 0) :
    (Q - C Q.leadingCoeff * P).natDegree < d := by
  have hterm : (C Q.leadingCoeff * P).natDegree = d := by
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hQ), hPd]
  have hlc : (C Q.leadingCoeff * P).leadingCoeff = Q.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C, hP.leadingCoeff, mul_one]
  have hdeg_le : (Q - C Q.leadingCoeff * P).natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le hQd.le hterm.le)
  refine lt_of_le_of_ne hdeg_le fun heq ↦ ?_
  have hcoeff_d : (Q - C Q.leadingCoeff * P).coeff d = 0 := by
    rw [coeff_sub]
    have hc1 : Q.coeff d = Q.leadingCoeff := by rw [← hQd, coeff_natDegree]
    have hc2 : (C Q.leadingCoeff * P).coeff d = (C Q.leadingCoeff * P).leadingCoeff := by
      rw [← hterm, coeff_natDegree]
    rw [hc1, hc2, hlc, sub_self]
  have hlc_zero : (Q - C Q.leadingCoeff * P).leadingCoeff = 0 := by
    rw [leadingCoeff, heq, hcoeff_d]
  exact leadingCoeff_ne_zero.mpr hsub hlc_zero

/-- Every polynomial of degree `< n` is orthogonal to `P_n`. -/
theorem genCharlierInner_eq_zero_of_natDegree_lt {μ : ℝ} (hμ : 0 < μ)
    {Q : ℝ[X]} {n : ℕ} (hQ : Q = 0 ∨ Q.natDegree < n) :
    genCharlierInner μ Q (genCharlierPoly μ n) = 0 := by
  rcases hQ with rfl | hdeg
  · simp
  · suffices hgen : ∀ k : ℕ, ∀ R : ℝ[X], R.natDegree = k → R.natDegree < n →
        genCharlierInner μ R (genCharlierPoly μ n) = 0 from hgen Q.natDegree Q rfl hdeg
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro R hk hRn
      rcases eq_or_ne R 0 with rfl | hR0
      · simp
      · let d := R.natDegree
        have hd : d < n := hRn
        let R' := R - C R.leadingCoeff * genCharlierPoly μ d
        have hR' : R' = 0 ∨ R'.natDegree < d := by
          by_cases h0' : R' = 0
          · exact Or.inl h0'
          · exact Or.inr (natDegree_sub_lt_of_monic_mul hR0 rfl
              (genCharlierPoly_monic μ d) (genCharlierPoly_natDegree μ d) h0')
        have hdecomp : R = R' + C R.leadingCoeff * genCharlierPoly μ d := by simp [R']
        rw [hdecomp, genCharlierInner_add_left, genCharlierInner_smul_left,
          genCharlierInner_genCharlierPoly_of_ne hμ hd.ne, mul_zero, add_zero]
        rcases hR' with h0' | hlt
        · rw [h0', genCharlierInner_zero_left]
        · exact ih R'.natDegree (hk ▸ hlt) R' rfl (hlt.trans hd)

/-- Uniqueness of the monic orthogonal polynomial sequence `(P_n)_{n\ge 0}`. -/
theorem eq_genCharlierPoly_of_orthogonal {μ : ℝ} (hμ : 0 < μ) {Q : ℕ → ℝ[X]}
    (hmon : ∀ n, (Q n).Monic) (hdeg : ∀ n, (Q n).natDegree = n)
    (horth : ∀ m n, m ≠ n → genCharlierInner μ (Q m) (Q n) = 0) (n : ℕ) :
    Q n = genCharlierPoly μ n := by
  have hdiff_deg : Q n - genCharlierPoly μ n = 0 ∨ (Q n - genCharlierPoly μ n).natDegree < n := by
    by_cases h0 : Q n - genCharlierPoly μ n = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have hsub := natDegree_sub_lt_of_monic_mul (hmon n).ne_zero (hdeg n)
        (genCharlierPoly_monic μ n) (genCharlierPoly_natDegree μ n)
        (by simpa [(hmon n).leadingCoeff] using h0)
      simpa [(hmon n).leadingCoeff] using hsub
  have hself : genCharlierInner μ (Q n - genCharlierPoly μ n) (Q n - genCharlierPoly μ n) = 0 := by
    rw [genCharlierInner_comm μ (Q n - genCharlierPoly μ n) (Q n - genCharlierPoly μ n),
      genCharlierInner_sub_left,
      genCharlierInner_comm μ (genCharlierPoly μ n) (Q n - genCharlierPoly μ n),
      genCharlierInner_eq_zero_of_natDegree_lt hμ hdiff_deg, sub_zero]
    rcases hdiff_deg with h0 | hlt
    · simp [h0]
    · suffices hgen : ∀ k : ℕ, ∀ R : ℝ[X], R.natDegree = k → R.natDegree < n →
          genCharlierInner μ R (Q n) = 0 by
        rw [genCharlierInner_comm]
        exact hgen (Q n - genCharlierPoly μ n).natDegree (Q n - genCharlierPoly μ n) rfl hlt
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ihk =>
        intro R hk hR
        rcases eq_or_ne R 0 with rfl | hR0
        · simp
        · let R' := R - C R.leadingCoeff * Q R.natDegree
          have hR'deg : R' = 0 ∨ R'.natDegree < R.natDegree := by
            by_cases h0' : R' = 0
            · exact Or.inl h0'
            · exact Or.inr (natDegree_sub_lt_of_monic_mul hR0 rfl
                (hmon R.natDegree) (hdeg R.natDegree) h0')
          have hdec : R = R' + C R.leadingCoeff * Q R.natDegree := by simp [R']
          rw [hdec, genCharlierInner_add_left, genCharlierInner_smul_left,
            horth R.natDegree n hR.ne, mul_zero, add_zero]
          rcases hR'deg with h0' | hlt'
          · simp [h0']
          · exact ihk R'.natDegree (hk ▸ hlt') R' rfl (hlt'.trans hR)
  by_contra hne
  exact (genCharlierInner_self_pos hμ
    ((sub_ne_zero (a := Q n) (b := genCharlierPoly μ n)).mpr hne)).ne' hself

/-! ### Three-term recurrence coefficients and initial values -/

/-- Diagonal three-term recurrence coefficient
`\beta_n(\mu) = \langle x P_n, P_n \rangle_\mu / h_n`. -/
@[expose] def betaCoeff (μ : ℝ) (n : ℕ) : ℝ :=
  genCharlierInner μ (X * genCharlierPoly μ n) (genCharlierPoly μ n) / genCharlierNormSq μ n

theorem betaCoeff_def (μ : ℝ) (n : ℕ) :
    betaCoeff μ n =
      genCharlierInner μ (X * genCharlierPoly μ n) (genCharlierPoly μ n) / genCharlierNormSq μ n :=
  rfl

/-- Subdiagonal three-term recurrence coefficient
`\gamma_n(\mu) = h_n / h_{n-1}` (`\gamma_0 = 0`). -/
@[expose] def gammaCoeff (μ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else genCharlierNormSq μ n / genCharlierNormSq μ (n - 1)

theorem gammaCoeff_def (μ : ℝ) (n : ℕ) :
    gammaCoeff μ n = if n = 0 then 0 else genCharlierNormSq μ n / genCharlierNormSq μ (n - 1) :=
  rfl

@[simp]
theorem gammaCoeff_zero (μ : ℝ) : gammaCoeff μ 0 = 0 :=
  rfl

@[simp]
theorem gammaCoeff_succ (μ : ℝ) (n : ℕ) :
    gammaCoeff μ (n + 1) = genCharlierNormSq μ (n + 1) / genCharlierNormSq μ n := by
  simp [gammaCoeff_def]

theorem gammaCoeff_pos {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    0 < gammaCoeff μ n := by
  rw [gammaCoeff_def, ite_eq_right (by omega)]
  exact div_pos (genCharlierNormSq_pos hμ n) (genCharlierNormSq_pos hμ (n - 1))

/-- Three-term recurrence relation
`x P_n(x) = P_{n+1}(x) + \beta_n P_n(x) + \gamma_n P_{n-1}(x)`. -/
theorem three_term_recurrence {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    X * genCharlierPoly μ n =
      genCharlierPoly μ (n + 1) + C (betaCoeff μ n) * genCharlierPoly μ n +
        C (gammaCoeff μ n) * genCharlierPoly μ (n - 1) := by
  let R := X * genCharlierPoly μ n - genCharlierPoly μ (n + 1) -
    C (betaCoeff μ n) * genCharlierPoly μ n - C (gammaCoeff μ n) * genCharlierPoly μ (n - 1)
  suffices hR : R = 0 by
    have h1 : X * genCharlierPoly μ n -
        (genCharlierPoly μ (n + 1) + C (betaCoeff μ n) * genCharlierPoly μ n +
          C (gammaCoeff μ n) * genCharlierPoly μ (n - 1)) = 0 := by
      dsimp only [R] at hR
      linear_combination hR
    exact sub_eq_zero.mp h1
  by_contra hR0
  have hXP_mon : (X * genCharlierPoly μ n).Monic := monic_X.mul (genCharlierPoly_monic μ n)
  have hXP_deg : (X * genCharlierPoly μ n).natDegree = n + 1 := by
    rw [natDegree_X_mul (genCharlierPoly_ne_zero μ n), genCharlierPoly_natDegree]
  have hdiff_deg : (X * genCharlierPoly μ n - genCharlierPoly μ (n + 1)).natDegree ≤ n := by
    by_cases h0 : X * genCharlierPoly μ n - genCharlierPoly μ (n + 1) = 0
    · simp [h0]
    · have hlt := natDegree_sub_lt_of_monic_mul hXP_mon.ne_zero hXP_deg
        (genCharlierPoly_monic μ (n + 1)) (genCharlierPoly_natDegree μ (n + 1))
        (by simpa [hXP_mon.leadingCoeff] using h0)
      rw [hXP_mon.leadingCoeff, C_1, one_mul] at hlt
      omega
  have hR_deg : R.natDegree ≤ n := by
    have h1 : (C (betaCoeff μ n) * genCharlierPoly μ n).natDegree ≤ n :=
      (natDegree_C_mul_le _ _).trans (genCharlierPoly_natDegree μ n).le
    have h2 : (C (gammaCoeff μ n) * genCharlierPoly μ (n - 1)).natDegree ≤ n :=
      (natDegree_C_mul_le _ _).trans ((genCharlierPoly_natDegree μ (n - 1)).le.trans (by omega))
    exact (natDegree_sub_le _ _).trans
      (max_le ((natDegree_sub_le _ _).trans (max_le hdiff_deg h1)) h2)
  have horth_all : ∀ m ≤ n, genCharlierInner μ R (genCharlierPoly μ m) = 0 := by
    intro m hm
    simp only [R, genCharlierInner_sub_left, genCharlierInner_smul_left]
    have hPn1 : genCharlierInner μ (genCharlierPoly μ (n + 1)) (genCharlierPoly μ m) = 0 :=
      genCharlierInner_genCharlierPoly_of_ne hμ (by omega)
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rw [hPn1, sub_zero, genCharlierInner_genCharlierPoly_self, betaCoeff_def,
        div_mul_cancel₀ _ (genCharlierNormSq_pos hμ m).ne', sub_self]
      have hpred : gammaCoeff μ m *
          genCharlierInner μ (genCharlierPoly μ (m - 1)) (genCharlierPoly μ m) = 0 := by
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · simp [gammaCoeff_zero]
        · rw [genCharlierInner_genCharlierPoly_of_ne hμ (by omega), mul_zero]
      rw [hpred, sub_zero]
    · have hPn : genCharlierInner μ (genCharlierPoly μ n) (genCharlierPoly μ m) = 0 :=
        genCharlierInner_genCharlierPoly_of_ne hμ hlt.ne'
      rw [hPn1, hPn, sub_zero, mul_zero, sub_zero]
      rcases eq_or_ne m (n - 1) with rfl | hmn1
      · have hn1 : 1 ≤ n := by omega
        rw [gammaCoeff_def, ite_eq_right (by omega), genCharlierInner_genCharlierPoly_self,
          div_mul_cancel₀ _ (genCharlierNormSq_pos hμ (n - 1)).ne',
          genCharlierInner_X_mul_left]
        have hstep : X * genCharlierPoly μ (n - 1) - genCharlierPoly μ n = 0 ∨
            (X * genCharlierPoly μ (n - 1) - genCharlierPoly μ n).natDegree < n := by
          by_cases h0 : X * genCharlierPoly μ (n - 1) - genCharlierPoly μ n = 0
          · exact Or.inl h0
          · refine Or.inr ?_
            have hmon1 : (X * genCharlierPoly μ (n - 1)).Monic :=
              monic_X.mul (genCharlierPoly_monic μ (n - 1))
            have hdeg1 : (X * genCharlierPoly μ (n - 1)).natDegree = n := by
              rw [natDegree_X_mul (genCharlierPoly_ne_zero μ (n - 1)),
                genCharlierPoly_natDegree]
              omega
            have hlt' := natDegree_sub_lt_of_monic_mul hmon1.ne_zero hdeg1
              (genCharlierPoly_monic μ n) (genCharlierPoly_natDegree μ n)
              (by simpa [hmon1.leadingCoeff] using h0)
            simpa [hmon1.leadingCoeff] using hlt'
        have hzero := genCharlierInner_eq_zero_of_natDegree_lt hμ hstep
        rw [genCharlierInner_sub_left, genCharlierInner_genCharlierPoly_self, sub_eq_zero] at hzero
        rw [genCharlierInner_comm, hzero, sub_self]
      · rw [genCharlierInner_genCharlierPoly_of_ne hμ hmn1.symm, mul_zero, sub_zero]
        have hXm_deg : (X * genCharlierPoly μ m).natDegree < n := by
          rw [natDegree_X_mul (genCharlierPoly_ne_zero μ m), genCharlierPoly_natDegree]
          omega
        rw [genCharlierInner_comm, ← genCharlierInner_X_mul_left,
          genCharlierInner_eq_zero_of_natDegree_lt hμ (Or.inr hXm_deg)]
  have hR_zero : R = 0 := by
    suffices h : ∀ Q : ℝ[X], Q.natDegree ≤ n →
        (∀ m ≤ n, genCharlierInner μ Q (genCharlierPoly μ m) = 0) → Q = 0 from
      h R hR_deg horth_all
    intro Q hQd horthQ
    by_contra hQ0
    let Qsub := Q - C Q.leadingCoeff * genCharlierPoly μ Q.natDegree
    have hdec : Q = Qsub + C Q.leadingCoeff * genCharlierPoly μ Q.natDegree := by
      simp [Qsub]
    have hsub_deg : Qsub = 0 ∨ Qsub.natDegree < Q.natDegree := by
      by_cases h0' : Qsub = 0
      · exact Or.inl h0'
      · exact Or.inr (natDegree_sub_lt_of_monic_mul hQ0 rfl
          (genCharlierPoly_monic μ Q.natDegree) (genCharlierPoly_natDegree μ Q.natDegree) h0')
    have hinner_d : genCharlierInner μ (Qsub + C Q.leadingCoeff * genCharlierPoly μ Q.natDegree)
        (genCharlierPoly μ Q.natDegree) = 0 := by
      rw [← hdec]
      exact horthQ Q.natDegree hQd
    rw [genCharlierInner_add_left, genCharlierInner_smul_left,
      genCharlierInner_eq_zero_of_natDegree_lt hμ hsub_deg, zero_add,
      genCharlierInner_genCharlierPoly_self] at hinner_d
    rcases mul_eq_zero.mp hinner_d with hlc | hnorm
    · exact leadingCoeff_ne_zero.mpr hQ0 hlc
    · exact (genCharlierNormSq_pos hμ Q.natDegree).ne' hnorm
  exact hR0 hR_zero

/-- Subleading coefficient relation
`\beta_n = (P_n).\mathrm{coeff}(n-1) - (P_{n+1}).\mathrm{coeff}(n)`. -/
theorem betaCoeff_eq_coeff_sub {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    betaCoeff μ n =
      (if n = 0 then 0 else (genCharlierPoly μ n).coeff (n - 1)) -
        (genCharlierPoly μ (n + 1)).coeff n := by
  have hrec := congrArg (fun p : ℝ[X] ↦ p.coeff n) (three_term_recurrence hμ n)
  simp only [coeff_add, coeff_C_mul] at hrec
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [gammaCoeff_zero, genCharlierPoly_zero, mul_one, zero_mul, add_zero,
      coeff_X_zero] at hrec
    have hc1 : ((1 : ℝ[X]).coeff 0) = 1 := by simp
    rw [hc1, mul_one] at hrec
    simp only [↓reduceIte, zero_sub]
    linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hdeg_pred : (genCharlierPoly μ m).coeff (m + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [genCharlierPoly_natDegree]; omega)
    have hcoeff_self : (genCharlierPoly μ (m + 1)).coeff (m + 1) = 1 := by
      have hm := (genCharlierPoly_monic μ (m + 1)).coeff_natDegree
      rwa [genCharlierPoly_natDegree] at hm
    rw [coeff_X_mul] at hrec
    simp only [Nat.succ_sub_one, hdeg_pred, hcoeff_self, mul_one, mul_zero, add_zero] at hrec
    rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one]
    linarith

/-- Telescoping sum `\sum_{j=0}^{n-1} \beta_j = -(P_n).\mathrm{coeff}(n-1)` for `n \ge 1`. -/
theorem sum_betaCoeff_eq_neg_coeff {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    ∑ j ∈ Finset.range n, betaCoeff μ j =
      -(if n = 0 then 0 else (genCharlierPoly μ n).coeff (n - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, betaCoeff_eq_coeff_sub hμ n,
      ite_eq_right (Nat.succ_ne_zero n), Nat.succ_sub_one]
    ring

/-- Initial diagonal recurrence coefficient `\beta_0 = M_1(\mu) / M_0(\mu)`. -/
theorem betaCoeff_zero_eq_moment_div (μ : ℝ) :
    betaCoeff μ 0 = genCharlierMoment μ 1 / genCharlierMoment μ 0 := by
  rw [betaCoeff_def, genCharlierNormSq_def, genCharlierPoly_zero, mul_one]
  have h1 : genCharlierInner μ X 1 = genCharlierMoment μ 1 := by
    simpa using genCharlierInner_X_pow μ 1 0
  have h0 : genCharlierInner μ 1 1 = genCharlierMoment μ 0 := by
    simpa using genCharlierInner_X_pow μ 0 0
  rw [h1, h0]

/-- Explicit Bessel formula `\beta_0 = \sqrt{\mu}\, I_1(2\sqrt{\mu}) / I_0(2\sqrt{\mu})`. -/
theorem betaCoeff_zero_eq_bessel {μ : ℝ} (hμ : 0 < μ) :
    betaCoeff μ 0 =
      Real.sqrt μ * (Real.besselI 1 (2 * Real.sqrt μ) / Real.besselI 0 (2 * Real.sqrt μ)) := by
  rw [betaCoeff_zero_eq_moment_div, genCharlierMoment_one hμ, genCharlierMoment_zero hμ,
    mul_div_assoc]

/-- Moment formula `\gamma_1 = (M_0 M_2 - M_1^2) / M_0^2`. -/
theorem gammaCoeff_one_eq_moment {μ : ℝ} (hμ : 0 < μ) :
    gammaCoeff μ 1 =
      (genCharlierMoment μ 0 * genCharlierMoment μ 2 - (genCharlierMoment μ 1) ^ 2) /
        (genCharlierMoment μ 0) ^ 2 := by
  have hP1 : genCharlierPoly μ 1 = X - C (betaCoeff μ 0) := by
    have hrec := three_term_recurrence hμ 0
    simp only [genCharlierPoly_zero, mul_one, gammaCoeff_zero, C_0, zero_mul, add_zero] at hrec
    exact eq_sub_of_add_eq hrec.symm
  have hh0 : genCharlierNormSq μ 0 = genCharlierMoment μ 0 := by
    simpa [genCharlierNormSq_def] using genCharlierInner_X_pow μ 0 0
  have hM0_ne : genCharlierMoment μ 0 ≠ 0 := (genCharlierMoment_zero_pos hμ).ne'
  have hh1 : genCharlierNormSq μ 1 =
      genCharlierMoment μ 2 - (genCharlierMoment μ 1) ^ 2 / genCharlierMoment μ 0 := by
    rw [genCharlierNormSq_def, hP1, genCharlierInner_sub_left,
      genCharlierInner_comm μ X (X - C (betaCoeff μ 0)),
      genCharlierInner_comm μ (C (betaCoeff μ 0)) (X - C (betaCoeff μ 0)),
      genCharlierInner_sub_left, genCharlierInner_sub_left]
    have hsm1 : genCharlierInner μ (C (betaCoeff μ 0)) X =
        betaCoeff μ 0 * genCharlierInner μ 1 X := by
      simpa using genCharlierInner_smul_left μ (betaCoeff μ 0) 1 X
    have hsm2 : genCharlierInner μ (C (betaCoeff μ 0)) (C (betaCoeff μ 0)) =
        betaCoeff μ 0 * genCharlierInner μ 1 (C (betaCoeff μ 0)) := by
      simpa using genCharlierInner_smul_left μ (betaCoeff μ 0) 1 (C (betaCoeff μ 0))
    have hsm3 : genCharlierInner μ 1 (C (betaCoeff μ 0)) =
        betaCoeff μ 0 * genCharlierInner μ 1 1 := by
      rw [genCharlierInner_comm]
      simpa using genCharlierInner_smul_left μ (betaCoeff μ 0) 1 1
    rw [genCharlierInner_comm μ X (C (betaCoeff μ 0)), hsm1, hsm2, hsm3,
      genCharlierInner_comm μ 1 X]
    have hX2 : genCharlierInner μ X X = genCharlierMoment μ 2 := by
      simpa using genCharlierInner_X_pow μ 1 1
    have hX1 : genCharlierInner μ X 1 = genCharlierMoment μ 1 := by
      simpa using genCharlierInner_X_pow μ 1 0
    have h11 : genCharlierInner μ 1 1 = genCharlierMoment μ 0 := by
      simpa using genCharlierInner_X_pow μ 0 0
    rw [hX2, hX1, h11, betaCoeff_zero_eq_moment_div]
    field_simp
    ring
  rw [gammaCoeff_succ, hh1, hh0]
  field_simp

/-- Explicit formula `\gamma_1 = \mu - \beta_0^2`. -/
theorem gammaCoeff_one_eq_sub_sq {μ : ℝ} (hμ : 0 < μ) :
    gammaCoeff μ 1 = μ - (betaCoeff μ 0) ^ 2 := by
  have hM0_ne : genCharlierMoment μ 0 ≠ 0 := (genCharlierMoment_zero_pos hμ).ne'
  rw [gammaCoeff_one_eq_moment hμ, genCharlierMoment_two hμ, ← genCharlierMoment_zero hμ,
    betaCoeff_zero_eq_moment_div]
  field_simp

end Papers.arxiv_2609_35895
