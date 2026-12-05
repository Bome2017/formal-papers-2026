module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, Annie Cuyt,
   "Approximation by short exponential sums with geometric error decay based on Gauss
   quadrature", arXiv:2606.03855 (v2), https://arxiv.org/abs/2606.03855. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03855.GaussianApprox
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# High-Precision Exponential Sum Approximation of the Error Function

Formalizes Section 3.3 of Plonka, Riebe, and Cuyt, integrating the
piecewise Gauss–Hermite exponential sum approximation of `exp (-t ^ 2)` (`σ = 1 / 2`) on
`[b_j, x] ⊆ [b_j, b_{j+1}]` to obtain the `(N + 1)`-term exponential sum representation of
`TauCeti.Real.erf x` together with the uniform subinterval error bound, interval-index selection
`⌊x / b_1⌋`, complex exponential-sum form, and intended-domain non-vacuity checks.

## Main declarations

* `Papers.arxiv_2606_03855.integral_exp_neg_mul_cos`:
  closed-form interval integral `∫ t in 0..b, exp (-2 * α * t) * cos (2 * ω * t)`.
* `Papers.arxiv_2606_03855.erfIntervalExpSum`,
  `Papers.arxiv_2606_03855.integral_gaussianShiftedExpSum_subinterval_eq`:
  piecewise Gauss–Hermite exponential sum approximation of `erf x` on `[b_j, b_{j+1}]` and its
  closed-form subinterval integral identity.
* `Papers.arxiv_2606_03855.abs_erf_sub_erfIntervalExpSum_le`:
  error bound for `erfIntervalExpSum` on `[b_j, b_{j+1}]` (Corollary 3.7, Eq. (3.7)).
* `Papers.arxiv_2606_03855.erfIntervalIndex`,
  `Papers.arxiv_2606_03855.mem_Ico_gaussGridNode_erfIntervalIndex`,
  `Papers.arxiv_2606_03855.abs_erf_sub_erfIntervalExpSum_index_le`:
  interval index `⌊x / b_1⌋` placing `x ∈ [b_j, b_{j+1})` for `0 ≤ x` and the resulting
  subinterval error bound.
* `Papers.arxiv_2606_03855.erfIntervalExpSum_eq_complex`:
  complex exponential-sum expansion of length `N + 1` including the constant term (Remark 3.8).
* `Papers.arxiv_2606_03855.gaussianApprox_example_nonvacuous`,
  `Papers.arxiv_2606_03855.erfApprox_example_nonvacuous`:
  intended-domain non-vacuity checks at the concrete parameters of Examples 3.5 and 3.9.

## Source correspondence (`arXiv:2606.03855v2`, `Exponential_quadrature_revisedb.tex`)

* Section 3.3 (`\label{ApproxErf}`, lines 1267–1383): Corollary 3.7 (`\label{ErfApproximation}`,
  Eq. (3.7) `\label{erf}`), Remark 3.8, and Example 3.9 (plus Example 3.5 check).
-/

public section

noncomputable section

open Finset MeasureTheory

namespace Papers.arxiv_2606_03855

/-- Closed-form damped-cosine interval integral: for `α ^ 2 + ω ^ 2 ≠ 0` and `b : ℝ`,
`∫ t in 0..b, exp (-2 * α * t) * cos (2 * ω * t) =
  (1 / (2 * (α ^ 2 + ω ^ 2))) *
    (exp (-2 * α * b) * (-α * cos (2 * ω * b) + ω * sin (2 * ω * b)) + α)`. -/
theorem integral_exp_neg_mul_cos {α ω : ℝ} (hαω : α ^ 2 + ω ^ 2 ≠ 0) (b : ℝ) :
    ∫ t in (0 : ℝ)..b, Real.exp (-2 * α * t) * Real.cos (2 * ω * t) =
      (1 / (2 * (α ^ 2 + ω ^ 2))) *
        (Real.exp (-2 * α * b) * (-α * Real.cos (2 * ω * b) + ω * Real.sin (2 * ω * b)) + α) := by
  let c : ℝ := 2 * (α ^ 2 + ω ^ 2)
  let F : ℝ → ℝ := fun t ↦
    (Real.exp (-2 * α * t) / c) * (-α * Real.cos (2 * ω * t) + ω * Real.sin (2 * ω * t))
  have hc_ne : c ≠ 0 := mul_ne_zero two_ne_zero hαω
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt F (Real.exp (-2 * α * t) * Real.cos (2 * ω * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * α * s) / c)
        (-2 * α * Real.exp (-2 * α * t) / c) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ -2 * α * s) (-2 * α) t := by
        simpa using (hasDerivAt_id' t).const_mul (-2 * α)
      refine ((Real.hasDerivAt_exp (-2 * α * t)).comp t ha |>.div_const c).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ -α * Real.cos (2 * ω * s) + ω * Real.sin (2 * ω * s))
        (2 * α * ω * Real.sin (2 * ω * t) + 2 * ω ^ 2 * Real.cos (2 * ω * t)) t := by
      have hb : HasDerivAt (fun s : ℝ ↦ 2 * ω * s) (2 * ω) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * ω)
      have hcos := ((Real.hasDerivAt_cos (2 * ω * t)).comp t hb).const_mul (-α)
      have hsin := ((Real.hasDerivAt_sin (2 * ω * t)).comp t hb).const_mul ω
      refine (hcos.add hsin).congr_deriv ?_
      ring
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [c]
    field_simp [hc_ne]
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-2 * α * t) * Real.cos (2 * ω * t)) volume 0 b :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Real.exp (-2 * α * t) * Real.cos (2 * ω * t)).intervalIntegrable 0 b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F, c]
  simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one]
  ring

/-- The `(N / 2)`-term Gauss–Hermite exponential sum approximating `erf x` on `[b_j, b_{j+1}]`
with `σ = 1 / 2`, where `b_j = gaussGridNode N ρ (1 / 2) j` and `d = x - b_j`
(Section 3.3, Corollary 3.7). -/
@[expose] def erfIntervalExpSum (N : ℕ) (ρ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  let b_j := gaussGridNode N ρ (1 / 2) j
  let d := x - b_j
  TauCeti.Real.erf b_j +
    (2 / Real.pi) * ∑ k : Fin (N / 2),
      hermiteWeight N ⟨N / 2 + k.val, by omega⟩ *
        (Real.exp (-b_j ^ 2) / (b_j ^ 2 + (hermiteNode N ⟨N / 2 + k.val, by omega⟩) ^ 2)) *
        (b_j + Real.exp (-2 * b_j * d) *
          (-b_j * Real.cos (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * d) +
            hermiteNode N ⟨N / 2 + k.val, by omega⟩ *
              Real.sin (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * d)))

/-- Definitional expansion of `erfIntervalExpSum`. -/
theorem erfIntervalExpSum_def (N : ℕ) (ρ : ℝ) (j : ℕ) (x : ℝ) :
    erfIntervalExpSum N ρ j x =
      let b_j := gaussGridNode N ρ (1 / 2) j
      let d := x - b_j
      TauCeti.Real.erf b_j +
        (2 / Real.pi) * ∑ k : Fin (N / 2),
          hermiteWeight N ⟨N / 2 + k.val, by omega⟩ *
            (Real.exp (-b_j ^ 2) / (b_j ^ 2 + (hermiteNode N ⟨N / 2 + k.val, by omega⟩) ^ 2)) *
            (b_j + Real.exp (-2 * b_j * d) *
              (-b_j * Real.cos (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * d) +
                hermiteNode N ⟨N / 2 + k.val, by omega⟩ *
                  Real.sin (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * d))) :=
  rfl

private lemma hermiteNode_half_pos {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) (k : Fin (N / 2)) :
    0 < hermiteNode N ⟨N / 2 + k.val, by omega⟩ := by
  obtain ⟨M, rfl⟩ := hNeven
  revert hN k
  rw [show M + M = 2 * M by omega]
  intro hN k
  let k' : Fin M := finCongr (by omega) k
  have hidx : (⟨(2 * M) / 2 + k.val, by omega⟩ : Fin (2 * M)) =
      Fin.cast (by omega) (Fin.natAdd M k') := by
    ext
    change (2 * M) / 2 + k.val = M + k.val
    omega
  rw [hidx]
  exact hermiteNode_natAdd_pos M k'

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b ∧
      ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, by simp⟩
    simp
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    obtain ⟨hfs_int, hfs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_fn : (fun t : ℝ ↦ ∑ j ∈ insert i s, f j t) =
        fun t : ℝ ↦ f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hsum_fn, Finset.sum_insert hi]
    exact ⟨hfi.add hfs_int, (intervalIntegral.integral_add hfi hfs_int).trans (by rw [hfs_eq])⟩

private lemma integral_gaussianShiftedExpSum_step {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    (2 / Real.sqrt Real.pi) * ∫ t in a..(a + d), gaussianShiftedExpSum N (1 / 2) a t =
      (2 / Real.pi) * ∑ k : Fin (N / 2),
        hermiteWeight N ⟨N / 2 + k.val, by omega⟩ *
          (Real.exp (-a ^ 2) / (a ^ 2 + (hermiteNode N ⟨N / 2 + k.val, by omega⟩) ^ 2)) *
          (Real.exp (-2 * a * d) *
            (-a * Real.cos (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * d) +
              hermiteNode N ⟨N / 2 + k.val, by omega⟩ *
                Real.sin (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * d)) + a) := by
  have hcongr :
      ∫ t in a..(a + d), gaussianShiftedExpSum N (1 / 2) a t =
        ∫ t in a..(a + d), ∑ k : Fin (N / 2),
          ((2 / Real.sqrt Real.pi) * Real.exp (-a ^ 2) *
            hermiteWeight N ⟨N / 2 + k.val, by omega⟩) *
            (Real.exp (-2 * a * (t - a)) *
              Real.cos (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * (t - a))) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    have ht_nn : 0 ≤ t := by linarith [ht.1]
    rw [gaussianShiftedExpSum_def, abs_of_nonneg ht_nn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsqrt4 : Real.sqrt (2 / (1 / 2 : ℝ)) = 2 := by
      rw [show (2 / (1 / 2 : ℝ)) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hexp_eq :
        Real.exp (a ^ 2 / (2 * (1 / 2 : ℝ)) - a * t / (1 / 2 : ℝ)) =
          Real.exp (-a ^ 2) * Real.exp (-2 * a * (t - a)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsqrt4, hexp_eq]
    ring
  have hint_terms : ∀ k ∈ (Finset.univ : Finset (Fin (N / 2))),
      IntervalIntegrable (fun t : ℝ ↦
        ((2 / Real.sqrt Real.pi) * Real.exp (-a ^ 2) *
          hermiteWeight N ⟨N / 2 + k.val, by omega⟩) *
          (Real.exp (-2 * a * (t - a)) *
            Real.cos (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * (t - a)))) volume a (a + d) :=
    fun k _ ↦ (by fun_prop : Continuous fun t : ℝ ↦
      ((2 / Real.sqrt Real.pi) * Real.exp (-a ^ 2) *
        hermiteWeight N ⟨N / 2 + k.val, by omega⟩) *
        (Real.exp (-2 * a * (t - a)) *
          Real.cos (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * (t - a)))).intervalIntegrable
      a (a + d)
  rw [hcongr, (intervalIntegral_finset_sum_aux Finset.univ hint_terms).2,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  have hshift :
      (∫ t in a..(a + d),
        Real.exp (-2 * a * (t - a)) *
          Real.cos (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * (t - a))) =
      ∫ u in (0 : ℝ)..d,
        Real.exp (-2 * a * u) *
          Real.cos (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * u) := by
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ Real.exp (-2 * a * u) *
        Real.cos (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * u)) a
      (a := a) (b := a + d)
    simpa using hcomp
  rw [hshift]
  have hpos_node := hermiteNode_half_pos hN hNeven k
  have hdenom_ne : a ^ 2 + (hermiteNode N ⟨N / 2 + k.val, by omega⟩) ^ 2 ≠ 0 := by
    positivity
  rw [integral_exp_neg_mul_cos hdenom_ne d]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
  have hsq_pi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  calc (2 / Real.sqrt Real.pi) *
          (((2 / Real.sqrt Real.pi) * Real.exp (-a ^ 2) *
            hermiteWeight N ⟨N / 2 + k.val, by omega⟩) *
            ((1 / (2 * (a ^ 2 + (hermiteNode N ⟨N / 2 + k.val, by omega⟩) ^ 2))) *
              (Real.exp (-2 * a * d) *
                (-a * Real.cos (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * d) +
                  hermiteNode N ⟨N / 2 + k.val, by omega⟩ *
                    Real.sin (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * d)) + a)))
      = (2 / Real.sqrt Real.pi ^ 2) *
          hermiteWeight N ⟨N / 2 + k.val, by omega⟩ *
          (Real.exp (-a ^ 2) / (a ^ 2 + (hermiteNode N ⟨N / 2 + k.val, by omega⟩) ^ 2)) *
          (Real.exp (-2 * a * d) *
            (-a * Real.cos (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * d) +
              hermiteNode N ⟨N / 2 + k.val, by omega⟩ *
                Real.sin (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * d)) + a) := by
        field_simp [hpi_ne, hdenom_ne]
    _ = (2 / Real.pi) *
          (hermiteWeight N ⟨N / 2 + k.val, by omega⟩ *
            (Real.exp (-a ^ 2) / (a ^ 2 + (hermiteNode N ⟨N / 2 + k.val, by omega⟩) ^ 2)) *
            (Real.exp (-2 * a * d) *
              (-a * Real.cos (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * d) +
                hermiteNode N ⟨N / 2 + k.val, by omega⟩ *
                  Real.sin (2 * hermiteNode N ⟨N / 2 + k.val, by omega⟩ * d)) + a)) := by
        rw [hsq_pi]
        ring

private lemma gaussGridNode_half_one_pos {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < gaussGridNode N ρ (1 / 2) 1 := by
  simp only [gaussGridNode_def]
  positivity

private lemma gaussGridNode_half_one_sq {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    (gaussGridNode N ρ (1 / 2) 1) ^ 2 = 2 * (N : ℝ) / (Real.exp 1 * ρ ^ 2) := by
  rw [gaussGridNode_def, Nat.cast_one, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [hρ.ne', Real.exp_ne_zero]

/-- **Closed-form integration of the subinterval Gaussian exponential sum** (Section 3.3):
for `2 ≤ N` even, `0 < ρ`, `j : ℕ`, and `gaussGridNode N ρ (1 / 2) j ≤ x`, adding `erf b_j` to
`(2 / √π) ∫_{b_j}^x gaussianShiftedExpSum N (1 / 2) b_j t dt` yields `erfIntervalExpSum N ρ j x`.
-/
theorem integral_gaussianShiftedExpSum_subinterval_eq {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) {x : ℝ} (hx : gaussGridNode N ρ (1 / 2) j ≤ x) :
    TauCeti.Real.erf (gaussGridNode N ρ (1 / 2) j) +
        (2 / Real.sqrt Real.pi) *
          ∫ t in (gaussGridNode N ρ (1 / 2) j)..x,
            gaussianShiftedExpSum N (1 / 2) (gaussGridNode N ρ (1 / 2) j) t =
      erfIntervalExpSum N ρ j x := by
  set b_j := gaussGridNode N ρ (1 / 2) j
  have hbj_nn : 0 ≤ b_j := by
    rw [show b_j = (j : ℝ) * gaussGridNode N ρ (1 / 2) 1 from
      gaussGridNode_eq_mul_one N ρ (1 / 2) j]
    exact mul_nonneg (Nat.cast_nonneg j) (gaussGridNode_half_one_pos (by omega) hρ).le
  have hd_nn : 0 ≤ x - b_j := sub_nonneg.mpr hx
  have hstep := integral_gaussianShiftedExpSum_step hN hNeven hbj_nn hd_nn
  have hx_eq : b_j + (x - b_j) = x := by ring
  rw [hx_eq] at hstep
  rw [erfIntervalExpSum_def]
  dsimp only
  rw [hstep]
  congr 1
  refine congrArg ((2 / Real.pi) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  ring

private lemma continuous_gaussianShiftedExpSum (N : ℕ) (σ b_j : ℝ) :
    Continuous fun t : ℝ ↦ gaussianShiftedExpSum N σ b_j t := by
  simp_rw [gaussianShiftedExpSum_def]
  fun_prop

private lemma abs_integral_exp_neg_sq_sub_shifted_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {ρ : ℝ} (hρ : 0 < ρ) (l : ℕ) {b d : ℝ} (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) (hdb : d ≤ b)
    (hb1 : b ≤ gaussGridNode N ρ (1 / 2) 1) :
    |∫ t in ((l : ℝ) * b)..((l : ℝ) * b + d),
        (Real.exp (-t ^ 2) - gaussianShiftedExpSum N (1 / 2) ((l : ℝ) * b) t)| ≤
      (1 / Real.sqrt (2 * Real.exp 1 * (2 * (N : ℝ) + 1))) *
        Real.exp (-((l : ℝ) * b) ^ 2) * ρ⁻¹ ^ (2 * N + 1) := by
  set a : ℝ := (l : ℝ) * b
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg l) hb0
  have ha_le : a ≤ a + d := by linarith
  have hcont_lhs : Continuous fun t : ℝ ↦
      |Real.exp (-t ^ 2) - gaussianShiftedExpSum N (1 / 2) a t| :=
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).sub
      (continuous_gaussianShiftedExpSum N (1 / 2) a)).abs
  have hcont_rhs : Continuous fun t : ℝ ↦
      Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
        ((t - a) ^ 2 * Real.exp 1 / (2 * (N : ℝ))) ^ N *
        Real.exp (-a * (2 * t - a)) := by
    fun_prop
  have hpt : ∀ t ∈ Set.Icc a (a + d),
      |Real.exp (-t ^ 2) - gaussianShiftedExpSum N (1 / 2) a t| ≤
        Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          ((t - a) ^ 2 * Real.exp 1 / (2 * (N : ℝ))) ^ N *
          Real.exp (-a * (2 * t - a)) := by
    intro t ht
    have ht_nn : 0 ≤ t := ha0.trans ht.1
    have ht_Icc : |t| ∈ Set.Icc ((l : ℝ) * b) (((l + 1 : ℕ) : ℝ) * b) := by
      rw [abs_of_nonneg ht_nn, Nat.cast_add_one]
      exact ⟨ht.1, by dsimp only [a] at ht; linarith [ht.2]⟩
    have herr := (abs_gaussian_sub_shiftedExpSum_le hN hNeven hρ (by positivity : (0 : ℝ) < 1 / 2)
      l hb0 hb1 ht_Icc).1
    have h1 : -t ^ 2 / (2 * (1 / 2 : ℝ)) = -t ^ 2 := by ring
    have h2 : 4 * (N : ℝ) * (1 / 2 : ℝ) = 2 * (N : ℝ) := by ring
    have h3 : -a * (2 * t - a) / (2 * (1 / 2 : ℝ)) = -a * (2 * t - a) := by ring
    rw [abs_of_nonneg ht_nn, h1, h2, h3] at herr
    exact herr
  have hmono := intervalIntegral.integral_mono_on ha_le
    (hcont_lhs.intervalIntegrable (μ := volume) a (a + d))
    (hcont_rhs.intervalIntegrable (μ := volume) a (a + d)) hpt
  have hshift :
      (∫ t in a..(a + d),
        Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          ((t - a) ^ 2 * Real.exp 1 / (2 * (N : ℝ))) ^ N *
          Real.exp (-a * (2 * t - a))) =
      Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
        (Real.exp 1 / (2 * (N : ℝ))) ^ N * Real.exp (-a ^ 2) *
        ∫ u in (0 : ℝ)..d, u ^ (2 * N) * Real.exp (-2 * a * u) := by
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
        (u ^ 2 * Real.exp 1 / (2 * (N : ℝ))) ^ N *
        Real.exp (-a * (2 * (u + a) - a))) a (a := a) (b := a + d)
    have heq_fn :
        (fun t : ℝ ↦ Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          ((t - a) ^ 2 * Real.exp 1 / (2 * (N : ℝ))) ^ N *
          Real.exp (-a * (2 * t - a))) =
        fun t : ℝ ↦ Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          ((t - a) ^ 2 * Real.exp 1 / (2 * (N : ℝ))) ^ N *
          Real.exp (-a * (2 * ((t - a) + a) - a)) := by
      ext t; ring_nf
    rw [heq_fn, hcomp]
    simp only [sub_self, add_sub_cancel_left]
    have hfn_u :
        (fun u : ℝ ↦ Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          (u ^ 2 * Real.exp 1 / (2 * (N : ℝ))) ^ N *
          Real.exp (-a * (2 * (u + a) - a))) =
        fun u : ℝ ↦ (Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          (Real.exp 1 / (2 * (N : ℝ))) ^ N * Real.exp (-a ^ 2)) *
          (u ^ (2 * N) * Real.exp (-2 * a * u)) := by
      ext u
      have hexp : Real.exp (-a * (2 * (u + a) - a)) =
          Real.exp (-a ^ 2) * Real.exp (-2 * a * u) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpow : (u ^ 2 * Real.exp 1 / (2 * (N : ℝ))) ^ N =
          u ^ (2 * N) * (Real.exp 1 / (2 * (N : ℝ))) ^ N := by
        rw [pow_mul, ← mul_pow]
        congr 1; ring
      rw [hexp, hpow]
      ring
    rw [hfn_u, intervalIntegral.integral_const_mul]
  have hdom_u :
      ∫ u in (0 : ℝ)..d, u ^ (2 * N) * Real.exp (-2 * a * u) ≤
        d ^ (2 * N + 1) / (2 * (N : ℝ) + 1) := by
    have hmono_u := intervalIntegral.integral_mono_on hd0
      ((by fun_prop : Continuous fun u : ℝ ↦
        u ^ (2 * N) * Real.exp (-2 * a * u)).intervalIntegrable (μ := volume) 0 d)
      ((by fun_prop : Continuous fun u : ℝ ↦ u ^ (2 * N)).intervalIntegrable (μ := volume) 0 d)
      (fun u hu ↦ mul_le_of_le_one_right (pow_nonneg hu.1 (2 * N))
        (Real.exp_le_one_iff.mpr (by nlinarith [hu.1])))
    rw [integral_pow, zero_pow (by omega), sub_zero, Nat.cast_mul, Nat.cast_ofNat] at hmono_u
    exact hmono_u
  have hpow_d : d ^ (2 * N + 1) ≤ (gaussGridNode N ρ (1 / 2) 1) ^ (2 * N + 1) :=
    pow_le_pow_left₀ hd0 (hdb.trans hb1) (2 * N + 1)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hconst_simp :
      Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          (Real.exp 1 / (2 * (N : ℝ))) ^ N *
          ((gaussGridNode N ρ (1 / 2) 1) ^ (2 * N + 1) / (2 * (N : ℝ) + 1)) =
        (1 / Real.sqrt (2 * Real.exp 1 * (2 * (N : ℝ) + 1))) * ρ⁻¹ ^ (2 * N + 1) := by
    have hb1_pow :
        (gaussGridNode N ρ (1 / 2) 1) ^ (2 * N + 1) =
          (2 * (N : ℝ) / Real.exp 1) ^ N *
            Real.sqrt (2 * (N : ℝ) / Real.exp 1) * ρ⁻¹ ^ (2 * N + 1) := by
      rw [pow_succ, pow_mul, gaussGridNode_half_one_sq hρ]
      have hsq_part : (2 * (N : ℝ) / (Real.exp 1 * ρ ^ 2)) ^ N =
          (2 * (N : ℝ) / Real.exp 1) ^ N * (ρ⁻¹ ^ 2) ^ N := by
        rw [← mul_pow]
        congr 1
        field_simp [Real.exp_ne_zero, hρ.ne']
      have hlin_part : gaussGridNode N ρ (1 / 2) 1 =
          Real.sqrt (2 * (N : ℝ) / Real.exp 1) * ρ⁻¹ := by
        rw [gaussGridNode_def, Nat.cast_one]
        have harg : (N : ℝ) * (1 / 2 : ℝ) / Real.exp 1 =
            (1 / 4 : ℝ) * (2 * (N : ℝ) / Real.exp 1) := by ring
        rw [harg, Real.sqrt_mul (by positivity),
          show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
      rw [hsq_part, hlin_part, ← pow_mul]
      ring
    have hcancel_pow :
        (Real.exp 1 / (2 * (N : ℝ))) ^ N * (2 * (N : ℝ) / Real.exp 1) ^ N = 1 := by
      rw [← mul_pow,
        show Real.exp 1 / (2 * (N : ℝ)) * (2 * (N : ℝ) / Real.exp 1) = 1 by
          field_simp [Real.exp_ne_zero, hN_pos.ne'],
        one_pow]
    have hsqrt_simp :
        Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
            (Real.sqrt (2 * (N : ℝ) / Real.exp 1) / (2 * (N : ℝ) + 1)) =
          1 / Real.sqrt (2 * Real.exp 1 * (2 * (N : ℝ) + 1)) := by
      have h2N1_pos : 0 < 2 * (N : ℝ) + 1 := by positivity
      rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, div_pow, div_pow, one_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      field_simp [hN_pos.ne', Real.exp_ne_zero, h2N1_pos.ne']
      ring
    rw [hb1_pow]
    calc Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
            (Real.exp 1 / (2 * (N : ℝ))) ^ N *
            ((2 * (N : ℝ) / Real.exp 1) ^ N *
              Real.sqrt (2 * (N : ℝ) / Real.exp 1) * ρ⁻¹ ^ (2 * N + 1) / (2 * (N : ℝ) + 1))
        = (Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
            (Real.sqrt (2 * (N : ℝ) / Real.exp 1) / (2 * (N : ℝ) + 1))) *
            ((Real.exp 1 / (2 * (N : ℝ))) ^ N * (2 * (N : ℝ) / Real.exp 1) ^ N) *
            ρ⁻¹ ^ (2 * N + 1) := by ring
      _ = (1 / Real.sqrt (2 * Real.exp 1 * (2 * (N : ℝ) + 1))) * ρ⁻¹ ^ (2 * N + 1) := by
          rw [hsqrt_simp, hcancel_pow, mul_one]
  have hu_bound :
      ∫ u in (0 : ℝ)..d, u ^ (2 * N) * Real.exp (-2 * a * u) ≤
        (gaussGridNode N ρ (1 / 2) 1) ^ (2 * N + 1) / (2 * (N : ℝ) + 1) :=
    hdom_u.trans (div_le_div_of_nonneg_right hpow_d (by positivity))
  calc |∫ t in a..(a + d), (Real.exp (-t ^ 2) - gaussianShiftedExpSum N (1 / 2) a t)|
      ≤ ∫ t in a..(a + d), |Real.exp (-t ^ 2) - gaussianShiftedExpSum N (1 / 2) a t| :=
        intervalIntegral.abs_integral_le_integral_abs ha_le
    _ ≤ Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          (Real.exp 1 / (2 * (N : ℝ))) ^ N * Real.exp (-a ^ 2) *
          ∫ u in (0 : ℝ)..d, u ^ (2 * N) * Real.exp (-2 * a * u) :=
        hmono.trans_eq hshift
    _ ≤ Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          (Real.exp 1 / (2 * (N : ℝ))) ^ N * Real.exp (-a ^ 2) *
          ((gaussGridNode N ρ (1 / 2) 1) ^ (2 * N + 1) / (2 * (N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hu_bound (by positivity)
    _ = (Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) *
          (Real.exp 1 / (2 * (N : ℝ))) ^ N *
          ((gaussGridNode N ρ (1 / 2) 1) ^ (2 * N + 1) / (2 * (N : ℝ) + 1))) *
          Real.exp (-a ^ 2) := by ring
    _ = (1 / Real.sqrt (2 * Real.exp 1 * (2 * (N : ℝ) + 1))) *
          Real.exp (-a ^ 2) * ρ⁻¹ ^ (2 * N + 1) := by
        rw [hconst_simp]
        ring

/-- **Error bound for subinterval exponential sum approximation of `erf x`** (Corollary 3.7,
Eq. (3.7)): for `2 ≤ N` even, `0 < ρ`, `j : ℕ`, and `x ∈ [b_j, b_{j+1}]` where
`b_j = gaussGridNode N ρ (1 / 2) j`,
`|TauCeti.Real.erf x - erfIntervalExpSum N ρ j x| ≤
  (2 / √π) * (1 / √(2 * e * (2 * N + 1))) * exp (-b_j ^ 2) * ρ⁻¹ ^ (2 * N + 1)`. -/
theorem abs_erf_sub_erfIntervalExpSum_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (gaussGridNode N ρ (1 / 2) j) (gaussGridNode N ρ (1 / 2) (j + 1))) :
    |TauCeti.Real.erf x - erfIntervalExpSum N ρ j x| ≤
      (2 / Real.sqrt Real.pi) *
        (1 / Real.sqrt (2 * Real.exp 1 * (2 * (N : ℝ) + 1))) *
        Real.exp (-(gaussGridNode N ρ (1 / 2) j) ^ 2) * ρ⁻¹ ^ (2 * N + 1) := by
  set b₁ := gaussGridNode N ρ (1 / 2) 1
  set b_j := gaussGridNode N ρ (1 / 2) j
  have hb₁_pos : 0 < b₁ := gaussGridNode_half_one_pos (by omega) hρ
  have hb₁_nn : 0 ≤ b₁ := hb₁_pos.le
  have hb_j_eq : b_j = (j : ℝ) * b₁ := gaussGridNode_eq_mul_one N ρ (1 / 2) j
  have hb_j1_eq : gaussGridNode N ρ (1 / 2) (j + 1) = (j : ℝ) * b₁ + b₁ := by
    rw [gaussGridNode_eq_mul_one N ρ (1 / 2) (j + 1), Nat.cast_add_one]
    ring
  have herr_eq :
      TauCeti.Real.erf x - erfIntervalExpSum N ρ j x =
        (2 / Real.sqrt Real.pi) *
          ∫ t in b_j..x, (Real.exp (-t ^ 2) - gaussianShiftedExpSum N (1 / 2) b_j t) := by
    rw [← integral_gaussianShiftedExpSum_subinterval_eq hN hNeven hρ j hx.1,
      TauCeti.Real.erf_def, TauCeti.Real.erf_def]
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume 0 b_j :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume b_j x :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable _ _
    have hint3 : IntervalIntegrable
        (fun t : ℝ ↦ gaussianShiftedExpSum N (1 / 2) b_j t) volume b_j x :=
      (continuous_gaussianShiftedExpSum N (1 / 2) b_j).intervalIntegrable _ _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hsub := intervalIntegral.integral_sub hint2 hint3
    rw [← hsplit, hsub]
    ring
  set d := x - b_j
  have hd0 : 0 ≤ d := sub_nonneg.mpr hx.1
  have hdb : d ≤ b₁ := by
    have hx2 := hx.2
    rw [hb_j1_eq] at hx2
    dsimp only [d]
    linarith [hb_j_eq]
  have hint_bd :
      |∫ t in b_j..x, (Real.exp (-t ^ 2) - gaussianShiftedExpSum N (1 / 2) b_j t)| ≤
        (1 / Real.sqrt (2 * Real.exp 1 * (2 * (N : ℝ) + 1))) *
          Real.exp (-b_j ^ 2) * ρ⁻¹ ^ (2 * N + 1) := by
    have hbd := abs_integral_exp_neg_sq_sub_shifted_le hN hNeven hρ j hb₁_nn hd0 hdb le_rfl
    rw [← hb_j_eq, show b_j + d = x by dsimp only [d]; ring] at hbd
    exact hbd
  rw [herr_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.sqrt Real.pi)]
  calc (2 / Real.sqrt Real.pi) *
          |∫ t in b_j..x, (Real.exp (-t ^ 2) - gaussianShiftedExpSum N (1 / 2) b_j t)|
      ≤ (2 / Real.sqrt Real.pi) *
          ((1 / Real.sqrt (2 * Real.exp 1 * (2 * (N : ℝ) + 1))) *
            Real.exp (-b_j ^ 2) * ρ⁻¹ ^ (2 * N + 1)) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = (2 / Real.sqrt Real.pi) *
          (1 / Real.sqrt (2 * Real.exp 1 * (2 * (N : ℝ) + 1))) *
          Real.exp (-b_j ^ 2) * ρ⁻¹ ^ (2 * N + 1) := by ring

/-- Interval index `j := ⌊x / b_1⌋` selecting the subinterval `[b_j, b_{j+1})` containing `x`,
where `b_1 = gaussGridNode N ρ (1 / 2) 1 = (1 / ρ) * √(2 * N / e)`. -/
@[expose] def erfIntervalIndex (N : ℕ) (ρ x : ℝ) : ℕ :=
  Nat.floor (x / gaussGridNode N ρ (1 / 2) 1)

/-- Definitional expansion of `erfIntervalIndex`. -/
theorem erfIntervalIndex_def (N : ℕ) (ρ x : ℝ) :
    erfIntervalIndex N ρ x = Nat.floor (x / gaussGridNode N ρ (1 / 2) 1) :=
  rfl

/-- For `1 ≤ N`, `0 < ρ`, and `0 ≤ x`, the point `x` lies in
`[gaussGridNode N ρ (1 / 2) j, gaussGridNode N ρ (1 / 2) (j + 1))` where
`j = erfIntervalIndex N ρ x`. -/
theorem mem_Ico_gaussGridNode_erfIntervalIndex {N : ℕ} (hN : 1 ≤ N) {ρ x : ℝ}
    (hρ : 0 < ρ) (hx : 0 ≤ x) :
    x ∈ Set.Ico (gaussGridNode N ρ (1 / 2) (erfIntervalIndex N ρ x))
      (gaussGridNode N ρ (1 / 2) (erfIntervalIndex N ρ x + 1)) := by
  set b₁ := gaussGridNode N ρ (1 / 2) 1
  set j := erfIntervalIndex N ρ x
  have hb₁_pos : 0 < b₁ := gaussGridNode_half_one_pos hN hρ
  have hdiv_nn : 0 ≤ x / b₁ := div_nonneg hx hb₁_pos.le
  have hj_le : (j : ℝ) ≤ x / b₁ := Nat.floor_le hdiv_nn
  have hlt_j1 : x / b₁ < (j : ℝ) + 1 := Nat.lt_floor_add_one (x / b₁)
  rw [gaussGridNode_eq_mul_one N ρ (1 / 2) j, gaussGridNode_eq_mul_one N ρ (1 / 2) (j + 1),
    Nat.cast_add_one]
  exact ⟨(le_div_iff₀ hb₁_pos).mp hj_le, (div_lt_iff₀ hb₁_pos).mp hlt_j1⟩

/-- **Subinterval error bound at the selected interval index `j = erfIntervalIndex N ρ x`**:
for all `2 ≤ N` even, `0 < ρ`, and `0 ≤ x`,
`|TauCeti.Real.erf x - erfIntervalExpSum N ρ (erfIntervalIndex N ρ x) x| ≤
  (2 / √π) * (1 / √(2 * e * (2 * N + 1))) * exp (-b_j ^ 2) * ρ⁻¹ ^ (2 * N + 1)`. -/
theorem abs_erf_sub_erfIntervalExpSum_index_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) :
    let j := erfIntervalIndex N ρ x
    |TauCeti.Real.erf x - erfIntervalExpSum N ρ j x| ≤
      (2 / Real.sqrt Real.pi) *
        (1 / Real.sqrt (2 * Real.exp 1 * (2 * (N : ℝ) + 1))) *
        Real.exp (-(gaussGridNode N ρ (1 / 2) j) ^ 2) * ρ⁻¹ ^ (2 * N + 1) := by
  intro j
  have hmem := mem_Ico_gaussGridNode_erfIntervalIndex (Nat.le_trans (by decide) hN) hρ hx
  exact abs_erf_sub_erfIntervalExpSum_le hN hNeven hρ j ⟨hmem.1, hmem.2.le⟩

private lemma erfIntervalExpSum_term_eq_complex (w e₀ b t d : ℝ) (ht : 0 < t) :
    (((2 / Real.pi) * (w * (e₀ / (b ^ 2 + t ^ 2)) *
        (b + Real.exp (-2 * b * d) *
          (-b * Real.cos (2 * t * d) + t * Real.sin (2 * t * d)))) : ℝ) : ℂ) =
      ((2 * b / Real.pi : ℝ) : ℂ) * ((w * e₀ / (b ^ 2 + t ^ 2) : ℝ) : ℂ) -
        ((1 / Real.pi : ℝ) : ℂ) *
          ((((w * e₀ : ℝ) : ℂ) / ((b : ℂ) - Complex.I * (t : ℂ))) *
            Complex.exp (-2 * ((b : ℂ) - Complex.I * (t : ℂ)) * (d : ℂ))) -
        ((1 / Real.pi : ℝ) : ℂ) *
          ((((w * e₀ : ℝ) : ℂ) / ((b : ℂ) + Complex.I * (t : ℂ))) *
            Complex.exp (-2 * ((b : ℂ) + Complex.I * (t : ℂ)) * (d : ℂ))) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hbt_real_ne : b ^ 2 + t ^ 2 ≠ 0 := by positivity
  have hbt_ne : (b : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr hbt_real_ne
  have hprod :
      ((b : ℂ) - Complex.I * (t : ℂ)) * ((b : ℂ) + Complex.I * (t : ℂ)) =
        (b : ℂ) ^ 2 + (t : ℂ) ^ 2 := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have hminus_ne : (b : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
    intro h
    apply hbt_ne
    rw [← hprod, h, zero_mul]
  have hplus_ne : (b : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
    intro h
    apply hbt_ne
    rw [← hprod, h, mul_zero]
  have hdiv_minus (z : ℂ) :
      z / ((b : ℂ) - Complex.I * (t : ℂ)) =
        z * ((b : ℂ) + Complex.I * (t : ℂ)) / ((b : ℂ) ^ 2 + (t : ℂ) ^ 2) := by
    rw [div_eq_div_iff hminus_ne hbt_ne, ← hprod]
    ring
  have hdiv_plus (z : ℂ) :
      z / ((b : ℂ) + Complex.I * (t : ℂ)) =
        z * ((b : ℂ) - Complex.I * (t : ℂ)) / ((b : ℂ) ^ 2 + (t : ℂ) ^ 2) := by
    rw [div_eq_div_iff hplus_ne hbt_ne, ← hprod]
    ring
  have hexp_minus :
      Complex.exp (-2 * ((b : ℂ) - Complex.I * (t : ℂ)) * (d : ℂ)) =
        (Real.exp (-2 * b * d) : ℂ) *
          ((Real.cos (2 * t * d) : ℂ) + (Real.sin (2 * t * d) : ℂ) * Complex.I) := by
    rw [show -2 * ((b : ℂ) - Complex.I * (t : ℂ)) * (d : ℂ) =
        ((-2 * b * d : ℝ) : ℂ) + ((2 * t * d : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
  have hexp_plus :
      Complex.exp (-2 * ((b : ℂ) + Complex.I * (t : ℂ)) * (d : ℂ)) =
        (Real.exp (-2 * b * d) : ℂ) *
          ((Real.cos (2 * t * d) : ℂ) - (Real.sin (2 * t * d) : ℂ) * Complex.I) := by
    rw [show -2 * ((b : ℂ) + Complex.I * (t : ℂ)) * (d : ℂ) =
        ((-2 * b * d : ℝ) : ℂ) + ((-(2 * t * d) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hcomb :
      ((b : ℂ) + Complex.I * (t : ℂ)) *
          ((Real.cos (2 * t * d) : ℂ) + (Real.sin (2 * t * d) : ℂ) * Complex.I) +
        ((b : ℂ) - Complex.I * (t : ℂ)) *
          ((Real.cos (2 * t * d) : ℂ) - (Real.sin (2 * t * d) : ℂ) * Complex.I) =
        2 * ((b : ℂ) * (Real.cos (2 * t * d) : ℂ) - (t : ℂ) * (Real.sin (2 * t * d) : ℂ)) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hdiv_minus, hdiv_plus, hexp_minus, hexp_plus]
  have hfactor :
      ((1 / Real.pi : ℝ) : ℂ) *
          ((((w * e₀ : ℝ) : ℂ) * ((b : ℂ) + Complex.I * (t : ℂ)) /
              ((b : ℂ) ^ 2 + (t : ℂ) ^ 2)) *
            ((Real.exp (-2 * b * d) : ℂ) *
              ((Real.cos (2 * t * d) : ℂ) + (Real.sin (2 * t * d) : ℂ) * Complex.I))) +
        ((1 / Real.pi : ℝ) : ℂ) *
          ((((w * e₀ : ℝ) : ℂ) * ((b : ℂ) - Complex.I * (t : ℂ)) /
              ((b : ℂ) ^ 2 + (t : ℂ) ^ 2)) *
            ((Real.exp (-2 * b * d) : ℂ) *
              ((Real.cos (2 * t * d) : ℂ) - (Real.sin (2 * t * d) : ℂ) * Complex.I))) =
        ((1 / Real.pi : ℝ) : ℂ) * ((w * e₀ : ℝ) : ℂ) * (Real.exp (-2 * b * d) : ℂ) /
          ((b : ℂ) ^ 2 + (t : ℂ) ^ 2) *
          (((b : ℂ) + Complex.I * (t : ℂ)) *
              ((Real.cos (2 * t * d) : ℂ) + (Real.sin (2 * t * d) : ℂ) * Complex.I) +
            ((b : ℂ) - Complex.I * (t : ℂ)) *
              ((Real.cos (2 * t * d) : ℂ) - (Real.sin (2 * t * d) : ℂ) * Complex.I)) := by
    ring
  rw [sub_sub, hfactor, hcomb]
  push_cast
  field_simp [hpi_ne, hbt_ne]
  ring

/-- **Complex exponential-sum representation of `erfIntervalExpSum`** (Remark 3.8):
for `2 ≤ N` even, `erfIntervalExpSum N ρ j x` equals the `(N + 1)`-term complex exponential sum
consisting of the constant term plus two `(N / 2)`-term conjugate exponential sums. -/
theorem erfIntervalExpSum_eq_complex {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    (ρ : ℝ) (j : ℕ) (x : ℝ) :
    let b_j := gaussGridNode N ρ (1 / 2) j
    let d := x - b_j
    (erfIntervalExpSum N ρ j x : ℂ) =
      (TauCeti.Real.erf b_j : ℂ) +
        ((2 * b_j / Real.pi : ℝ) : ℂ) * ∑ k : Fin (N / 2),
          ((hermiteWeight N ⟨N / 2 + k.val, by omega⟩ * Real.exp (-b_j ^ 2) /
            (b_j ^ 2 + (hermiteNode N ⟨N / 2 + k.val, by omega⟩) ^ 2) : ℝ) : ℂ) -
        ((1 / Real.pi : ℝ) : ℂ) * ∑ k : Fin (N / 2),
          (((hermiteWeight N ⟨N / 2 + k.val, by omega⟩ * Real.exp (-b_j ^ 2) : ℝ) : ℂ) /
            ((b_j : ℂ) - Complex.I * (hermiteNode N ⟨N / 2 + k.val, by omega⟩ : ℂ))) *
            Complex.exp (-2 * ((b_j : ℂ) -
              Complex.I * (hermiteNode N ⟨N / 2 + k.val, by omega⟩ : ℂ)) * (d : ℂ)) -
        ((1 / Real.pi : ℝ) : ℂ) * ∑ k : Fin (N / 2),
          (((hermiteWeight N ⟨N / 2 + k.val, by omega⟩ * Real.exp (-b_j ^ 2) : ℝ) : ℂ) /
            ((b_j : ℂ) + Complex.I * (hermiteNode N ⟨N / 2 + k.val, by omega⟩ : ℂ))) *
            Complex.exp (-2 * ((b_j : ℂ) +
              Complex.I * (hermiteNode N ⟨N / 2 + k.val, by omega⟩ : ℂ)) * (d : ℂ)) := by
  dsimp only
  rw [erfIntervalExpSum_def]
  dsimp only
  set b_j := gaussGridNode N ρ (1 / 2) j
  set d := x - b_j
  rw [Finset.mul_sum, Complex.ofReal_add, Complex.ofReal_sum]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    add_sub_assoc, add_sub_assoc, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine congrArg ((TauCeti.Real.erf b_j : ℂ) + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  exact erfIntervalExpSum_term_eq_complex _ _ _ _ _ (hermiteNode_half_pos hN hNeven k)

/-! ### Intended-Domain Non-Vacuity and Concrete Parameter Checks -/

private lemma gridNode_eight_four_half_one :
    gaussGridNode 8 4 (1 / 2) 1 = Real.sqrt (1 / Real.exp 1) := by
  rw [gaussGridNode_def, Nat.cast_one]
  push_cast
  have harg : (8 : ℝ) * (1 / 2 : ℝ) / Real.exp 1 = 2 ^ 2 * (1 / Real.exp 1) := by ring
  rw [harg, Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
  ring

private lemma gridNode_eight_four_half (j : ℕ) :
    gaussGridNode 8 4 (1 / 2) j = (j : ℝ) / Real.sqrt (Real.exp 1) := by
  rw [gaussGridNode_eq_mul_one, gridNode_eight_four_half_one,
    Real.sqrt_div zero_le_one, Real.sqrt_one]
  ring

/-- **Intended-domain non-vacuity check for `abs_gaussian_sub_gaussianExpSum_le`** (Example 3.5):
the hypotheses hold jointly at `N = 8, ρ = 4, σ = 1, j = 0, x = 1 / 2`, yielding the concrete
error bound `√(17 / 32) * (1 / 4) ^ 16`. -/
theorem gaussianApprox_example_nonvacuous :
    |Real.exp (-(1 / 2 : ℝ) ^ 2 / (2 * 1)) - gaussianExpSum 8 4 1 0 (1 / 2)| ≤
      Real.sqrt ((2 * (8 : ℝ) + 1) / (4 * (8 : ℝ))) *
        Real.exp (-gaussGridNode 8 4 1 0 ^ 2 / (2 * 1)) * (4 : ℝ)⁻¹ ^ (2 * 8) := by
  have hx : |(1 / 2 : ℝ)| ∈ Set.Icc (gaussGridNode 8 4 1 0) (gaussGridNode 8 4 1 1) := by
    rw [abs_of_pos (by norm_num), gaussGridNode_zero]
    refine ⟨by norm_num, ?_⟩
    rw [gaussGridNode_def, Nat.cast_one]
    push_cast
    have hexp_lt : Real.exp 1 < 8 :=
      (Real.exp_lt_two_add_div_two_sub zero_lt_one one_lt_two).trans (by norm_num)
    have hsqrt : (1 : ℝ) ≤ Real.sqrt ((8 : ℝ) * 1 / Real.exp 1) := by
      nth_rw 1 [show (1 : ℝ) = Real.sqrt 1 by simp]
      refine Real.sqrt_le_sqrt ?_
      rw [le_div_iff₀ (Real.exp_pos 1)]
      linarith
    linarith
  exact (abs_gaussian_sub_gaussianExpSum_le (by norm_num) (by decide)
    (by norm_num) (by norm_num) 0 hx).2.trans'
    (abs_gaussian_sub_gaussianExpSum_le (by norm_num) (by decide)
      (by norm_num) (by norm_num) 0 hx).1

/-- **Intended-domain non-vacuity check for Section 3.3** (Example 3.9 and Remark 3.8):
for `N = 8` and `ρ = 4`, `gaussGridNode 8 4 (1 / 2) j = j / √e` and Corollary 3.7 gives the
bound `(2 / √π) * (1 / √(34 * e)) * exp (-(j ^ 2 / e)) * 4⁻¹ ^ 17` on `[j / √e, (j + 1) / √e]`;
at `j = 1, x = 1`, `erfIntervalIndex 8 4 1 = 1`, the concrete error bound holds, and the
Remark 3.8 complex exponential-sum identity holds. -/
theorem erfApprox_example_nonvacuous :
    (∀ (j : ℕ) {x : ℝ},
      x ∈ Set.Icc ((j : ℝ) / Real.sqrt (Real.exp 1))
        (((j + 1 : ℕ) : ℝ) / Real.sqrt (Real.exp 1)) →
      |TauCeti.Real.erf x - erfIntervalExpSum 8 4 j x| ≤
        (2 / Real.sqrt Real.pi) * (1 / Real.sqrt (34 * Real.exp 1)) *
          Real.exp (-((j : ℝ) ^ 2 / Real.exp 1)) * (4 : ℝ)⁻¹ ^ 17) ∧
    erfIntervalIndex 8 4 1 = 1 ∧
    |TauCeti.Real.erf 1 - erfIntervalExpSum 8 4 1 1| ≤
      (2 / Real.sqrt Real.pi) * (1 / Real.sqrt (34 * Real.exp 1)) *
        Real.exp (-(1 / Real.exp 1)) * (4 : ℝ)⁻¹ ^ 17 ∧
    (erfIntervalExpSum 8 4 1 1 : ℂ) =
      let b₁ := gaussGridNode 8 4 (1 / 2) 1
      let d := (1 : ℝ) - b₁
      (TauCeti.Real.erf b₁ : ℂ) +
        ((2 * b₁ / Real.pi : ℝ) : ℂ) * ∑ k : Fin (8 / 2),
          ((hermiteWeight 8 ⟨8 / 2 + k.val, by omega⟩ * Real.exp (-b₁ ^ 2) /
            (b₁ ^ 2 + (hermiteNode 8 ⟨8 / 2 + k.val, by omega⟩) ^ 2) : ℝ) : ℂ) -
        ((1 / Real.pi : ℝ) : ℂ) * ∑ k : Fin (8 / 2),
          (((hermiteWeight 8 ⟨8 / 2 + k.val, by omega⟩ * Real.exp (-b₁ ^ 2) : ℝ) : ℂ) /
            ((b₁ : ℂ) - Complex.I * (hermiteNode 8 ⟨8 / 2 + k.val, by omega⟩ : ℂ))) *
            Complex.exp (-2 * ((b₁ : ℂ) -
              Complex.I * (hermiteNode 8 ⟨8 / 2 + k.val, by omega⟩ : ℂ)) * (d : ℂ)) -
        ((1 / Real.pi : ℝ) : ℂ) * ∑ k : Fin (8 / 2),
          (((hermiteWeight 8 ⟨8 / 2 + k.val, by omega⟩ * Real.exp (-b₁ ^ 2) : ℝ) : ℂ) /
            ((b₁ : ℂ) + Complex.I * (hermiteNode 8 ⟨8 / 2 + k.val, by omega⟩ : ℂ))) *
            Complex.exp (-2 * ((b₁ : ℂ) +
              Complex.I * (hermiteNode 8 ⟨8 / 2 + k.val, by omega⟩ : ℂ)) * (d : ℂ)) := by
  have hidx : erfIntervalIndex 8 4 1 = 1 := by
    have hexp_ge : (1 : ℝ) ≤ Real.exp 1 := (Real.one_lt_exp_iff.mpr zero_lt_one).le
    have hexp_lt : Real.exp 1 < 4 :=
      (Real.exp_lt_two_add_div_two_sub zero_lt_one one_lt_two).trans (by norm_num)
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (Real.exp 1) := Real.one_le_sqrt.mpr hexp_ge
    have hsqrt_lt : Real.sqrt (Real.exp 1) < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    have hdiv : (1 : ℝ) / gaussGridNode 8 4 (1 / 2) 1 = Real.sqrt (Real.exp 1) := by
      rw [gridNode_eight_four_half_one, one_div, one_div, Real.sqrt_inv, inv_inv]
    rw [erfIntervalIndex_def, hdiv, Nat.floor_eq_iff (Real.sqrt_nonneg _)]
    exact ⟨by push_cast; exact hsqrt_ge, by push_cast; linarith⟩
  refine ⟨?_, hidx, ?_, ?_⟩
  · intro j x hx
    have hx' : x ∈ Set.Icc (gaussGridNode 8 4 (1 / 2) j) (gaussGridNode 8 4 (1 / 2) (j + 1)) := by
      rw [gridNode_eight_four_half j, gridNode_eight_four_half (j + 1)]
      exact hx
    have hbd := abs_erf_sub_erfIntervalExpSum_le (N := 8) (by norm_num) (by decide)
      (ρ := 4) (by norm_num) j hx'
    rw [gridNode_eight_four_half j] at hbd
    have hsq : ((j : ℝ) / Real.sqrt (Real.exp 1)) ^ 2 = (j : ℝ) ^ 2 / Real.exp 1 := by
      rw [div_pow, Real.sq_sqrt (Real.exp_pos 1).le]
    have hcoeff : 2 * Real.exp 1 * (2 * ((8 : ℕ) : ℝ) + 1) = 34 * Real.exp 1 := by
      push_cast
      ring
    rw [hsq, hcoeff] at hbd
    exact hbd
  · have hidx_bd := abs_erf_sub_erfIntervalExpSum_index_le (N := 8) (by norm_num) (by decide)
      (ρ := 4) (x := 1) (by norm_num) (by norm_num)
    dsimp only at hidx_bd
    rw [hidx, gridNode_eight_four_half 1, Nat.cast_one] at hidx_bd
    have hsq1 : ((1 : ℝ) / Real.sqrt (Real.exp 1)) ^ 2 = 1 / Real.exp 1 := by
      rw [div_pow, one_pow, Real.sq_sqrt (Real.exp_pos 1).le]
    have hcoeff : 2 * Real.exp 1 * (2 * ((8 : ℕ) : ℝ) + 1) = 34 * Real.exp 1 := by
      push_cast
      ring
    rw [hsq1, hcoeff] at hidx_bd
    exact hidx_bd
  · exact erfIntervalExpSum_eq_complex (N := 8) (by norm_num) (by decide) 4 1 1

end Papers.arxiv_2606_03855
