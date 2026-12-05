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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2606_03855.ReciprocalApprox

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# High-Precision Exponential Sum Approximation of the Natural Logarithm

Formalizes Section 2.3 (`\label{ApproxLog}`, lines 790–911) of Plonka, Riebe, and Cuyt
(`arXiv:2606.03855v2`, `Exponential_quadrature_revisedb.tex`), integrating the piecewise
Gauss–Laguerre exponential sum approximation of `1 / (t + 1)` over `[b_j, x]` for `x ≥ 0` to
obtain an `(N + 1)`-term exponential sum representation of `Real.log (x + 1)` (Eq. (2.12)), the
`j`-independent geometric error bound `≤ (4 * ρ / (ρ - 1) ^ 2) * ρ ^ (-2 * N)` (Corollary 2.10),
the normalized-coordinate error representation (Corollary 2.11), and the extension to the matrix
logarithm `log (x • A + 1)` for symmetric positive definite matrices (Remark 2.12).

## Main declarations

* `Papers.arxiv_2606_03855.logExpSum`,
  `Papers.arxiv_2606_03855.logExpSum_eq_const_sub_sum_exp`,
  `Papers.arxiv_2606_03855.integral_laguerreIntervalExpSum_eq_logExpSum`:
  `(N + 1)`-term constant-plus-exponential representation of `Real.log (x + 1)` on `[b_j, b_{j+1})`
  obtained by integrating `laguerreIntervalExpSum N 1 ρ j` over `[b_j, x]` (Eq. (2.12)).
* `Papers.arxiv_2606_03855.logIntervalIndex`,
  `Papers.arxiv_2606_03855.abs_log_add_one_sub_logExpSum_le`,
  `Papers.arxiv_2606_03855.abs_log_add_one_sub_logExpSum_index_le`:
  interval index and `j`-independent geometric error bound `(4 * ρ / (ρ - 1) ^ 2) * ρ ^ (-2 * N)`
  for all `1 ≤ N`, `1 < ρ`, and `x ≥ 0` (Corollary 2.10, Eq. (2.12)).
* `Papers.arxiv_2606_03855.log_add_one_sub_logExpSum_eq_scaled`:
  normalized-coordinate representation showing that the error depends only on `x̃` (Corollary 2.11).
* `Papers.arxiv_2606_03855.exp_conj_diagonal_log_eq`,
  `Papers.arxiv_2606_03855.posDef_exists_exp_log_eq`,
  `Papers.arxiv_2606_03855.log_mul_add_one_eq_add_integral`,
  `Papers.arxiv_2606_03855.remark_2_12_integral_witness`:
  matrix logarithm spectral identity for real symmetric positive definite matrices and scalar
  component integral representation (Remark 2.12).
* `Papers.arxiv_2606_03855.logApprox_example_nonvacuous`:
  intended-domain non-vacuity checks for Corollary 2.10, Corollary 2.11, and Remark 2.12 at
  `N = 8, ρ = 3`, `N = 1, ρ = 2`, and the `2 × 2` identity matrix.

## Source correspondence (`arXiv:2606.03855v2`, `Exponential_quadrature_revisedb.tex`)

* Section 2.3, lines 790–911: Eq. (2.12), Corollary 2.10,
  Corollary 2.11, and Remark 2.12.

## Formalization notes

* In `arXiv:2606.03855v2` Remark 2.12 (lines 909–910), the componentwise integral formula writes
  `log(d_j * x + 1) = log(d_j) + log(x + 1/d_j) = log(d_j) + ∫_0^x 1 / (t + 1/d_j) dt`. Since
  `∫_0^x 1 / (t + 1/d_j) dt = log(x + 1/d_j) - log(1/d_j) = log(d_j) + log(x + 1/d_j)`, the
  extra `log(d_j)` in the rightmost expression is superfluous (at `d = 2, x = 1` with `0 < x`,
  `∫_0^1 1 / (t + 1/2) dt = log 3` while `log 2 + log 3 ≠ log 3`).
  `log_mul_add_one_eq_add_integral` proves both exact equalities and
  `remark_2_12_integral_witness` records the `d = 2, x = 1` (`0 < x`) check.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_03855

open Finset MeasureTheory
open scoped Matrix

/-! ### Closed-Form Exponential Sum Representation of `log (x + 1)` (Eq. (2.12)) -/

/-- The `(N + 1)`-term Gauss–Laguerre exponential sum approximating `Real.log (x + 1)` on
`[b_j, b_{j+1})` (Section 2.3, Eq. (2.12) `\label{logerror}`):
`j * log ((ρ + 1) / (ρ - 1)) + ∑ k : Fin N, (w_{N,k}^{(L)} / t_{N,k}^{(L)}) *
  (exp (t_{N,k}^{(L)} / (ρ + 1)) - exp (t_{N,k}^{(L)} * (1 - (x + 1) / a_j)))`. -/
@[expose] def logExpSum (N : ℕ) (ρ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (j : ℝ) * Real.log ((ρ + 1) / (ρ - 1)) +
    ∑ k : Fin N,
      (laguerreWeight N k / laguerreNode N k) *
        (Real.exp (laguerreNode N k / (ρ + 1)) -
          Real.exp (laguerreNode N k * (1 - (x + 1) / laguerreScaleParam ρ j)))

/-- Definitional expansion of `logExpSum`. -/
theorem logExpSum_def (N : ℕ) (ρ : ℝ) (j : ℕ) (x : ℝ) :
    logExpSum N ρ j x =
      (j : ℝ) * Real.log ((ρ + 1) / (ρ - 1)) +
        ∑ k : Fin N,
          (laguerreWeight N k / laguerreNode N k) *
            (Real.exp (laguerreNode N k / (ρ + 1)) -
              Real.exp (laguerreNode N k * (1 - (x + 1) / laguerreScaleParam ρ j))) :=
  rfl

/-- Explicit `(N + 1)`-term constant-plus-exponential representation of `logExpSum`
(Section 2.3, lines 849–850). -/
theorem logExpSum_eq_const_sub_sum_exp (N : ℕ) (ρ : ℝ) (j : ℕ) (x : ℝ) :
    logExpSum N ρ j x =
      ((j : ℝ) * Real.log ((ρ + 1) / (ρ - 1)) +
        ∑ k : Fin N,
          (laguerreWeight N k / laguerreNode N k) * Real.exp (laguerreNode N k / (ρ + 1))) -
        ∑ k : Fin N,
          ((laguerreWeight N k / laguerreNode N k) *
            Real.exp (laguerreNode N k * (1 - 1 / laguerreScaleParam ρ j))) *
            Real.exp (-laguerreNode N k * x / laguerreScaleParam ρ j) := by
  rw [logExpSum_def]
  have hsum :
      (∑ k : Fin N,
        (laguerreWeight N k / laguerreNode N k) *
          (Real.exp (laguerreNode N k / (ρ + 1)) -
            Real.exp (laguerreNode N k * (1 - (x + 1) / laguerreScaleParam ρ j)))) =
        (∑ k : Fin N,
          (laguerreWeight N k / laguerreNode N k) * Real.exp (laguerreNode N k / (ρ + 1))) -
        ∑ k : Fin N,
          ((laguerreWeight N k / laguerreNode N k) *
            Real.exp (laguerreNode N k * (1 - 1 / laguerreScaleParam ρ j))) *
            Real.exp (-laguerreNode N k * x / laguerreScaleParam ρ j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp_arg :
        laguerreNode N k * (1 - (x + 1) / laguerreScaleParam ρ j) =
          laguerreNode N k * (1 - 1 / laguerreScaleParam ρ j) +
            (-laguerreNode N k * x / laguerreScaleParam ρ j) := by
      rw [add_div]
      ring
    rw [hexp_arg, Real.exp_add]
    ring
  rw [hsum]
  ring

private lemma integral_laguerreExpSum_Ioc {N : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u v : ℝ) :
    ∫ t in u..v, laguerreExpSum N a b t =
      ∑ k : Fin N,
        (laguerreWeight N k / laguerreNode N k) *
          (Real.exp (laguerreNode N k * (1 - (u + a) / (a * b))) -
            Real.exp (laguerreNode N k * (1 - (v + a) / (a * b)))) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hterm_int : ∀ k : Fin N,
      IntervalIntegrable
        (fun t : ℝ ↦ (laguerreWeight N k / (a * b)) *
          Real.exp (-laguerreNode N k * ((t + a) / (a * b) - 1)))
        volume u v := fun k ↦
    ((Real.continuous_exp.comp
      (continuous_const.mul
        (((continuous_id.add continuous_const).div_const (a * b)).sub continuous_const))).const_mul
      _).intervalIntegrable u v
  have hfn : (fun t : ℝ ↦ laguerreExpSum N a b t) =
      fun t : ℝ ↦ ∑ k : Fin N, (laguerreWeight N k / (a * b)) *
        Real.exp (-laguerreNode N k * ((t + a) / (a * b) - 1)) := by
    ext t; exact laguerreExpSum_def N a b t
  rw [hfn, intervalIntegral.integral_finsetSum (fun k _ ↦ hterm_int k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have htk : 0 < laguerreNode N k := laguerreNode_pos N k
  let F : ℝ → ℝ := fun t ↦
    -(laguerreWeight N k / laguerreNode N k) *
      Real.exp (laguerreNode N k * (1 - (t + a) / (a * b)))
  have hderiv : ∀ t ∈ Set.uIcc u v,
      HasDerivAt F
        ((laguerreWeight N k / (a * b)) *
          Real.exp (-laguerreNode N k * ((t + a) / (a * b) - 1))) t := by
    intro t _
    have hinner : HasDerivAt (fun s : ℝ ↦ laguerreNode N k * (1 - (s + a) / (a * b)))
        (-laguerreNode N k / (a * b)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - (s + a) / (a * b)) (-(1 / (a * b))) t := by
        simpa using ((hasDerivAt_id' t).add_const a |>.div_const (a * b)).const_sub 1
      refine (h1.const_mul (laguerreNode N k)).congr_deriv ?_
      ring
    refine ((Real.hasDerivAt_exp _).comp t hinner |>.const_mul
      (-(laguerreWeight N k / laguerreNode N k))).congr_deriv ?_
    have hexp_eq : laguerreNode N k * (1 - (t + a) / (a * b)) =
        -laguerreNode N k * ((t + a) / (a * b) - 1) := by ring
    rw [hexp_eq]
    field_simp [htk.ne', hab.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hterm_int k)]
  dsimp only [F]
  ring

/-- **Exact integral identity for `logExpSum`** (Section 2.3, lines 797–816):
for `1 < ρ`, `j : ℕ`, and `x : ℝ`, integrating `laguerreIntervalExpSum N 1 ρ j` over
`[b_j, x]` and adding `j * log ((ρ + 1) / (ρ - 1))` yields `logExpSum N ρ j x`. -/
theorem integral_laguerreIntervalExpSum_eq_logExpSum (N : ℕ) {ρ : ℝ} (hρ : 1 < ρ)
    (j : ℕ) (x : ℝ) :
    (j : ℝ) * Real.log ((ρ + 1) / (ρ - 1)) +
      ∫ t in (laguerreGridNode 1 ρ j)..x, laguerreIntervalExpSum N 1 ρ j t =
      logExpSum N ρ j x := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρ1 : 0 < ρ - 1 := by linarith
  have hρ2 : 0 < ρ + 1 := by linarith
  have haj : 0 < laguerreScaleParam ρ j := laguerreScaleParam_pos hρ j
  have hfn :
      (fun t : ℝ ↦ laguerreIntervalExpSum N 1 ρ j t) =
      fun t : ℝ ↦ laguerreExpSum N 1 (laguerreScaleParam ρ j) t := by
    ext t; exact laguerreIntervalExpSum_eq_laguerreExpSum N hρ zero_lt_one j t
  rw [hfn, integral_laguerreExpSum_Ioc zero_lt_one haj, logExpSum_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hq_ne : ((ρ + 1) / (ρ - 1)) ^ j ≠ 0 := pow_ne_zero j (by positivity)
  have hlo : 1 - (laguerreGridNode 1 ρ j + 1) / (1 * laguerreScaleParam ρ j) = 1 / (ρ + 1) := by
    rw [laguerreGridNode_def, laguerreScaleParam_def, zpow_natCast]
    field_simp [hρ_pos.ne', hρ1.ne', hρ2.ne', hq_ne]
    ring
  rw [hlo, mul_one_div, one_mul]

/-! ### Interval Index and Geometric Error Bound (Corollary 2.10, Eq. (2.12)) -/

/-- Interval index `j := ⌊log x / (log (ρ + 1) - log (ρ - 1))⌋` locating `x ∈ [1, ∞)` inside
`[((ρ + 1) / (ρ - 1)) ^ j, ((ρ + 1) / (ρ - 1)) ^ (j + 1))`. -/
@[expose] def logIntervalIndex (ρ x : ℝ) : ℕ :=
  Int.toNat ⌊Real.log x / (Real.log (ρ + 1) - Real.log (ρ - 1))⌋

/-- Definitional expansion of `logIntervalIndex`. -/
theorem logIntervalIndex_def (ρ x : ℝ) :
    logIntervalIndex ρ x = Int.toNat ⌊Real.log x / (Real.log (ρ + 1) - Real.log (ρ - 1))⌋ :=
  rfl

/-- For `1 < ρ` and `1 ≤ x`, `x` lies in `[((ρ + 1) / (ρ - 1)) ^ j, ((ρ + 1) / (ρ - 1)) ^ (j + 1))`
where `j = logIntervalIndex ρ x`. -/
theorem mem_Ico_pow_logIntervalIndex {ρ x : ℝ} (hρ : 1 < ρ) (hx : 1 ≤ x) :
    x ∈ Set.Ico (((ρ + 1) / (ρ - 1)) ^ logIntervalIndex ρ x)
      (((ρ + 1) / (ρ - 1)) ^ (logIntervalIndex ρ x + 1)) := by
  have hρ1 : 0 < ρ - 1 := by linarith
  have hρ2 : 0 < ρ + 1 := by linarith
  have hq_gt : 1 < (ρ + 1) / (ρ - 1) := by rw [one_lt_div hρ1]; linarith
  have hq_pos : 0 < (ρ + 1) / (ρ - 1) := zero_lt_one.trans hq_gt
  have hlog_q : Real.log ((ρ + 1) / (ρ - 1)) = Real.log (ρ + 1) - Real.log (ρ - 1) :=
    Real.log_div hρ2.ne' hρ1.ne'
  have hden_pos : 0 < Real.log (ρ + 1) - Real.log (ρ - 1) := by
    rw [← hlog_q]
    exact Real.log_pos hq_gt
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hfl_nn : 0 ≤ ⌊Real.log x / (Real.log (ρ + 1) - Real.log (ρ - 1))⌋ :=
    Int.floor_nonneg.mpr (div_nonneg hlogx_nn hden_pos.le)
  have hj_cast : (logIntervalIndex ρ x : ℝ) =
      (⌊Real.log x / (Real.log (ρ + 1) - Real.log (ρ - 1))⌋ : ℝ) := by
    rw [logIntervalIndex_def]
    exact_mod_cast Int.toNat_of_nonneg hfl_nn
  have hfl_le : (logIntervalIndex ρ x : ℝ) ≤
      Real.log x / (Real.log (ρ + 1) - Real.log (ρ - 1)) := by
    rw [hj_cast]
    exact Int.floor_le _
  have hlt_fl : Real.log x / (Real.log (ρ + 1) - Real.log (ρ - 1)) <
      (logIntervalIndex ρ x : ℝ) + 1 := by
    rw [hj_cast]
    exact Int.lt_floor_add_one _
  have hlogq_pos : 0 < Real.log ((ρ + 1) / (ρ - 1)) := Real.log_pos hq_gt
  rw [← hlog_q] at hfl_le hlt_fl
  rw [le_div_iff₀ hlogq_pos, ← Real.log_pow] at hfl_le
  rw [div_lt_iff₀ hlogq_pos, ← Nat.cast_add_one, ← Real.log_pow] at hlt_fl
  exact ⟨(Real.log_le_log_iff (pow_pos hq_pos _) hx_pos).mp hfl_le,
    (Real.log_lt_log_iff hx_pos (pow_pos hq_pos _)).mp hlt_fl⟩

/-- For `1 < ρ` and `1 ≤ x`, `x - 1 ∈ [b_j, b_{j+1})` where `j = logIntervalIndex ρ x`. -/
theorem sub_one_mem_Ico_laguerreGridNode {ρ x : ℝ} (hρ : 1 < ρ) (hx : 1 ≤ x) :
    x - 1 ∈ Set.Ico (laguerreGridNode 1 ρ (logIntervalIndex ρ x))
      (laguerreGridNode 1 ρ (logIntervalIndex ρ x + 1)) := by
  have hmem := mem_Ico_pow_logIntervalIndex hρ hx
  rw [laguerreGridNode_def, laguerreGridNode_def]
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- For `1 < ρ` and `0 ≤ x`, `x ∈ [b_j, b_{j+1})` where `j = logIntervalIndex ρ (x + 1)`. -/
theorem add_one_logIntervalIndex_mem_Ico {ρ x : ℝ} (hρ : 1 < ρ) (hx : 0 ≤ x) :
    x ∈ Set.Ico (laguerreGridNode 1 ρ (logIntervalIndex ρ (x + 1)))
      (laguerreGridNode 1 ρ (logIntervalIndex ρ (x + 1) + 1)) := by
  simpa using sub_one_mem_Ico_laguerreGridNode hρ (by linarith : 1 ≤ x + 1)

private lemma log_add_one_eq_mul_log_add_integral {ρ : ℝ} (hρ : 1 < ρ) (j : ℕ)
    {x : ℝ} (hx : laguerreGridNode 1 ρ j ≤ x) :
    Real.log (x + 1) =
      (j : ℝ) * Real.log ((ρ + 1) / (ρ - 1)) +
        ∫ t in (laguerreGridNode 1 ρ j)..x, 1 / (t + 1) := by
  have hρ1 : 0 < ρ - 1 := by linarith
  have hbj_add_one : laguerreGridNode 1 ρ j + 1 = ((ρ + 1) / (ρ - 1)) ^ j := by
    rw [laguerreGridNode_def]
    ring
  have hbj_nn : 0 ≤ laguerreGridNode 1 ρ j := by
    have hpow_ge : 1 ≤ ((ρ + 1) / (ρ - 1)) ^ j :=
      one_le_pow₀ (by rw [one_le_div hρ1]; linarith)
    linarith
  have hlog_bj : Real.log (laguerreGridNode 1 ρ j + 1) =
      (j : ℝ) * Real.log ((ρ + 1) / (ρ - 1)) := by
    rw [hbj_add_one, Real.log_pow]
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / (t + 1))
      (Set.Icc (laguerreGridNode 1 ρ j) x) :=
    continuousOn_const.div (by fun_prop) fun t ht ↦ by linarith [hbj_nn.trans ht.1]
  have hderiv : ∀ t ∈ Set.uIcc (laguerreGridNode 1 ρ j) x,
      HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (1 / (t + 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht1 : t + 1 ≠ 0 := by linarith [hbj_nn.trans ht.1]
    have hd := ((hasDerivAt_id' t).add_const (1 : ℝ)).log ht1
    simpa [one_div] using hd
  have hint :
      ∫ t in (laguerreGridNode 1 ρ j)..x, 1 / (t + 1) =
        Real.log (x + 1) - Real.log (laguerreGridNode 1 ρ j + 1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hx)
  rw [hint, hlog_bj]
  ring

/-- **Geometric error bound for `Real.log (x + 1)` on `[b_j, b_{j+1})`**
(Corollary 2.10 `\label{corolog}`, Eq. (2.12) `\label{logerror}`):
for `1 ≤ N`, `1 < ρ`, `j : ℕ`, and `x ∈ [b_j, b_{j+1})`,
`|Real.log (x + 1) - logExpSum N ρ j x| ≤ (4 * ρ / (ρ - 1) ^ 2) * ρ⁻¹ ^ (2 * N)`. -/
theorem abs_log_add_one_sub_logExpSum_le {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 1 < ρ)
    (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (laguerreGridNode 1 ρ j) (laguerreGridNode 1 ρ (j + 1))) :
    |Real.log (x + 1) - logExpSum N ρ j x| ≤ (4 * ρ / (ρ - 1) ^ 2) * ρ⁻¹ ^ (2 * N) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρ1 : 0 < ρ - 1 := by linarith
  have hρ2 : 0 < ρ + 1 := by linarith
  set bj : ℝ := laguerreGridNode 1 ρ j
  set bj1 : ℝ := laguerreGridNode 1 ρ (j + 1)
  have hbj_nn : 0 ≤ bj := by
    dsimp only [bj]
    rw [laguerreGridNode_def]
    have hpow_ge : 1 ≤ ((ρ + 1) / (ρ - 1)) ^ j :=
      one_le_pow₀ (by rw [one_le_div hρ1]; linarith)
    linarith
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ 1 / (t + 1)) volume bj x :=
    (continuousOn_const.div (by fun_prop) fun t ht ↦ by
      linarith [hbj_nn.trans ht.1]).intervalIntegrable_of_Icc hx.1
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ laguerreIntervalExpSum N 1 ρ j t) volume bj x := by
    have hfn : (fun t : ℝ ↦ laguerreIntervalExpSum N 1 ρ j t) =
        fun t : ℝ ↦ ∑ k : Fin N,
          (laguerreWeight N k / (1 * laguerreScaleParam ρ j) *
            Real.exp (laguerreNode N k * (laguerreScaleParam ρ j - 1) /
              laguerreScaleParam ρ j)) *
            Real.exp (-laguerreNode N k * t / (1 * laguerreScaleParam ρ j)) :=
      funext fun t ↦ laguerreIntervalExpSum_def N 1 ρ j t
    rw [hfn]
    exact (by fun_prop : Continuous fun t : ℝ ↦ ∑ k : Fin N,
      (laguerreWeight N k / (1 * laguerreScaleParam ρ j) *
        Real.exp (laguerreNode N k * (laguerreScaleParam ρ j - 1) /
          laguerreScaleParam ρ j)) *
        Real.exp (-laguerreNode N k * t / (1 * laguerreScaleParam ρ j))).intervalIntegrable bj x
  have hdiff :
      Real.log (x + 1) - logExpSum N ρ j x =
        ∫ t in bj..x, (1 / (t + 1) - laguerreIntervalExpSum N 1 ρ j t) := by
    rw [log_add_one_eq_mul_log_add_integral hρ j hx.1,
      ← integral_laguerreIntervalExpSum_eq_logExpSum N hρ j x]
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
  set C : ℝ := (2 / (1 * laguerreScaleParam ρ ((j : ℤ) - 1))) * ρ⁻¹ ^ (2 * N)
  have hC_nn : 0 ≤ C := by
    have ha_pos := laguerreScaleParam_pos hρ ((j : ℤ) - 1)
    positivity
  have hnorm_int : IntervalIntegrable
      (fun t : ℝ ↦ ‖1 / (t + 1) - laguerreIntervalExpSum N 1 ρ j t‖) volume bj x :=
    (hi1.sub hi2).norm
  have habs_le : |Real.log (x + 1) - logExpSum N ρ j x| ≤ (x - bj) * C := by
    rw [hdiff]
    calc |∫ t in bj..x, (1 / (t + 1) - laguerreIntervalExpSum N 1 ρ j t)|
        = ‖∫ t in bj..x, (1 / (t + 1) - laguerreIntervalExpSum N 1 ρ j t)‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in bj..x, ‖1 / (t + 1) - laguerreIntervalExpSum N 1 ρ j t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx.1
      _ ≤ ∫ _t in bj..x, C := by
            refine intervalIntegral.integral_mono_on hx.1 hnorm_int intervalIntegrable_const
              fun t ht ↦ ?_
            rw [Real.norm_eq_abs]
            have hpt := abs_one_div_add_sub_laguerreIntervalExpSum_le hN hρ zero_lt_one j
              ⟨ht.1, ht.2.trans hx.2.le⟩
            exact hpt.1.trans hpt.2
      _ = (x - bj) * C := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hstep_le : (x - bj) * C ≤ (bj1 - bj) * C :=
    mul_le_mul_of_nonneg_right (by linarith [hx.2]) hC_nn
  have hprod_eq : (bj1 - bj) * C = (4 * ρ / (ρ - 1) ^ 2) * ρ⁻¹ ^ (2 * N) := by
    have hq_ne : ((ρ + 1) / (ρ - 1)) ^ j ≠ 0 := pow_ne_zero j (by positivity)
    have hq_base_ne : (ρ + 1) / (ρ - 1) ≠ 0 := by positivity
    dsimp only [bj, bj1, C]
    rw [laguerreGridNode_succ_sub hρ j, laguerreScaleParam_def, zpow_sub₀ hq_base_ne,
      zpow_natCast, zpow_one]
    field_simp [hρ_pos.ne', hρ1.ne', hρ2.ne', hq_ne]
    ring
  exact habs_le.trans (hstep_le.trans_eq hprod_eq)

/-- **Uniform geometric error bound for `Real.log (x + 1)` on `[0, ∞)`**
(Corollary 2.10 `\label{corolog}`, Eq. (2.12) `\label{logerror}`):
for `1 ≤ N`, `1 < ρ`, and `0 ≤ x`, letting `j := logIntervalIndex ρ (x + 1)`,
`|Real.log (x + 1) - logExpSum N ρ j x| ≤ (4 * ρ / (ρ - 1) ^ 2) * ρ⁻¹ ^ (2 * N)`. -/
theorem abs_log_add_one_sub_logExpSum_index_le {N : ℕ} (hN : 1 ≤ N) {ρ x : ℝ}
    (hρ : 1 < ρ) (hx : 0 ≤ x) :
    |Real.log (x + 1) - logExpSum N ρ (logIntervalIndex ρ (x + 1)) x| ≤
      (4 * ρ / (ρ - 1) ^ 2) * ρ⁻¹ ^ (2 * N) :=
  abs_log_add_one_sub_logExpSum_le hN hρ _ (add_one_logIntervalIndex_mem_Ico hρ hx)

/-! ### Normalized-Coordinate Representation (Corollary 2.11) -/

/-- **Interval-independent error representation in normalized coordinates**
(Corollary 2.11, lines 877–891):
for `1 < ρ`, `j : ℕ`, and `x ∈ [b_j, b_{j+1})`, letting
`x̃ := (x - b_j) / (b_{j+1} - b_j)`, the error `Real.log (x + 1) - logExpSum N ρ j x`
depends only on `x̃` and not on `j`. -/
theorem log_add_one_sub_logExpSum_eq_scaled (N : ℕ) {ρ : ℝ} (hρ : 1 < ρ) (j : ℕ)
    {x : ℝ} (hx : x ∈ Set.Ico (laguerreGridNode 1 ρ j) (laguerreGridNode 1 ρ (j + 1))) :
    let xTilde := (x - laguerreGridNode 1 ρ j) /
      (laguerreGridNode 1 ρ (j + 1) - laguerreGridNode 1 ρ j)
    Real.log (x + 1) - logExpSum N ρ j x =
      Real.log ((2 / (ρ - 1)) * xTilde + 1) -
        ∑ k : Fin N,
          (laguerreWeight N k / laguerreNode N k) *
            (Real.exp (laguerreNode N k / (ρ + 1)) -
              Real.exp (-laguerreNode N k * ((1 / (ρ + 1)) * (2 * ρ * xTilde / (ρ - 1) - 1)))) := by
  intro xTilde
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρ1 : 0 < ρ - 1 := by linarith
  have hρ2 : 0 < ρ + 1 := by linarith
  have hq_pos : 0 < (ρ + 1) / (ρ - 1) := div_pos hρ2 hρ1
  have hq_ne : ((ρ + 1) / (ρ - 1)) ^ j ≠ 0 := pow_ne_zero j hq_pos.ne'
  have hbj_add_one : laguerreGridNode 1 ρ j + 1 = ((ρ + 1) / (ρ - 1)) ^ j := by
    rw [laguerreGridNode_def]
    ring
  have hbj_nn : 0 ≤ laguerreGridNode 1 ρ j := by
    rw [laguerreGridNode_def]
    have hpow_ge : 1 ≤ ((ρ + 1) / (ρ - 1)) ^ j :=
      one_le_pow₀ (by rw [one_le_div hρ1]; linarith)
    linarith
  have hx_pos : 0 < x + 1 := by linarith [hx.1]
  have hbj1_pos : 0 < laguerreGridNode 1 ρ j + 1 := by linarith
  have hlog_bj :
      (j : ℝ) * Real.log ((ρ + 1) / (ρ - 1)) = Real.log (laguerreGridNode 1 ρ j + 1) := by
    rw [hbj_add_one, Real.log_pow]
  have hratio :
      (x + 1) / (laguerreGridNode 1 ρ j + 1) = (2 / (ρ - 1)) * xTilde + 1 := by
    dsimp only [xTilde]
    rw [laguerreGridNode_succ_sub hρ j, laguerreGridNode_def]
    field_simp [hρ1.ne', hq_ne]
    ring
  have hlog_part :
      Real.log (x + 1) - (j : ℝ) * Real.log ((ρ + 1) / (ρ - 1)) =
        Real.log ((2 / (ρ - 1)) * xTilde + 1) := by
    rw [hlog_bj, ← Real.log_div hx_pos.ne' hbj1_pos.ne', hratio]
  rw [logExpSum_def]
  have hexp_sum :
      (∑ k : Fin N,
        (laguerreWeight N k / laguerreNode N k) *
          (Real.exp (laguerreNode N k / (ρ + 1)) -
            Real.exp (laguerreNode N k * (1 - (x + 1) / laguerreScaleParam ρ j)))) =
        ∑ k : Fin N,
          (laguerreWeight N k / laguerreNode N k) *
            (Real.exp (laguerreNode N k / (ρ + 1)) -
              Real.exp (-laguerreNode N k *
                ((1 / (ρ + 1)) * (2 * ρ * xTilde / (ρ - 1) - 1)))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 3
    dsimp only [xTilde]
    rw [laguerreGridNode_succ_sub hρ j, laguerreGridNode_def, laguerreScaleParam_def, zpow_natCast]
    field_simp [hρ_pos.ne', hρ1.ne', hρ2.ne', hq_ne]
    ring
  rw [hexp_sum, ← sub_sub, hlog_part]

/-! ### Matrix Logarithm via Orthogonal Diagonalization (Remark 2.12) -/

/-- **Matrix exponential of orthogonally diagonalized logarithm** (Remark 2.12, lines 896–907):
if `U` is orthogonal (`U * Uᵀ = 1`, `Uᵀ * U = 1`), `d i > 0` for all `i`, and
`A = U * diagonal d * Uᵀ`, then for `x ≥ 0`,
`exp (U * diagonal (fun i ↦ log (x * d i + 1)) * Uᵀ) = x • A + 1`. -/
theorem exp_conj_diagonal_log_eq {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    {d : n → ℝ} (hd : ∀ i, 0 < d i) {A : Matrix n n ℝ}
    (hA : A = U * Matrix.diagonal d * Uᵀ) {x : ℝ} (hx : 0 ≤ x) :
    NormedSpace.exp (U * Matrix.diagonal (fun i ↦ Real.log (x * d i + 1)) * Uᵀ) =
      x • A + 1 := by
  let u : (Matrix n n ℝ)ˣ := ⟨U, Uᵀ, hU1, hU2⟩
  have hconj :
      U * Matrix.diagonal (fun i ↦ Real.log (x * d i + 1)) * Uᵀ =
        (u : Matrix n n ℝ) * Matrix.diagonal (fun i ↦ Real.log (x * d i + 1)) *
          (↑(u⁻¹) : Matrix n n ℝ) := rfl
  rw [hconj, Matrix.exp_units_conj u, Matrix.exp_diagonal]
  have hdiag :
      NormedSpace.exp (fun i : n ↦ Real.log (x * d i + 1)) = fun i : n ↦ x * d i + 1 := by
    rw [Pi.exp_def]
    ext i
    rw [← Real.exp_eq_exp_ℝ, Real.exp_log (by nlinarith [hd i])]
  rw [hdiag]
  have hmat :
      Matrix.diagonal (fun i : n ↦ x * d i + 1) = x • Matrix.diagonal d + 1 := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> ring
  change U * Matrix.diagonal (fun i : n ↦ x * d i + 1) * Uᵀ = x • A + 1
  rw [hmat, mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, hU1, ← hA]

/-- **Existence of orthogonal diagonalization and matrix logarithm identity for SPD matrices**
(Remark 2.12, lines 895–907):
for every real symmetric positive definite matrix `A` and `x ≥ 0`, there exist an orthogonal matrix
`U` and strictly positive diagonal entries `d` such that `A = U * diagonal d * Uᵀ` and
`exp (U * diagonal (fun i ↦ log (x * d i + 1)) * Uᵀ) = x • A + 1`. -/
theorem posDef_exists_exp_log_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {x : ℝ} (hx : 0 ≤ x) :
    ∃ (U : Matrix n n ℝ) (d : n → ℝ),
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ (∀ i, 0 < d i) ∧
        A = U * Matrix.diagonal d * Uᵀ ∧
        NormedSpace.exp (U * Matrix.diagonal (fun i ↦ Real.log (x * d i + 1)) * Uᵀ) =
          x • A + 1 := by
  let U : Matrix n n ℝ := hA.1.eigenvectorUnitary
  let d : n → ℝ := hA.1.eigenvalues
  have hU_star : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU1 : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
    simpa [U, hU_star] using h
  have hU2 : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
    simpa [U, hU_star] using h
  have hd : ∀ i, 0 < d i := fun i ↦ hA.eigenvalues_pos i
  have hspec : A = U * Matrix.diagonal d * Uᵀ := by
    have hs := hA.1.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def, RCLike.ofReal_real_eq_id] using hs
  exact ⟨U, d, hU1, hU2, hd, hspec, exp_conj_diagonal_log_eq hU1 hU2 hd hspec hx⟩

/-- **Exact componentwise integral representation of `log (d * x + 1)`**
(Remark 2.12, lines 908–910):
for `0 < d` and `0 ≤ x`,
`Real.log (d * x + 1) = Real.log d + Real.log (x + d⁻¹)` and
`Real.log (d * x + 1) = ∫ t in (0 : ℝ)..x, 1 / (t + d⁻¹)`. -/
theorem log_mul_add_one_eq_add_integral {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    Real.log (d * x + 1) = Real.log d + Real.log (x + d⁻¹) ∧
      Real.log (d * x + 1) = ∫ t in (0 : ℝ)..x, 1 / (t + d⁻¹) := by
  have hd_inv : 0 < d⁻¹ := inv_pos.mpr hd
  have hxd_pos : 0 < x + d⁻¹ := by linarith
  have hmul : d * x + 1 = d * (x + d⁻¹) := by
    rw [mul_add, mul_inv_cancel₀ hd.ne']
  have hlog_split : Real.log (d * x + 1) = Real.log d + Real.log (x + d⁻¹) := by
    rw [hmul, Real.log_mul hd.ne' hxd_pos.ne']
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / (t + d⁻¹)) (Set.Icc (0 : ℝ) x) :=
    continuousOn_const.div (by fun_prop) fun t ht ↦ by linarith [ht.1]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ ↦ Real.log (s + d⁻¹)) (1 / (t + d⁻¹)) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht_ne : t + d⁻¹ ≠ 0 := by linarith [ht.1]
    have hd_s := ((hasDerivAt_id' t).add_const d⁻¹).log ht_ne
    simpa [one_div] using hd_s
  have hint :
      ∫ t in (0 : ℝ)..x, 1 / (t + d⁻¹) = Real.log (x + d⁻¹) - Real.log (0 + d⁻¹) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hx)
  refine ⟨hlog_split, ?_⟩
  rw [hint, zero_add, Real.log_inv, sub_neg_eq_add, add_comm (Real.log (x + d⁻¹)), ← hlog_split]

/-- **Witness for the extra `log d` term in Remark 2.12 (lines 909–910)**:
at `d = 2, x = 1` (with `0 < x`),
`Real.log (2 * 1 + 1) ≠ Real.log 2 + ∫ t in 0..1, 1 / (t + 2⁻¹)`. -/
theorem remark_2_12_integral_witness :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧
      Real.log (2 * (1 : ℝ) + 1) ≠
        Real.log (2 : ℝ) + ∫ t in (0 : ℝ)..(1 : ℝ), 1 / (t + (2 : ℝ)⁻¹) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h := log_mul_add_one_eq_add_integral (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) ≤ 1)
  rw [← h.2]
  have hlog : (0 : ℝ) < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  linarith

/-! ### Intended-Domain Non-Vacuity Check -/

/-- **Intended-domain non-vacuity check for Section 2.3 (Corollaries 2.10–2.11 and Remark 2.12)**:
instantiates Corollary 2.10, `abs_log_add_one_sub_logExpSum_index_le`, and Corollary 2.11 at
`N = 8, ρ = 3, j = 1, x = 2` (lines 852 and 877–891), plus Corollary 2.10 at
`N = 8, ρ = 3, j = 0, x = 1 / 2` and `N = 1, ρ = 2, j = 0, x = 0`, and Remark 2.12 on the
`2 × 2` identity matrix at `x = 2`. -/
theorem logApprox_example_nonvacuous :
    |Real.log (2 + 1) - logExpSum 8 3 1 2| ≤ 3 * (3 : ℝ)⁻¹ ^ 16 ∧
      logIntervalIndex 3 (2 + 1) = 1 ∧
      Real.log (2 + 1) - logExpSum 8 3 1 2 =
        Real.log ((2 / ((3 : ℝ) - 1)) * (1 / 2) + 1) -
          ∑ k : Fin 8,
            (laguerreWeight 8 k / laguerreNode 8 k) *
              (Real.exp (laguerreNode 8 k / ((3 : ℝ) + 1)) -
                Real.exp (-laguerreNode 8 k *
                  ((1 / ((3 : ℝ) + 1)) * (2 * 3 * (1 / 2) / ((3 : ℝ) - 1) - 1)))) ∧
      |Real.log (1 / 2 + 1) - logExpSum 8 3 0 (1 / 2)| ≤ 3 * (3 : ℝ)⁻¹ ^ 16 ∧
      |Real.log (0 + 1) - logExpSum 1 2 0 0| ≤ 2 ∧
      ∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
        U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ (∀ i, 0 < d i) ∧
          (1 : Matrix (Fin 2) (Fin 2) ℝ) = U * Matrix.diagonal d * Uᵀ ∧
          NormedSpace.exp (U * Matrix.diagonal (fun i ↦ Real.log (2 * d i + 1)) * Uᵀ) =
            (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 := by
  have hb0_3 : laguerreGridNode 1 3 0 = 0 := laguerreGridNode_zero 1 3
  have hb1_3 : laguerreGridNode 1 3 1 = 1 := by
    rw [laguerreGridNode_def]
    norm_num
  have hb2_3 : laguerreGridNode 1 3 2 = 3 := by
    rw [laguerreGridNode_def]
    norm_num
  have hx2_mem : (2 : ℝ) ∈ Set.Ico (laguerreGridNode 1 3 1) (laguerreGridNode 1 3 2) := by
    rw [hb1_3, hb2_3]
    exact ⟨by norm_num, by norm_num⟩
  have hcor10_8 : |Real.log (2 + 1) - logExpSum 8 3 1 2| ≤ 3 * (3 : ℝ)⁻¹ ^ 16 := by
    have h := abs_log_add_one_sub_logExpSum_le (N := 8) (by norm_num) (ρ := 3) (by norm_num) 1
      hx2_mem
    refine h.trans_eq ?_
    norm_num
  have hj_3 : logIntervalIndex 3 (2 + 1) = 1 := by
    rw [logIntervalIndex_def]
    have hq : ((3 : ℝ) + 1) / ((3 : ℝ) - 1) = 2 := by norm_num
    have hden : Real.log ((3 : ℝ) + 1) - Real.log ((3 : ℝ) - 1) = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num), hq]
    rw [show (2 + 1 : ℝ) = 3 by norm_num, hden]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hfl : ⌊Real.log 3 / Real.log 2⌋ = 1 := by
      rw [Int.floor_eq_iff, Int.cast_one]
      refine ⟨?_, ?_⟩
      · rw [one_le_div hlog2_pos]
        exact Real.log_le_log (by norm_num) (by norm_num)
      · rw [div_lt_iff₀ hlog2_pos,
          show (1 + 1 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 2) by rw [Real.log_pow]; ring]
        exact Real.log_lt_log (by norm_num) (by norm_num)
    rw [hfl]
    rfl
  have hcor11_8 :
      Real.log (2 + 1) - logExpSum 8 3 1 2 =
        Real.log ((2 / ((3 : ℝ) - 1)) * (1 / 2) + 1) -
          ∑ k : Fin 8,
            (laguerreWeight 8 k / laguerreNode 8 k) *
              (Real.exp (laguerreNode 8 k / ((3 : ℝ) + 1)) -
                Real.exp (-laguerreNode 8 k *
                  ((1 / ((3 : ℝ) + 1)) * (2 * 3 * (1 / 2) / ((3 : ℝ) - 1) - 1)))) := by
    have h := log_add_one_sub_logExpSum_eq_scaled 8 (ρ := 3) (by norm_num) 1 hx2_mem
    have hxt : ((2 : ℝ) - laguerreGridNode 1 3 1) /
        (laguerreGridNode 1 3 2 - laguerreGridNode 1 3 1) = 1 / 2 := by
      rw [hb1_3, hb2_3]
      norm_num
    simpa only [hxt] using h
  have hcor10_half :
      |Real.log (1 / 2 + 1) - logExpSum 8 3 0 (1 / 2)| ≤ 3 * (3 : ℝ)⁻¹ ^ 16 := by
    have hmem : (1 / 2 : ℝ) ∈ Set.Ico (laguerreGridNode 1 3 0) (laguerreGridNode 1 3 1) := by
      rw [hb0_3, hb1_3]
      exact ⟨by norm_num, by norm_num⟩
    have h := abs_log_add_one_sub_logExpSum_le (N := 8) (by norm_num) (ρ := 3) (by norm_num) 0
      hmem
    refine h.trans_eq ?_
    norm_num
  have hcor10_edge : |Real.log (0 + 1) - logExpSum 1 2 0 0| ≤ 2 := by
    have hb0_2 : laguerreGridNode 1 2 0 = 0 := laguerreGridNode_zero 1 2
    have hb1_2 : laguerreGridNode 1 2 1 = 2 := by
      rw [laguerreGridNode_def]
      norm_num
    have hmem : (0 : ℝ) ∈ Set.Ico (laguerreGridNode 1 2 0) (laguerreGridNode 1 2 1) := by
      rw [hb0_2, hb1_2]
      exact ⟨le_rfl, by norm_num⟩
    have h := abs_log_add_one_sub_logExpSum_le (N := 1) (by norm_num) (ρ := 2) (by norm_num) 0
      hmem
    refine h.trans_eq ?_
    norm_num
  have hmat :
      ∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
        U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ (∀ i, 0 < d i) ∧
          (1 : Matrix (Fin 2) (Fin 2) ℝ) = U * Matrix.diagonal d * Uᵀ ∧
          NormedSpace.exp (U * Matrix.diagonal (fun i ↦ Real.log (2 * d i + 1)) * Uᵀ) =
            (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 :=
    posDef_exists_exp_log_eq (Matrix.PosDef.one (n := Fin 2) (R := ℝ)) (x := 2) (by norm_num)
  exact ⟨hcor10_8, hj_3, hcor11_8, hcor10_half, hcor10_edge, hmat⟩

end Papers.arxiv_2606_03855
