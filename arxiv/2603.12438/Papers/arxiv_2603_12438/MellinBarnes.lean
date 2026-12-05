module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taro Kimura, "Determinantal formulas for
   Sklyanin-Whittaker integrals", arXiv:2603.12438 (v1), https://arxiv.org/abs/2603.12438.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12438.ContourResidue
public import Papers.arxiv_2603_12438.RootData
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Mellin--Barnes Sklyanin--Whittaker Integrals and Wronskian Formulas (Type $A_{n-1}$)

This module formalizes Section 3.1 of Taro Kimura, "Determinantal formulas for Sklyanin--Whittaker
integrals" (`arXiv:2603.12438v1`), establishing the Gamma shift identities, the Euler differential
operator $d_z = z \partial / \partial z$ (`Hypergeometric.eulerThetaOp`) on power series, Cauchy
contour integrals and residue series for the single-variable and multi-variable type-$A_{n-1}$
Mellin--Barnes integrals, the hypergeometric expansion via `Hypergeometric.generalized`
(Proposition 3.1), and the Wronskian determinant formula (Theorem 3.2).

## Main declarations

* `Papers.arxiv_2603_12438.ascPochhammer_eval_ne_zero`,
  `Papers.arxiv_2603_12438.gamma_add_nat_eq`,
  `Papers.arxiv_2603_12438.gamma_add_nat_div_gamma`,
  `Papers.arxiv_2603_12438.gamma_div_gamma_sub_nat`: rising Pochhammer non-vanishing and Gamma
  shift identities.
* `Papers.arxiv_2603_12438.eulerThetaOp_cpow`,
  `Papers.arxiv_2603_12438.eulerThetaOp_iterate_cpow`,
  `Papers.arxiv_2603_12438.eulerThetaOp_iterate_tsum_cpow_add_nat`,
  `Papers.arxiv_2603_12438.eulerThetaOp_phase_tsum_of_im_neg`: action of the canonical Euler
  differential operator `Hypergeometric.eulerThetaOp` on complex powers and slit-disk series.
* `Papers.arxiv_2603_12438.psiSingleAIntegrand`, `Papers.arxiv_2603_12438.psiSingleA`,
  `Papers.arxiv_2603_12438.psiSingleA_eq_tsum`,
  `Papers.arxiv_2603_12438.psiSingleA_partialSum_eq_circleIntegral`,
  `Papers.arxiv_2603_12438.psiSingleA_eq_hypergeom`: single-variable contour integral,
  Cauchy residue expansion, macroscopic circle integral, and ${}_s F_{r-1}$ identity
  (Proposition 3.1).
* `Papers.arxiv_2603_12438.psiTypeA`, `Papers.arxiv_2603_12438.mellinBarnesSWAIntegrand`,
  `Papers.arxiv_2603_12438.mellinBarnesSWA`, `Papers.arxiv_2603_12438.mellinBarnesSWA_eq_tsum`,
  `Papers.arxiv_2603_12438.mellinBarnesSWA_eq_wronskian_of_any_rank`,
  `Papers.arxiv_2603_12438.mellinBarnesSWA_eq_wronskian`,
  `Papers.arxiv_2603_12438.mellinBarnesSWA_eq_wronskian_nonvacuity_n3`: multi-variable
  contour integral, residue series, Wronskian determinant formulas (Theorem 3.2), and $n = 3$
  non-vacuity witness.

## Source correspondence

* `draft.v1.tex` (`arXiv:2603.12438v1`):
  * Eq. (A.5a): generalized hypergeometric series ${}_r F_s$ (`Hypergeometric.generalized`).
  * Eqs. (3.6), (3.8), (3.10), (3.11): `psiSingleAIntegrand`, `psiSingleA`,
    `psiSingleA_eq_tsum`, `psiSingleA_partialSum_eq_circleIntegral`, `psiSingleA_eq_hypergeom`,
    `gamma_div_gamma_sub_nat`, `psiTypeA`.
  * Eqs. (3.4a), (3.5), (3.12) (Theorem 3.2): `mellinBarnesSWAIntegrand`, `mellinBarnesSWA`,
    `mellinBarnesSWA_eq_tsum`, `mellinBarnesSWA_eq_wronskian_of_any_rank`,
    `mellinBarnesSWA_eq_wronskian`.
-/

public section

namespace Papers.arxiv_2603_12438

open Finset Filter Matrix Polynomial Topology
open scoped Polynomial

/-! ### Pochhammer non-vanishing and Gamma shift identities -/

/-- Non-vanishing of the rising Pochhammer symbol `(ascPochhammer ℂ m).eval a` when
$a \notin -\mathbb{N}$. -/
theorem ascPochhammer_eval_ne_zero {a : ℂ} (ha : ∀ k : ℕ, a ≠ -(k : ℂ)) (m : ℕ) :
    (ascPochhammer ℂ m).eval a ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero ih fun h0 ↦ ha m ?_
    linear_combination h0

/-- Forward Gamma shift identity $\Gamma(x + m) = \Gamma(x)(x)_m$ away from poles. -/
theorem gamma_add_nat_eq {x : ℂ} (m : ℕ) (hx : ∀ k < m, x + (k : ℂ) ≠ 0) :
    Complex.Gamma (x + (m : ℂ)) = Complex.Gamma x * (ascPochhammer ℂ m).eval x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : x + (m : ℂ) ≠ 0 := hx m (Nat.lt_succ_self m)
    have hprev := ih fun k hk ↦ hx k (Nat.lt_succ_of_lt hk)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one _ hm, hprev,
      ascPochhammer_succ_eval]
    ring

/-- Forward Gamma shift identity $\Gamma(x + m) / \Gamma(x) = (x)_m$ for $m \in \mathbb{N}$
when $\Gamma(x) \neq 0$. -/
theorem gamma_add_nat_div_gamma {x : ℂ} (m : ℕ) (hx : Complex.Gamma x ≠ 0) :
    Complex.Gamma (x + (m : ℂ)) / Complex.Gamma x = (ascPochhammer ℂ m).eval x := by
  have hne : ∀ k < m, x + (k : ℂ) ≠ 0 := by
    intro k _ hk
    apply hx
    rw [Complex.Gamma_eq_zero_iff]
    exact ⟨k, by linear_combination hk⟩
  rw [gamma_add_nat_eq m hne, mul_div_cancel_left₀ _ hx]

private lemma gamma_sub_nat_eq {x : ℂ} (m : ℕ) (hx : ∀ k < m, x - ((k : ℂ) + 1) ≠ 0) :
    Complex.Gamma x =
      (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 - x) * Complex.Gamma (x - (m : ℂ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : x - ((m : ℂ) + 1) ≠ 0 := hx m (Nat.lt_succ_self m)
    have hprev := ih fun k hk ↦ hx k (Nat.lt_succ_of_lt hk)
    have hstep : Complex.Gamma (x - (m : ℂ)) =
        (x - ((m : ℂ) + 1)) * Complex.Gamma (x - ((m + 1 : ℕ) : ℂ)) := by
      have harg : x - (m : ℂ) = (x - ((m + 1 : ℕ) : ℂ)) + 1 := by push_cast; ring
      rw [harg, Complex.Gamma_add_one _ (by push_cast at hm ⊢; exact hm)]
      push_cast; ring
    rw [hprev, hstep, pow_succ, ascPochhammer_succ_eval]
    ring

/-- Backward Gamma shift identity (proof of Proposition 3.1):
$\Gamma(x) / \Gamma(x - m) = (-1)^m (1 - x)_m$ for $m \in \mathbb{N}$. -/
theorem gamma_div_gamma_sub_nat {x : ℂ} (m : ℕ) (hx0 : Complex.Gamma x ≠ 0)
    (hx : ∀ k < m, x - ((k : ℂ) + 1) ≠ 0) :
    Complex.Gamma x / Complex.Gamma (x - (m : ℂ)) =
      (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 - x) := by
  have heq := gamma_sub_nat_eq m hx
  have hsub_ne : Complex.Gamma (x - (m : ℂ)) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at heq; exact hx0 heq
  rw [heq, mul_div_cancel_right₀ _ hsub_ne]

/-- Canonical order-preserving embedding `Fin (r - 1) ↪ Fin r` skipping `α`. -/
@[expose] def finEraseEmb {r : ℕ} (α : Fin r) : Fin (r - 1) ↪ Fin r :=
  (Fin.succAboveEmb (α.cast (Nat.succ_pred_eq_of_pos α.pos).symm)).trans
    (Fin.castOrderIso (Nat.succ_pred_eq_of_pos α.pos)).toEquiv.toEmbedding

/-- Definitional unfolding of `finEraseEmb`. -/
theorem finEraseEmb_def {r : ℕ} (α : Fin r) :
    finEraseEmb α =
      (Fin.succAboveEmb (α.cast (Nat.succ_pred_eq_of_pos α.pos).symm)).trans
        (Fin.castOrderIso (Nat.succ_pred_eq_of_pos α.pos)).toEquiv.toEmbedding := rfl

/-- Every index in the image of `finEraseEmb α` is distinct from `α`. -/
theorem finEraseEmb_ne {r : ℕ} (α : Fin r) (j : Fin (r - 1)) : finEraseEmb α j ≠ α := by
  intro h
  have h1 : (Fin.succAboveEmb (α.cast (Nat.succ_pred_eq_of_pos α.pos).symm)) j =
      α.cast (Nat.succ_pred_eq_of_pos α.pos).symm :=
    Fin.ext (congrArg (fun x : Fin r ↦ x.1) h)
  exact Fin.succAbove_ne _ j h1

/-- Product along `finEraseEmb α` equals the product over `Finset.univ.erase α`. -/
theorem prod_finEraseEmb_eq_prod_erase {r : ℕ} (α : Fin r) (f : Fin r → ℂ) :
    (∏ j : Fin (r - 1), f (finEraseEmb α j)) = ∏ β ∈ Finset.univ.erase α, f β := by
  refine Finset.prod_bij (fun j _ ↦ finEraseEmb α j) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_erase.mpr ⟨finEraseEmb_ne α j, Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ h
    exact (finEraseEmb α).injective h
  · intro β hβ
    have hne : β ≠ α := (Finset.mem_erase.mp hβ).1
    let α' : Fin ((r - 1) + 1) := α.cast (Nat.succ_pred_eq_of_pos α.pos).symm
    let β' : Fin ((r - 1) + 1) := β.cast (Nat.succ_pred_eq_of_pos α.pos).symm
    have hne' : β' ≠ α' := fun h ↦ hne (Fin.ext (congrArg (fun x : Fin ((r - 1) + 1) ↦ x.1) h))
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne'
    refine ⟨j, Finset.mem_univ j, ?_⟩
    exact Fin.ext (congrArg (fun x : Fin ((r - 1) + 1) ↦ x.1) hj)
  · intro _ _; rfl

/-! ### Euler differential operator $d_z =
  z \partial / \partial z$ (`Hypergeometric.eulerThetaOp`) -/

/-- Action of `Hypergeometric.eulerThetaOp` on complex power functions $w \mapsto w^c$ away from
the branch cut. -/
theorem eulerThetaOp_cpow {c z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Hypergeometric.eulerThetaOp (fun w : ℂ ↦ w ^ c) z = c * z ^ c := by
  have h := Hypergeometric.eulerThetaOp_cpow_mul c hz (differentiableAt_const (1 : ℂ))
  simp only [mul_one, Hypergeometric.eulerThetaOp_const, add_zero] at h
  rw [h, mul_comm]

/-- Iterated action $d_z^k (w \mapsto w^c) = c^k z^c$ on the slit plane. -/
theorem eulerThetaOp_iterate_cpow {c z : ℂ} (hz : z ∈ Complex.slitPlane) (k : ℕ) :
    (Hypergeometric.eulerThetaOp^[k]) (fun w : ℂ ↦ w ^ c) z = c ^ k * z ^ c := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hcongr : Hypergeometric.eulerThetaOp
        ((Hypergeometric.eulerThetaOp^[k]) (fun w : ℂ ↦ w ^ c)) z =
        Hypergeometric.eulerThetaOp (fun w : ℂ ↦ c ^ k * w ^ c) z := by
      refine Hypergeometric.eulerThetaOp_congr_of_eventuallyEq ?_
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
      exact ih hw
    rw [hcongr, Hypergeometric.eulerThetaOp_const_mul, eulerThetaOp_cpow hz, pow_succ]
    ring

private lemma summable_mul_pow_nat_of_lt {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    {d : ℕ → ℂ} (hd : Summable (fun m : ℕ ↦ ‖d m‖ * R ^ m)) (k : ℕ) :
    Summable (fun m : ℕ ↦ ‖d m‖ * (m : ℝ) ^ k * r ^ m) := by
  have hRpos : 0 < R := lt_of_le_of_lt hr0 hrR
  have hq : r / R < 1 := (div_lt_one hRpos).mpr hrR
  have hq0 : 0 ≤ r / R := div_nonneg hr0 hRpos.le
  have ht : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ k * (r / R) ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one k hq0 hq
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun _ ↦ le_rfl)
    (Summable.of_norm_bounded_eventually_nat hd ?_)
  filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖d m‖ * (m : ℝ) ^ k * r ^ m
    _ = ‖d m‖ * R ^ m * ((m : ℝ) ^ k * (r / R) ^ m) := by
        rw [div_pow]; field_simp [hRpos.ne']
    _ ≤ ‖d m‖ * R ^ m * 1 := mul_le_mul_of_nonneg_left hm.le (by positivity)
    _ = ‖d m‖ * R ^ m := mul_one _

private lemma summable_affine_pow_mul {a : ℂ} {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    {d : ℕ → ℂ} (hd : Summable (fun m : ℕ ↦ ‖d m‖ * R ^ m)) (k : ℕ) :
    Summable (fun m : ℕ ↦ ‖d m * (-a + (m : ℂ)) ^ k‖ * r ^ m) := by
  have h1 := summable_mul_pow_nat_of_lt hr0 hrR hd k
  have h0 := summable_mul_pow_nat_of_lt hr0 hrR hd 0
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((h1.add h0).mul_left ((2 * (‖a‖ + 1)) ^ k))
  rw [norm_mul, norm_pow]
  have htri : ‖-a + (m : ℂ)‖ ≤ (‖a‖ + 1) * ((m : ℝ) + 1) := by
    calc ‖-a + (m : ℂ)‖ ≤ ‖-a‖ + ‖(m : ℂ)‖ := norm_add_le _ _
      _ = ‖a‖ + (m : ℝ) := by rw [norm_neg, Complex.norm_natCast]
      _ ≤ (‖a‖ + 1) * ((m : ℝ) + 1) := by nlinarith [norm_nonneg a, Nat.cast_nonneg (α := ℝ) m]
  have hm_pow : ((m : ℝ) + 1) ^ k ≤ 2 ^ k * ((m : ℝ) ^ k + 1) := by
    cases m with
    | zero =>
      have h1' : (1 : ℝ) ≤ (0 : ℝ) ^ k + 1 := le_add_of_nonneg_left (pow_nonneg le_rfl k)
      have h2' : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
      simp only [Nat.cast_zero, zero_add, one_pow]; nlinarith
    | succ n =>
      have hle : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact (pow_le_pow_left₀ (by positivity) hle k).trans
        ((mul_pow _ _ k).trans_le (by gcongr; linarith))
  have hpow : ‖-a + (m : ℂ)‖ ^ k ≤ (2 * (‖a‖ + 1)) ^ k * ((m : ℝ) ^ k + 1) := by
    calc ‖-a + (m : ℂ)‖ ^ k
      _ ≤ ((‖a‖ + 1) * ((m : ℝ) + 1)) ^ k := pow_le_pow_left₀ (norm_nonneg _) htri k
      _ = (‖a‖ + 1) ^ k * ((m : ℝ) + 1) ^ k := mul_pow _ _ k
      _ ≤ (‖a‖ + 1) ^ k * (2 ^ k * ((m : ℝ) ^ k + 1)) := by gcongr
      _ = (2 * (‖a‖ + 1)) ^ k * ((m : ℝ) ^ k + 1) := by rw [mul_pow]; ring
  calc ‖d m‖ * ‖-a + (m : ℂ)‖ ^ k * r ^ m
    _ ≤ ‖d m‖ * ((2 * (‖a‖ + 1)) ^ k * ((m : ℝ) ^ k + 1)) * r ^ m := by gcongr
    _ = (2 * (‖a‖ + 1)) ^ k * (‖d m‖ * (m : ℝ) ^ k * r ^ m + ‖d m‖ * (m : ℝ) ^ 0 * r ^ m) := by
        simp; ring

private lemma summable_mul_pow_sub_one {R r : ℝ} (hr0 : 0 < r) (hrR : r < R)
    {d : ℕ → ℂ} (hd : Summable (fun m : ℕ ↦ ‖d m‖ * R ^ m)) :
    Summable (fun m : ℕ ↦ ‖d m‖ * (m : ℝ) * r ^ (m - 1)) := by
  have h1 := summable_mul_pow_nat_of_lt hr0.le hrR hd 1
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) (h1.mul_left (r⁻¹ + 1))
  cases m with
  | zero => simp
  | succ k =>
    have hinv : (r⁻¹ + 1) * (r * r ^ k) = r ^ k + r * r ^ k := by field_simp [hr0.ne']
    have hle_r : r ^ k ≤ (r⁻¹ + 1) * (r * r ^ k) := by
      rw [hinv]; linarith [mul_pos hr0 (pow_pos hr0 k)]
    simp only [Nat.add_sub_cancel, Nat.cast_add_one]
    rw [pow_succ' r k]
    calc ‖d (k + 1)‖ * ((k : ℝ) + 1) * r ^ k
      _ ≤ ‖d (k + 1)‖ * ((k : ℝ) + 1) * ((r⁻¹ + 1) * (r * r ^ k)) := by gcongr
      _ = (r⁻¹ + 1) * (‖d (k + 1)‖ * ((k : ℝ) + 1) ^ 1 * (r * r ^ k)) := by rw [pow_one]; ring

private lemma hasDerivAt_powerSeries_ball {R : ℝ} (hRpos : 0 < R)
    {d : ℕ → ℂ} (hd : Summable (fun m : ℕ ↦ ‖d m‖ * R ^ m))
    {z : ℂ} (hzR : ‖z‖ < R) :
    HasDerivAt (fun w : ℂ ↦ ∑' m : ℕ, d m * w ^ m)
      (∑' m : ℕ, d m * ((m : ℂ) * z ^ (m - 1))) z := by
  have hzr : ‖z‖ < (‖z‖ + R) / 2 := by linarith
  have hrR : (‖z‖ + R) / 2 < R := by linarith
  have hrpos : 0 < (‖z‖ + R) / 2 := lt_of_le_of_lt (norm_nonneg z) hzr
  have hsum_u := summable_mul_pow_sub_one hrpos hrR hd
  have hsum_0 : Summable (fun m : ℕ ↦ d m * (0 : ℂ) ^ m) := by
    refine Summable.of_norm_bounded hd fun m ↦ ?_
    rw [norm_mul, norm_pow, norm_zero]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ le_rfl hRpos.le m) (norm_nonneg _)
  refine hasDerivAt_tsum_of_isPreconnected hsum_u Metric.isOpen_ball
    (convex_ball (0 : ℂ) ((‖z‖ + R) / 2)).isPreconnected
    (fun m w _ ↦ (hasDerivAt_pow m w).const_mul (d m)) ?_
    (Metric.mem_ball_self hrpos) hsum_0 (Metric.mem_ball.mpr (by simpa using hzr))
  intro m w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
  have hw_le : ‖w‖ ^ (m - 1) ≤ ((‖z‖ + R) / 2) ^ (m - 1) :=
    pow_le_pow_left₀ (norm_nonneg w) hw.le _
  calc ‖d m‖ * ((m : ℝ) * ‖w‖ ^ (m - 1))
    _ = ‖d m‖ * (m : ℝ) * ‖w‖ ^ (m - 1) := by ring
    _ ≤ ‖d m‖ * (m : ℝ) * ((‖z‖ + R) / 2) ^ (m - 1) := by gcongr

private lemma eulerThetaOp_tsum_cpow_add_nat {a z : ℂ} {R : ℝ} (hz : z ∈ Complex.slitPlane)
    (hzR : ‖z‖ < R) {d : ℕ → ℂ} (hd : Summable (fun m : ℕ ↦ ‖d m‖ * R ^ m)) :
    Hypergeometric.eulerThetaOp (fun w : ℂ ↦ ∑' m : ℕ, d m * w ^ (-a + (m : ℂ))) z =
      ∑' m : ℕ, (d m * (-a + (m : ℂ))) * z ^ (-a + (m : ℂ)) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hRpos : 0 < R := lt_of_le_of_lt (norm_nonneg z) hzR
  have heq_nhds : (fun w : ℂ ↦ ∑' m : ℕ, d m * w ^ (-a + (m : ℂ))) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ w ^ (-a) * ∑' m : ℕ, d m * w ^ m) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hw), Complex.cpow_natCast]; ring
  have hg := hasDerivAt_powerSeries_ball hRpos hd hzR
  rw [Hypergeometric.eulerThetaOp_congr_of_eventuallyEq heq_nhds,
    Hypergeometric.eulerThetaOp_cpow_mul (-a) hz hg.differentiableAt,
    Hypergeometric.eulerThetaOp_apply, hg.deriv]
  have hsum_gm : Summable (fun m : ℕ ↦ d m * z ^ m) := by
    refine Summable.of_norm_bounded hd fun m ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR.le m) (norm_nonneg _)
  have hsum_g'm : Summable (fun m : ℕ ↦ d m * ((m : ℂ) * z ^ (m - 1))) := by
    refine Summable.of_norm_bounded (summable_mul_pow_sub_one (norm_pos_iff.mpr hz0) hzR hd)
      fun m ↦ ?_
    simp [norm_pow, mul_assoc]
  have hz_pow2 : ∀ m : ℕ, z * ((m : ℂ) * z ^ (m - 1)) = (m : ℂ) * z ^ m := by
    intro m; cases m with | zero => simp | succ k => simp [pow_succ']; ring
  have hterm1 : z ^ (-a) * (-a * ∑' m : ℕ, d m * z ^ m) =
      ∑' m : ℕ, (-a) * (z ^ (-a) * (d m * z ^ m)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_; ring
  have hterm2 : z ^ (-a) * (z * ∑' m : ℕ, d m * ((m : ℂ) * z ^ (m - 1))) =
      ∑' m : ℕ, z ^ (-a) * (d m * ((m : ℂ) * z ^ m)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_; rw [← hz_pow2 m]; ring
  rw [mul_add, hterm1, hterm2, ← Summable.tsum_add]
  · refine tsum_congr fun m ↦ ?_
    rw [Complex.cpow_add _ _ hz0, Complex.cpow_natCast]; ring
  · exact (hsum_gm.mul_left (z ^ (-a))).mul_left (-a)
  · have hrew : (fun m : ℕ ↦ z ^ (-a) * (d m * ((m : ℂ) * z ^ m))) =
        (fun m : ℕ ↦ (z ^ (-a) * z) * (d m * ((m : ℂ) * z ^ (m - 1)))) := by
      ext m; rw [← hz_pow2 m]; ring
    rw [hrew]; exact hsum_g'm.mul_left _

/-- Term-by-term iterated Euler derivative $d_z^k \sum_{m=0}^\infty d_m z^{-a+m}$ on the slit
disk $|z| < R$. -/
theorem eulerThetaOp_iterate_tsum_cpow_add_nat {a z : ℂ} {R : ℝ} (hz : z ∈ Complex.slitPlane)
    (hzR : ‖z‖ < R) {d : ℕ → ℂ} (hd : Summable (fun m : ℕ ↦ ‖d m‖ * R ^ m)) (k : ℕ) :
    (Hypergeometric.eulerThetaOp^[k]) (fun w : ℂ ↦ ∑' m : ℕ, d m * w ^ (-a + (m : ℂ))) z =
      ∑' m : ℕ, (d m * (-a + (m : ℂ)) ^ k) * z ^ (-a + (m : ℂ)) := by
  induction k generalizing z R with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hzr : ‖z‖ < (‖z‖ + R) / 2 := by linarith
    have hrR : (‖z‖ + R) / 2 < R := by linarith
    have hr0 : 0 ≤ (‖z‖ + R) / 2 := le_trans (norm_nonneg z) hzr.le
    have hdk := summable_affine_pow_mul (a := a) hr0 hrR hd k
    have hcongr :
        Hypergeometric.eulerThetaOp
          ((Hypergeometric.eulerThetaOp^[k]) (fun w : ℂ ↦ ∑' m : ℕ, d m * w ^ (-a + (m : ℂ)))) z =
        Hypergeometric.eulerThetaOp
          (fun w : ℂ ↦ ∑' m : ℕ, (d m * (-a + (m : ℂ)) ^ k) * w ^ (-a + (m : ℂ))) z := by
      refine Hypergeometric.eulerThetaOp_congr_of_eventuallyEq ?_
      have hopen : IsOpen {w : ℂ | w ∈ Complex.slitPlane ∧ ‖w‖ < (‖z‖ + R) / 2} :=
        Complex.isOpen_slitPlane.inter (isOpen_lt continuous_norm continuous_const)
      filter_upwards [hopen.mem_nhds ⟨hz, hzr⟩] with w ⟨hw_slit, hw_ball⟩
      exact ih hw_slit (lt_trans hw_ball hrR) hd
    rw [hcongr, eulerThetaOp_tsum_cpow_add_nat hz hzr hdk]
    refine tsum_congr fun m ↦ ?_; rw [pow_succ]; ring

/-! ### Gamma reflection, trigonometric shifts, and lower-half-plane branch lemmas -/

/-- Euler reflection identity in reciprocal form:
$\Gamma(u)^{-1}\Gamma(-u)^{-1} = (-u)\sin(\pi u)/\pi$. -/
theorem gamma_inv_mul_gamma_neg_inv (u : ℂ) :
    (Complex.Gamma u)⁻¹ * (Complex.Gamma (-u))⁻¹ =
      (-u) * (Complex.sin ((Real.pi : ℂ) * u) / (Real.pi : ℂ)) := by
  by_cases hu : u = 0
  · simp [hu]
  · have hrec : Complex.Gamma (1 - u) = (-u) * Complex.Gamma (-u) := by
      have h := Complex.Gamma_add_one (-u) (neg_ne_zero.mpr hu)
      rwa [sub_eq_add_neg, add_comm]
    have hrefl := Complex.Gamma_mul_Gamma_one_sub u
    rw [hrec] at hrefl
    calc (Complex.Gamma u)⁻¹ * (Complex.Gamma (-u))⁻¹
      _ = (-u) * ((-u)⁻¹ * ((Complex.Gamma u)⁻¹ * (Complex.Gamma (-u))⁻¹)) := by
          rw [← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr hu), one_mul]
      _ = (-u) * (Complex.Gamma u * ((-u) * Complex.Gamma (-u)))⁻¹ := by
          rw [mul_inv, mul_inv]; ring
      _ = (-u) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * u))⁻¹ := by rw [hrefl]
      _ = (-u) * (Complex.sin ((Real.pi : ℂ) * u) / (Real.pi : ℂ)) := by rw [inv_div]

/-- Integer-$\pi$ shift identity $\sin(\pi u + k\pi) = (-1)^k \sin(\pi u)$ for
$k \in \mathbb{Z}$. -/
theorem sin_pi_add_int (u : ℂ) (k : ℤ) :
    Complex.sin ((Real.pi : ℂ) * u + (k : ℂ) * (Real.pi : ℂ)) =
      (-1 : ℂ) ^ k * Complex.sin ((Real.pi : ℂ) * u) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih
    have harg : (Real.pi : ℂ) * u + ((n + 1 : ℤ) : ℂ) * (Real.pi : ℂ) =
        ((Real.pi : ℂ) * u + (n : ℂ) * (Real.pi : ℂ)) + (Real.pi : ℂ) := by push_cast; ring
    rw [harg, Complex.sin_add_pi, ih, zpow_add₀ (by norm_num), zpow_one]; ring
  | pred n ih =>
    have harg : (Real.pi : ℂ) * u + ((-n - 1 : ℤ) : ℂ) * (Real.pi : ℂ) =
        ((Real.pi : ℂ) * u + ((-n : ℤ) : ℂ) * (Real.pi : ℂ)) - (Real.pi : ℂ) := by
      push_cast; ring
    rw [harg, Complex.sin_sub_pi, ih, sub_eq_add_neg, zpow_add₀ (by norm_num),
      _root_.zpow_neg_one]
    ring

/-- Self-inverse property $((-1)^k)^{-1} = (-1)^k$ on $\mathbb{C}$. -/
theorem neg_one_pow_inv (k : ℕ) : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
  have h2 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  exact (eq_inv_of_mul_eq_one_left h2).symm

/-- Parity identity $(-1)^{m - k} = (-1)^{m + k}$ for $m, k \in \mathbb{N}$. -/
theorem neg_one_zpow_sub_eq_pow_add (m k : ℕ) :
    (-1 : ℂ) ^ ((m : ℤ) - (k : ℤ)) = (-1 : ℂ) ^ (m + k) := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast, _root_.zpow_neg, zpow_natCast,
    pow_add, neg_one_pow_inv]

/-- Principal-branch negation $(-z)^c = \mathrm{e}^{\pi\mathrm{i} c} z^c$ when
$\mathrm{Im}(z) < 0$. -/
theorem cpow_neg_of_im_neg {z : ℂ} (hz : z.im < 0) (c : ℂ) :
    (-z) ^ c = Complex.exp ((Real.pi : ℂ) * Complex.I * c) * z ^ c := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hneg0 : -z ≠ 0 := neg_ne_zero.mpr hz0
  have hlog : Complex.log (-z) = Complex.log z + (Real.pi : ℂ) * Complex.I := by
    have harg := Complex.arg_neg_eq_arg_add_pi_of_im_neg hz
    simp only [Complex.log, norm_neg, harg, Complex.ofReal_add]; ring
  rw [Complex.cpow_def_of_ne_zero hneg0, Complex.cpow_def_of_ne_zero hz0, hlog, add_mul,
    Complex.exp_add]
  ring

private lemma tendsto_const_add_nat_div_add_one (c : ℝ) :
    Tendsto (fun m : ℕ ↦ (c + (m : ℝ)) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
  have hrew : (fun m : ℕ ↦ (c + (m : ℝ)) / ((m : ℝ) + 1)) =
      (fun m : ℕ ↦ 1 + (c - 1) / ((m : ℝ) + 1)) := by
    ext m; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
  rw [hrew]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := c - 1)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))

/-- Ratio-test summability of the ${}_p F_q$ Pochhammer coefficients on $|z| = R < 1$ when
$p \le q + 1$. -/
theorem summable_pochhammer_ratio {p q : ℕ} (hpq : p ≤ q + 1)
    (u : Fin p → ℂ) (v : Fin q → ℂ) (hv : ∀ β : Fin q, ∀ k : ℕ, v β ≠ -(k : ℂ))
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Summable (fun m : ℕ ↦
      ‖(∏ α : Fin p, (ascPochhammer ℂ m).eval (u α)) /
          (∏ β : Fin q, (ascPochhammer ℂ m).eval (v β))‖ *
        (R ^ m / (m.factorial : ℝ))) := by
  by_cases hR : R = 0
  · subst hR
    refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    simp only [Finset.mem_singleton] at hm; simp [hm]
  have hlim_v : ∀ β : Fin q,
      Tendsto (fun m : ℕ ↦ ‖v β + (m : ℂ)‖ / ((m : ℝ) + 1)) atTop (𝓝 1) := by
    intro β
    have hup : ∀ m : ℕ, ‖v β + (m : ℂ)‖ / ((m : ℝ) + 1) ≤ (‖v β‖ + (m : ℝ)) / ((m : ℝ) + 1) :=
      fun m ↦ by gcongr; exact (norm_add_le _ _).trans_eq (by rw [Complex.norm_natCast])
    have hlow : ∀ m : ℕ, (-‖v β‖ + (m : ℝ)) / ((m : ℝ) + 1) ≤
        ‖v β + (m : ℂ)‖ / ((m : ℝ) + 1) := by
      intro m; gcongr
      have h1 : (m : ℝ) - ‖v β‖ ≤ ‖(m : ℂ)‖ - ‖-v β‖ := by simp
      linarith [h1.trans ((norm_sub_norm_le _ _).trans_eq (by rw [sub_neg_eq_add, add_comm]))]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_add_nat_div_add_one (-‖v β‖)) (tendsto_const_add_nat_div_add_one ‖v β‖)
      hlow hup
  have hfin_prod : ∀ {k : ℕ} (f : Fin k → ℕ → ℝ),
      (∀ i : Fin k, Tendsto (f i) atTop (𝓝 1)) →
      Tendsto (fun m : ℕ ↦ ∏ i : Fin k, f i m) atTop (𝓝 1) := by
    intro k; induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro f hf; simp_rw [Fin.prod_univ_succ]
      simpa using (hf 0).mul (ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ))
  have hprod_lim : Tendsto (fun m : ℕ ↦
      R * ((∏ α : Fin p, (‖u α‖ + (m : ℝ)) / ((m : ℝ) + 1)) /
        ∏ β : Fin q, (‖v β + (m : ℂ)‖ / ((m : ℝ) + 1)))) atTop (𝓝 R) := by
    have hnum := hfin_prod _ fun α ↦ tendsto_const_add_nat_div_add_one ‖u α‖
    simpa using tendsto_const_nhds.mul (hnum.div (hfin_prod _ hlim_v) one_ne_zero)
  refine summable_of_ratio_norm_eventually_le (by linarith : (R + 1) / 2 < 1) ?_
  filter_upwards [hprod_lim.eventually (Iio_mem_nhds (by linarith : R < (R + 1) / 2))] with m hm
  have hv_ne : ∀ β : Fin q, ‖v β + (m : ℂ)‖ ≠ 0 := fun β h0 ↦
    hv β m (by linear_combination norm_eq_zero.mp h0)
  have hstep :
      ‖‖(∏ α : Fin p, (ascPochhammer ℂ (m + 1)).eval (u α)) /
          (∏ β : Fin q, (ascPochhammer ℂ (m + 1)).eval (v β))‖ *
        (R ^ (m + 1) / ((m + 1).factorial : ℝ))‖ ≤
      (R * ((∏ α : Fin p, (‖u α‖ + (m : ℝ)) / ((m : ℝ) + 1)) /
        ∏ β : Fin q, (‖v β + (m : ℂ)‖ / ((m : ℝ) + 1)))) *
      ‖‖(∏ α : Fin p, (ascPochhammer ℂ m).eval (u α)) /
          (∏ β : Fin q, (ascPochhammer ℂ m).eval (v β))‖ *
        (R ^ m / (m.factorial : ℝ))‖ := by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    simp only [ascPochhammer_succ_eval, Finset.prod_mul_distrib, norm_mul, norm_div,
      Complex.norm_prod, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hpoch_v_ne : (∏ β : Fin q, ‖(ascPochhammer ℂ m).eval (v β)‖) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun β _ ↦
        norm_ne_zero_iff.mpr (ascPochhammer_eval_ne_zero (hv β) m)
    have hprod_v_ne : (∏ β : Fin q, ‖v β + (m : ℂ)‖) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun β _ ↦ hv_ne β
    have hdiv_prod_v : (∏ β : Fin q, ‖v β + (m : ℂ)‖ / ((m : ℝ) + 1)) =
        (∏ β : Fin q, ‖v β + (m : ℂ)‖) / ((m : ℝ) + 1) ^ q := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdiv_prod_u : (∏ α : Fin p, (‖u α‖ + (m : ℝ)) / ((m : ℝ) + 1)) =
        (∏ α : Fin p, (‖u α‖ + (m : ℝ))) / ((m : ℝ) + 1) ^ p := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hdiv_prod_u, hdiv_prod_v]
    have hnum_le : (∏ α : Fin p, ‖u α + (m : ℂ)‖) ≤ ∏ α : Fin p, (‖u α‖ + (m : ℝ)) := by
      gcongr with α; exact (norm_add_le _ _).trans_eq (by rw [Complex.norm_natCast])
    have hp_le : ((m : ℝ) + 1) ^ p ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ q := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) hpq
    have hbase_nonneg : 0 ≤ (∏ α : Fin p, ‖(ascPochhammer ℂ m).eval (u α)‖) /
        (∏ β : Fin q, ‖(ascPochhammer ℂ m).eval (v β)‖) * (R ^ m / (m.factorial : ℝ)) := by
      positivity
    calc (∏ α : Fin p, ‖(ascPochhammer ℂ m).eval (u α)‖) * (∏ α : Fin p, ‖u α + (m : ℂ)‖) /
          ((∏ β : Fin q, ‖(ascPochhammer ℂ m).eval (v β)‖) * (∏ β : Fin q, ‖v β + (m : ℂ)‖)) *
          (R ^ m * R / (((m : ℝ) + 1) * (m.factorial : ℝ)))
      _ = ((∏ α : Fin p, ‖(ascPochhammer ℂ m).eval (u α)‖) /
              (∏ β : Fin q, ‖(ascPochhammer ℂ m).eval (v β)‖) *
            (R ^ m / (m.factorial : ℝ))) *
          (R * ((∏ α : Fin p, ‖u α + (m : ℂ)‖) /
            (((m : ℝ) + 1) * (∏ β : Fin q, ‖v β + (m : ℂ)‖)))) := by
          field_simp [hpoch_v_ne, hprod_v_ne, hfac_ne, hm1_ne]
      _ ≤ ((∏ α : Fin p, ‖(ascPochhammer ℂ m).eval (u α)‖) /
              (∏ β : Fin q, ‖(ascPochhammer ℂ m).eval (v β)‖) *
            (R ^ m / (m.factorial : ℝ))) *
          (R * ((∏ α : Fin p, (‖u α‖ + (m : ℝ))) / ((m : ℝ) + 1) ^ p /
            ((∏ β : Fin q, ‖v β + (m : ℂ)‖) / ((m : ℝ) + 1) ^ q))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hR0) hbase_nonneg
          rw [div_div_div_eq, div_le_div_iff₀ (by positivity) (by positivity)]
          calc (∏ α : Fin p, ‖u α + (m : ℂ)‖) *
                (((m : ℝ) + 1) ^ p * (∏ β : Fin q, ‖v β + (m : ℂ)‖))
            _ = (∏ β : Fin q, ‖v β + (m : ℂ)‖) *
                  ((∏ α : Fin p, ‖u α + (m : ℂ)‖) * ((m : ℝ) + 1) ^ p) := by ring
            _ ≤ (∏ β : Fin q, ‖v β + (m : ℂ)‖) *
                  ((∏ α : Fin p, (‖u α‖ + (m : ℝ))) * (((m : ℝ) + 1) * ((m : ℝ) + 1) ^ q)) := by
                gcongr
            _ = (∏ α : Fin p, (‖u α‖ + (m : ℝ))) * ((m : ℝ) + 1) ^ q *
                  (((m : ℝ) + 1) * (∏ β : Fin q, ‖v β + (m : ℂ)‖)) := by ring
      _ = (R * ((∏ α : Fin p, (‖u α‖ + (m : ℝ))) / ((m : ℝ) + 1) ^ p /
            ((∏ β : Fin q, ‖v β + (m : ℂ)‖) / ((m : ℝ) + 1) ^ q))) *
          ((∏ α : Fin p, ‖(ascPochhammer ℂ m).eval (u α)‖) /
              (∏ β : Fin q, ‖(ascPochhammer ℂ m).eval (v β)‖) *
            (R ^ m / (m.factorial : ℝ))) := by ring
  exact hstep.trans (mul_le_mul_of_nonneg_right (le_of_lt hm) (norm_nonneg _))

/-! ### Multi-dimensional series and determinant commutation -/

private lemma summable_pi_prod_of_summable_norm {n : ℕ} (g : Fin n → ℕ → ℂ)
    (hg : ∀ i : Fin n, Summable (fun k : ℕ ↦ ‖g i k‖)) :
    Summable (fun m : Fin n → ℕ ↦ ‖∏ i : Fin n, g i (m i)‖) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, norm_one]
    exact ⟨1, hasSum_single default fun b hb ↦ absurd (Subsingleton.elim b default) hb⟩
  | succ n ih =>
    have htail := ih (fun i ↦ g i.succ) (fun i ↦ hg i.succ)
    have hpair : Summable (fun p : ℕ × (Fin n → ℕ) ↦
        ‖g 0 p.1‖ * ‖∏ i : Fin n, g i.succ (p.2 i)‖) :=
      Summable.mul_of_nonneg (hg 0) htail (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have heq : (fun p : ℕ × (Fin n → ℕ) ↦ ‖g 0 p.1‖ * ‖∏ i : Fin n, g i.succ (p.2 i)‖) =
        (fun m : Fin (n + 1) → ℕ ↦ ‖∏ i : Fin (n + 1), g i (m i)‖) ∘
          (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)) := by
      ext ⟨k, m⟩; simp [Fin.prod_univ_succ]
    rw [heq] at hpair
    exact (Equiv.summable_iff (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ))).mp hpair

private lemma tsum_pi_prod_eq_prod_tsum {n : ℕ} (g : Fin n → ℕ → ℂ)
    (hg : ∀ i : Fin n, Summable (fun k : ℕ ↦ ‖g i k‖)) :
    (∑' m : Fin n → ℕ, ∏ i : Fin n, g i (m i)) = ∏ i : Fin n, ∑' k : ℕ, g i k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have htail_norm := summable_pi_prod_of_summable_norm (fun i ↦ g i.succ) (fun i ↦ hg i.succ)
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)).tsum_eq]
    have hfun : (fun p : ℕ × (Fin n → ℕ) ↦
          ∏ i : Fin (n + 1), g i (Fin.consEquiv (fun _ ↦ ℕ) p i)) =
        (fun p : ℕ × (Fin n → ℕ) ↦ g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i)) := by
      ext ⟨k, m⟩; simp [Fin.prod_univ_succ]
    rw [hfun, ← tsum_mul_tsum_of_summable_norm (hg 0) htail_norm,
      ih (fun i ↦ g i.succ) (fun i ↦ hg i.succ), Fin.prod_univ_succ]

/-- Commutation of multi-index `tsum` and determinant when column entries are absolutely
summable. -/
theorem tsum_pi_det_eq_det_tsum {n : ℕ} (f : Fin n → Fin n → ℕ → ℂ)
    (hf : ∀ i j : Fin n, Summable (fun k : ℕ ↦ ‖f i j k‖)) :
    (∑' m : Fin n → ℕ, (Matrix.of fun i j : Fin n ↦ f i j (m j)).det) =
      (Matrix.of fun i j : Fin n ↦ ∑' k : ℕ, f i j k).det := by
  simp_rw [Matrix.det_apply, Matrix.of_apply]
  have hsum_perm : ∀ σ : Equiv.Perm (Fin n),
      Summable (fun m : Fin n → ℕ ↦ Equiv.Perm.sign σ • ∏ i : Fin n, f (σ i) i (m i)) := by
    intro σ
    have hp := summable_pi_prod_of_summable_norm (fun i k ↦ f (σ i) i k) (fun i ↦ hf (σ i) i)
    refine Summable.of_norm_bounded hp fun m ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, norm_mul]
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul]
  rw [Summable.tsum_finsetSum fun σ _ ↦ hsum_perm σ]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp_rw [Units.smul_def, zsmul_eq_mul, tsum_mul_left]
  rw [tsum_pi_prod_eq_prod_tsum (fun i k ↦ f (σ i) i k) (fun i ↦ hf (σ i) i)]

/-- Absolute summability of differentiated Wronskian matrix entries on $|z| < R$. -/
theorem summable_wronskian_entry {r : ℕ} (a : Fin r → ℂ) (α : Fin r)
    {c : ℕ → ℂ} {R : ℝ} (hc : Summable (fun k : ℕ ↦ ‖c k‖ * R ^ k))
    {z : ℂ} (hz0 : z ≠ 0) (hzR : ‖z‖ < R) (ord : ℕ) :
    Summable (fun k : ℕ ↦
      ‖(-a α + (k : ℂ)) ^ ord * (c k * z ^ (-a α + (k : ℂ)))‖) := by
  have h := (summable_affine_pow_mul (a := a α) (norm_nonneg z) hzR hc ord).mul_left
    ‖z ^ (-a α)‖
  refine h.congr fun k ↦ ?_
  have hsplit : (-a α + (k : ℂ)) ^ ord * (c k * z ^ (-a α + (k : ℂ))) =
      z ^ (-a α) * (c k * (-a α + (k : ℂ)) ^ ord * z ^ k) := by
    rw [Complex.cpow_add _ _ hz0, Complex.cpow_natCast]; ring
  rw [hsplit]
  simp only [norm_mul, norm_pow]

/-- Iterated Euler derivative of a function agreeing on the lower half-plane with
`phase * ∑' k, c k * w ^ (-a + k)`. -/
theorem eulerThetaOp_phase_tsum_of_im_neg {a z : ℂ} {R : ℝ} (hz_im : z.im < 0) (hzR : ‖z‖ < R)
    {f : ℂ → ℂ} (phase : ℂ) {c : ℕ → ℂ} (hc : Summable (fun k : ℕ ↦ ‖c k‖ * R ^ k))
    (hf : ∀ w : ℂ, w.im < 0 → f w = phase * ∑' k : ℕ, c k * w ^ (-a + (k : ℂ))) (ord : ℕ) :
    (Hypergeometric.eulerThetaOp^[ord]) f z =
      phase * ∑' k : ℕ, (-a + (k : ℂ)) ^ ord * c k * z ^ (-a + (k : ℂ)) := by
  have hopen : IsOpen {w : ℂ | w.im < 0 ∧ ‖w‖ < R} :=
    (isOpen_lt Complex.continuous_im continuous_const).inter
      (isOpen_lt continuous_norm continuous_const)
  have hcongr : (Hypergeometric.eulerThetaOp^[ord]) f z =
      (Hypergeometric.eulerThetaOp^[ord])
        (fun w : ℂ ↦ phase * ∑' k : ℕ, c k * w ^ (-a + (k : ℂ))) z := by
    induction ord generalizing z with
    | zero => exact hf z hz_im
    | succ m ihm =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine Hypergeometric.eulerThetaOp_congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨hz_im, hzR⟩] with w ⟨hw_im, hwR⟩
      exact ihm hw_im hwR
  have hz_slit : z ∈ Complex.slitPlane := Or.inr hz_im.ne
  have hconst :
      (Hypergeometric.eulerThetaOp^[ord])
          (fun w : ℂ ↦ phase * ∑' k : ℕ, c k * w ^ (-a + (k : ℂ))) z =
        phase * (Hypergeometric.eulerThetaOp^[ord])
          (fun w : ℂ ↦ ∑' k : ℕ, c k * w ^ (-a + (k : ℂ))) z := by
    simpa only [Hypergeometric.iterEulerThetaOp_def] using
      Hypergeometric.iterEulerThetaOp_const_mul ord phase
        (fun w : ℂ ↦ ∑' k : ℕ, c k * w ^ (-a + (k : ℂ))) z
  rw [hcongr, hconst, eulerThetaOp_iterate_tsum_cpow_add_nat hz_slit hzR hc ord]
  congr 1; refine tsum_congr fun k ↦ ?_; ring

/-! ### Subsection 3.1: Type $A_{n-1}$ Mellin--Barnes SW integral -/

/-- Integrand of the single-variable Mellin--Barnes integral $\psi_\alpha(z)$ (Eq. 3.6). -/
noncomputable def psiSingleAIntegrand {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (z x : ℂ) : ℂ :=
  ((∏ β : Fin r, Complex.Gamma (x - a β)) / (∏ β : Fin s, Complex.Gamma (x - b β))) *
    z ^ (-x)

/-- Definitional unfolding of `psiSingleAIntegrand`. -/
theorem psiSingleAIntegrand_def {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) (z x : ℂ) :
    psiSingleAIntegrand a b z x =
      ((∏ β : Fin r, Complex.Gamma (x - a β)) / (∏ β : Fin s, Complex.Gamma (x - b β))) *
        z ^ (-x) := by
  rfl

/-- Single-variable Mellin--Barnes contour integral $\psi_\alpha(z)$ of type $A_{n-1}$, defined as
the sum of small-circle Cauchy contour integrals enclosing $x = a_\alpha - m$
($m \in \mathbb{N}$) (Eq. 3.6). -/
noncomputable def psiSingleA {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    (z : ℂ) : ℂ :=
  ∑' m : ℕ, poleCircleIntegral (psiSingleAIntegrand a b z) (a α - (m : ℂ))

/-- Definitional unfolding of `psiSingleA`. -/
theorem psiSingleA_def {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (z : ℂ) :
    psiSingleA a b α z =
      ∑' m : ℕ, poleCircleIntegral (psiSingleAIntegrand a b z) (a α - (m : ℂ)) := by
  rfl

private lemma poleCircleIntegral_psiSingleAIntegrand {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) {z : ℂ} (hz : z ≠ 0) (m : ℕ)
    (hsep : ∀ β ≠ α, ∀ k : ℕ, (a α - (m : ℂ)) - a β ≠ -(k : ℂ)) :
    poleCircleIntegral (psiSingleAIntegrand a b z) (a α - (m : ℂ)) =
      z ^ (-a α + (m : ℂ)) * ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
        ((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (m : ℂ))) /
          (∏ β : Fin s, Complex.Gamma (a α - b β - (m : ℂ)))) := by
  let x₀ : ℂ := a α - (m : ℂ)
  let φ : ℂ → ℂ := fun x ↦
    (∏ β ∈ Finset.univ.erase α, Complex.Gamma (x - a β)) *
      (∏ β : Fin s, (Complex.Gamma (x - b β))⁻¹) * z ^ (-x)
  have heq : psiSingleAIntegrand a b z = fun x ↦ Complex.Gamma (x - a α) * φ x := by
    ext x
    simp only [psiSingleAIntegrand, φ, div_eq_mul_inv, Finset.prod_inv_distrib]
    rw [← Finset.mul_prod_erase Finset.univ (fun β ↦ Complex.Gamma (x - a β)) (Finset.mem_univ α)]
    ring
  have hnum_an : AnalyticAt ℂ
      (fun x ↦ ∏ β ∈ Finset.univ.erase α, Complex.Gamma (x - a β)) x₀ :=
    Finset.analyticAt_fun_prod _ fun β hβ ↦
      analyticAt_gamma_sub fun k ↦ hsep β (Finset.mem_erase.mp hβ).1 k
  have hden_an : AnalyticAt ℂ (fun x ↦ ∏ β : Fin s, (Complex.Gamma (x - b β))⁻¹) x₀ :=
    Finset.analyticAt_fun_prod _ fun β _ ↦ analyticAt_inv_gamma_sub (b β) x₀
  have hφ : AnalyticAt ℂ φ x₀ :=
    (hnum_an.mul hden_an).mul (analyticAt_cpow_const_left hz analyticAt_id.neg)
  rw [heq, poleCircleIntegral_mul_analyticAt hφ (meromorphicAt_gamma_sub (a α) x₀)
    (neg_one_le_meromorphicOrderAt_gamma_sub (a α) m), poleCircleIntegral_gamma_sub]
  dsimp only [φ, x₀]
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
  have hz_arg : -(a α - (m : ℂ)) = -a α + (m : ℂ) := by ring
  have ha_arg : ∀ β, a α - (m : ℂ) - a β = a α - a β - (m : ℂ) := fun β ↦ by ring
  have hb_arg : ∀ β, a α - (m : ℂ) - b β = a α - b β - (m : ℂ) := fun β ↦ by ring
  simp_rw [hz_arg, ha_arg, hb_arg]
  ring

/-- Cauchy residue series evaluation of `psiSingleA` under generic separation of the
`a`-parameters (Eq. 3.10). -/
theorem psiSingleA_eq_tsum {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    {z : ℂ} (hz : z ≠ 0) (ha : ∀ β ≠ α, ∀ k : ℤ, a α - a β ≠ (k : ℂ)) :
    psiSingleA a b α z =
      ∑' m : ℕ,
        z ^ (-a α + (m : ℂ)) * ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
          ((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (m : ℂ))) /
            (∏ β : Fin s, Complex.Gamma (a α - b β - (m : ℂ)))) := by
  rw [psiSingleA]
  refine tsum_congr fun m ↦ poleCircleIntegral_psiSingleAIntegrand a b α hz m ?_
  intro β hβ k h0
  exact ha β hβ ((m : ℤ) - (k : ℤ)) (by push_cast; linear_combination h0)

/-- Macroscopic Cauchy circle integral of `psiSingleAIntegrand` enclosing `{a α - k | k < M}` and
separated from all other poles equals the `M`-th partial sum of the residue series. -/
theorem psiSingleA_partialSum_eq_circleIntegral {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) {z : ℂ} (hz : z ≠ 0) {c : ℂ} {R : ℝ} (hR : 0 < R) (M : ℕ)
    (ha_in : ∀ k < M, a α - (k : ℂ) ∈ Metric.ball c R)
    (ha_out : ∀ k ≥ M, a α - (k : ℂ) ∉ Metric.closedBall c R)
    (hother : ∀ β ≠ α, ∀ k : ℕ, a β - (k : ℂ) ∉ Metric.closedBall c R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ x in C(c, R), psiSingleAIntegrand a b z x) =
      ∑ m ∈ Finset.range M,
        z ^ (-a α + (m : ℂ)) * ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
          ((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (m : ℂ))) /
            (∏ β : Fin s, Complex.Gamma (a α - b β - (m : ℂ)))) := by
  let S : Finset ℂ := (Finset.range M).image (fun k : ℕ ↦ a α - (k : ℂ))
  have heq : psiSingleAIntegrand a b z = fun y ↦
      (∏ β : Fin r, Complex.Gamma (y - a β)) *
        ((∏ β : Fin s, (Complex.Gamma (y - b β))⁻¹) * z ^ (-y)) := by
    ext y; simp only [psiSingleAIntegrand, div_eq_mul_inv, Finset.prod_inv_distrib]; ring
  have hf_mero : MeromorphicOn (psiSingleAIntegrand a b z) (Metric.closedBall c R) := by
    intro x _
    rw [heq]
    have h1 : MeromorphicAt (fun y ↦ ∏ β : Fin r, Complex.Gamma (y - a β)) x :=
      MeromorphicAt.fun_prod fun β _ ↦ meromorphicAt_gamma_sub (a β) x
    have h2 : AnalyticAt ℂ (fun y ↦ ∏ β : Fin s, (Complex.Gamma (y - b β))⁻¹) x :=
      Finset.analyticAt_fun_prod _ fun β _ ↦ analyticAt_inv_gamma_sub (b β) x
    exact h1.mul (h2.mul (analyticAt_cpow_const_left hz analyticAt_id.neg)).meromorphicAt
  have hS : (S : Set ℂ) ⊆ Metric.ball c R := by
    intro w hw
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨k, hk, rfl⟩
    exact ha_in k (Finset.mem_range.mp hk)
  have hsupp : ∀ x ∈ Metric.closedBall c R,
      meromorphicOrderAt (psiSingleAIntegrand a b z) x < 0 → x ∈ S := by
    intro x hx hord
    by_contra hxS
    have hnonneg : ∀ β : Fin r, ∀ k : ℕ, x - a β ≠ -(k : ℂ) := by
      intro β k hxk
      have hx_eq : x = a β - (k : ℂ) := by linear_combination hxk
      by_cases hβ : β = α
      · subst hβ
        have hk_ge : M ≤ k := by
          by_contra hk_lt
          exact hxS (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_of_not_le hk_lt),
            hx_eq.symm⟩)
        exact ha_out k hk_ge (hx_eq ▸ hx)
      · exact hother β hβ k (hx_eq ▸ hx)
    have han : AnalyticAt ℂ (psiSingleAIntegrand a b z) x := by
      rw [heq]
      have h1 := Finset.analyticAt_fun_prod (Finset.univ : Finset (Fin r))
        fun β _ ↦ analyticAt_gamma_sub (hnonneg β)
      have h2 := Finset.analyticAt_fun_prod (Finset.univ : Finset (Fin s))
        fun β _ ↦ analyticAt_inv_gamma_sub (b β) x
      exact h1.mul (h2.mul (analyticAt_cpow_const_left hz analyticAt_id.neg))
    exact not_lt.mpr han.meromorphicOrderAt_nonneg hord
  rw [circleIntegral_eq_sum_poleCircleIntegral hR S hf_mero hS hsupp, Finset.sum_image]
  · refine Finset.sum_congr rfl fun m hm ↦ poleCircleIntegral_psiSingleAIntegrand a b α hz m ?_
    intro β hβ k h0
    have hm_in : a α - (m : ℂ) ∈ Metric.closedBall c R :=
      Metric.ball_subset_closedBall (ha_in m (Finset.mem_range.mp hm))
    exact hother β hβ k ((by linear_combination -h0 : a β - (k : ℂ) = a α - (m : ℂ)) ▸ hm_in)
  · intro k₁ _ k₂ _ hk
    exact Nat.cast_injective (by linear_combination -hk)

private noncomputable def psiSingleACoeff {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (m : ℕ) : ℂ :=
  ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
    ((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (m : ℂ))) /
      (∏ β : Fin s, Complex.Gamma (a α - b β - (m : ℂ))))

private lemma gamma_sub_nat_eq_mul_pochhammer_inv {u : ℂ} (hu_gam : Complex.Gamma u ≠ 0)
    (hu : ∀ k : ℕ, u ≠ (k : ℂ)) (m : ℕ) :
    Complex.Gamma (u - (m : ℂ)) =
      Complex.Gamma u * ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 - u))⁻¹ := by
  have hshift := gamma_div_gamma_sub_nat (x := u) m hu_gam
    (fun k _ h0 ↦ hu (k + 1) (by push_cast; linear_combination h0))
  have hp_ne : (ascPochhammer ℂ m).eval (1 - u) ≠ 0 :=
    ascPochhammer_eval_ne_zero (fun k h0 ↦ hu (k + 1) (by push_cast; linear_combination -h0)) m
  have hs_ne : (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 - u) ≠ 0 :=
    mul_ne_zero (pow_ne_zero m (by norm_num)) hp_ne
  have hsub_ne : Complex.Gamma (u - (m : ℂ)) ≠ 0 := by
    intro h0; rw [h0, div_zero] at hshift; exact hs_ne hshift.symm
  rw [eq_mul_inv_iff_mul_eq₀ hs_ne, ← hshift, mul_div_cancel₀ _ hsub_ne]

private lemma gamma_sub_nat_eq_zero_of_eq_zero {u : ℂ} (hu : Complex.Gamma u = 0) (m : ℕ) :
    Complex.Gamma (u - (m : ℂ)) = 0 := by
  obtain ⟨n₀, hn₀⟩ := (Complex.Gamma_eq_zero_iff u).mp hu
  exact (Complex.Gamma_eq_zero_iff _).mpr ⟨n₀ + m, by push_cast; linear_combination hn₀⟩

private lemma psiSingleACoeff_eq_pochhammer {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    (ha_gam : ∀ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β) ≠ 0)
    (hb_gam : ∀ β : Fin s, Complex.Gamma (a α - b β) ≠ 0)
    (ha : ∀ β ≠ α, ∀ k : ℕ, a α - a β ≠ (k : ℂ))
    (hb : ∀ β : Fin s, ∀ k : ℕ, a α - b β ≠ (k : ℂ)) (m : ℕ) :
    psiSingleACoeff a b α m =
      ((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β)) /
        (∏ β : Fin s, Complex.Gamma (a α - b β))) *
        ((∏ β : Fin s, (ascPochhammer ℂ m).eval (1 + b β - a α)) /
          ∏ j : Fin (r - 1), (ascPochhammer ℂ m).eval (1 + a (finEraseEmb α j) - a α)) *
        (((-1 : ℂ) ^ (r + s)) ^ m / (m.factorial : ℂ)) := by
  have hnum_step : ∀ β ∈ Finset.univ.erase α,
      Complex.Gamma (a α - a β - (m : ℂ)) =
        Complex.Gamma (a α - a β) *
          ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 + a β - a α))⁻¹ := by
    intro β hβ
    rw [show 1 + a β - a α = 1 - (a α - a β) by ring]
    exact gamma_sub_nat_eq_mul_pochhammer_inv (ha_gam β hβ)
      (ha β (Finset.mem_erase.mp hβ).1) m
  have hden_step : ∀ β : Fin s,
      Complex.Gamma (a α - b β - (m : ℂ)) =
        Complex.Gamma (a α - b β) *
          ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 + b β - a α))⁻¹ := by
    intro β
    rw [show 1 + b β - a α = 1 - (a α - b β) by ring]
    exact gamma_sub_nat_eq_mul_pochhammer_inv (hb_gam β) (hb β) m
  have hnum_prod :
      (∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (m : ℂ))) =
        (∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β)) *
          ((-1 : ℂ) ^ m) ^ (r - 1) *
          (∏ j : Fin (r - 1), (ascPochhammer ℂ m).eval (1 + a (finEraseEmb α j) - a α))⁻¹ := by
    rw [Finset.prod_congr rfl hnum_step, Finset.prod_mul_distrib]
    simp only [mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ, Fintype.card_fin]
    rw [neg_one_pow_inv, Finset.prod_inv_distrib,
      prod_finEraseEmb_eq_prod_erase α (fun β ↦ (ascPochhammer ℂ m).eval (1 + a β - a α))]
    ring
  have hden_prod :
      (∏ β : Fin s, Complex.Gamma (a α - b β - (m : ℂ)))⁻¹ =
        (∏ β : Fin s, Complex.Gamma (a α - b β))⁻¹ *
          ((-1 : ℂ) ^ m) ^ s *
          (∏ β : Fin s, (ascPochhammer ℂ m).eval (1 + b β - a α)) := by
    rw [Finset.prod_congr rfl (fun β _ ↦ hden_step β), Finset.prod_mul_distrib]
    simp only [mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← inv_pow, inv_inv, Finset.prod_inv_distrib, inv_inv]; ring
  simp only [psiSingleACoeff, div_eq_mul_inv, hnum_prod, hden_prod]
  have hsign : (-1 : ℂ) ^ m * (((-1 : ℂ) ^ m) ^ (r - 1) * ((-1 : ℂ) ^ m) ^ s) =
      ((-1 : ℂ) ^ (r + s)) ^ m := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
    congr 1
    have := α.pos
    cases r with | zero => omega | succ r' => simp only [Nat.add_sub_cancel]; ring
  rw [← hsign]; ring

/-- **Proposition 3.1** (Eq. 3.8): single-variable Mellin--Barnes contour integral $\psi_\alpha(z)$
expressed as a generalized hypergeometric function ${}_s F_{r-1}$ via
`Hypergeometric.generalized`. -/
theorem psiSingleA_eq_hypergeom {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    {z : ℂ} (hz : z ≠ 0)
    (ha : ∀ β ≠ α, ∀ k : ℤ, a α - a β ≠ (k : ℂ))
    (hb : ∀ β : Fin s, ∀ k : ℕ, a α - b β ≠ (k : ℂ)) :
    psiSingleA a b α z =
      ((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β)) /
        (∏ β : Fin s, Complex.Gamma (a α - b β))) *
        z ^ (-a α) *
        Hypergeometric.generalized (fun β : Fin s ↦ 1 + b β - a α)
          (fun j : Fin (r - 1) ↦ 1 + a (finEraseEmb α j) - a α)
          ((-1 : ℂ) ^ (r + s) * z) := by
  have ha_nat : ∀ β ≠ α, ∀ k : ℕ, a α - a β ≠ (k : ℂ) := fun β hβ k ↦ ha β hβ (k : ℤ)
  rw [psiSingleA_eq_tsum a b α hz ha]
  by_cases ha_gam : ∀ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β) ≠ 0
  · by_cases hb_gam : ∀ β : Fin s, Complex.Gamma (a α - b β) ≠ 0
    · simp only [Hypergeometric.generalized_def, Hypergeometric.generalizedCoeff_def,
        ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hc := psiSingleACoeff_eq_pochhammer a b α ha_gam hb_gam ha_nat hb m
      simp only [psiSingleACoeff] at hc
      have hz_pow : z ^ (-a α + (m : ℂ)) = z ^ (-a α) * z ^ m := by
        rw [Complex.cpow_add _ _ hz, Complex.cpow_natCast]
      rw [hz_pow, mul_assoc (z ^ (-a α) * z ^ m), hc, mul_pow]; ring
    · push Not at hb_gam
      obtain ⟨β₀, hβ₀⟩ := hb_gam
      have hden0 : (∏ β : Fin s, Complex.Gamma (a α - b β)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ β₀) hβ₀
      have hdm : ∀ m : ℕ, (∏ β : Fin s, Complex.Gamma (a α - b β - (m : ℂ))) = 0 := fun m ↦
        Finset.prod_eq_zero (Finset.mem_univ β₀) (gamma_sub_nat_eq_zero_of_eq_zero hβ₀ m)
      simp [hden0, hdm]
  · push Not at ha_gam
    obtain ⟨β₀, hβ₀_mem, hβ₀⟩ := ha_gam
    have hnum0 : (∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β)) = 0 :=
      Finset.prod_eq_zero hβ₀_mem hβ₀
    have hnm : ∀ m : ℕ, (∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (m : ℂ))) = 0 :=
      fun m ↦ Finset.prod_eq_zero hβ₀_mem (gamma_sub_nat_eq_zero_of_eq_zero hβ₀ m)
    simp [hnum0, hnm]

private lemma summable_psiSingleACoeff {r s : ℕ} (hsr : s ≤ r)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    (ha : ∀ β ≠ α, ∀ k : ℕ, a α - a β ≠ (k : ℂ))
    (hb : ∀ β : Fin s, ∀ k : ℕ, a α - b β ≠ (k : ℂ))
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Summable (fun m : ℕ ↦ ‖psiSingleACoeff a b α m‖ * R ^ m) := by
  by_cases ha_gam : ∀ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β) ≠ 0
  · by_cases hb_gam : ∀ β : Fin s, Complex.Gamma (a α - b β) ≠ 0
    · have h1_le_r : 1 ≤ r := Nat.succ_le_of_lt α.pos
      have hbase := summable_pochhammer_ratio (p := s) (q := r - 1) (by omega)
        (fun β : Fin s ↦ 1 + b β - a α)
        (fun j : Fin (r - 1) ↦ 1 + a (finEraseEmb α j) - a α)
        (fun j k h0 ↦ ha (finEraseEmb α j) (finEraseEmb_ne α j) (k + 1)
          (by push_cast; linear_combination -h0))
        hR0 hR1
      set C₀ := (∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β)) /
        (∏ β : Fin s, Complex.Gamma (a α - b β))
      have heq : (fun m : ℕ ↦ ‖psiSingleACoeff a b α m‖ * R ^ m) =
          (fun m : ℕ ↦ ‖C₀‖ *
            (‖(∏ β : Fin s, (ascPochhammer ℂ m).eval (1 + b β - a α)) /
              (∏ j : Fin (r - 1),
                (ascPochhammer ℂ m).eval (1 + a (finEraseEmb α j) - a α))‖ *
              (R ^ m / (m.factorial : ℝ)))) := by
        ext m
        rw [psiSingleACoeff_eq_pochhammer a b α ha_gam hb_gam ha hb m]
        simp only [C₀, norm_mul, norm_div, norm_pow, norm_neg, norm_one,
          one_pow, one_div, Complex.norm_natCast]
        ring
      rw [heq]; exact hbase.mul_left ‖C₀‖
    · push Not at hb_gam
      obtain ⟨β₀, hβ₀⟩ := hb_gam
      have hdm : ∀ m : ℕ, (∏ β : Fin s, Complex.Gamma (a α - b β - (m : ℂ))) = 0 := fun m ↦
        Finset.prod_eq_zero (Finset.mem_univ β₀) (gamma_sub_nat_eq_zero_of_eq_zero hβ₀ m)
      simp [psiSingleACoeff, hdm, summable_zero]
  · push Not at ha_gam
    obtain ⟨β₀, hβ₀_mem, hβ₀⟩ := ha_gam
    have hnm : ∀ m : ℕ, (∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (m : ℂ))) = 0 :=
      fun m ↦ Finset.prod_eq_zero hβ₀_mem (gamma_sub_nat_eq_zero_of_eq_zero hβ₀ m)
    simp [psiSingleACoeff, hnm, summable_zero]

/-- Normalized single-variable basis function $\psi_{A_{n-1},\alpha}(z)$ (Eq. 3.11). -/
noncomputable def psiTypeA {r s : ℕ} (n : ℕ) (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    (z : ℂ) : ℂ :=
  Complex.exp (((n : ℂ) - 1) * (Real.pi : ℂ) * Complex.I * a α) *
    psiSingleA a b α ((-1 : ℂ) ^ (n - 1) * z)

/-- Definitional unfolding of `psiTypeA`. -/
theorem psiTypeA_def {r s : ℕ} (n : ℕ) (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    (z : ℂ) :
    psiTypeA n a b α z =
      Complex.exp (((n : ℂ) - 1) * (Real.pi : ℂ) * Complex.I * a α) *
        psiSingleA a b α ((-1 : ℂ) ^ (n - 1) * z) := by
  rfl

/-- Integrand of the multi-variable type-$A_{n-1}$ Mellin--Barnes SW integral
$\Psi_{A_{n-1},I}(z)$ (Eqs. 3.4a & 3.5). -/
noncomputable def mellinBarnesSWAIntegrand {r s n : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (z : ℂ) (x : Fin n → ℂ) : ℂ :=
  (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (Complex.Gamma (x i - x j))⁻¹) *
    ∏ i : Fin n, psiSingleAIntegrand a b z (x i)

/-- Definitional unfolding of `mellinBarnesSWAIntegrand`. -/
theorem mellinBarnesSWAIntegrand_def {r s n : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (z : ℂ) (x : Fin n → ℂ) :
    mellinBarnesSWAIntegrand a b z x =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (Complex.Gamma (x i - x j))⁻¹) *
        ∏ i : Fin n, psiSingleAIntegrand a b z (x i) := by
  rfl

/-- Multi-variable Mellin--Barnes SW contour integral $\Psi_{A_{n-1},I}(z)$ of type $A_{n-1}$,
defined as the sum over $m \in \mathbb{N}^n$ of iterated small-circle Cauchy contour integrals
around $x_i = a_{I(i)} - m_i$ (Eqs. 3.4a & 3.5). -/
noncomputable def mellinBarnesSWA {r s n : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (I : Fin n ↪ Fin r) (z : ℂ) : ℂ :=
  ∑' m : Fin n → ℕ,
    multiPoleContourIntegral (mellinBarnesSWAIntegrand a b z) (fun i ↦ a (I i) - (m i : ℂ))

/-- Definitional unfolding of `mellinBarnesSWA`. -/
theorem mellinBarnesSWA_def {r s n : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (I : Fin n ↪ Fin r) (z : ℂ) :
    mellinBarnesSWA a b I z =
      ∑' m : Fin n → ℕ,
        multiPoleContourIntegral (mellinBarnesSWAIntegrand a b z)
          (fun i ↦ a (I i) - (m i : ℂ)) := by
  rfl

private lemma multiPoleContourIntegral_mellinBarnesSWAIntegrand {r s n : ℕ} (a : Fin r → ℂ)
    (b : Fin s → ℂ) (I : Fin n ↪ Fin r) {z : ℂ} (hz : z ≠ 0)
    (ha : ∀ i : Fin n, ∀ β ≠ I i, ∀ k : ℤ, a (I i) - a β ≠ (k : ℂ)) (m : Fin n → ℕ) :
    multiPoleContourIntegral (mellinBarnesSWAIntegrand a b z) (fun i ↦ a (I i) - (m i : ℂ)) =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
        (Complex.Gamma ((a (I i) - (m i : ℂ)) - (a (I j) - (m j : ℂ))))⁻¹) *
        ∏ i : Fin n,
          z ^ (-a (I i) + (m i : ℂ)) * ((-1 : ℂ) ^ (m i) / ((m i).factorial : ℂ)) *
            ((∏ β ∈ Finset.univ.erase (I i), Complex.Gamma (a (I i) - a β - (m i : ℂ))) /
              (∏ β : Fin s, Complex.Gamma (a (I i) - b β - (m i : ℂ)))) := by
  let poles : Fin n → ℂ := fun i ↦ a (I i) - (m i : ℂ)
  let p : Fin n → ℂ → ℂ := fun i w ↦ Complex.Gamma (w - a (I i))
  let G : (Fin n → ℂ) → ℂ := fun x ↦
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (Complex.Gamma (x i - x j))⁻¹) *
      ∏ i : Fin n,
        ((∏ β ∈ Finset.univ.erase (I i), Complex.Gamma (x i - a β)) *
          (∏ β : Fin s, (Complex.Gamma (x i - b β))⁻¹) * z ^ (-(x i)))
  let U : Fin n → Set ℂ := fun i ↦
    ⋂ β ∈ Finset.univ.erase (I i),
      (fun w : ℂ ↦ w - a β) ⁻¹' {u : ℂ | ∀ k : ℕ, u ≠ -(k : ℂ)}
  have hsplit : mellinBarnesSWAIntegrand a b z = fun x ↦ G x * ∏ i : Fin n, p i (x i) := by
    ext x
    simp only [mellinBarnesSWAIntegrand, G, p]
    have hsingle : (∏ i : Fin n, psiSingleAIntegrand a b z (x i)) =
        (∏ i : Fin n,
          ((∏ β ∈ Finset.univ.erase (I i), Complex.Gamma (x i - a β)) *
            (∏ β : Fin s, (Complex.Gamma (x i - b β))⁻¹) * z ^ (-(x i)))) *
          ∏ i : Fin n, Complex.Gamma (x i - a (I i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [psiSingleAIntegrand, div_eq_mul_inv, Finset.prod_inv_distrib]
      rw [← Finset.mul_prod_erase Finset.univ (fun β ↦ Complex.Gamma (x i - a β))
        (Finset.mem_univ (I i))]
      ring
    rw [hsingle, mul_assoc]
  have hU_open : ∀ i : Fin n, IsOpen (U i) := fun i ↦
    isOpen_biInter_finset fun β _ ↦
      isOpen_compl_neg_nat.preimage (continuous_id.sub continuous_const)
  have hpoles_U : ∀ i : Fin n, poles i ∈ U i := by
    intro i
    simp only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, poles]
    intro β hβ k h0
    exact ha i β (Finset.mem_erase.mp hβ).1 ((m i : ℤ) - (k : ℤ))
      (by push_cast; linear_combination h0)
  have hG : ∀ x ∈ Set.pi Set.univ U, ∀ i : Fin n,
      AnalyticAt ℂ (fun w ↦ G (Function.update x i w)) (x i) := by
    intro x hx i
    have hxi : x i ∈ U i := hx i (Set.mem_univ i)
    have hroot : AnalyticAt ℂ (fun w ↦ ∏ k₁ : Fin n, ∏ k₂ ∈ Finset.univ.erase k₁,
        (Complex.Gamma (Function.update x i w k₁ - Function.update x i w k₂))⁻¹) (x i) := by
      refine Finset.analyticAt_fun_prod _ fun k₁ _ ↦
        Finset.analyticAt_fun_prod _ fun k₂ hk₂ ↦ ?_
      have hne : k₂ ≠ k₁ := (Finset.mem_erase.mp hk₂).1
      by_cases h1 : k₁ = i
      · subst h1
        simp only [Function.update_self, Function.update_of_ne hne]
        exact analyticAt_inv_gamma_sub (x k₂) (x k₁)
      · by_cases h2 : k₂ = i
        · subst h2
          simp only [Function.update_of_ne h1, Function.update_self]
          exact AnalyticAt.comp (f := fun w : ℂ ↦ x k₁ - w)
            (Complex.differentiable_one_div_Gamma.analyticAt (x k₁ - x k₂))
            (analyticAt_const.sub analyticAt_id)
        · simp only [Function.update_of_ne h1, Function.update_of_ne h2]
          exact analyticAt_const
    have hprod : AnalyticAt ℂ (fun w ↦ ∏ j : Fin n,
        ((∏ β ∈ Finset.univ.erase (I j), Complex.Gamma (Function.update x i w j - a β)) *
          (∏ β : Fin s, (Complex.Gamma (Function.update x i w j - b β))⁻¹) *
          z ^ (-(Function.update x i w j)))) (x i) := by
      refine Finset.analyticAt_fun_prod _ fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        have hnum := Finset.analyticAt_fun_prod (Finset.univ.erase (I j))
          fun β hβ ↦ analyticAt_gamma_sub ((Set.mem_iInter₂.mp hxi) β hβ)
        have hden := Finset.analyticAt_fun_prod (Finset.univ : Finset (Fin s))
          fun β _ ↦ analyticAt_inv_gamma_sub (b β) (x j)
        exact (hnum.mul hden).mul (analyticAt_cpow_const_left hz analyticAt_id.neg)
      · simp only [Function.update_of_ne hj]
        exact analyticAt_const
    exact hroot.mul hprod
  change multiPoleContourIntegral (mellinBarnesSWAIntegrand a b z) poles = _
  rw [hsplit, multiPoleContourIntegral_prod_eq G p poles U hU_open hpoles_U hG
    (fun i ↦ meromorphicAt_gamma_sub (a (I i)) (poles i))
    (fun i ↦ neg_one_le_meromorphicOrderAt_gamma_sub (a (I i)) (m i))]
  have hres : (∏ i : Fin n, poleCircleIntegral (p i) (poles i)) =
      ∏ i : Fin n, (-1 : ℂ) ^ (m i) / ((m i).factorial : ℂ) :=
    Finset.prod_congr rfl fun i _ ↦ poleCircleIntegral_gamma_sub (a (I i)) (m i)
  rw [hres]
  dsimp only [G, poles]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
  have hz_arg : -(a (I i) - (m i : ℂ)) = -a (I i) + (m i : ℂ) := by ring
  have ha_arg : ∀ β, a (I i) - (m i : ℂ) - a β = a (I i) - a β - (m i : ℂ) := fun β ↦ by ring
  have hb_arg : ∀ β, a (I i) - (m i : ℂ) - b β = a (I i) - b β - (m i : ℂ) := fun β ↦ by ring
  simp_rw [hz_arg, ha_arg, hb_arg]; ring

/-- Multi-pole Cauchy residue series evaluation of `mellinBarnesSWA` under generic separation
of the `a`-parameters (Eqs. 3.4a & 3.5). -/
theorem mellinBarnesSWA_eq_tsum {r s n : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (I : Fin n ↪ Fin r) {z : ℂ} (hz : z ≠ 0)
    (ha : ∀ i : Fin n, ∀ β ≠ I i, ∀ k : ℤ, a (I i) - a β ≠ (k : ℂ)) :
    mellinBarnesSWA a b I z =
      ∑' m : Fin n → ℕ,
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          (Complex.Gamma ((a (I i) - (m i : ℂ)) - (a (I j) - (m j : ℂ))))⁻¹) *
          ∏ i : Fin n,
            z ^ (-a (I i) + (m i : ℂ)) * ((-1 : ℂ) ^ (m i) / ((m i).factorial : ℂ)) *
              ((∏ β ∈ Finset.univ.erase (I i), Complex.Gamma (a (I i) - a β - (m i : ℂ))) /
                (∏ β : Fin s, Complex.Gamma (a (I i) - b β - (m i : ℂ)))) := by
  rw [mellinBarnesSWA]
  exact tsum_congr fun m ↦ multiPoleContourIntegral_mellinBarnesSWAIntegrand a b I hz ha m

private lemma finset_Iio_union_Ioi {n : ℕ} (i : Fin n) :
    Finset.Iio i ∪ Finset.Ioi i = Finset.univ.erase i := by
  ext j
  simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
    Finset.mem_univ, and_true]
  exact (ne_iff_lt_or_gt (a := j) (b := i)).symm

private lemma prod_Iio_eq_prod_Ioi {n : ℕ} (f : Fin n → Fin n → ℂ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f j i := by
  rw [Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ by simpa using hp)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
    (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa using hq, rfl⟩) (fun _ _ ↦ rfl)

private lemma prod_erase_eq_prod_Ioi {n : ℕ} (f : Fin n → Fin n → ℂ) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (f i j * f j i) := by
  have hsplit : ∀ i : Fin n,
      (∏ j ∈ Finset.univ.erase i, f i j) =
        (∏ j ∈ Finset.Iio i, f i j) * ∏ j ∈ Finset.Ioi i, f i j := fun i ↦ by
    rw [← finset_Iio_union_Ioi i, Finset.prod_union]
    exact Finset.disjoint_left.mpr fun j h1 h2 ↦
      lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
  simp_rw [hsplit, Finset.prod_mul_distrib]
  rw [prod_Iio_eq_prod_Ioi, mul_comm]

private lemma prod_Ioi_neg_one_pow_add {n : ℕ} (m : Fin n → ℕ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (-1 : ℂ) ^ (m i + m j)) =
      ∏ i : Fin n, (-1 : ℂ) ^ ((n - 1) * m i) := by
  simp_rw [pow_add, Finset.prod_mul_distrib]
  rw [← prod_Iio_eq_prod_Ioi (fun i _ ↦ (-1 : ℂ) ^ m i), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_union, Finset.prod_const, Finset.union_comm, finset_Iio_union_Ioi i,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm]
  exact Finset.disjoint_left.mpr fun j h1 h2 ↦
    lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)

private lemma psiTypeA_eq_exp_mul_tsum {r s n : ℕ} (hn : 1 ≤ n)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r)
    (ha : ∀ β ≠ α, ∀ k : ℤ, a α - a β ≠ (k : ℂ)) {z : ℂ} (hz : z.im < 0) :
    psiTypeA n a b α z =
      Complex.exp ((((n - 1) / 2 * 2 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I * a α) *
        ∑' k : ℕ, (-1 : ℂ) ^ ((n - 1) * k) * psiSingleACoeff a b α k * z ^ (-a α + (k : ℂ)) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hz_sign : (-1 : ℂ) ^ (n - 1) * z ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hz0
  have hcast_n : ((n : ℂ) - 1) = ((n - 1 : ℕ) : ℂ) := by rw [Nat.cast_sub hn, Nat.cast_one]
  rcases Nat.even_or_odd (n - 1) with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq_div : (n - 1) / 2 * 2 = n - 1 := by omega
    have hneg1 : (-1 : ℂ) ^ (n - 1) = 1 := by rw [hq, ← two_mul, pow_mul]; norm_num
    have hneg1_k : ∀ k : ℕ, (-1 : ℂ) ^ ((n - 1) * k) = 1 := fun k ↦ by
      rw [pow_mul, hneg1, one_pow]
    rw [psiTypeA, psiSingleA_eq_tsum a b α hz_sign ha]
    simp only [hcast_n, hq_div, hneg1, one_mul, hneg1_k, psiSingleACoeff]
    congr 1; refine tsum_congr fun k ↦ ?_; ring
  · have hq_div : (n - 1) / 2 * 2 = 2 * q := by omega
    have hneg1 : (-1 : ℂ) ^ (n - 1) = -1 := by rw [hq, pow_add, pow_mul]; norm_num
    have hneg1_k : ∀ k : ℕ, (-1 : ℂ) ^ ((n - 1) * k) = (-1 : ℂ) ^ k := fun k ↦ by
      rw [pow_mul, hneg1]
    have hdecomp : ((n - 1 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I * a α =
        (((2 * q : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I * a α) +
          (Real.pi : ℂ) * Complex.I * a α := by rw [hq]; push_cast; ring
    rw [psiTypeA, psiSingleA_eq_tsum a b α hz_sign ha]
    simp only [hcast_n, hq_div, hneg1, neg_one_mul, hneg1_k, hdecomp, Complex.exp_add,
      psiSingleACoeff]
    rw [mul_assoc, ← tsum_mul_left]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [cpow_neg_of_im_neg hz (-a α + (k : ℂ))]
    have hexp_k : Complex.exp ((Real.pi : ℂ) * Complex.I * (-a α + (k : ℂ))) =
        Complex.exp (-(Real.pi : ℂ) * Complex.I * a α) * (-1 : ℂ) ^ k := by
      have h1 : (Real.pi : ℂ) * Complex.I * (-a α + (k : ℂ)) =
          (-(Real.pi : ℂ) * Complex.I * a α) + (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by ring
      rw [h1, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    have hexp_cancel : Complex.exp ((Real.pi : ℂ) * Complex.I * a α) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * a α) = 1 := by
      rw [← Complex.exp_add, show (Real.pi : ℂ) * Complex.I * a α +
        -(Real.pi : ℂ) * Complex.I * a α = 0 by ring, Complex.exp_zero]
    rw [hexp_k]
    calc Complex.exp ((Real.pi : ℂ) * Complex.I * a α) * _
      _ = (Complex.exp ((Real.pi : ℂ) * Complex.I * a α) *
            Complex.exp (-(Real.pi : ℂ) * Complex.I * a α)) *
          ((-1 : ℂ) ^ k * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
            ((∏ β ∈ Finset.univ.erase α, Complex.Gamma (a α - a β - (k : ℂ))) /
              (∏ β : Fin s, Complex.Gamma (a α - b β - (k : ℂ))))) *
            z ^ (-a α + (k : ℂ))) := by ring
      _ = _ := by rw [hexp_cancel, one_mul]

/-- General-rank Wronskian determinant formula for the type-$A_{n-1}$ Mellin--Barnes SW contour
integral (Theorem 3.2, Eq. 3.12), accounting explicitly for the
$2\pi\mathrm{i} \lfloor (n-1)/2 \rfloor a_{I(j)}$ branch monodromy of principal-branch complex
powers. -/
theorem mellinBarnesSWA_eq_wronskian_of_any_rank {r s n : ℕ} (hsr : s ≤ r)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r)
    {z : ℂ} (hz_im : z.im < 0) (hz_norm : ‖z‖ < 1)
    (ha : ∀ i : Fin n, ∀ β ≠ I i, ∀ k : ℤ, a (I i) - a β ≠ (k : ℂ))
    (hb : ∀ i : Fin n, ∀ β : Fin s, ∀ k : ℕ, a (I i) - b β ≠ (k : ℂ)) :
    (∏ j : Fin n,
      Complex.exp ((((n - 1) / 2 * 2 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I * a (I j))) *
      mellinBarnesSWA a b I z =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        Complex.sin ((Real.pi : ℂ) * (a (I j) - a (I i))) / (Real.pi : ℂ)) *
        (Matrix.of fun i j : Fin n ↦
          (Hypergeometric.eulerThetaOp^[i.1]) (psiTypeA n a b (I j)) z).det := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero (Or.inr hz_im.ne)
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [mellinBarnesSWA_eq_tsum a b I hz0 ha]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    let R : ℝ := (‖z‖ + 1) / 2
    have hzR : ‖z‖ < R := by simp only [R]; linarith
    have hR1 : R < 1 := by simp only [R]; linarith
    have hR0 : 0 ≤ R := le_trans (norm_nonneg z) hzR.le
    have hrew_sum : mellinBarnesSWA a b I z =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          Complex.sin ((Real.pi : ℂ) * (a (I j) - a (I i))) / (Real.pi : ℂ)) *
          ∑' m : Fin n → ℕ,
            (Matrix.of fun i j : Fin n ↦
              (-a (I j) + (m j : ℂ)) ^ i.1 *
                ((-1 : ℂ) ^ ((n - 1) * m j) * psiSingleACoeff a b (I j) (m j) *
                  z ^ (-a (I j) + (m j : ℂ)))).det := by
      rw [mellinBarnesSWA_eq_tsum a b I hz0 ha, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [prod_erase_eq_prod_Ioi]
      have hpair : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
          (Complex.Gamma ((a (I i) - (m i : ℂ)) - (a (I j) - (m j : ℂ))))⁻¹ *
            (Complex.Gamma ((a (I j) - (m j : ℂ)) - (a (I i) - (m i : ℂ))))⁻¹ =
          (Complex.sin ((Real.pi : ℂ) * (a (I j) - a (I i))) / (Real.pi : ℂ)) *
            ((-1 : ℂ) ^ (m i + m j) *
              ((-a (I j) + (m j : ℂ)) - (-a (I i) + (m i : ℂ)))) := by
        intro i j _
        have hneg_arg : (a (I j) - (m j : ℂ)) - (a (I i) - (m i : ℂ)) =
            -((a (I i) - (m i : ℂ)) - (a (I j) - (m j : ℂ))) := by ring
        rw [hneg_arg, gamma_inv_mul_gamma_neg_inv]
        let d : ℤ := (m i : ℤ) - (m j : ℤ)
        have hsin_neg : Complex.sin ((Real.pi : ℂ) *
            ((a (I i) - (m i : ℂ)) - (a (I j) - (m j : ℂ)))) =
            -Complex.sin ((Real.pi : ℂ) * (a (I j) - a (I i)) + (d : ℂ) * (Real.pi : ℂ)) := by
          rw [← Complex.sin_neg]; congr 1
          dsimp [d]; rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; ring
        rw [hsin_neg, sin_pi_add_int]
        dsimp [d]; rw [neg_one_zpow_sub_eq_pow_add]
        have hdiff : -((a (I i) - (m i : ℂ)) - (a (I j) - (m j : ℂ))) =
            (-a (I i) + (m i : ℂ)) - (-a (I j) + (m j : ℂ)) := by ring
        rw [hdiff]; ring
      simp_rw [Finset.prod_congr rfl (fun i _ ↦ Finset.prod_congr rfl (hpair i)),
        Finset.prod_mul_distrib, prod_Ioi_neg_one_pow_add, prod_Ioi_sub_eq_det_vandermonde]
      have hdet_col :
          (Matrix.of fun i j : Fin n ↦ (-a (I j) + (m j : ℂ)) ^ i.1).det *
            ∏ j : Fin n, ((-1 : ℂ) ^ ((n - 1) * m j) * psiSingleACoeff a b (I j) (m j) *
              z ^ (-a (I j) + (m j : ℂ))) =
          (Matrix.of fun i j : Fin n ↦
            (-a (I j) + (m j : ℂ)) ^ i.1 *
              ((-1 : ℂ) ^ ((n - 1) * m j) * psiSingleACoeff a b (I j) (m j) *
                z ^ (-a (I j) + (m j : ℂ)))).det := by
        rw [mul_comm, ← Matrix.det_mul_row
          (fun j : Fin n ↦ (-1 : ℂ) ^ ((n - 1) * m j) * psiSingleACoeff a b (I j) (m j) *
            z ^ (-a (I j) + (m j : ℂ)))]
        congr 1; ext i j; simp only [Matrix.of_apply]; ring
      have hT : (Matrix.of fun i j : Fin n ↦ (-a (I i) + (m i : ℂ)) ^ j.1)ᵀ =
          Matrix.of fun i j : Fin n ↦ (-a (I j) + (m j : ℂ)) ^ i.1 := by ext i j; rfl
      rw [← Matrix.det_transpose, hT, ← hdet_col]
      simp only [psiSingleACoeff, div_eq_mul_inv, Finset.prod_mul_distrib]; ring
    have hcoeff_sum : ∀ j : Fin n,
        Summable
          (fun k : ℕ ↦ ‖(-1 : ℂ) ^ ((n - 1) * k) * psiSingleACoeff a b (I j) k‖ * R ^ k) := by
      intro j
      convert summable_psiSingleACoeff hsr a b (I j) (fun β hβ k ↦ ha j β hβ (k : ℤ))
        (hb j) hR0 hR1 using 3
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hentry_sum : ∀ i j : Fin n,
        Summable (fun k : ℕ ↦
          ‖(-a (I j) + (k : ℂ)) ^ i.1 *
            ((-1 : ℂ) ^ ((n - 1) * k) * psiSingleACoeff a b (I j) k *
              z ^ (-a (I j) + (k : ℂ)))‖) := fun i j ↦
      summable_wronskian_entry a (I j) (hcoeff_sum j) hz0 hzR i.1
    rw [hrew_sum, tsum_pi_det_eq_det_tsum _ hentry_sum, ← mul_assoc,
      mul_comm (∏ j : Fin n, Complex.exp _), mul_assoc]
    congr 1
    rw [← Matrix.det_mul_row (fun j : Fin n ↦
      Complex.exp ((((n - 1) / 2 * 2 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I * a (I j)))]
    congr 1; ext i j
    simp only [Matrix.of_apply]
    rw [eulerThetaOp_phase_tsum_of_im_neg hz_im hzR _ (hcoeff_sum j)
      (fun _ hw_im ↦ psiTypeA_eq_exp_mul_tsum hn a b (I j) (ha j) hw_im) i.1]
    congr 1; refine tsum_congr fun k ↦ ?_; ring

/-- **Theorem 3.2** (Eq. 3.12): Wronskian determinant formula for the type-$A_{n-1}$
Mellin--Barnes SW contour integral when the total branch-monodromy product
$\prod_{j=1}^n \exp(2\pi\mathrm{i}\lfloor (n-1)/2 \rfloor a_{I(j)}) = 1$ (holding in particular
for $n \le 2$ or whenever $\lfloor (n-1)/2 \rfloor \sum_{j=1}^n a_{I(j)} \in \mathbb{Z}$). -/
theorem mellinBarnesSWA_eq_wronskian {r s n : ℕ} (hsr : s ≤ r)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (I : Fin n ↪ Fin r)
    {z : ℂ} (hz_im : z.im < 0) (hz_norm : ‖z‖ < 1)
    (ha : ∀ i : Fin n, ∀ β ≠ I i, ∀ k : ℤ, a (I i) - a β ≠ (k : ℂ))
    (hb : ∀ i : Fin n, ∀ β : Fin s, ∀ k : ℕ, a (I i) - b β ≠ (k : ℂ))
    (hmono : (∏ j : Fin n,
      Complex.exp ((((n - 1) / 2 * 2 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I * a (I j))) = 1) :
    mellinBarnesSWA a b I z =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        Complex.sin ((Real.pi : ℂ) * (a (I j) - a (I i))) / (Real.pi : ℂ)) *
        (Matrix.of fun i j : Fin n ↦
          (Hypergeometric.eulerThetaOp^[i.1]) (psiTypeA n a b (I j)) z).det := by
  have h := mellinBarnesSWA_eq_wronskian_of_any_rank hsr a b I hz_im hz_norm ha hb
  rwa [hmono, one_mul] at h

private lemma complex_ne_intCast_of_abs_re {w : ℂ} (h0 : w.re ≠ 0) (h1 : |w.re| < 1) (k : ℤ) :
    w ≠ (k : ℂ) := by
  intro hk
  have hre : w.re = (k : ℝ) := by rw [hk, Complex.intCast_re]
  rcases Int.lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    linarith [neg_le_abs w.re]
  · exact h0 (by simp [hre])
  · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith [le_abs_self w.re]

/-- Non-vacuity witness for `mellinBarnesSWA_eq_wronskian` at rank $n = 3$ ($r = 3$, $s = 0$),
with non-integral separated parameters $a = (1/3, 1/6, 1/2)$ satisfying the product monodromy
condition $\sum_j a_j = 1 \in \mathbb{Z}$ and $z = -\mathrm{i}/2$. -/
theorem mellinBarnesSWA_eq_wronskian_nonvacuity_n3 :
    let a : Fin 3 → ℂ := ![(1 / 3 : ℂ), (1 / 6 : ℂ), (1 / 2 : ℂ)]
    let b : Fin 0 → ℂ := Fin.elim0
    let I : Fin 3 ↪ Fin 3 := Function.Embedding.refl (Fin 3)
    let z : ℂ := -Complex.I / 2
    ((0 : ℕ) ≤ 3 ∧ z.im < 0 ∧ ‖z‖ < 1 ∧
      (∀ i : Fin 3, ∀ β ≠ I i, ∀ k : ℤ, a (I i) - a β ≠ (k : ℂ)) ∧
      (∀ i : Fin 3, ∀ β : Fin 0, ∀ k : ℕ, a (I i) - b β ≠ (k : ℂ)) ∧
      (∏ j : Fin 3,
        Complex.exp ((((3 - 1) / 2 * 2 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I * a (I j))) = 1) ∧
    mellinBarnesSWA a b I z =
      (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i,
        Complex.sin ((Real.pi : ℂ) * (a (I j) - a (I i))) / (Real.pi : ℂ)) *
        (Matrix.of fun i j : Fin 3 ↦
          (Hypergeometric.eulerThetaOp^[i.1]) (psiTypeA 3 a b (I j)) z).det := by
  intro a b I z
  have hsr : (0 : ℕ) ≤ 3 := Nat.zero_le 3
  have hz_im : z.im < 0 := by
    dsimp [z]
    simp only [Complex.div_ofNat_im, Complex.neg_im, Complex.I_im]
    norm_num
  have hz_norm : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
    norm_num
  have ha : ∀ i : Fin 3, ∀ β ≠ I i, ∀ k : ℤ, a (I i) - a β ≠ (k : ℂ) := by
    intro i β hne k
    fin_cases i <;> fin_cases β
    all_goals first
      | exact absurd rfl hne
      | exact complex_ne_intCast_of_abs_re (by dsimp [a, I]; norm_num)
          (by dsimp [a, I]; norm_num) k
  have hb : ∀ i : Fin 3, ∀ β : Fin 0, ∀ k : ℕ, a (I i) - b β ≠ (k : ℂ) :=
    fun _ β ↦ Fin.elim0 β
  have hmono : (∏ j : Fin 3,
      Complex.exp ((((3 - 1) / 2 * 2 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I * a (I j))) = 1 := by
    rw [← Complex.exp_sum]
    have hsum : (∑ j : Fin 3,
        ((((3 - 1) / 2 * 2 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I * a (I j))) =
        2 * (Real.pi : ℂ) * Complex.I := by
      simp only [Fin.sum_univ_three, a, I, Function.Embedding.refl_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hsum, Complex.exp_two_pi_mul_I]
  exact ⟨⟨hsr, hz_im, hz_norm, ha, hb, hmono⟩,
    mellinBarnesSWA_eq_wronskian hsr a b I hz_im hz_norm ha hb hmono⟩

end Papers.arxiv_2603_12438
