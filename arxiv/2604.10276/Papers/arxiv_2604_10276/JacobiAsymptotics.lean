module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Neha, "Geronimus transformation and
   Sobolev-type orthogonal polynomials", arXiv:2604.10276v1, https://arxiv.org/abs/2604.10276v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Gamma Scaling, Scaled Jacobi Polynomials, and Christoffel–Darboux Endpoint Asymptotics

This module formalizes the foundational asymptotic analysis in Section 4 (Lemmas 4.1–4.3) of
N. Neha, *Geronimus transformation and Sobolev-type orthogonal polynomials* (`arXiv:2604.10276`),
under standard Lean axioms.

Starting from uniform complex Stirling bounds for Gamma ratios, we establish the real Gamma ratio
scaling limit for arbitrary real shifts and deduce Lemma 4.1. We then introduce the scaled Jacobi
polynomials $\tilde{P}_n^{(\alpha,\beta)}(x)$, prove their exact equivalence with the paper's
Pochhammer-rescaled monic Jacobi definition, establish iterated derivative formulas and bridges
between `iteratedDeriv` and `Polynomial.derivative^[k]`, and prove the large-$n$ asymptotics of
$(\tilde{P}_n^{(\alpha,\beta)})^{(k)}(-1)$ and $\|\tilde{P}_n^{(\alpha,\beta)}\|_\mu^2$
(Lemma 4.2). Finally, we define the mixed partial derivatives $K_{n-1}^{(k,s)}(x, y)$ of the
Jacobi Christoffel–Darboux kernel, prove their scale invariance across classical, scaled, monic,
and orthonormal Jacobi bases, and establish their exact power-law asymptotics at $(-1, -1)$ via
the Stolz–Cesàro theorem (Lemma 4.3), together with the dominant $2 \times 2$ Wronskian-type
kernel determinant asymptotic used in downstream Sobolev-Jacobi ratio limits.

## Main declarations

* `Papers.«arxiv-2604.10276».abs_rpow_mul_gamma_div_gamma_sub_one_le`,
  `Papers.«arxiv-2604.10276».tendsto_rpow_mul_gamma_div_gamma`,
  `Papers.«arxiv-2604.10276».tendsto_gamma_div_gamma_div_rpow`,
  `Papers.«arxiv-2604.10276».tendsto_rpow_mul_gamma_nat_div_gamma_nat`,
  `Papers.«arxiv-2604.10276».tendsto_zpow_mul_gamma_nat_div_gamma_nat`: quantitative $O(1/n)$
  real Gamma ratio bound and scaling limits for real and natural-number shifts.
* `Papers.«arxiv-2604.10276».iteratedDeriv_eval_eq_eval_iterate_derivative`,
  `Papers.«arxiv-2604.10276».iterate_derivative_C_mul`,
  `Papers.«arxiv-2604.10276».iterate_derivative_jacobiPoly`,
  `Papers.«arxiv-2604.10276».iterate_derivative_jacobiPoly_of_lt`: iterated differentiation of
  polynomial evaluations and parameter-shift formula for `Polynomial.jacobiPoly`.
* `Papers.«arxiv-2604.10276».scaledJacobiPoly`,
  `Papers.«arxiv-2604.10276».scaledJacobiPoly_eq_pochhammer_div_mul_monic`,
  `Papers.«arxiv-2604.10276».eval_one_scaledJacobiPoly`,
  `Papers.«arxiv-2604.10276».eval_neg_one_iterate_derivative_scaledJacobiPoly`,
  `Papers.«arxiv-2604.10276».tendsto_scaledJacobiPoly_iteratedDeriv_neg_one`,
  `Papers.«arxiv-2604.10276».tendsto_iteratedDeriv_scaledJacobiPoly_neg_one`: scaled Jacobi
  polynomials $\tilde{P}_n^{(\alpha,\beta)}$ and endpoint derivative asymptotics at $x = -1$.
* `Papers.«arxiv-2604.10276».scaledJacobiNormSq`,
  `Papers.«arxiv-2604.10276».scaledJacobiNormSq_pos`,
  `Papers.«arxiv-2604.10276».tendsto_rpow_mul_scaledJacobiNormSq`,
  `Papers.«arxiv-2604.10276».tendsto_rpow_mul_sqrt_scaledJacobiNormSq`: squared $L^2(\mu)$ norms
  of $\tilde{P}_n^{(\alpha,\beta)}$ and their large-degree asymptotics.
* `Papers.«arxiv-2604.10276».jacobiCDKernelDeriv`,
  `Papers.«arxiv-2604.10276».jacobiCDKernelDeriv_eq_jacobiPoly`,
  `Papers.«arxiv-2604.10276».jacobiCDKernelDeriv_eq_monic`,
  `Papers.«arxiv-2604.10276».jacobiCDKernelDeriv_eq_orthonormalJacobiPoly`,
  `Papers.«arxiv-2604.10276».iteratedDeriv_iteratedDeriv_jacobiCDKernelDeriv`,
  `Papers.«arxiv-2604.10276».tendsto_jacobiCDKernelDeriv_neg_one`,
  `Papers.«arxiv-2604.10276».tendsto_jacobiCDKernelDeriv_det_neg_one`: mixed partial derivatives
  of the Jacobi Christoffel–Darboux kernel, normalization invariance, calculus characterization,
  and $(-1, -1)$ endpoint asymptotics.

## Source correspondence

* Section 4 (`\section{Asymptotics}`, lines 492–553 of `Neha_DG_STP.tex`):
  - Lemma 4.1, Eq. (4.1) (lines 495–500): `tendsto_zpow_mul_gamma_nat_div_gamma_nat`,
    `tendsto_rpow_mul_gamma_nat_div_gamma_nat`, generalized to arbitrary real shifts in
    `tendsto_rpow_mul_gamma_div_gamma`.
  - Lemma 4.2, definition of $\tilde{P}_n^{(\alpha,\beta)}$ (line 506): `scaledJacobiPoly` and
    `scaledJacobiPoly_eq_pochhammer_div_mul_monic`.
  - Lemma 4.2, Eq. (4.2) (lines 507–509, 515–523):
    `tendsto_scaledJacobiPoly_iteratedDeriv_neg_one` and
    `tendsto_iteratedDeriv_scaledJacobiPoly_neg_one`.
  - Lemma 4.2, Eq. (4.3) (lines 511–513, 524–529): `scaledJacobiNormSq` and
    `tendsto_rpow_mul_scaledJacobiNormSq`.
  - Lemma 4.3 (lines 533–552) and Section 3 kernel definition (line 300):
    `jacobiCDKernelDeriv`, `jacobiCDKernelDeriv_eq_monic`, and
    `tendsto_jacobiCDKernelDeriv_neg_one`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2604_10276

/-! ### Private algebraic and analytic helpers -/

private lemma factorial_mul_ringChoose (r : ℝ) (n : ℕ) :
    (n ! : ℝ) * Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r := by
  have h1 : (n ! : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_eval_pos_of_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ascPochhammer_eval_eq_gamma_div {s : ℝ} (hs : 0 < s) (m : ℕ) :
    (ascPochhammer ℝ m).eval s = Real.Gamma (s + (m : ℝ)) / Real.Gamma s := by
  induction m with
  | zero =>
    simp [div_self (Real.Gamma_pos_of_pos hs).ne']
  | succ m ih =>
    have hsm : 0 < s + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [ascPochhammer_succ_eval, ih, Nat.cast_add, Nat.cast_one,
      ← add_assoc, Real.Gamma_add_one hsm.ne']
    ring

private lemma ascPochhammer_jacobi_shift_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval ((n : ℝ) + α + β + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    exact ascPochhammer_eval_pos_of_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
      (m + 1)

private lemma leadingCoeff_jacobiPoly_eq_pochhammer {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    (Polynomial.jacobiPoly ℝ α β n).leadingCoeff =
      (ascPochhammer ℝ n).eval ((n : ℝ) + α + β + 1) / ((2 : ℝ) ^ n * (n ! : ℝ)) := by
  rw [Polynomial.leadingCoeff, Polynomial.natDegree_jacobiPoly_of_gt_neg_one hα hβ n,
    Polynomial.coeff_jacobiPoly_self]
  have hmul := factorial_mul_ringChoose ((n : ℝ) + α + β + 1) n
  rw [show (n : ℝ) + α + β + 1 + (n : ℝ) - 1 = α + β + 2 * (n : ℝ) by ring] at hmul
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp [hfac, h2n]
  linarith

private lemma iterate_derivative_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    Polynomial.derivative^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.derivative^[k] (f i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Function.iterate_succ_apply' _ k (f i)).symm

private lemma deriv_mul_deriv_div_normSq_C_mul (α β : ℝ) {c : ℝ} (hc : c ≠ 0) (p : ℝ[X])
    (k s : ℕ) (x y : ℝ) :
    (Polynomial.derivative^[k] (C c * p)).eval x *
        (Polynomial.derivative^[s] (C c * p)).eval y /
        (∫ t, ((C c * p).eval t) ^ 2 ∂(Polynomial.jacobiMeasure α β)) =
      (Polynomial.derivative^[k] p).eval x *
        (Polynomial.derivative^[s] p).eval y /
        (∫ t, (p.eval t) ^ 2 ∂(Polynomial.jacobiMeasure α β)) := by
  have hderiv : ∀ m : ℕ, Polynomial.derivative^[m] (C c * p) = C c * Polynomial.derivative^[m] p :=
    fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_C_mul]
  have hint :
      (∫ t, ((C c * p).eval t) ^ 2 ∂(Polynomial.jacobiMeasure α β)) =
        c ^ 2 * ∫ t, (p.eval t) ^ 2 ∂(Polynomial.jacobiMeasure α β) := by
    have hfun : (fun t : ℝ ↦ ((C c * p).eval t) ^ 2) = fun t : ℝ ↦ c ^ 2 * (p.eval t) ^ 2 := by
      ext t
      simp only [eval_mul, eval_C]
      ring
    rw [hfun, integral_const_mul]
  rw [hderiv k, hderiv s, hint, eval_mul, eval_C, eval_mul, eval_C]
  have hnum : c * (Polynomial.derivative^[k] p).eval x *
      (c * (Polynomial.derivative^[s] p).eval y) =
      c ^ 2 * ((Polynomial.derivative^[k] p).eval x *
        (Polynomial.derivative^[s] p).eval y) := by ring
  rw [hnum]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

private lemma tendsto_nat_succ_rpow_sub_div (p : ℝ) :
    Tendsto
      (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ p - (n : ℝ) ^ p) / (n : ℝ) ^ (p - 1))
      atTop (𝓝 p) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ x ^ p) p 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := p) (Or.inl one_ne_zero)
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * ((1 + t) ^ p - 1)) (𝓝[≠] 0) (𝓝 p) := by
    simpa [smul_eq_mul, Real.one_rpow] using hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hinv_nhds : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact Set.mem_compl_singleton_iff.mpr
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)))
  refine (hslope.comp hinv_nhds).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) * (1 + (n : ℝ)⁻¹) := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, mul_inv_cancel₀ hn_pos.ne']
  have h1_nonneg : 0 ≤ 1 + (n : ℝ)⁻¹ := by positivity
  have hrpow : (n : ℝ) ^ p = (n : ℝ) ^ (p - 1) * (n : ℝ) := by
    conv_lhs => rw [show p = p - 1 + 1 by ring, Real.rpow_add_one hn_pos.ne' (p - 1)]
  have hp_ne : (n : ℝ) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos (p - 1)).ne'
  dsimp only [Function.comp_def]
  rw [inv_inv, hn1, Real.mul_rpow hn_pos.le h1_nonneg, hrpow]
  field_simp [hp_ne]

/-! ### Real Gamma ratio asymptotics and Gamma function scaling -/

/-- Quantitative $O(1/n)$ error bound for the rescaled real Gamma ratio
`n ^ (b - a) * Γ(n + a) / Γ(n + b)` on closed intervals `|a| ≤ R`, `|b| ≤ R`: for `R ≥ 0` and
`8 + 6 * R ^ 2 + 2 * R ≤ n`,
`|n ^ (b - a) * Γ(n + a) / Γ(n + b) - 1| ≤ (16 + 12 * R ^ 2 + 4 * R) / n`. -/
theorem abs_rpow_mul_gamma_div_gamma_sub_one_le {R : ℝ} (hR : 0 ≤ R) {n : ℕ}
    (hn : 8 + 6 * R ^ 2 + 2 * R ≤ (n : ℝ)) {a b : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |(n : ℝ) ^ (b - a) * Real.Gamma ((n : ℝ) + a) / Real.Gamma ((n : ℝ) + b) - 1| ≤
      (16 + 12 * R ^ 2 + 4 * R) / (n : ℝ) := by
  have ha_c : ‖(a : ℂ)‖ ≤ R := by simpa [Complex.norm_real] using ha
  have hb_c : ‖(b : ℂ)‖ ≤ R := by simpa [Complex.norm_real] using hb
  have hbound := PaperLib.Complex.norm_gamma_ratio_div_cpow_sub_one_le hR hn ha_c hb_c
  have hrew :
      (n : ℝ) ^ (b - a) * Real.Gamma ((n : ℝ) + a) / Real.Gamma ((n : ℝ) + b) =
        Real.Gamma ((n : ℝ) + a) / Real.Gamma ((n : ℝ) + b) / (n : ℝ) ^ (a - b) := by
    rw [show b - a = -(a - b) by ring, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    ring
  have hcast :
      (((Real.Gamma ((n : ℝ) + a) / Real.Gamma ((n : ℝ) + b) / (n : ℝ) ^ (a - b) - 1 : ℝ) :
          ℂ)) =
        Complex.Gamma ((n : ℂ) + (a : ℂ)) / Complex.Gamma ((n : ℂ) + (b : ℂ)) /
          ((n : ℂ) ^ ((a : ℂ) - (b : ℂ))) - 1 := by
    push_cast
    rw [← Complex.Gamma_ofReal ((n : ℝ) + a), ← Complex.Gamma_ofReal ((n : ℝ) + b),
      Complex.ofReal_cpow (Nat.cast_nonneg n) (a - b)]
    push_cast
    rfl
  rw [hrew, ← Real.norm_eq_abs, ← Complex.norm_real, hcast]
  exact hbound

/-- Large-$n$ real Gamma ratio scaling limit for arbitrary real parameters `a b : ℝ`:
`n ^ (b - a) * Γ(n + a) / Γ(n + b) → 1` as `n → ∞`. -/
theorem tendsto_rpow_mul_gamma_div_gamma (a b : ℝ) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (b - a) * Real.Gamma ((n : ℝ) + a) / Real.Gamma ((n : ℝ) + b))
      atTop (𝓝 1) := by
  set R : ℝ := max |a| |b|
  have hR : 0 ≤ R := (abs_nonneg a).trans (le_max_left _ _)
  have hzero : Tendsto (fun n : ℕ ↦ (16 + 12 * R ^ 2 + 4 * R) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop ⌈8 + 6 * R ^ 2 + 2 * R⌉₊] with n hn
  rw [Real.norm_eq_abs]
  exact abs_rpow_mul_gamma_div_gamma_sub_one_le hR
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) (le_max_left _ _) (le_max_right _ _)

/-- Ratio-form real Gamma asymptotic `Γ(n + a) / Γ(n + b) / n ^ (a - b) → 1` as `n → ∞` for all
`a b : ℝ`. -/
theorem tendsto_gamma_div_gamma_div_rpow (a b : ℝ) :
    Tendsto
      (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + a) / Real.Gamma ((n : ℝ) + b) / (n : ℝ) ^ (a - b))
      atTop (𝓝 1) := by
  refine (tendsto_rpow_mul_gamma_div_gamma a b).congr fun n ↦ ?_
  rw [show b - a = -(a - b) by ring, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  ring

/-- Real-power Gamma scaling limit for nonnegative integer shifts `k l : ℕ`:
`n ^ ((k : ℝ) - (l : ℝ)) * Γ(n + l) / Γ(n + k) → 1` as `n → ∞`. -/
theorem tendsto_rpow_mul_gamma_nat_div_gamma_nat (k l : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) ^ ((k : ℝ) - (l : ℝ)) * Real.Gamma ((n : ℝ) + (l : ℝ)) /
          Real.Gamma ((n : ℝ) + (k : ℝ)))
      atTop (𝓝 1) :=
  tendsto_rpow_mul_gamma_div_gamma (l : ℝ) (k : ℝ)

/-- Integer-power Gamma scaling limit for nonnegative integer shifts `k l : ℕ`:
`n ^ ((k : ℤ) - (l : ℤ)) * Γ(n + l) / Γ(n + k) → 1` as `n → ∞`. -/
theorem tendsto_zpow_mul_gamma_nat_div_gamma_nat (k l : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) ^ ((k : ℤ) - (l : ℤ)) * Real.Gamma ((n : ℝ) + (l : ℝ)) /
          Real.Gamma ((n : ℝ) + (k : ℝ)))
      atTop (𝓝 1) := by
  refine (tendsto_rpow_mul_gamma_nat_div_gamma_nat k l).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
  have hexp : ((k : ℝ) - (l : ℝ)) = (((k : ℤ) - (l : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  rw [hexp, Real.rpow_intCast]

/-! ### Iterated polynomial derivatives and Jacobi derivative-shift formula -/

/-- For every real polynomial `p : ℝ[X]`, order `k : ℕ`, and point `a : ℝ`, the analytic
`k`-th iterated derivative `iteratedDeriv k (fun x ↦ p.eval x) a` coincides with evaluating
`Polynomial.derivative^[k] p` at `a`. -/
theorem iteratedDeriv_eval_eq_eval_iterate_derivative (p : ℝ[X]) (k : ℕ) (a : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ p.eval x) a = (Polynomial.derivative^[k] p).eval a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have hfun : iteratedDeriv k (fun x : ℝ ↦ p.eval x) =
        fun x : ℝ ↦ (Polynomial.derivative^[k] p).eval x := funext ih
    rw [iteratedDeriv_succ, hfun, Polynomial.deriv, Function.iterate_succ_apply']

/-- Scalar linearity of iterated formal polynomial differentiation:
`Polynomial.derivative^[k] (C c * p) = C c * Polynomial.derivative^[k] p`. -/
theorem iterate_derivative_C_mul (c : ℝ) (p : ℝ[X]) (k : ℕ) :
    Polynomial.derivative^[k] (C c * p) = C c * Polynomial.derivative^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_C_mul]

/-- Iterated derivative-shift identity for classical Jacobi polynomials: for `k ≤ n`,
`Polynomial.derivative^[k] (jacobiPoly ℝ α β n) =
  C ((n + α + β + 1)_k / 2 ^ k) * jacobiPoly ℝ (α + k) (β + k) (n - k)`. -/
theorem iterate_derivative_jacobiPoly (α β : ℝ) {n k : ℕ} (hkn : k ≤ n) :
    Polynomial.derivative^[k] (Polynomial.jacobiPoly ℝ α β n) =
      C ((ascPochhammer ℝ k).eval ((n : ℝ) + α + β + 1) / (2 : ℝ) ^ k) *
        Polynomial.jacobiPoly ℝ (α + (k : ℝ)) (β + (k : ℝ)) (n - k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hkn' : k ≤ n := Nat.le_of_succ_le hkn
    have hsub : n - k = n - (k + 1) + 1 := by omega
    rw [Function.iterate_succ_apply', ih hkn', hsub, derivative_C_mul,
      Polynomial.derivative_jacobiPoly_succ ℝ (α + (k : ℝ)) (β + (k : ℝ)) (n - (k + 1)),
      ← mul_assoc, ← map_mul]
    congr 1
    · rw [ascPochhammer_succ_eval, Nat.cast_sub hkn, Nat.cast_add, Nat.cast_one, pow_succ]
      have hshift :
          ((n : ℝ) - ((k : ℝ) + 1) + (α + (k : ℝ)) + (β + (k : ℝ)) + 2) =
            (n : ℝ) + α + β + 1 + (k : ℝ) := by ring
      rw [hshift, div_mul_div_comm]
    · congr 1 <;> (push_cast; ring)

/-- For `n < k`, the `k`-th formal derivative of `jacobiPoly ℝ α β n` vanishes identically. -/
theorem iterate_derivative_jacobiPoly_of_lt (α β : ℝ) {n k : ℕ} (hnk : n < k) :
    Polynomial.derivative^[k] (Polynomial.jacobiPoly ℝ α β n) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hnk
  have hzero : ∀ m : ℕ, Polynomial.derivative^[m] (0 : ℝ[X]) = 0 := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, derivative_zero]
  have h1 : Polynomial.derivative^[n + 1] (Polynomial.jacobiPoly ℝ α β n) = 0 := by
    rw [Function.iterate_succ_apply', iterate_derivative_jacobiPoly α β le_rfl,
      Nat.sub_self, Polynomial.jacobiPoly_zero, mul_one, derivative_C]
  rw [show n + d + 1 = d + (n + 1) by omega, Function.iterate_add_apply, h1, hzero]

/-! ### Scaled Jacobi polynomials `\tilde{P}_n^{(\alpha,\beta)}` and endpoint asymptotics -/

/-- The scaled Jacobi polynomial
`scaledJacobiPoly α β n = C (n! / (α + 1)_n) * jacobiPoly ℝ α β n`, normalized to take the value
`1` at `x = 1` when `-1 < α` and equal to `((n + α + β + 1)_n / (2 ^ n * (α + 1)_n))` times the
monic Jacobi polynomial when `-1 < α` and `-1 < β`. -/
def scaledJacobiPoly (α β : ℝ) (n : ℕ) : ℝ[X] :=
  C ((n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1)) * Polynomial.jacobiPoly ℝ α β n

/-- Explicit formula for `scaledJacobiPoly`. -/
theorem scaledJacobiPoly_def (α β : ℝ) (n : ℕ) :
    scaledJacobiPoly α β n =
      C ((n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1)) * Polynomial.jacobiPoly ℝ α β n := by
  rfl

/-- At degree `n = 0`, `scaledJacobiPoly α β 0 = 1`. -/
@[simp, grind =]
theorem scaledJacobiPoly_zero (α β : ℝ) : scaledJacobiPoly α β 0 = 1 := by
  simp [scaledJacobiPoly_def]

/-- For `-1 < α`, `scaledJacobiPoly α β n` equals `jacobiPoly ℝ α β n` normalized by its value at
`x = 1`. -/
theorem scaledJacobiPoly_eq_inv_eval_one_mul {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    scaledJacobiPoly α β n =
      C ((Polynomial.jacobiPoly ℝ α β n).eval 1)⁻¹ * Polynomial.jacobiPoly ℝ α β n := by
  rw [scaledJacobiPoly_def, Polynomial.eval_one_jacobiPoly]
  congr 2
  have hmul := factorial_mul_ringChoose (α + 1) n
  rw [show α + 1 + (n : ℝ) - 1 = α + (n : ℝ) by ring] at hmul
  have hpoch : (ascPochhammer ℝ n).eval (α + 1) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) n).ne'
  have hch : Ring.choose (α + (n : ℝ)) n ≠ 0 := by
    have hpos := Polynomial.eval_one_jacobiPoly_pos hα β n
    rw [Polynomial.eval_one_jacobiPoly] at hpos
    exact hpos.ne'
  field_simp [hpoch, hch]
  linarith

/-- Equivalence of `scaledJacobiPoly` with the Pochhammer-rescaled monic Jacobi polynomial:
for `-1 < α` and `-1 < β`,
`scaledJacobiPoly α β n =
  C ((n + α + β + 1)_n / (2 ^ n * (α + 1)_n)) * (C (leadingCoeff P_n)⁻¹ * P_n)`. -/
theorem scaledJacobiPoly_eq_pochhammer_div_mul_monic {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    scaledJacobiPoly α β n =
      C ((ascPochhammer ℝ n).eval ((n : ℝ) + α + β + 1) /
          (2 ^ n * (ascPochhammer ℝ n).eval (α + 1))) *
        (C (Polynomial.jacobiPoly ℝ α β n).leadingCoeff⁻¹ *
          Polynomial.jacobiPoly ℝ α β n) := by
  rw [scaledJacobiPoly_def, ← mul_assoc, ← map_mul, leadingCoeff_jacobiPoly_eq_pochhammer hα hβ n]
  congr 2
  have hpoch_shift : (ascPochhammer ℝ n).eval ((n : ℝ) + α + β + 1) ≠ 0 :=
    (ascPochhammer_jacobi_shift_pos hα hβ n).ne'
  have hpoch_α : (ascPochhammer ℝ n).eval (α + 1) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) n).ne'
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hpoch_shift, hpoch_α, h2n, hfac]

/-- Exact natural degree `natDegree (scaledJacobiPoly α β n) = n` for `-1 < α` and `-1 < β`. -/
theorem natDegree_scaledJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (scaledJacobiPoly α β n).natDegree = n := by
  have hc : (n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
      (ascPochhammer_eval_pos_of_pos (by linarith) n).ne'
  rw [scaledJacobiPoly_def, natDegree_C_mul hc,
    Polynomial.natDegree_jacobiPoly_of_gt_neg_one hα hβ n]

/-- Nonvanishing of `scaledJacobiPoly α β n` for `-1 < α`. -/
theorem scaledJacobiPoly_ne_zero {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    scaledJacobiPoly α β n ≠ 0 := by
  have hc : (n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
      (ascPochhammer_eval_pos_of_pos (by linarith) n).ne'
  rw [scaledJacobiPoly_def]
  exact mul_ne_zero (C_ne_zero.mpr hc) (Polynomial.jacobiPoly_ne_zero_of_gt_neg_one hα β n)

/-- Normalization at the right endpoint: `(scaledJacobiPoly α β n).eval 1 = 1` for `-1 < α`. -/
theorem eval_one_scaledJacobiPoly {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    (scaledJacobiPoly α β n).eval 1 = 1 := by
  rw [scaledJacobiPoly_eq_inv_eval_one_mul hα β n, eval_mul, eval_C]
  exact inv_mul_cancel₀ (Polynomial.eval_one_jacobiPoly_pos hα β n).ne'

/-- Parameter-shift identity for the `k`-th formal derivative of `scaledJacobiPoly` (`k ≤ n`). -/
theorem iterate_derivative_scaledJacobiPoly (α β : ℝ) {n k : ℕ} (hkn : k ≤ n) :
    Polynomial.derivative^[k] (scaledJacobiPoly α β n) =
      C ((n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1) *
          ((ascPochhammer ℝ k).eval ((n : ℝ) + α + β + 1) / (2 : ℝ) ^ k)) *
        Polynomial.jacobiPoly ℝ (α + (k : ℝ)) (β + (k : ℝ)) (n - k) := by
  rw [scaledJacobiPoly_def, iterate_derivative_C_mul, iterate_derivative_jacobiPoly α β hkn,
    ← mul_assoc, ← map_mul]

/-- Closed-form evaluation of `Polynomial.derivative^[k] (scaledJacobiPoly α β n)` at `x = -1`
for `k ≤ n`. -/
theorem eval_neg_one_iterate_derivative_scaledJacobiPoly (α β : ℝ) {n k : ℕ} (hkn : k ≤ n) :
    (Polynomial.derivative^[k] (scaledJacobiPoly α β n)).eval (-1) =
      (n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1) *
        ((ascPochhammer ℝ k).eval ((n : ℝ) + α + β + 1) / (2 : ℝ) ^ k) *
        ((-1 : ℝ) ^ (n - k) * Ring.choose (β + (n : ℝ)) (n - k)) := by
  rw [iterate_derivative_scaledJacobiPoly α β hkn, eval_mul, eval_C,
    Polynomial.eval_neg_one_jacobiPoly]
  have harg : β + (k : ℝ) + ((n - k : ℕ) : ℝ) = β + (n : ℝ) := by
    rw [Nat.cast_sub hkn]; ring
  rw [harg]

/-- For `-1 < α`, `-1 < β`, and `k ≤ n`, `(derivative^[k] (scaledJacobiPoly α β n)).eval (-1)` is
nonzero. -/
theorem eval_neg_one_iterate_derivative_scaledJacobiPoly_ne_zero {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) {n k : ℕ} (hkn : k ≤ n) :
    (Polynomial.derivative^[k] (scaledJacobiPoly α β n)).eval (-1) ≠ 0 := by
  rw [iterate_derivative_scaledJacobiPoly α β hkn, eval_mul, eval_C]
  have hc1 : (n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
      (ascPochhammer_eval_pos_of_pos (by linarith) n).ne'
  have hc2 : (ascPochhammer ℝ k).eval ((n : ℝ) + α + β + 1) / (2 : ℝ) ^ k ≠ 0 := by
    refine div_ne_zero ?_ (pow_ne_zero k two_ne_zero)
    cases k with
    | zero => simp
    | succ m =>
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact (ascPochhammer_eval_pos_of_pos (by linarith) (m + 1)).ne'
  have hev : (Polynomial.jacobiPoly ℝ (α + (k : ℝ)) (β + (k : ℝ)) (n - k)).eval (-1) ≠ 0 := by
    have hsign := Polynomial.eval_neg_one_jacobiPoly_sign (α + (k : ℝ))
      (show -1 < β + (k : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k]) (n - k)
    exact right_ne_zero_of_mul hsign.ne'
  exact mul_ne_zero (mul_ne_zero hc1 hc2) hev

/-- Asymptotic limit of the `k`-th formal derivative of `scaledJacobiPoly α β n` at `x = -1`:
for `-1 < α`, `-1 < β`, and `k : ℕ`,
`(-1) ^ n * (derivative^[k] (scaledJacobiPoly α β n)).eval (-1) / n ^ (-α + β + 2 * k)` converges
to `Γ(α + 1) / ((-2) ^ k * Γ(β + k + 1))` as `n → ∞`. -/
theorem tendsto_scaledJacobiPoly_iteratedDeriv_neg_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (k : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n * (Polynomial.derivative^[k] (scaledJacobiPoly α β n)).eval (-1) /
          (n : ℝ) ^ (-α + β + 2 * (k : ℝ)))
      atTop
      (𝓝 (Real.Gamma (α + 1) / ((-2 : ℝ) ^ k * Real.Gamma (β + (k : ℝ) + 1)))) := by
  have h1 := tendsto_rpow_mul_gamma_div_gamma 1 (α + 1)
  have h2 := tendsto_rpow_mul_gamma_div_gamma (α + β + 1 + (k : ℝ)) (α + β + 1)
  have h3 := tendsto_rpow_mul_gamma_div_gamma (β + 1) (1 - (k : ℝ))
  have hprod :
      Tendsto
        (fun n : ℕ ↦
          (Real.Gamma (α + 1) / ((-2 : ℝ) ^ k * Real.Gamma (β + (k : ℝ) + 1))) *
            (((n : ℝ) ^ ((α + 1) - 1) * Real.Gamma ((n : ℝ) + 1) /
                Real.Gamma ((n : ℝ) + (α + 1))) *
              ((n : ℝ) ^ ((α + β + 1) - (α + β + 1 + (k : ℝ))) *
                Real.Gamma ((n : ℝ) + (α + β + 1 + (k : ℝ))) /
                Real.Gamma ((n : ℝ) + (α + β + 1))) *
              ((n : ℝ) ^ ((1 - (k : ℝ)) - (β + 1)) * Real.Gamma ((n : ℝ) + (β + 1)) /
                Real.Gamma ((n : ℝ) + (1 - (k : ℝ))))))
        atTop
        (𝓝 (Real.Gamma (α + 1) / ((-2 : ℝ) ^ k * Real.Gamma (β + (k : ℝ) + 1)))) := by
    simpa using tendsto_const_nhds.mul ((h1.mul h2).mul h3)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  have hkn : k ≤ n := (le_max_left k 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right k 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [eval_neg_one_iterate_derivative_scaledJacobiPoly α β hkn]
  have hpoch_α :
      (ascPochhammer ℝ n).eval (α + 1) =
        Real.Gamma ((n : ℝ) + (α + 1)) / Real.Gamma (α + 1) := by
    rw [ascPochhammer_eval_eq_gamma_div (by linarith : 0 < α + 1) n, add_comm]
  have hpoch_k :
      (ascPochhammer ℝ k).eval ((n : ℝ) + α + β + 1) =
        Real.Gamma ((n : ℝ) + (α + β + 1 + (k : ℝ))) /
          Real.Gamma ((n : ℝ) + (α + β + 1)) := by
    have hshift_pos : 0 < (n : ℝ) + α + β + 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    rw [ascPochhammer_eval_eq_gamma_div hshift_pos k]
    have ha1 : (n : ℝ) + α + β + 1 + (k : ℝ) = (n : ℝ) + (α + β + 1 + (k : ℝ)) := by ring
    have ha2 : (n : ℝ) + α + β + 1 = (n : ℝ) + (α + β + 1) := by ring
    rw [ha1, ha2]
  have hchoose_β :
      Ring.choose (β + (n : ℝ)) (n - k) =
        Real.Gamma ((n : ℝ) + (β + 1)) /
          (Real.Gamma ((n : ℝ) + (1 - (k : ℝ))) * Real.Gamma (β + (k : ℝ) + 1)) := by
    have hmul := factorial_mul_ringChoose (β + (k : ℝ) + 1) (n - k)
    rw [show β + (k : ℝ) + 1 + ((n - k : ℕ) : ℝ) - 1 = β + (n : ℝ) by
      rw [Nat.cast_sub hkn]; ring] at hmul
    have hβk_pos : 0 < β + (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpoch_β := ascPochhammer_eval_eq_gamma_div hβk_pos (n - k)
    rw [show β + (k : ℝ) + 1 + ((n - k : ℕ) : ℝ) = (n : ℝ) + (β + 1) by
      rw [Nat.cast_sub hkn]; ring] at hpoch_β
    have hfac_nk : ((n - k)! : ℝ) = Real.Gamma ((n : ℝ) + (1 - (k : ℝ))) := by
      rw [← Real.Gamma_nat_eq_factorial, Nat.cast_sub hkn]
      congr 1
      ring
    have hG_nk_ne : Real.Gamma ((n : ℝ) + (1 - (k : ℝ))) ≠ 0 := by
      rw [← hfac_nk]
      exact Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
    have hG_βk_ne : Real.Gamma (β + (k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hβk_pos).ne'
    rw [hpoch_β, hfac_nk] at hmul
    field_simp [hG_nk_ne, hG_βk_ne] at hmul ⊢
    linarith
  have hfac_n : (n ! : ℝ) = Real.Gamma ((n : ℝ) + 1) := (Real.Gamma_nat_eq_factorial n).symm
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ k := by
    rw [← pow_add, show n + (n - k) = 2 * (n - k) + k by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, one_mul]
  have hneg2 : ((-2 : ℝ) ^ k) = (-1 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  have hsign_sq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow]
  have hrpow_prod :
      (n : ℝ) ^ ((α + 1) - 1) * (n : ℝ) ^ ((α + β + 1) - (α + β + 1 + (k : ℝ))) *
          (n : ℝ) ^ ((1 - (k : ℝ)) - (β + 1)) =
        ((n : ℝ) ^ (-α + β + 2 * (k : ℝ)))⁻¹ := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
    congr 1
    ring
  have hGα1_ne : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGnα1_ne : Real.Gamma ((n : ℝ) + (α + 1)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGshift_ne : Real.Gamma ((n : ℝ) + (α + β + 1)) ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGnk_ne : Real.Gamma ((n : ℝ) + (1 - (k : ℝ))) ≠ 0 := by
    have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGβk_ne : Real.Gamma (β + (k : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hm1_ne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hrpow_ne : (n : ℝ) ^ (-α + β + 2 * (k : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [hpoch_α, hpoch_k, hchoose_β, hfac_n, hneg2]
  have hrearr :
      (-1 : ℝ) ^ n *
          (Real.Gamma ((n : ℝ) + 1) / (Real.Gamma ((n : ℝ) + (α + 1)) / Real.Gamma (α + 1)) *
            (Real.Gamma ((n : ℝ) + (α + β + 1 + (k : ℝ))) / Real.Gamma ((n : ℝ) + (α + β + 1)) /
              (2 : ℝ) ^ k) *
            ((-1 : ℝ) ^ (n - k) *
              (Real.Gamma ((n : ℝ) + (β + 1)) /
                (Real.Gamma ((n : ℝ) + (1 - (k : ℝ))) * Real.Gamma (β + (k : ℝ) + 1))))) /
          (n : ℝ) ^ (-α + β + 2 * (k : ℝ)) =
        ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k)) *
          (Real.Gamma (α + 1) * Real.Gamma ((n : ℝ) + 1) *
            Real.Gamma ((n : ℝ) + (α + β + 1 + (k : ℝ))) *
            Real.Gamma ((n : ℝ) + (β + 1))) /
          ((2 : ℝ) ^ k * Real.Gamma (β + (k : ℝ) + 1) *
            Real.Gamma ((n : ℝ) + (α + 1)) * Real.Gamma ((n : ℝ) + (α + β + 1)) *
            Real.Gamma ((n : ℝ) + (1 - (k : ℝ))) *
            (n : ℝ) ^ (-α + β + 2 * (k : ℝ))) := by
    field_simp [hGα1_ne, hGnα1_ne, hGshift_ne, hGnk_ne, hGβk_ne, h2k_ne, hrpow_ne]
  rw [hrearr, hsign]
  have hrhs :
      Real.Gamma (α + 1) / ((-1 : ℝ) ^ k * (2 : ℝ) ^ k * Real.Gamma (β + (k : ℝ) + 1)) *
          ((n : ℝ) ^ ((α + 1) - 1) * Real.Gamma ((n : ℝ) + 1) /
              Real.Gamma ((n : ℝ) + (α + 1)) *
            ((n : ℝ) ^ ((α + β + 1) - (α + β + 1 + (k : ℝ))) *
              Real.Gamma ((n : ℝ) + (α + β + 1 + (k : ℝ))) /
              Real.Gamma ((n : ℝ) + (α + β + 1))) *
            ((n : ℝ) ^ ((1 - (k : ℝ)) - (β + 1)) * Real.Gamma ((n : ℝ) + (β + 1)) /
              Real.Gamma ((n : ℝ) + (1 - (k : ℝ))))) =
        ((n : ℝ) ^ ((α + 1) - 1) * (n : ℝ) ^ ((α + β + 1) - (α + β + 1 + (k : ℝ))) *
            (n : ℝ) ^ ((1 - (k : ℝ)) - (β + 1))) *
          (Real.Gamma (α + 1) * Real.Gamma ((n : ℝ) + 1) *
            Real.Gamma ((n : ℝ) + (α + β + 1 + (k : ℝ))) *
            Real.Gamma ((n : ℝ) + (β + 1))) /
          ((-1 : ℝ) ^ k * (2 : ℝ) ^ k * Real.Gamma (β + (k : ℝ) + 1) *
            Real.Gamma ((n : ℝ) + (α + 1)) * Real.Gamma ((n : ℝ) + (α + β + 1)) *
            Real.Gamma ((n : ℝ) + (1 - (k : ℝ)))) := by
    field_simp [hm1_ne, h2k_ne, hGβk_ne, hGnα1_ne, hGshift_ne, hGnk_ne]
  rw [hrhs, hrpow_prod]
  field_simp [hm1_ne, h2k_ne, hGβk_ne, hGnα1_ne, hGshift_ne, hGnk_ne, hrpow_ne]
  rw [hsign_sq, mul_one]

/-- Analytic `iteratedDeriv` twin of `tendsto_scaledJacobiPoly_iteratedDeriv_neg_one`:
for `-1 < α`, `-1 < β`, and `k : ℕ`,
`(-1) ^ n * iteratedDeriv k (fun x ↦ (scaledJacobiPoly α β n).eval x) (-1) / n ^ (-α + β + 2 * k)`
converges to `Γ(α + 1) / ((-2) ^ k * Γ(β + k + 1))` as `n → ∞`. -/
theorem tendsto_iteratedDeriv_scaledJacobiPoly_neg_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (k : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n *
            iteratedDeriv k (fun x : ℝ ↦ (scaledJacobiPoly α β n).eval x) (-1) /
          (n : ℝ) ^ (-α + β + 2 * (k : ℝ)))
      atTop
      (𝓝 (Real.Gamma (α + 1) / ((-2 : ℝ) ^ k * Real.Gamma (β + (k : ℝ) + 1)))) := by
  simp_rw [iteratedDeriv_eval_eq_eval_iterate_derivative]
  exact tendsto_scaledJacobiPoly_iteratedDeriv_neg_one hα hβ k

/-- Squared `L²` norm of `scaledJacobiPoly α β n` with respect to `Polynomial.jacobiMeasure α β`.
-/
def scaledJacobiNormSq (α β : ℝ) (n : ℕ) : ℝ :=
  ∫ x, ((scaledJacobiPoly α β n).eval x) ^ 2 ∂(Polynomial.jacobiMeasure α β)

/-- Explicit Bochner-integral definition of `scaledJacobiNormSq`. -/
theorem scaledJacobiNormSq_def (α β : ℝ) (n : ℕ) :
    scaledJacobiNormSq α β n =
      ∫ x, ((scaledJacobiPoly α β n).eval x) ^ 2 ∂(Polynomial.jacobiMeasure α β) := by
  rfl

/-- Weighted interval-integral representation of `scaledJacobiNormSq` on `[-1, 1]`. -/
theorem scaledJacobiNormSq_eq_intervalIntegral (α β : ℝ) (n : ℕ) :
    scaledJacobiNormSq α β n =
      ∫ x in (-1 : ℝ)..1,
        Polynomial.jacobiWeight α β x * ((scaledJacobiPoly α β n).eval x) ^ 2 :=
  Polynomial.integral_jacobiMeasure_eq_intervalIntegral α β _

/-- Exact scaling relation between `scaledJacobiNormSq` and `Polynomial.jacobiNormSq`. -/
theorem scaledJacobiNormSq_eq_mul_jacobiNormSq (α β : ℝ) (n : ℕ) :
    scaledJacobiNormSq α β n =
      ((n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1)) ^ 2 * Polynomial.jacobiNormSq α β n := by
  rw [scaledJacobiNormSq_eq_intervalIntegral, Polynomial.jacobiNormSq_def]
  have hfun :
      (fun x : ℝ ↦ Polynomial.jacobiWeight α β x * ((scaledJacobiPoly α β n).eval x) ^ 2) =
        fun x : ℝ ↦ ((n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1)) ^ 2 *
          (Polynomial.jacobiWeight α β x * ((Polynomial.jacobiPoly ℝ α β n).eval x) ^ 2) := by
    ext x
    simp only [scaledJacobiPoly_def, eval_mul, eval_C]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]

/-- At degree `n = 0`, `scaledJacobiNormSq α β 0 = jacobiNormSq α β 0`. -/
@[simp]
theorem scaledJacobiNormSq_zero (α β : ℝ) :
    scaledJacobiNormSq α β 0 = Polynomial.jacobiNormSq α β 0 := by
  simp [scaledJacobiNormSq_eq_mul_jacobiNormSq]

/-- Strict positivity `0 < scaledJacobiNormSq α β n` for `-1 < α`, `-1 < β`, and all `n : ℕ`. -/
theorem scaledJacobiNormSq_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < scaledJacobiNormSq α β n := by
  rw [scaledJacobiNormSq_eq_mul_jacobiNormSq]
  have hc : 0 < (n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1) :=
    div_pos (Nat.cast_pos.mpr n.factorial_pos)
      (ascPochhammer_eval_pos_of_pos (by linarith) n)
  exact mul_pos (pow_pos hc 2) (Polynomial.jacobiNormSq_pos hα hβ n)

/-- Nonvanishing of `scaledJacobiNormSq α β n` for `-1 < α`, `-1 < β`, and all `n : ℕ`. -/
theorem scaledJacobiNormSq_ne_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    scaledJacobiNormSq α β n ≠ 0 :=
  (scaledJacobiNormSq_pos hα hβ n).ne'

/-- Large-degree asymptotic for the squared norm of `scaledJacobiPoly α β n`:
for `-1 < α` and `-1 < β`,
`n ^ (2 * α + 1) * scaledJacobiNormSq α β n → 2 ^ (α + β) * (Γ(α + 1)) ^ 2` as `n → ∞`. -/
theorem tendsto_rpow_mul_scaledJacobiNormSq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (2 * α + 1) * scaledJacobiNormSq α β n)
      atTop
      (𝓝 ((2 : ℝ) ^ (α + β) * (Real.Gamma (α + 1)) ^ 2)) := by
  have h1 := tendsto_rpow_mul_gamma_div_gamma 1 (α + β + 1)
  have h2 := tendsto_rpow_mul_gamma_div_gamma (β + 1) (α + 1)
  have hrat : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * (n : ℝ) + α + β + 1)) atTop (𝓝 (2 : ℝ)⁻¹) := by
    have hd : Tendsto (fun n : ℕ ↦ 2 + (α + β + 1) / (n : ℝ)) atTop (𝓝 (2 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (α + β + 1))
    rw [add_zero] at hd
    refine (hd.inv₀ two_ne_zero).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : 2 * (n : ℝ) + α + β + 1 ≠ 0 := by linarith
    have hden' : 2 * (n : ℝ) + (α + β + 1) ≠ 0 := by linarith
    field_simp [hn0, hden, hden']
    ring
  have hlim_eq :
      (2 : ℝ) ^ (α + β + 1) * (Real.Gamma (α + 1)) ^ 2 * (1 * 1 * (2 : ℝ)⁻¹) =
        (2 : ℝ) ^ (α + β) * (Real.Gamma (α + 1)) ^ 2 := by
    rw [Real.rpow_add two_pos (α + β) 1, Real.rpow_one]
    ring
  have hcomb :=
    tendsto_const_nhds (x := (2 : ℝ) ^ (α + β + 1) * (Real.Gamma (α + 1)) ^ 2) |>.mul
      ((h1.mul h2).mul hrat)
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [scaledJacobiNormSq_eq_mul_jacobiNormSq, Polynomial.jacobiNormSq_eq hα hβ n (Or.inl hn0)]
  have hpoch_α :
      (ascPochhammer ℝ n).eval (α + 1) =
        Real.Gamma ((n : ℝ) + (α + 1)) / Real.Gamma (α + 1) := by
    rw [ascPochhammer_eval_eq_gamma_div (by linarith : 0 < α + 1) n, add_comm]
  have hfac_n : (n ! : ℝ) = Real.Gamma ((n : ℝ) + 1) := (Real.Gamma_nat_eq_factorial n).symm
  have hrpow_split :
      (n : ℝ) ^ ((α + β + 1) - 1) * (n : ℝ) ^ ((α + 1) - (β + 1)) * (n : ℝ) =
        (n : ℝ) ^ (2 * α + 1) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add_one hn_pos.ne']
    congr 1
    ring
  have hGα1_ne : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGnα1_ne : Real.Gamma ((n : ℝ) + (α + 1)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGn1_ne : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGnαβ_ne : Real.Gamma ((n : ℝ) + (α + β + 1)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2n_ne : 2 * (n : ℝ) + α + β + 1 ≠ 0 := by linarith
  rw [hpoch_α, hfac_n,
    show (n : ℝ) + α + 1 = (n : ℝ) + (α + 1) by ring,
    show (n : ℝ) + β + 1 = (n : ℝ) + (β + 1) by ring,
    show (n : ℝ) + α + β + 1 = (n : ℝ) + (α + β + 1) by ring]
  have hlhs :
      (2 : ℝ) ^ (α + β + 1) * (Real.Gamma (α + 1)) ^ 2 *
          ((n : ℝ) ^ ((α + β + 1) - 1) * Real.Gamma ((n : ℝ) + 1) /
              Real.Gamma ((n : ℝ) + (α + β + 1)) *
            ((n : ℝ) ^ ((α + 1) - (β + 1)) * Real.Gamma ((n : ℝ) + (β + 1)) /
              Real.Gamma ((n : ℝ) + (α + 1))) *
            ((n : ℝ) / (2 * (n : ℝ) + α + β + 1))) =
        ((n : ℝ) ^ ((α + β + 1) - 1) * (n : ℝ) ^ ((α + 1) - (β + 1)) * (n : ℝ)) *
          ((2 : ℝ) ^ (α + β + 1) * (Real.Gamma (α + 1)) ^ 2 *
            Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + (β + 1))) /
          ((2 * (n : ℝ) + α + β + 1) * Real.Gamma ((n : ℝ) + (α + β + 1)) *
            Real.Gamma ((n : ℝ) + (α + 1))) := by
    field_simp [hGnαβ_ne, hGnα1_ne, h2n_ne]
  rw [hlhs, hrpow_split]
  field_simp [hGα1_ne, hGnα1_ne, hGn1_ne, hGnαβ_ne, h2n_ne]

/-- Square-root companion to `tendsto_rpow_mul_scaledJacobiNormSq`:
for `-1 < α` and `-1 < β`,
`n ^ (α + 1 / 2) * Real.sqrt (scaledJacobiNormSq α β n) → 2 ^ ((α + β) / 2) * Γ(α + 1)`. -/
theorem tendsto_rpow_mul_sqrt_scaledJacobiNormSq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (α + 1 / 2) * Real.sqrt (scaledJacobiNormSq α β n))
      atTop
      (𝓝 ((2 : ℝ) ^ ((α + β) / 2) * Real.Gamma (α + 1))) := by
  have hsq := (Real.continuous_sqrt.continuousAt.tendsto).comp
    (tendsto_rpow_mul_scaledJacobiNormSq hα hβ)
  have hGpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2_eq : ((2 : ℝ) ^ (α + β)) = ((2 : ℝ) ^ ((α + β) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    congr 1
    ring
  have hlim_sqrt :
      Real.sqrt ((2 : ℝ) ^ (α + β) * (Real.Gamma (α + 1)) ^ 2) =
        (2 : ℝ) ^ ((α + β) / 2) * Real.Gamma (α + 1) := by
    rw [h2_eq, ← mul_pow, Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg two_pos.le _) hGpos.le)]
  rw [hlim_sqrt] at hsq
  refine hsq.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrpow_sq : (n : ℝ) ^ (2 * α + 1) = ((n : ℝ) ^ (α + 1 / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    congr 1
    ring
  dsimp only [Function.comp_def]
  rw [hrpow_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hn_pos.le _)]

/-! ### Christoffel–Darboux kernel derivatives and endpoint asymptotics -/

/-- The `(k, s)`-th mixed partial derivative of the `n`-term Jacobi Christoffel–Darboux kernel
(`K_{n - 1}^{(k, s)}(x, y)`, summing over degrees `0 ≤ j < n`):
`∑ j ∈ Finset.range n, (P̃_j^{(k)}(x) * P̃_j^{(s)}(y)) / ‖P̃_j‖_μ^2`. -/
def jacobiCDKernelDeriv (α β : ℝ) (n k s : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n,
    (Polynomial.derivative^[k] (scaledJacobiPoly α β j)).eval x *
      (Polynomial.derivative^[s] (scaledJacobiPoly α β j)).eval y /
      scaledJacobiNormSq α β j

/-- Explicit finite-sum formula for `jacobiCDKernelDeriv`. -/
theorem jacobiCDKernelDeriv_def (α β : ℝ) (n k s : ℕ) (x y : ℝ) :
    jacobiCDKernelDeriv α β n k s x y =
      ∑ j ∈ Finset.range n,
        (Polynomial.derivative^[k] (scaledJacobiPoly α β j)).eval x *
          (Polynomial.derivative^[s] (scaledJacobiPoly α β j)).eval y /
          scaledJacobiNormSq α β j := by
  rfl

/-- Empty-sum base case `jacobiCDKernelDeriv α β 0 k s x y = 0`. -/
@[simp, grind =]
theorem jacobiCDKernelDeriv_zero (α β : ℝ) (k s : ℕ) (x y : ℝ) :
    jacobiCDKernelDeriv α β 0 k s x y = 0 := by
  simp [jacobiCDKernelDeriv_def]

/-- Step decomposition of `jacobiCDKernelDeriv` at `n + 1`. -/
theorem jacobiCDKernelDeriv_succ (α β : ℝ) (n k s : ℕ) (x y : ℝ) :
    jacobiCDKernelDeriv α β (n + 1) k s x y =
      jacobiCDKernelDeriv α β n k s x y +
        (Polynomial.derivative^[k] (scaledJacobiPoly α β n)).eval x *
          (Polynomial.derivative^[s] (scaledJacobiPoly α β n)).eval y /
          scaledJacobiNormSq α β n :=
  Finset.sum_range_succ _ n

/-- Symmetry `K_{n-1}^{(k, s)}(x, y) = K_{n-1}^{(s, k)}(y, x)` under simultaneous swap of the
derivative orders and spatial arguments. -/
theorem jacobiCDKernelDeriv_comm (α β : ℝ) (n k s : ℕ) (x y : ℝ) :
    jacobiCDKernelDeriv α β n k s x y = jacobiCDKernelDeriv α β n s k y x := by
  rw [jacobiCDKernelDeriv_def, jacobiCDKernelDeriv_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]

/-- On the diagonal `y = x`, `jacobiCDKernelDeriv α β n k s x x` is symmetric in `k` and `s`. -/
theorem jacobiCDKernelDeriv_diag_comm (α β : ℝ) (n k s : ℕ) (x : ℝ) :
    jacobiCDKernelDeriv α β n k s x x = jacobiCDKernelDeriv α β n s k x x :=
  jacobiCDKernelDeriv_comm α β n k s x x

/-- Nonnegativity of the diagonal kernel derivative `jacobiCDKernelDeriv α β n k k x x` for
`-1 < α` and `-1 < β`. -/
theorem jacobiCDKernelDeriv_diag_nonneg {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n k : ℕ)
    (x : ℝ) :
    0 ≤ jacobiCDKernelDeriv α β n k k x x := by
  rw [jacobiCDKernelDeriv_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  exact div_nonneg (mul_self_nonneg _) (scaledJacobiNormSq_pos hα hβ j).le

/-- Normalization invariance: for `-1 < α`, `jacobiCDKernelDeriv` coincides identically with the
Christoffel–Darboux kernel derivative formed from classical `Polynomial.jacobiPoly` and
`Polynomial.jacobiNormSq`. -/
theorem jacobiCDKernelDeriv_eq_jacobiPoly {α : ℝ} (hα : -1 < α) (β : ℝ) (n k s : ℕ)
    (x y : ℝ) :
    jacobiCDKernelDeriv α β n k s x y =
      ∑ j ∈ Finset.range n,
        (Polynomial.derivative^[k] (Polynomial.jacobiPoly ℝ α β j)).eval x *
          (Polynomial.derivative^[s] (Polynomial.jacobiPoly ℝ α β j)).eval y /
          Polynomial.jacobiNormSq α β j := by
  rw [jacobiCDKernelDeriv_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : (j ! : ℝ) / (ascPochhammer ℝ j).eval (α + 1) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
      (ascPochhammer_eval_pos_of_pos (by linarith) j).ne'
  rw [scaledJacobiNormSq_def]
  simp_rw [scaledJacobiPoly_def]
  rw [deriv_mul_deriv_div_normSq_C_mul α β hc,
    Polynomial.integral_jacobiMeasure_eq_intervalIntegral, ← Polynomial.jacobiNormSq_def]

/-- Normalization invariance: for `-1 < α`, `jacobiCDKernelDeriv` coincides identically with the
Christoffel–Darboux kernel derivative formed from the monic Jacobi polynomials
`C (leadingCoeff P_j)⁻¹ * P_j` (`P_j` monic when `-1 < β`) and their `L²(jacobiMeasure α β)`
squared norms. -/
theorem jacobiCDKernelDeriv_eq_monic {α : ℝ} (hα : -1 < α) (β : ℝ) (n k s : ℕ)
    (x y : ℝ) :
    jacobiCDKernelDeriv α β n k s x y =
      ∑ j ∈ Finset.range n,
        (Polynomial.derivative^[k]
            (C (Polynomial.jacobiPoly ℝ α β j).leadingCoeff⁻¹ *
              Polynomial.jacobiPoly ℝ α β j)).eval x *
          (Polynomial.derivative^[s]
            (C (Polynomial.jacobiPoly ℝ α β j).leadingCoeff⁻¹ *
              Polynomial.jacobiPoly ℝ α β j)).eval y /
          (∫ t, ((C (Polynomial.jacobiPoly ℝ α β j).leadingCoeff⁻¹ *
              Polynomial.jacobiPoly ℝ α β j).eval t) ^ 2
            ∂(Polynomial.jacobiMeasure α β)) := by
  rw [jacobiCDKernelDeriv_eq_jacobiPoly hα β n k s x y]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlc : (Polynomial.jacobiPoly ℝ α β j).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (leadingCoeff_ne_zero.mpr (Polynomial.jacobiPoly_ne_zero_of_gt_neg_one hα β j))
  rw [deriv_mul_deriv_div_normSq_C_mul α β hlc,
    Polynomial.integral_jacobiMeasure_eq_intervalIntegral, ← Polynomial.jacobiNormSq_def]

/-- Orthonormal basis representation: for `-1 < α` and `-1 < β`, `jacobiCDKernelDeriv` equals
`∑ j ∈ Finset.range n, p_j^{(k)}(x) * p_j^{(s)}(y)` in terms of `Polynomial.orthonormalJacobiPoly`.
-/
theorem jacobiCDKernelDeriv_eq_orthonormalJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n k s : ℕ) (x y : ℝ) :
    jacobiCDKernelDeriv α β n k s x y =
      ∑ j ∈ Finset.range n,
        (Polynomial.derivative^[k] (Polynomial.orthonormalJacobiPoly α β j)).eval x *
          (Polynomial.derivative^[s] (Polynomial.orthonormalJacobiPoly α β j)).eval y := by
  rw [jacobiCDKernelDeriv_eq_jacobiPoly hα β n k s x y]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.orthonormalJacobiPoly_def, iterate_derivative_C_mul, iterate_derivative_C_mul,
    eval_mul, eval_C, eval_mul, eval_C]
  have hpos : 0 < Polynomial.jacobiNormSq α β j := Polynomial.jacobiNormSq_pos hα hβ j
  have hsq : (Real.sqrt (Polynomial.jacobiNormSq α β j))⁻¹ *
      (Real.sqrt (Polynomial.jacobiNormSq α β j))⁻¹ =
      (Polynomial.jacobiNormSq α β j)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  symm
  calc (Real.sqrt (Polynomial.jacobiNormSq α β j))⁻¹ *
          (Polynomial.derivative^[k] (Polynomial.jacobiPoly ℝ α β j)).eval x *
          ((Real.sqrt (Polynomial.jacobiNormSq α β j))⁻¹ *
            (Polynomial.derivative^[s] (Polynomial.jacobiPoly ℝ α β j)).eval y)
      = ((Polynomial.derivative^[k] (Polynomial.jacobiPoly ℝ α β j)).eval x *
          (Polynomial.derivative^[s] (Polynomial.jacobiPoly ℝ α β j)).eval y) *
          ((Real.sqrt (Polynomial.jacobiNormSq α β j))⁻¹ *
            (Real.sqrt (Polynomial.jacobiNormSq α β j))⁻¹) := by ring
    _ = _ := by rw [hsq, ← div_eq_mul_inv]

/-- Differentiating `t ↦ jacobiCDKernelDeriv α β n 0 s t y` `k` times at `x` yields
`jacobiCDKernelDeriv α β n k s x y`. -/
theorem iteratedDeriv_jacobiCDKernelDeriv_left (α β : ℝ) (n k s : ℕ) (x y : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ jacobiCDKernelDeriv α β n 0 s t y) x =
      jacobiCDKernelDeriv α β n k s x y := by
  let P : ℝ[X] := ∑ j ∈ Finset.range n,
    C ((Polynomial.derivative^[s] (scaledJacobiPoly α β j)).eval y /
        scaledJacobiNormSq α β j) *
      scaledJacobiPoly α β j
  have hfun : (fun t : ℝ ↦ jacobiCDKernelDeriv α β n 0 s t y) = fun t : ℝ ↦ P.eval t := by
    ext t
    simp only [P, jacobiCDKernelDeriv_def, Function.iterate_zero, id_eq, eval_finsetSum, eval_mul,
      eval_C]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, iteratedDeriv_eval_eq_eval_iterate_derivative, iterate_derivative_finset_sum,
    eval_finsetSum, jacobiCDKernelDeriv_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iterate_derivative_C_mul, eval_mul, eval_C]
  ring

/-- Differentiating `u ↦ jacobiCDKernelDeriv α β n k 0 x u` `s` times at `y` yields
`jacobiCDKernelDeriv α β n k s x y`. -/
theorem iteratedDeriv_jacobiCDKernelDeriv_right (α β : ℝ) (n k s : ℕ) (x y : ℝ) :
    iteratedDeriv s (fun u : ℝ ↦ jacobiCDKernelDeriv α β n k 0 x u) y =
      jacobiCDKernelDeriv α β n k s x y := by
  have hsym : (fun u : ℝ ↦ jacobiCDKernelDeriv α β n k 0 x u) =
      fun u : ℝ ↦ jacobiCDKernelDeriv α β n 0 k u x :=
    funext fun u ↦ jacobiCDKernelDeriv_comm α β n k 0 x u
  rw [hsym, iteratedDeriv_jacobiCDKernelDeriv_left, jacobiCDKernelDeriv_comm]

/-- Mixed partial `iteratedDeriv` representation of `jacobiCDKernelDeriv` from the undifferentiated
Christoffel–Darboux kernel `jacobiCDKernelDeriv α β n 0 0`. -/
theorem iteratedDeriv_iteratedDeriv_jacobiCDKernelDeriv (α β : ℝ) (n k s : ℕ) (x y : ℝ) :
    iteratedDeriv k
        (fun t : ℝ ↦ iteratedDeriv s (fun u : ℝ ↦ jacobiCDKernelDeriv α β n 0 0 t u) y) x =
      jacobiCDKernelDeriv α β n k s x y := by
  have hinner :
      (fun t : ℝ ↦ iteratedDeriv s (fun u : ℝ ↦ jacobiCDKernelDeriv α β n 0 0 t u) y) =
        fun t : ℝ ↦ jacobiCDKernelDeriv α β n 0 s t y :=
    funext fun t ↦ iteratedDeriv_jacobiCDKernelDeriv_right α β n 0 s t y
  rw [hinner, iteratedDeriv_jacobiCDKernelDeriv_left]

/-- Endpoint asymptotic of the `(k, s)`-th mixed partial derivative of the Jacobi
Christoffel–Darboux kernel at `(-1, -1)`: for `-1 < α`, `-1 < β`, and `k s : ℕ`,
`jacobiCDKernelDeriv α β n k s (-1) (-1) / n ^ (2 * β + 2 * k + 2 * s + 2)` converges to
`(-1) ^ (k + s) / (2 ^ (α + β + k + s + 1) * (β + k + s + 1) * Γ(β + k + 1) * Γ(β + s + 1))`. -/
theorem tendsto_jacobiCDKernelDeriv_neg_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k s : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        jacobiCDKernelDeriv α β n k s (-1) (-1) /
          (n : ℝ) ^ (2 * β + 2 * (k : ℝ) + 2 * (s : ℝ) + 2))
      atTop
      (𝓝 ((-1 : ℝ) ^ (k + s) /
        ((2 : ℝ) ^ (α + β + (k : ℝ) + (s : ℝ) + 1) *
          (β + (k : ℝ) + (s : ℝ) + 1) *
          Real.Gamma (β + (k : ℝ) + 1) *
          Real.Gamma (β + (s : ℝ) + 1)))) := by
  set p : ℝ := 2 * β + 2 * (k : ℝ) + 2 * (s : ℝ) + 2
  have hp_pos : 0 < p := by
    dsimp only [p]
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) s]
  set b : ℕ → ℝ := fun n ↦ (n : ℝ) ^ p
  set a : ℕ → ℝ := fun n ↦ jacobiCDKernelDeriv α β n k s (-1) (-1)
  have hb_mono : StrictMono b := fun i j hij ↦
    Real.rpow_lt_rpow (Nat.cast_nonneg i) (Nat.cast_lt.mpr hij) hp_pos
  have hb_top : Tendsto b atTop atTop :=
    (tendsto_rpow_atTop hp_pos).comp tendsto_natCast_atTop_atTop
  have hUk := tendsto_scaledJacobiPoly_iteratedDeriv_neg_one hα hβ k
  have hUs := tendsto_scaledJacobiPoly_iteratedDeriv_neg_one hα hβ s
  have hV := tendsto_rpow_mul_scaledJacobiNormSq hα hβ
  have hW := tendsto_nat_succ_rpow_sub_div p
  have hGα_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hden_lim_ne :
      (2 : ℝ) ^ (α + β) * (Real.Gamma (α + 1)) ^ 2 * p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos two_pos _).ne' (pow_ne_zero 2 hGα_pos.ne'))
      hp_pos.ne'
  have hquot :
      Tendsto
        (fun n : ℕ ↦ (b (n + 1) - b n)⁻¹ • (a (n + 1) - a n))
        atTop
        (𝓝 ((-1 : ℝ) ^ (k + s) /
          ((2 : ℝ) ^ (α + β + (k : ℝ) + (s : ℝ) + 1) *
            (β + (k : ℝ) + (s : ℝ) + 1) *
            Real.Gamma (β + (k : ℝ) + 1) *
            Real.Gamma (β + (s : ℝ) + 1)))) := by
    have hcomb :
        Tendsto
          (fun n : ℕ ↦
            ((-1 : ℝ) ^ n * (Polynomial.derivative^[k] (scaledJacobiPoly α β n)).eval (-1) /
                (n : ℝ) ^ (-α + β + 2 * (k : ℝ)) *
              ((-1 : ℝ) ^ n * (Polynomial.derivative^[s] (scaledJacobiPoly α β n)).eval (-1) /
                (n : ℝ) ^ (-α + β + 2 * (s : ℝ)))) /
              ((n : ℝ) ^ (2 * α + 1) * scaledJacobiNormSq α β n *
                ((((n + 1 : ℕ) : ℝ) ^ p - (n : ℝ) ^ p) / (n : ℝ) ^ (p - 1))))
          atTop
          (𝓝 ((Real.Gamma (α + 1) / ((-2 : ℝ) ^ k * Real.Gamma (β + (k : ℝ) + 1)) *
              (Real.Gamma (α + 1) / ((-2 : ℝ) ^ s * Real.Gamma (β + (s : ℝ) + 1)))) /
            ((2 : ℝ) ^ (α + β) * (Real.Gamma (α + 1)) ^ 2 * p))) :=
      (hUk.mul hUs).div (hV.mul hW) hden_lim_ne
    have hlim_eq :
        (Real.Gamma (α + 1) / ((-2 : ℝ) ^ k * Real.Gamma (β + (k : ℝ) + 1)) *
            (Real.Gamma (α + 1) / ((-2 : ℝ) ^ s * Real.Gamma (β + (s : ℝ) + 1)))) /
          ((2 : ℝ) ^ (α + β) * (Real.Gamma (α + 1)) ^ 2 * p) =
        (-1 : ℝ) ^ (k + s) /
          ((2 : ℝ) ^ (α + β + (k : ℝ) + (s : ℝ) + 1) *
            (β + (k : ℝ) + (s : ℝ) + 1) *
            Real.Gamma (β + (k : ℝ) + 1) *
            Real.Gamma (β + (s : ℝ) + 1)) := by
      have hp_eq : p = 2 * (β + (k : ℝ) + (s : ℝ) + 1) := by dsimp only [p]; ring
      have hneg2_k : ((-2 : ℝ) ^ k) = (-1 : ℝ) ^ k * (2 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      have hneg2_s : ((-2 : ℝ) ^ s) = (-1 : ℝ) ^ s * (2 : ℝ) ^ s := by
        rw [← mul_pow]; norm_num
      have hsign_sq : (-1 : ℝ) ^ (k + s) * (-1 : ℝ) ^ (k + s) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hpow2 :
          (2 : ℝ) ^ (α + β + (k : ℝ) + (s : ℝ) + 1) =
            (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ k * (2 : ℝ) ^ s * 2 := by
        rw [show α + β + (k : ℝ) + (s : ℝ) + 1 = (α + β) + (k : ℝ) + (s : ℝ) + 1 by ring,
          Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos,
          Real.rpow_natCast, Real.rpow_natCast, Real.rpow_one]
      have hGβk_ne : Real.Gamma (β + (k : ℝ) + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
      have hGβs_ne : Real.Gamma (β + (s : ℝ) + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) s])).ne'
      have hbks_ne : β + (k : ℝ) + (s : ℝ) + 1 ≠ 0 := by
        linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) s]
      have h2αβ_ne : (2 : ℝ) ^ (α + β) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      have h2s_ne : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero s two_ne_zero
      have hm1k_ne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      have hm1s_ne : (-1 : ℝ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
      rw [hp_eq, hneg2_k, hneg2_s, hpow2]
      field_simp [hGα_pos.ne', hGβk_ne, hGβs_ne, hbks_ne, h2αβ_ne, h2k_ne, h2s_ne,
        hm1k_ne, hm1s_ne]
      rw [← pow_add (-1 : ℝ) k s, hsign_sq]
    rw [hlim_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have ha_diff :
        a (n + 1) - a n =
          (Polynomial.derivative^[k] (scaledJacobiPoly α β n)).eval (-1) *
            (Polynomial.derivative^[s] (scaledJacobiPoly α β n)).eval (-1) /
            scaledJacobiNormSq α β n := by
      simp [a, jacobiCDKernelDeriv_succ]
    have hb_diff_ne : (((n + 1 : ℕ) : ℝ) ^ p - (n : ℝ) ^ p) ≠ 0 :=
      (sub_pos.mpr (hb_mono (Nat.lt_succ_self n))).ne'
    have hnorm_ne : scaledJacobiNormSq α β n ≠ 0 := scaledJacobiNormSq_ne_zero hα hβ n
    have hrpow_id :
        (n : ℝ) ^ (-α + β + 2 * (k : ℝ)) * (n : ℝ) ^ (-α + β + 2 * (s : ℝ)) *
            (n : ℝ) ^ (2 * α + 1) =
          (n : ℝ) ^ (p - 1) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 1
      dsimp only [p]
      ring
    have hm1n_sq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow]
    have hrk_ne : (n : ℝ) ^ (-α + β + 2 * (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hrs_ne : (n : ℝ) ^ (-α + β + 2 * (s : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hrα_ne : (n : ℝ) ^ (2 * α + 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hrp_ne : (n : ℝ) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    simp only [smul_eq_mul, ha_diff]
    dsimp only [b]
    field_simp [hb_diff_ne, hnorm_ne, hrk_ne, hrs_ne, hrα_ne, hrp_ne]
    rw [hm1n_sq, one_mul, ← hrpow_id, show α * 2 + 1 = 2 * α + 1 by ring]
    ring
  exact (Filter.tendsto_stolz_cesaro_atTop hb_mono hb_top hquot).congr fun n ↦ by
    simp [a, b, p, div_eq_inv_mul]

/-- Dominant $2 \times 2$ Christoffel–Darboux kernel determinant asymptotic at `(-1, -1)`:
for `-1 < α` and `-1 < β`,
`(K_{n-1}(-1,-1) * K_{n-1}^{(1,1)}(-1,-1) - K_{n-1}^{(1,0)}(-1,-1) ^ 2) / n ^ (4 * β + 8)`
converges to `1 / ((2 ^ (α + β + 2) * Γ(β + 1) * Γ(β + 2)) ^ 2 * (β + 1) * (β + 3) * (β + 2) ^ 2)`.
-/
theorem tendsto_jacobiCDKernelDeriv_det_neg_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    Tendsto
      (fun n : ℕ ↦
        (jacobiCDKernelDeriv α β n 0 0 (-1) (-1) *
            jacobiCDKernelDeriv α β n 1 1 (-1) (-1) -
          jacobiCDKernelDeriv α β n 1 0 (-1) (-1) ^ 2) /
          (n : ℝ) ^ (4 * β + 8))
      atTop
      (𝓝 (1 /
        (((2 : ℝ) ^ (α + β + 2) * Real.Gamma (β + 1) * Real.Gamma (β + 2)) ^ 2 *
          (β + 1) * (β + 3) * (β + 2) ^ 2))) := by
  have h00 := tendsto_jacobiCDKernelDeriv_neg_one hα hβ 0 0
  have h11 := tendsto_jacobiCDKernelDeriv_neg_one hα hβ 1 1
  have h10 := tendsto_jacobiCDKernelDeriv_neg_one hα hβ 1 0
  have hcomb := (h00.mul h11).sub (h10.pow 2)
  have hlim_eq :
      (-1 : ℝ) ^ (0 + 0) /
          ((2 : ℝ) ^ (α + β + (0 : ℕ) + (0 : ℕ) + 1) * (β + (0 : ℕ) + (0 : ℕ) + 1) *
            Real.Gamma (β + (0 : ℕ) + 1) * Real.Gamma (β + (0 : ℕ) + 1)) *
        ((-1 : ℝ) ^ (1 + 1) /
          ((2 : ℝ) ^ (α + β + (1 : ℕ) + (1 : ℕ) + 1) * (β + (1 : ℕ) + (1 : ℕ) + 1) *
            Real.Gamma (β + (1 : ℕ) + 1) * Real.Gamma (β + (1 : ℕ) + 1))) -
        ((-1 : ℝ) ^ (1 + 0) /
          ((2 : ℝ) ^ (α + β + (1 : ℕ) + (0 : ℕ) + 1) * (β + (1 : ℕ) + (0 : ℕ) + 1) *
            Real.Gamma (β + (1 : ℕ) + 1) * Real.Gamma (β + (0 : ℕ) + 1))) ^ 2 =
      1 /
        (((2 : ℝ) ^ (α + β + 2) * Real.Gamma (β + 1) * Real.Gamma (β + 2)) ^ 2 *
          (β + 1) * (β + 3) * (β + 2) ^ 2) := by
    simp only [Nat.cast_zero, Nat.cast_one, add_zero]
    rw [show α + β + 1 + 1 + 1 = (α + β + 2) + 1 by ring,
      show β + 1 + 1 + 1 = β + 3 by ring,
      show β + 1 + 1 = β + 2 by ring,
      show α + β + 1 = (α + β + 2) - 1 by ring,
      Real.rpow_add two_pos (α + β + 2) 1, Real.rpow_sub two_pos (α + β + 2) 1, Real.rpow_one]
    have h2pos : (2 : ℝ) ^ (α + β + 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hG1 : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : Real.Gamma (β + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hb1 : β + 1 ≠ 0 := by linarith
    have hb2 : β + 2 ≠ 0 := by linarith
    have hb3 : β + 3 ≠ 0 := by linarith
    norm_num
    field_simp [h2pos, hG1, hG2, hb1, hb2, hb3]
    ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero]
  have hr1 :
      (n : ℝ) ^ (2 * β + 2) * (n : ℝ) ^ (2 * β + 2 + 2 + 2) = (n : ℝ) ^ (4 * β + 8) := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    ring
  have hr2 : ((n : ℝ) ^ (2 * β + 2 + 2)) ^ 2 = (n : ℝ) ^ (4 * β + 8) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    congr 1
    ring
  rw [div_mul_div_comm, div_pow, hr1, hr2, sub_div]

/-! ### Concrete benchmark evaluations -/

/-- At Legendre parameters `α = 0, β = 0` and degree `n = 1`, `scaledJacobiPoly 0 0 1 = X`. -/
theorem scaledJacobiPoly_legendre_one : scaledJacobiPoly 0 0 1 = X := by
  rw [scaledJacobiPoly_def, Polynomial.jacobiPoly_one]
  simp

/-- Concrete specialization of `tendsto_jacobiCDKernelDeriv_neg_one` at the benchmark parameters
`α = 0, β = 1` and `(k, s) = (0, 0)`:
`jacobiCDKernelDeriv 0 1 n 0 0 (-1) (-1) / n ^ 4 → 1 / 8` as `n → ∞`. -/
theorem tendsto_jacobiCDKernelDeriv_zero_one_neg_one :
    Tendsto
      (fun n : ℕ ↦ jacobiCDKernelDeriv 0 1 n 0 0 (-1) (-1) / (n : ℝ) ^ (4 : ℝ))
      atTop (𝓝 (1 / 8 : ℝ)) := by
  have h := tendsto_jacobiCDKernelDeriv_neg_one
    (show (-1 : ℝ) < 0 by norm_num) (show (-1 : ℝ) < 1 by norm_num) 0 0
  have hexp : (2 : ℝ) * 1 + 2 * (0 : ℕ) + 2 * (0 : ℕ) + 2 = 4 := by norm_num
  have hlim :
      (-1 : ℝ) ^ (0 + 0) /
          ((2 : ℝ) ^ ((0 : ℝ) + 1 + (0 : ℕ) + (0 : ℕ) + 1) *
            (1 + (0 : ℕ) + (0 : ℕ) + 1) *
            Real.Gamma (1 + (0 : ℕ) + 1) *
            Real.Gamma (1 + (0 : ℕ) + 1)) =
        (1 / 8 : ℝ) := by
    norm_num [Real.Gamma_two]
  rwa [hexp, hlim] at h

end Papers.arxiv_2604_10276

end
