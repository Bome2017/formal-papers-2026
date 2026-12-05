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

public import Papers.arxiv_2604_10276.DoubleGeronimusJacobi
public import Papers.arxiv_2604_10276.JacobiAsymptotics
public import Papers.arxiv_2604_10276.SobolevPolynomials

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotics of Sobolev–Jacobi Derivatives and Norms

Formalizes Propositions 4.1 and 4.2 (and the Figure 1–2 benchmark specializations) of Section 4 of
N. Neha, *Geronimus transformation and Sobolev-type orthogonal polynomials* (`arXiv:2604.10276`),
under standard Lean axioms.

We connect the general Sobolev orthogonal polynomial construction `sobolevPoly` to the scaled and
monic Jacobi bases at `a = -1`, establish exact scaling invariance of the endpoint derivative and
norm ratios, prove Proposition 4.1 for `0 < M`, `0 < N` together with exact boundary-regime limits
when `M = 0` or `N = 0`, and prove Proposition 4.2 for all `0 ≤ M`, `0 ≤ N`.

## Main declarations

* `monicSobolevJacobiPoly`, `scaledSobolevJacobiPoly`,
  `scaledSobolevJacobiPoly_eq_C_mul_monicSobolevJacobiPoly`,
  `cdKernelDeriv_scaledJacobi_eq_jacobiCDKernelDeriv`,
  `cdKernelDeriv_monicJacobi_eq_jacobiCDKernelDeriv`.
* `scaledSobolevJacobiPoly_deriv_ratio_eq`, `monicSobolevJacobiPoly_deriv_ratio_eq_scaled`,
  `sobolevNormSq_scaledSobolevJacobiPoly_div_eq`.
* `tendsto_scaledSobolevJacobiPoly_deriv_ratio`,
  `tendsto_iteratedDeriv_scaledSobolevJacobiPoly_ratio`,
  `tendsto_monicSobolevJacobiPoly_deriv_ratio`,
  `tendsto_scaledSobolevJacobiPoly_deriv_ratio_zero_right`,
  `tendsto_scaledSobolevJacobiPoly_deriv_ratio_zero_left`,
  `tendsto_scaledSobolevJacobiPoly_deriv_ratio_zero_zero`,
  `tendsto_scaledSobolevJacobiPoly_deriv_ratio_fig1`.
* `tendsto_scaledSobolevJacobiNormSq_div`, `tendsto_scaledSobolevJacobiNorm_div`,
  `tendsto_monicSobolevJacobiNorm_div`, `tendsto_scaledSobolevJacobiNorm_div_fig2`.

## Source correspondence

* Section 4, Proposition 4.1 (`Neha_DG_STP.tex`, lines 554–609):
  `scaledSobolevJacobiPoly_deriv_ratio_eq`, `tendsto_scaledSobolevJacobiPoly_deriv_ratio`,
  `tendsto_iteratedDeriv_scaledSobolevJacobiPoly_ratio`,
  `tendsto_monicSobolevJacobiPoly_deriv_ratio`.
* Section 4, Proposition 4.2 (`Neha_DG_STP.tex`, lines 611–643):
  `sobolevNormSq_scaledSobolevJacobiPoly_div_eq`, `tendsto_scaledSobolevJacobiNormSq_div`,
  `tendsto_scaledSobolevJacobiNorm_div`, `tendsto_monicSobolevJacobiNorm_div`.
* Section 4, Figures 1–2 (`Neha_DG_STP.tex`, lines 644–670):
  `tendsto_scaledSobolevJacobiPoly_deriv_ratio_fig1`,
  `tendsto_scaledSobolevJacobiNorm_div_fig2`.

## Formalization notes

* Section 4, Proposition 4.1 (`Neha_DG_STP.tex`, lines 554–609): the stated derivative-ratio
  limit `j * (j - 1) / ((β + j + 1) * (β + j + 2))` omits the strict positivity conditions
  `0 < M` and `0 < N` (alongside `-1 < α` and `-1 < β`). When `M = 0` or `N = 0`, the limit
  shifts to `j / (β + j + 1)` (`0 < M, N = 0`), `(j - 1) / (β + j + 2)` (`M = 0, 0 < N`), or `1`
  (`M = N = 0`), proved in `tendsto_scaledSobolevJacobiPoly_deriv_ratio_zero_right`,
  `tendsto_scaledSobolevJacobiPoly_deriv_ratio_zero_left`,
  `tendsto_scaledSobolevJacobiPoly_deriv_ratio_zero_zero`, and instantiated at `α = 0, β = 1, j = 2`
  in `erratum_prop41_boundary_counterexample`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2604_10276

/-! ### Scaled and monic Sobolev–Jacobi polynomials and bridges -/

/-- Monic Sobolev–Jacobi polynomial `Q_n^{M,N}` orthogonal with respect to
`sobolevInner (jacobiMeasure α β) (-1) M N`. -/
def monicSobolevJacobiPoly (α β M N : ℝ) (n : ℕ) : ℝ[X] :=
  sobolevPoly (jacobiMeasure α β) (monicJacobiPoly α β) (-1) M N n

theorem monicSobolevJacobiPoly_def (α β M N : ℝ) (n : ℕ) :
    monicSobolevJacobiPoly α β M N n =
      sobolevPoly (jacobiMeasure α β) (monicJacobiPoly α β) (-1) M N n :=
  (rfl)

/-- Scaled Sobolev–Jacobi polynomial
`sobolevPoly (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n`, normalized to share the
leading coefficient of `scaledJacobiPoly α β n`. -/
def scaledSobolevJacobiPoly (α β M N : ℝ) (n : ℕ) : ℝ[X] :=
  sobolevPoly (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n

theorem scaledSobolevJacobiPoly_def (α β M N : ℝ) (n : ℕ) :
    scaledSobolevJacobiPoly α β M N n =
      sobolevPoly (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n :=
  (rfl)

private def jacobiScaleCoeff (α β : ℝ) (n : ℕ) : ℝ :=
  (n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1) * (jacobiPoly ℝ α β n).coeff n

private lemma jacobiScaleCoeff_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < jacobiScaleCoeff α β n := by
  have hpoch : 0 < (ascPochhammer ℝ n).eval (α + 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hcoeff : 0 < (jacobiPoly ℝ α β n).coeff n := by
    have hlc : 0 < (jacobiPoly ℝ α β n).leadingCoeff := by
      have h1 := scaledJacobiPoly_eq_pochhammer_div_mul_monic hα hβ n
      have h2 : (jacobiPoly ℝ α β n).leadingCoeff =
          (ascPochhammer ℝ n).eval ((n : ℝ) + α + β + 1) / ((2 : ℝ) ^ n * (n ! : ℝ)) := by
        have hlc_ne : (jacobiPoly ℝ α β n).leadingCoeff ≠ 0 :=
          leadingCoeff_ne_zero.mpr (jacobiPoly_ne_zero_of_gt_neg_one hα β n)
        have hdeg := natDegree_jacobiPoly_of_gt_neg_one hα hβ n
        have hc := congrArg (fun p : ℝ[X] ↦ p.coeff n) h1
        rw [scaledJacobiPoly_def, coeff_C_mul, ← mul_assoc, ← map_mul, coeff_C_mul] at hc
        have hself : (jacobiPoly ℝ α β n).coeff n = (jacobiPoly ℝ α β n).leadingCoeff := by
          rw [leadingCoeff, hdeg]
        rw [hself] at hc
        have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
        have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
        have heq : (n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1) *
            (jacobiPoly ℝ α β n).leadingCoeff =
            (ascPochhammer ℝ n).eval ((n : ℝ) + α + β + 1) /
              ((2 : ℝ) ^ n * (ascPochhammer ℝ n).eval (α + 1)) := by
          simpa [mul_assoc, inv_mul_cancel₀ hlc_ne] using hc
        field_simp [hpoch.ne', hfac, h2n] at heq ⊢
        linarith
      rw [h2]
      refine div_pos ?_ (mul_pos (pow_pos two_pos n) (Nat.cast_pos.mpr n.factorial_pos))
      cases n with
      | zero => simp
      | succ m =>
        have hbase : 0 < ((m + 1 : ℕ) : ℝ) + α + β + 1 := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
        have hall : ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval (((m + 1 : ℕ) : ℝ) + α + β + 1) := by
          intro k
          induction k with
          | zero => simp
          | succ r ih =>
            rw [ascPochhammer_succ_eval]
            exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) r])
        exact hall (m + 1)
    rwa [leadingCoeff, natDegree_jacobiPoly_of_gt_neg_one hα hβ n] at hlc
  exact mul_pos (div_pos (Nat.cast_pos.mpr n.factorial_pos) hpoch) hcoeff

/-- Scaling relation `scaledJacobiPoly α β n = C (jacobiScaleCoeff α β n) * monicJacobiPoly α β n`
for `-1 < α` and `-1 < β`. -/
theorem scaledJacobiPoly_eq_C_mul_monicJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    scaledJacobiPoly α β n =
      C ((n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1) * (jacobiPoly ℝ α β n).coeff n) *
        monicJacobiPoly α β n := by
  rw [scaledJacobiPoly_def]
  conv_lhs => rw [jacobiPoly_eq_C_mul_monicJacobiPoly hα hβ n]
  rw [← mul_assoc, ← map_mul]

/-- Scaling relation linking `scaledSobolevJacobiPoly` and `monicSobolevJacobiPoly`. -/
theorem scaledSobolevJacobiPoly_eq_C_mul_monicSobolevJacobiPoly {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (M N : ℝ) (n : ℕ) :
    scaledSobolevJacobiPoly α β M N n =
      C ((n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1) * (jacobiPoly ℝ α β n).coeff n) *
        monicSobolevJacobiPoly α β M N n := by
  have hfun : scaledJacobiPoly α β =
      fun j ↦ C (jacobiScaleCoeff α β j) * monicJacobiPoly α β j :=
    funext fun j ↦ scaledJacobiPoly_eq_C_mul_monicJacobiPoly hα hβ j
  rw [scaledSobolevJacobiPoly_def, monicSobolevJacobiPoly_def, hfun,
    sobolevPoly_scale _ _ _ (fun j ↦ (jacobiScaleCoeff_pos hα hβ j).ne')]
  rfl

/-- Exact equality between `cdKernelDeriv` on `scaledJacobiPoly` and `jacobiCDKernelDeriv`. -/
theorem cdKernelDeriv_scaledJacobi_eq_jacobiCDKernelDeriv (α β : ℝ) (n k s : ℕ) (x y : ℝ) :
    cdKernelDeriv (jacobiMeasure α β) (scaledJacobiPoly α β) n k s x y =
      jacobiCDKernelDeriv α β n k s x y := by
  rw [cdKernelDeriv_def, jacobiCDKernelDeriv_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [scaledJacobiNormSq_def, measurePolyNormSq_def]

/-- Exact equality between `cdKernelDeriv` on `monicJacobiPoly` and `jacobiCDKernelDeriv`. -/
theorem cdKernelDeriv_monicJacobi_eq_jacobiCDKernelDeriv {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n k s : ℕ) (x y : ℝ) :
    cdKernelDeriv (jacobiMeasure α β) (monicJacobiPoly α β) n k s x y =
      jacobiCDKernelDeriv α β n k s x y := by
  rw [← cdKernelDeriv_scaledJacobi_eq_jacobiCDKernelDeriv]
  have hfun : scaledJacobiPoly α β =
      fun j ↦ C (jacobiScaleCoeff α β j) * monicJacobiPoly α β j :=
    funext fun j ↦ scaledJacobiPoly_eq_C_mul_monicJacobiPoly hα hβ j
  rw [hfun, cdKernelDeriv_scale_invariant _ _ _ (fun j ↦ (jacobiScaleCoeff_pos hα hβ j).ne')]

/-- Explicit formula for `sobolevDet` on `scaledJacobiPoly` in terms of `jacobiCDKernelDeriv`. -/
theorem sobolevDet_scaledJacobi_eq (α β M N : ℝ) (n : ℕ) :
    sobolevDet (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n =
      (1 + M * jacobiCDKernelDeriv α β n 0 0 (-1) (-1)) *
          (1 + N * jacobiCDKernelDeriv α β n 1 1 (-1) (-1)) -
        M * N * jacobiCDKernelDeriv α β n 1 0 (-1) (-1) ^ 2 := by
  rw [sobolevDet_def, cdKernelDeriv_scaledJacobi_eq_jacobiCDKernelDeriv,
    cdKernelDeriv_scaledJacobi_eq_jacobiCDKernelDeriv,
    cdKernelDeriv_scaledJacobi_eq_jacobiCDKernelDeriv]

/-- Sobolev orthogonality of `scaledSobolevJacobiPoly α β M N` for `m ≠ n`. -/
theorem sobolevInner_scaledSobolevJacobiPoly_ortho {α β M N : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hM : 0 ≤ M) (hN : 0 ≤ N) {m n : ℕ} (hmn : m ≠ n) :
    sobolevInner (jacobiMeasure α β) (-1) M N
      (scaledSobolevJacobiPoly α β M N m) (scaledSobolevJacobiPoly α β M N n) = 0 := by
  have hQ := sobolevPoly_jacobi_instantiation hα hβ hM hN
  rw [scaledSobolevJacobiPoly_eq_C_mul_monicSobolevJacobiPoly hα hβ M N m,
    scaledSobolevJacobiPoly_eq_C_mul_monicSobolevJacobiPoly hα hβ M N n,
    sobolevInner_C_mul_left, sobolevInner_C_mul_right]
  simp_rw [monicSobolevJacobiPoly_def]
  rw [hQ.ortho hmn, mul_zero, mul_zero]

/-- Strict positivity of the squared Sobolev norm of `scaledSobolevJacobiPoly α β M N n`. -/
theorem sobolevNormSq_scaledSobolevJacobiPoly_pos {α β M N : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (n : ℕ) :
    0 < sobolevNormSq (jacobiMeasure α β) (-1) M N (scaledSobolevJacobiPoly α β M N n) := by
  have hQ := sobolevPoly_jacobi_instantiation hα hβ hM hN
  rw [scaledSobolevJacobiPoly_eq_C_mul_monicSobolevJacobiPoly hα hβ M N n, sobolevNormSq_C_mul,
    monicSobolevJacobiPoly_def]
  exact mul_pos (sq_pos_of_pos (jacobiScaleCoeff_pos hα hβ n)) (hQ.normSq_pos n)

/-! ### Exact derivative-ratio and norm-ratio identities -/

/-- Exact decomposition of the `j`-th derivative ratio at `x = -1` between
`scaledSobolevJacobiPoly α β M N n` and `scaledJacobiPoly α β n` for `-1 < α`, `-1 < β`, `0 ≤ M`,
`0 ≤ N`, and `j ≤ n`. -/
theorem scaledSobolevJacobiPoly_deriv_ratio_eq {α β M N : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hM : 0 ≤ M) (hN : 0 ≤ N) {j n : ℕ} (hjn : j ≤ n) :
    (Polynomial.derivative^[j] (scaledSobolevJacobiPoly α β M N n)).eval (-1) /
        (Polynomial.derivative^[j] (scaledJacobiPoly α β n)).eval (-1) =
      1 -
        M * ((scaledJacobiPoly α β n).eval (-1) *
              (1 + N * jacobiCDKernelDeriv α β n 1 1 (-1) (-1)) -
            N * (scaledJacobiPoly α β n).derivative.eval (-1) *
              jacobiCDKernelDeriv α β n 1 0 (-1) (-1)) *
          jacobiCDKernelDeriv α β n 0 j (-1) (-1) /
        (sobolevDet (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n *
          (Polynomial.derivative^[j] (scaledJacobiPoly α β n)).eval (-1)) -
        N * ((1 + M * jacobiCDKernelDeriv α β n 0 0 (-1) (-1)) *
              (scaledJacobiPoly α β n).derivative.eval (-1) -
            M * jacobiCDKernelDeriv α β n 1 0 (-1) (-1) * (scaledJacobiPoly α β n).eval (-1)) *
          jacobiCDKernelDeriv α β n 1 j (-1) (-1) /
        (sobolevDet (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n *
          (Polynomial.derivative^[j] (scaledJacobiPoly α β n)).eval (-1)) := by
  have hdet : sobolevDet (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n ≠ 0 :=
    sobolevDet_ne_zero hM hN n
  have hpj : (Polynomial.derivative^[j] (scaledJacobiPoly α β n)).eval (-1) ≠ 0 :=
    eval_neg_one_iterate_derivative_scaledJacobiPoly_ne_zero hα hβ hjn
  have hsub : ∀ m : ℕ, ∀ p q : ℝ[X], Polynomial.derivative^[m] (p - q) =
      Polynomial.derivative^[m] p - Polynomial.derivative^[m] q := fun m p q ↦ by
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, derivative_sub]
  rw [scaledSobolevJacobiPoly_def, sobolevPoly_def, hsub j, hsub j,
    iterate_derivative_C_mul, iterate_derivative_C_mul, eval_sub, eval_sub, eval_mul, eval_C,
    eval_mul, eval_C, eval_iterate_derivative_cdKernelDerivPoly,
    eval_iterate_derivative_cdKernelDerivPoly,
    cdKernelDeriv_scaledJacobi_eq_jacobiCDKernelDeriv,
    cdKernelDeriv_scaledJacobi_eq_jacobiCDKernelDeriv,
    jacobiCDKernelDeriv_diag_comm α β n j 0 (-1), jacobiCDKernelDeriv_diag_comm α β n j 1 (-1),
    sobolevEvalAt_def, sobolevDerivAt_def, cdKernelDeriv_scaledJacobi_eq_jacobiCDKernelDeriv,
    cdKernelDeriv_scaledJacobi_eq_jacobiCDKernelDeriv,
    cdKernelDeriv_scaledJacobi_eq_jacobiCDKernelDeriv,
    cdKernelDeriv_scaledJacobi_eq_jacobiCDKernelDeriv,
    jacobiCDKernelDeriv_diag_comm α β n 0 1 (-1)]
  field_simp [hdet, hpj]

/-- Scale invariance of the `j`-th derivative ratio at `-1`: the monic Sobolev–Jacobi ratio
coincides identically with the scaled Sobolev–Jacobi ratio. -/
theorem monicSobolevJacobiPoly_deriv_ratio_eq_scaled {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (M N : ℝ) (j n : ℕ) :
    (Polynomial.derivative^[j] (monicSobolevJacobiPoly α β M N n)).eval (-1) /
        (Polynomial.derivative^[j] (monicJacobiPoly α β n)).eval (-1) =
      (Polynomial.derivative^[j] (scaledSobolevJacobiPoly α β M N n)).eval (-1) /
        (Polynomial.derivative^[j] (scaledJacobiPoly α β n)).eval (-1) := by
  have hc : jacobiScaleCoeff α β n ≠ 0 := (jacobiScaleCoeff_pos hα hβ n).ne'
  rw [scaledSobolevJacobiPoly_eq_C_mul_monicSobolevJacobiPoly hα hβ M N n,
    scaledJacobiPoly_eq_C_mul_monicJacobiPoly hα hβ n,
    iterate_derivative_C_mul, iterate_derivative_C_mul, eval_mul, eval_C, eval_mul, eval_C]
  exact (mul_div_mul_left _ _ hc).symm

/-- Exact squared Sobolev norm ratio identity for `-1 < α`, `-1 < β`, `0 ≤ M`, `0 ≤ N`, and `n : ℕ`:
`‖Q̃_n^{M,N}‖_S^2 / ‖P̃_n^{(α,β)}‖_μ^2 =
  1 + M Q̃_n(-1) P̃_n(-1) / ‖P̃_n‖_μ^2 + N Q̃_n'(-1) P̃_n'(-1) / ‖P̃_n‖_μ^2`. -/
theorem sobolevNormSq_scaledSobolevJacobiPoly_div_eq {α β M N : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (n : ℕ) :
    sobolevNormSq (jacobiMeasure α β) (-1) M N (scaledSobolevJacobiPoly α β M N n) /
        scaledJacobiNormSq α β n =
      1 + M * (sobolevEvalAt (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n *
            (scaledJacobiPoly α β n).eval (-1)) / scaledJacobiNormSq α β n +
        N * (sobolevDerivAt (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n *
            (scaledJacobiPoly α β n).derivative.eval (-1)) / scaledJacobiNormSq α β n := by
  have hP := isMonicOrthogonalSeq_jacobiMeasure hα hβ
  have hQ := sobolevPoly_jacobi_instantiation hα hβ hM hN
  have hdet_s : sobolevDet (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n ≠ 0 :=
    sobolevDet_ne_zero hM hN n
  have hsub_deg : (monicSobolevJacobiPoly α β M N n - monicJacobiPoly α β n).degree <
      (n : WithBot ℕ) := degree_sobolevPoly_sub_lt hP (-1) M N n
  have hsobolev_inner : sobolevNormSq (jacobiMeasure α β) (-1) M N
      (monicSobolevJacobiPoly α β M N n) =
      sobolevInner (jacobiMeasure α β) (-1) M N
        (monicSobolevJacobiPoly α β M N n) (monicJacobiPoly α β n) := by
    rw [sobolevNormSq_def]
    have hsplit : monicSobolevJacobiPoly α β M N n =
        monicJacobiPoly α β n + (monicSobolevJacobiPoly α β M N n - monicJacobiPoly α β n) := by
      ring
    conv_lhs => arg 6; rw [hsplit]
    rw [sobolevInner_add_right hP.integrable_pow]
    simp_rw [monicSobolevJacobiPoly_def] at hsub_deg ⊢
    rw [hQ.ortho_of_degree_lt_right hsub_deg, add_zero]
  have hmeas_inner : measurePolyInner (jacobiMeasure α β)
      (monicSobolevJacobiPoly α β M N n) (monicJacobiPoly α β n) =
      measurePolyNormSq (jacobiMeasure α β) (monicJacobiPoly α β n) := by
    have hsplit : monicSobolevJacobiPoly α β M N n =
        monicJacobiPoly α β n + (monicSobolevJacobiPoly α β M N n - monicJacobiPoly α β n) := by
      ring
    conv_lhs => arg 2; rw [hsplit]
    rw [measurePolyInner_add_left hP.integrable_pow, hP.ortho_of_degree_lt hsub_deg, add_zero,
      measurePolyNormSq_eq_inner]
  have hnorm_scaled : sobolevNormSq (jacobiMeasure α β) (-1) M N
      (scaledSobolevJacobiPoly α β M N n) =
      scaledJacobiNormSq α β n +
        M * sobolevEvalAt (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n *
          (scaledJacobiPoly α β n).eval (-1) +
        N * sobolevDerivAt (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n *
          (scaledJacobiPoly α β n).derivative.eval (-1) := by
    have hc_eq : scaledJacobiNormSq α β n =
        jacobiScaleCoeff α β n ^ 2 *
          measurePolyNormSq (jacobiMeasure α β) (monicJacobiPoly α β n) := by
      rw [scaledJacobiNormSq_def, ← measurePolyNormSq_def,
        scaledJacobiPoly_eq_C_mul_monicJacobiPoly hα hβ n, measurePolyNormSq_C_mul,
        jacobiScaleCoeff]
    have hev_s : (scaledSobolevJacobiPoly α β M N n).eval (-1) =
        sobolevEvalAt (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n :=
      eval_sobolevPoly_at hdet_s
    have hder_s : (scaledSobolevJacobiPoly α β M N n).derivative.eval (-1) =
        sobolevDerivAt (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n :=
      eval_derivative_sobolevPoly_at hdet_s
    rw [← hev_s, ← hder_s,
      scaledSobolevJacobiPoly_eq_C_mul_monicSobolevJacobiPoly hα hβ M N n,
      scaledJacobiPoly_eq_C_mul_monicJacobiPoly hα hβ n,
      sobolevNormSq_C_mul, hsobolev_inner, sobolevInner_def, hmeas_inner, hc_eq,
      eval_mul, eval_C, eval_mul, eval_C, derivative_C_mul, derivative_C_mul,
      eval_mul, eval_C, eval_mul, eval_C, jacobiScaleCoeff]
    ring
  have hpos := scaledJacobiNormSq_ne_zero hα hβ n
  rw [hnorm_scaled]
  field_simp [hpos]

/-- Scale invariance of the squared Sobolev norm ratio: the monic ratio equals the scaled ratio. -/
theorem sobolevNormSq_monicSobolevJacobiPoly_div_eq_scaled {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (M N : ℝ) (n : ℕ) :
    sobolevNormSq (jacobiMeasure α β) (-1) M N (monicSobolevJacobiPoly α β M N n) /
        measurePolyNormSq (jacobiMeasure α β) (monicJacobiPoly α β n) =
      sobolevNormSq (jacobiMeasure α β) (-1) M N (scaledSobolevJacobiPoly α β M N n) /
        scaledJacobiNormSq α β n := by
  have hc2 : jacobiScaleCoeff α β n ^ 2 ≠ 0 := pow_ne_zero 2 (jacobiScaleCoeff_pos hα hβ n).ne'
  rw [jacobiScaleCoeff] at hc2
  rw [scaledSobolevJacobiPoly_eq_C_mul_monicSobolevJacobiPoly hα hβ M N n, sobolevNormSq_C_mul,
    scaledJacobiNormSq_def, ← measurePolyNormSq_def,
    scaledJacobiPoly_eq_C_mul_monicJacobiPoly hα hβ n, measurePolyNormSq_C_mul]
  exact (mul_div_mul_left _ _ hc2).symm

/-! ### Auxiliary power-decay and dominant-term asymptotic lemmas -/

private lemma tendsto_inv_rpow_nat_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹) atTop (𝓝 (0 : ℝ)) :=
  tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)

private lemma tendsto_one_div_rpow_nat_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ p) atTop (𝓝 (0 : ℝ)) := by
  simpa [one_div] using tendsto_inv_rpow_nat_zero hp

private lemma tendsto_sobolevDet_div_rpow {α β M N : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    Tendsto
      (fun n : ℕ ↦
        sobolevDet (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n /
          (n : ℝ) ^ (4 * β + 8))
      atTop
      (𝓝 (M * N /
        (((2 : ℝ) ^ (α + β + 2) * Real.Gamma (β + 1) * Real.Gamma (β + 2)) ^ 2 *
          (β + 1) * (β + 3) * (β + 2) ^ 2))) := by
  have h00 := tendsto_jacobiCDKernelDeriv_neg_one hα hβ 0 0
  have h11 := tendsto_jacobiCDKernelDeriv_neg_one hα hβ 1 1
  have hdet := tendsto_jacobiCDKernelDeriv_det_neg_one hα hβ
  have hd1 := tendsto_one_div_rpow_nat_zero (show 0 < 4 * β + 8 by linarith)
  have hd00 := tendsto_inv_rpow_nat_zero (show 0 < 2 * β + 6 by linarith)
  have hd11 := tendsto_inv_rpow_nat_zero (show 0 < 2 * β + 2 by linarith)
  have ht00 : Tendsto (fun n : ℕ ↦ M * (jacobiCDKernelDeriv α β n 0 0 (-1) (-1) /
      (n : ℝ) ^ (2 * β + 2 * (0 : ℕ) + 2 * (0 : ℕ) + 2) * ((n : ℝ) ^ (2 * β + 6))⁻¹))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds (x := M) |>.mul (h00.mul hd00)
  have ht11 : Tendsto (fun n : ℕ ↦ N * (jacobiCDKernelDeriv α β n 1 1 (-1) (-1) /
      (n : ℝ) ^ (2 * β + 2 * (1 : ℕ) + 2 * (1 : ℕ) + 2) * ((n : ℝ) ^ (2 * β + 2))⁻¹))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds (x := N) |>.mul (h11.mul hd11)
  have hmain := (hd1.add ht00).add ht11 |>.add (tendsto_const_nhds (x := M * N) |>.mul hdet)
  have hlim : (0 : ℝ) + 0 + 0 +
      M * N * (1 / (((2 : ℝ) ^ (α + β + 2) * Real.Gamma (β + 1) * Real.Gamma (β + 2)) ^ 2 *
        (β + 1) * (β + 3) * (β + 2) ^ 2)) =
      M * N / (((2 : ℝ) ^ (α + β + 2) * Real.Gamma (β + 1) * Real.Gamma (β + 2)) ^ 2 *
        (β + 1) * (β + 3) * (β + 2) ^ 2) := by ring
  rw [hlim] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr1 : (n : ℝ) ^ (2 * β + 2 * (0 : ℕ) + 2 * (0 : ℕ) + 2) * (n : ℝ) ^ (2 * β + 6) =
      (n : ℝ) ^ (4 * β + 8) := by
    rw [← Real.rpow_add hn_pos]; congr 1; simp; ring
  have hr2 : (n : ℝ) ^ (2 * β + 2 * (1 : ℕ) + 2 * (1 : ℕ) + 2) * (n : ℝ) ^ (2 * β + 2) =
      (n : ℝ) ^ (4 * β + 8) := by
    rw [← Real.rpow_add hn_pos]; congr 1; simp; ring
  rw [sobolevDet_scaledJacobi_eq]
  have hsplit : ((1 + M * jacobiCDKernelDeriv α β n 0 0 (-1) (-1)) *
        (1 + N * jacobiCDKernelDeriv α β n 1 1 (-1) (-1)) -
      M * N * jacobiCDKernelDeriv α β n 1 0 (-1) (-1) ^ 2) / (n : ℝ) ^ (4 * β + 8) =
      1 / (n : ℝ) ^ (4 * β + 8) +
        M * (jacobiCDKernelDeriv α β n 0 0 (-1) (-1) / (n : ℝ) ^ (4 * β + 8)) +
        N * (jacobiCDKernelDeriv α β n 1 1 (-1) (-1) / (n : ℝ) ^ (4 * β + 8)) +
        M * N * ((jacobiCDKernelDeriv α β n 0 0 (-1) (-1) *
            jacobiCDKernelDeriv α β n 1 1 (-1) (-1) -
          jacobiCDKernelDeriv α β n 1 0 (-1) (-1) ^ 2) / (n : ℝ) ^ (4 * β + 8)) := by ring
  rw [hsplit]
  simp only [div_eq_mul_inv, mul_assoc]
  rw [← mul_inv, ← mul_inv, hr1, hr2]

private lemma tendsto_eval_num_div_rpow {α β N : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    Tendsto
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n *
          ((scaledJacobiPoly α β n).eval (-1) *
              (1 + N * jacobiCDKernelDeriv α β n 1 1 (-1) (-1)) -
            N * (scaledJacobiPoly α β n).derivative.eval (-1) *
              jacobiCDKernelDeriv α β n 1 0 (-1) (-1)) /
          (n : ℝ) ^ (-α + 3 * β + 6))
      atTop
      (𝓝 (-N * Real.Gamma (α + 1) /
        ((2 : ℝ) ^ (α + β + 3) * Real.Gamma (β + 1) * Real.Gamma (β + 2) ^ 2 *
          (β + 2) * (β + 3)))) := by
  have hP0 := tendsto_scaledJacobiPoly_iteratedDeriv_neg_one hα hβ 0
  have hP1 := tendsto_scaledJacobiPoly_iteratedDeriv_neg_one hα hβ 1
  have hK11 := tendsto_jacobiCDKernelDeriv_neg_one hα hβ 1 1
  have hK10 := tendsto_jacobiCDKernelDeriv_neg_one hα hβ 1 0
  have hd := tendsto_inv_rpow_nat_zero (show 0 < 2 * β + 6 by linarith)
  have hpart0 : Tendsto (fun n : ℕ ↦
      ((-1 : ℝ) ^ n * (scaledJacobiPoly α β n).eval (-1) /
        (n : ℝ) ^ (-α + β + 2 * (0 : ℕ))) * ((n : ℝ) ^ (2 * β + 6))⁻¹) atTop (𝓝 0) := by
    simpa using hP0.mul hd
  have hpart1 := (hP0.mul (tendsto_const_nhds (x := N) |>.mul hK11)).sub
    ((tendsto_const_nhds (x := N) |>.mul hP1).mul hK10)
  have hcomb := hpart0.add hpart1
  have hlim :
      (0 : ℝ) + (Real.Gamma (α + 1) / ((-2 : ℝ) ^ 0 * Real.Gamma (β + (0 : ℕ) + 1)) *
          (N * ((-1 : ℝ) ^ (1 + 1) / ((2 : ℝ) ^ (α + β + (1 : ℕ) + (1 : ℕ) + 1) *
            (β + (1 : ℕ) + (1 : ℕ) + 1) * Real.Gamma (β + (1 : ℕ) + 1) *
            Real.Gamma (β + (1 : ℕ) + 1)))) -
        N * (Real.Gamma (α + 1) / ((-2 : ℝ) ^ 1 * Real.Gamma (β + (1 : ℕ) + 1))) *
          ((-1 : ℝ) ^ (1 + 0) / ((2 : ℝ) ^ (α + β + (1 : ℕ) + (0 : ℕ) + 1) *
            (β + (1 : ℕ) + (0 : ℕ) + 1) * Real.Gamma (β + (1 : ℕ) + 1) *
            Real.Gamma (β + (0 : ℕ) + 1)))) =
      -N * Real.Gamma (α + 1) /
        ((2 : ℝ) ^ (α + β + 3) * Real.Gamma (β + 1) * Real.Gamma (β + 2) ^ 2 *
          (β + 2) * (β + 3)) := by
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, pow_zero, pow_one]
    rw [show α + β + 1 + 1 + 1 = α + β + 3 by ring,
      show β + 1 + 1 + 1 = β + 3 by ring, show β + 1 + 1 = β + 2 by ring,
      show α + β + 1 + 1 = (α + β + 3) - 1 by ring, Real.rpow_sub two_pos (α + β + 3) 1,
      Real.rpow_one]
    have h2 : (2 : ℝ) ^ (α + β + 3) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hG1 : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : Real.Gamma (β + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hb2 : β + 2 ≠ 0 := by linarith
    have hb3 : β + 3 ≠ 0 := by linarith
    norm_num
    field_simp [h2, hG1, hG2, hb2, hb3]
    ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr1 : (n : ℝ) ^ (-α + β + 2 * (0 : ℕ)) * (n : ℝ) ^ (2 * β + 6) =
      (n : ℝ) ^ (-α + 3 * β + 6) := by rw [← Real.rpow_add hn_pos]; congr 1; simp; ring
  have hr2 : (n : ℝ) ^ (-α + β + 2 * (0 : ℕ)) *
      (n : ℝ) ^ (2 * β + 2 * (1 : ℕ) + 2 * (1 : ℕ) + 2) =
      (n : ℝ) ^ (-α + 3 * β + 6) := by rw [← Real.rpow_add hn_pos]; congr 1; simp; ring
  have hr3 : (n : ℝ) ^ (-α + β + 2 * (1 : ℕ)) *
      (n : ℝ) ^ (2 * β + 2 * (1 : ℕ) + 2 * (0 : ℕ) + 2) =
      (n : ℝ) ^ (-α + 3 * β + 6) := by rw [← Real.rpow_add hn_pos]; congr 1; simp; ring
  have hne1 : (n : ℝ) ^ (-α + β + 2 * (0 : ℕ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hne2 : (n : ℝ) ^ (2 * β + 6) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hne3 : (n : ℝ) ^ (2 * β + 2 * (1 : ℕ) + 2 * (1 : ℕ) + 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hn_pos _).ne'
  have hne4 : (n : ℝ) ^ (-α + β + 2 * (1 : ℕ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hne5 : (n : ℝ) ^ (2 * β + 2 * (1 : ℕ) + 2 * (0 : ℕ) + 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hn_pos _).ne'
  simp only [Function.iterate_zero, Function.iterate_one, id_eq]
  rw [show (-1 : ℝ) ^ n * ((scaledJacobiPoly α β n).eval (-1) *
          (1 + N * jacobiCDKernelDeriv α β n 1 1 (-1) (-1)) -
        N * (scaledJacobiPoly α β n).derivative.eval (-1) *
          jacobiCDKernelDeriv α β n 1 0 (-1) (-1)) / (n : ℝ) ^ (-α + 3 * β + 6) =
      (-1 : ℝ) ^ n * (scaledJacobiPoly α β n).eval (-1) / (n : ℝ) ^ (-α + 3 * β + 6) +
        ((-1 : ℝ) ^ n * (scaledJacobiPoly α β n).eval (-1) *
            (N * jacobiCDKernelDeriv α β n 1 1 (-1) (-1)) / (n : ℝ) ^ (-α + 3 * β + 6) -
          N * ((-1 : ℝ) ^ n * (scaledJacobiPoly α β n).derivative.eval (-1)) *
            jacobiCDKernelDeriv α β n 1 0 (-1) (-1) / (n : ℝ) ^ (-α + 3 * β + 6)) by ring]
  congr 1
  · rw [← hr1]; field_simp [hne1, hne2]
  · congr 1
    · rw [← hr2]; field_simp [hne1, hne3]
    · rw [← hr3]; field_simp [hne4, hne5]

private lemma tendsto_deriv_num_div_rpow {α β M : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    Tendsto
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n *
          ((1 + M * jacobiCDKernelDeriv α β n 0 0 (-1) (-1)) *
              (scaledJacobiPoly α β n).derivative.eval (-1) -
            M * jacobiCDKernelDeriv α β n 1 0 (-1) (-1) *
              (scaledJacobiPoly α β n).eval (-1)) /
          (n : ℝ) ^ (-α + 3 * β + 4))
      atTop
      (𝓝 (-M * Real.Gamma (α + 1) /
        ((2 : ℝ) ^ (α + β + 2) * Real.Gamma (β + 1) ^ 2 * Real.Gamma (β + 2) *
          (β + 1) * (β + 2)))) := by
  have hP0 := tendsto_scaledJacobiPoly_iteratedDeriv_neg_one hα hβ 0
  have hP1 := tendsto_scaledJacobiPoly_iteratedDeriv_neg_one hα hβ 1
  have hK00 := tendsto_jacobiCDKernelDeriv_neg_one hα hβ 0 0
  have hK10 := tendsto_jacobiCDKernelDeriv_neg_one hα hβ 1 0
  have hd := tendsto_inv_rpow_nat_zero (show 0 < 2 * β + 2 by linarith)
  have hpart0 : Tendsto (fun n : ℕ ↦
      ((-1 : ℝ) ^ n * (scaledJacobiPoly α β n).derivative.eval (-1) /
        (n : ℝ) ^ (-α + β + 2 * (1 : ℕ))) * ((n : ℝ) ^ (2 * β + 2))⁻¹) atTop (𝓝 0) := by
    simpa using hP1.mul hd
  have hpart1 := ((tendsto_const_nhds (x := M) |>.mul hK00).mul hP1).sub
    ((tendsto_const_nhds (x := M) |>.mul hK10).mul hP0)
  have hcomb := hpart0.add hpart1
  have hlim :
      (0 : ℝ) + (M * ((-1 : ℝ) ^ (0 + 0) / ((2 : ℝ) ^ (α + β + (0 : ℕ) + (0 : ℕ) + 1) *
            (β + (0 : ℕ) + (0 : ℕ) + 1) * Real.Gamma (β + (0 : ℕ) + 1) *
            Real.Gamma (β + (0 : ℕ) + 1))) *
          (Real.Gamma (α + 1) / ((-2 : ℝ) ^ 1 * Real.Gamma (β + (1 : ℕ) + 1))) -
        M * ((-1 : ℝ) ^ (1 + 0) / ((2 : ℝ) ^ (α + β + (1 : ℕ) + (0 : ℕ) + 1) *
            (β + (1 : ℕ) + (0 : ℕ) + 1) * Real.Gamma (β + (1 : ℕ) + 1) *
            Real.Gamma (β + (0 : ℕ) + 1))) *
          (Real.Gamma (α + 1) / ((-2 : ℝ) ^ 0 * Real.Gamma (β + (0 : ℕ) + 1)))) =
      -M * Real.Gamma (α + 1) /
        ((2 : ℝ) ^ (α + β + 2) * Real.Gamma (β + 1) ^ 2 * Real.Gamma (β + 2) *
          (β + 1) * (β + 2)) := by
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, pow_zero, pow_one]
    rw [show α + β + 1 + 1 = α + β + 2 by ring, show β + 1 + 1 = β + 2 by ring,
      show α + β + 1 = (α + β + 2) - 1 by ring, Real.rpow_sub two_pos (α + β + 2) 1,
      Real.rpow_one]
    have h2 : (2 : ℝ) ^ (α + β + 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hG1 : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : Real.Gamma (β + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hb1 : β + 1 ≠ 0 := by linarith
    have hb2 : β + 2 ≠ 0 := by linarith
    norm_num
    field_simp [h2, hG1, hG2, hb1, hb2]
    ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr1 : (n : ℝ) ^ (-α + β + 2 * (1 : ℕ)) * (n : ℝ) ^ (2 * β + 2) =
      (n : ℝ) ^ (-α + 3 * β + 4) := by rw [← Real.rpow_add hn_pos]; congr 1; simp; ring
  have hr2 : (n : ℝ) ^ (2 * β + 2 * (0 : ℕ) + 2 * (0 : ℕ) + 2) *
      (n : ℝ) ^ (-α + β + 2 * (1 : ℕ)) =
      (n : ℝ) ^ (-α + 3 * β + 4) := by rw [← Real.rpow_add hn_pos]; congr 1; simp; ring
  have hr3 : (n : ℝ) ^ (2 * β + 2 * (1 : ℕ) + 2 * (0 : ℕ) + 2) *
      (n : ℝ) ^ (-α + β + 2 * (0 : ℕ)) =
      (n : ℝ) ^ (-α + 3 * β + 4) := by rw [← Real.rpow_add hn_pos]; congr 1; simp; ring
  have hne1 : (n : ℝ) ^ (-α + β + 2 * (1 : ℕ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hne2 : (n : ℝ) ^ (2 * β + 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hne3 : (n : ℝ) ^ (2 * β + 2 * (0 : ℕ) + 2 * (0 : ℕ) + 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hn_pos _).ne'
  have hne4 : (n : ℝ) ^ (2 * β + 2 * (1 : ℕ) + 2 * (0 : ℕ) + 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hn_pos _).ne'
  have hne5 : (n : ℝ) ^ (-α + β + 2 * (0 : ℕ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  simp only [Function.iterate_zero, Function.iterate_one, id_eq]
  rw [show (-1 : ℝ) ^ n * ((1 + M * jacobiCDKernelDeriv α β n 0 0 (-1) (-1)) *
          (scaledJacobiPoly α β n).derivative.eval (-1) -
        M * jacobiCDKernelDeriv α β n 1 0 (-1) (-1) * (scaledJacobiPoly α β n).eval (-1)) /
        (n : ℝ) ^ (-α + 3 * β + 4) =
      (-1 : ℝ) ^ n * (scaledJacobiPoly α β n).derivative.eval (-1) / (n : ℝ) ^ (-α + 3 * β + 4) +
        (M * jacobiCDKernelDeriv α β n 0 0 (-1) (-1) *
            ((-1 : ℝ) ^ n * (scaledJacobiPoly α β n).derivative.eval (-1)) /
            (n : ℝ) ^ (-α + 3 * β + 4) -
          M * jacobiCDKernelDeriv α β n 1 0 (-1) (-1) *
            ((-1 : ℝ) ^ n * (scaledJacobiPoly α β n).eval (-1)) /
            (n : ℝ) ^ (-α + 3 * β + 4)) by ring]
  congr 1
  · rw [← hr1]; field_simp [hne1, hne2]
  · congr 1
    · rw [← hr2]; field_simp [hne3, hne1]
    · rw [← hr3]; field_simp [hne4, hne5]

/-! ### Derivative ratio asymptotics and boundary-regime sharpness -/

/-- Large-degree limit of the `j`-th derivative ratio at `x = -1` for scaled Sobolev–Jacobi
polynomials: for `-1 < α`, `-1 < β`, `0 < M`, `0 < N`, and every `j : ℕ`,
`(scaledSobolevJacobiPoly α β M N n)^{(j)}(-1) / (scaledJacobiPoly α β n)^{(j)}(-1) →
  j * (j - 1) / ((β + j + 1) * (β + j + 2))` as `n → ∞`, independent of `α, M, N`. -/
theorem tendsto_scaledSobolevJacobiPoly_deriv_ratio {α β M N : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hM : 0 < M) (hN : 0 < N) (j : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (Polynomial.derivative^[j] (scaledSobolevJacobiPoly α β M N n)).eval (-1) /
          (Polynomial.derivative^[j] (scaledJacobiPoly α β n)).eval (-1))
      atTop
      (𝓝 ((j : ℝ) * ((j : ℝ) - 1) / ((β + (j : ℝ) + 1) * (β + (j : ℝ) + 2)))) := by
  have hD := tendsto_sobolevDet_div_rpow (M := M) (N := N) hα hβ
  have hPj := tendsto_scaledJacobiPoly_iteratedDeriv_neg_one hα hβ j
  have hE := tendsto_eval_num_div_rpow (N := N) hα hβ
  have hF := tendsto_deriv_num_div_rpow (M := M) hα hβ
  have hK0j := tendsto_jacobiCDKernelDeriv_neg_one hα hβ 0 j
  have hK1j := tendsto_jacobiCDKernelDeriv_neg_one hα hβ 1 j
  have h2αβ2 : (2 : ℝ) ^ (α + β + 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hGα : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG1 : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (β + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGj : Real.Gamma (β + (j : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
  have hb1 : β + 1 ≠ 0 := by linarith
  have hb2 : β + 2 ≠ 0 := by linarith
  have hb3 : β + 3 ≠ 0 := by linarith
  have hbj1 : β + (j : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hbj2 : β + (j : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hm2j : (-2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have hDlim_ne :
      M * N / (((2 : ℝ) ^ (α + β + 2) * Real.Gamma (β + 1) * Real.Gamma (β + 2)) ^ 2 *
          (β + 1) * (β + 3) * (β + 2) ^ 2) *
        (Real.Gamma (α + 1) / ((-2 : ℝ) ^ j * Real.Gamma (β + (j : ℝ) + 1))) ≠ 0 := by
    refine mul_ne_zero (div_ne_zero (mul_ne_zero hM.ne' hN.ne') ?_)
      (div_ne_zero hGα (mul_ne_zero hm2j hGj))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero
      (mul_ne_zero h2αβ2 hG1) hG2)) hb1) hb3) (pow_ne_zero 2 hb2)
  have hterm1 := ((tendsto_const_nhds (x := M) |>.mul hE).mul hK0j).div (hD.mul hPj) hDlim_ne
  have hterm2 := ((tendsto_const_nhds (x := N) |>.mul hF).mul hK1j).div (hD.mul hPj) hDlim_ne
  have hlim1 :
      M * (-N * Real.Gamma (α + 1) / ((2 : ℝ) ^ (α + β + 3) * Real.Gamma (β + 1) *
            Real.Gamma (β + 2) ^ 2 * (β + 2) * (β + 3))) *
          ((-1 : ℝ) ^ (0 + j) / ((2 : ℝ) ^ (α + β + (0 : ℕ) + (j : ℝ) + 1) *
            (β + (0 : ℕ) + (j : ℝ) + 1) * Real.Gamma (β + (0 : ℕ) + 1) *
            Real.Gamma (β + (j : ℝ) + 1))) /
        (M * N / (((2 : ℝ) ^ (α + β + 2) * Real.Gamma (β + 1) * Real.Gamma (β + 2)) ^ 2 *
            (β + 1) * (β + 3) * (β + 2) ^ 2) *
          (Real.Gamma (α + 1) / ((-2 : ℝ) ^ j * Real.Gamma (β + (j : ℝ) + 1)))) =
      -((β + 1) * (β + 2)) / (β + (j : ℝ) + 1) := by
    simp only [Nat.cast_zero, zero_add, add_zero]
    have hneg2 : (-2 : ℝ) ^ j = (-1 : ℝ) ^ j * (2 : ℝ) ^ j := by rw [← mul_pow]; norm_num
    have hpowA : (2 : ℝ) ^ (α + β + 3) = (2 : ℝ) ^ (α + β + 2) * 2 := by
      rw [show α + β + 3 = (α + β + 2) + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]
    have hpowB : (2 : ℝ) ^ (α + β + (j : ℝ) + 1) = (2 : ℝ) ^ (α + β + 2) * (2 : ℝ) ^ j / 2 := by
      rw [show α + β + (j : ℝ) + 1 = (α + β + 2) + (j : ℝ) - 1 by ring,
        Real.rpow_sub two_pos, Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_one]
    have hsq1 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow]
    have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
    have hm1j : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    rw [hneg2, hpowA, hpowB]
    field_simp [hM.ne', hN.ne', h2αβ2, hGα, hG1, hG2, hGj, hb1, hb2, hb3, hbj1, h2j, hm1j]
    simp [hsq1]
  have hlim2 :
      N * (-M * Real.Gamma (α + 1) / ((2 : ℝ) ^ (α + β + 2) * Real.Gamma (β + 1) ^ 2 *
            Real.Gamma (β + 2) * (β + 1) * (β + 2))) *
          ((-1 : ℝ) ^ (1 + j) / ((2 : ℝ) ^ (α + β + (1 : ℕ) + (j : ℝ) + 1) *
            (β + (1 : ℕ) + (j : ℝ) + 1) * Real.Gamma (β + (1 : ℕ) + 1) *
            Real.Gamma (β + (j : ℝ) + 1))) /
        (M * N / (((2 : ℝ) ^ (α + β + 2) * Real.Gamma (β + 1) * Real.Gamma (β + 2)) ^ 2 *
            (β + 1) * (β + 3) * (β + 2) ^ 2) *
          (Real.Gamma (α + 1) / ((-2 : ℝ) ^ j * Real.Gamma (β + (j : ℝ) + 1)))) =
      (β + 2) * (β + 3) / (β + (j : ℝ) + 2) := by
    simp only [Nat.cast_one]
    have hneg2 : (-2 : ℝ) ^ j = (-1 : ℝ) ^ j * (2 : ℝ) ^ j := by rw [← mul_pow]; norm_num
    have hpowC : (2 : ℝ) ^ (α + β + 1 + (j : ℝ) + 1) = (2 : ℝ) ^ (α + β + 2) * (2 : ℝ) ^ j := by
      rw [show α + β + 1 + (j : ℝ) + 1 = (α + β + 2) + (j : ℝ) by ring,
        Real.rpow_add two_pos, Real.rpow_natCast]
    have hsign : (-1 : ℝ) ^ (1 + j) = -((-1 : ℝ) ^ j) := by rw [pow_add, pow_one]; ring
    have hsq1 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow]
    have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
    have hm1j : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    rw [hneg2, hpowC, hsign, show β + 1 + (j : ℝ) + 1 = β + (j : ℝ) + 2 by ring,
      show β + 1 + 1 = β + 2 by ring]
    field_simp [hM.ne', hN.ne', h2αβ2, hGα, hG1, hG2, hGj, hb1, hb2, hb3, hbj2, h2j, hm1j]
    simp [hsq1]
  rw [hlim1] at hterm1
  rw [hlim2] at hterm2
  have hcomb := (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hterm1).sub hterm2
  have hfinal : (1 : ℝ) - -((β + 1) * (β + 2)) / (β + (j : ℝ) + 1) -
      (β + 2) * (β + 3) / (β + (j : ℝ) + 2) =
      (j : ℝ) * ((j : ℝ) - 1) / ((β + (j : ℝ) + 1) * (β + (j : ℝ) + 2)) := by
    field_simp [hbj1, hbj2]; ring
  rw [hfinal] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (max j 1)] with n hn
  have hjn : j ≤ n := (le_max_left j 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right j 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [scaledSobolevJacobiPoly_deriv_ratio_eq hα hβ hM.le hN.le hjn]
  have hne_s : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hne_D : sobolevDet (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n ≠ 0 :=
    sobolevDet_ne_zero hM.le hN.le n
  have hne_Pj : (Polynomial.derivative^[j] (scaledJacobiPoly α β n)).eval (-1) ≠ 0 :=
    eval_neg_one_iterate_derivative_scaledJacobiPoly_ne_zero hα hβ hjn
  have hp1 : (n : ℝ) ^ (4 * β + 8) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hp2 : (n : ℝ) ^ (-α + β + 2 * (j : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hp3 : (n : ℝ) ^ (-α + 3 * β + 6) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hp4 : (n : ℝ) ^ (2 * β + 2 * (0 : ℕ) + 2 * (j : ℝ) + 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hn_pos _).ne'
  have hp5 : (n : ℝ) ^ (-α + 3 * β + 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hp6 : (n : ℝ) ^ (2 * β + 2 * (1 : ℕ) + 2 * (j : ℝ) + 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hn_pos _).ne'
  dsimp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply]
  congr 1
  · congr 1
    field_simp [hne_s, hne_D, hne_Pj, hp1, hp2, hp3, hp4]
    have hpowL : (n : ℝ) ^ (β * 4 + 8) * (n : ℝ) ^ (-α + β + 2 * (j : ℝ)) =
        (n : ℝ) ^ (-α + 5 * β + 2 * (j : ℝ) + 8) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hpowR : (n : ℝ) ^ (-α + 3 * β + 6) * (n : ℝ) ^ (2 * (β + (0 : ℕ) + (j : ℝ) + 1)) =
        (n : ℝ) ^ (-α + 5 * β + 2 * (j : ℝ) + 8) := by
      rw [← Real.rpow_add hn_pos]; congr 1; simp; ring
    set A := (scaledJacobiPoly α β n).eval (-1) *
        (1 + N * jacobiCDKernelDeriv α β n 1 1 (-1) (-1)) -
      N * (scaledJacobiPoly α β n).derivative.eval (-1) * jacobiCDKernelDeriv α β n 1 0 (-1) (-1)
    set K := jacobiCDKernelDeriv α β n 0 j (-1) (-1)
    calc A * K * (n : ℝ) ^ (β * 4 + 8) * (n : ℝ) ^ (-α + β + 2 * (j : ℝ))
        = A * K * ((n : ℝ) ^ (β * 4 + 8) * (n : ℝ) ^ (-α + β + 2 * (j : ℝ))) := by ring
      _ = A * K * ((n : ℝ) ^ (-α + 3 * β + 6) *
            (n : ℝ) ^ (2 * (β + (0 : ℕ) + (j : ℝ) + 1))) := by rw [hpowL, hpowR]
      _ = A * (n : ℝ) ^ (-α + 3 * β + 6) * K *
            (n : ℝ) ^ (2 * (β + (0 : ℕ) + (j : ℝ) + 1)) := by ring
  · field_simp [hne_s, hne_D, hne_Pj, hp1, hp2, hp5, hp6]
    have hpowL : (n : ℝ) ^ (β * 4 + 8) * (n : ℝ) ^ (-α + β + 2 * (j : ℝ)) =
        (n : ℝ) ^ (-α + 5 * β + 2 * (j : ℝ) + 8) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hpowR : (n : ℝ) ^ (-α + 3 * β + 4) * (n : ℝ) ^ (2 * (β + (1 : ℕ) + (j : ℝ) + 1)) =
        (n : ℝ) ^ (-α + 5 * β + 2 * (j : ℝ) + 8) := by
      rw [← Real.rpow_add hn_pos]; congr 1; simp; ring
    set B := (1 + M * jacobiCDKernelDeriv α β n 0 0 (-1) (-1)) *
        (scaledJacobiPoly α β n).derivative.eval (-1) -
      M * jacobiCDKernelDeriv α β n 1 0 (-1) (-1) * (scaledJacobiPoly α β n).eval (-1)
    set K := jacobiCDKernelDeriv α β n 1 j (-1) (-1)
    calc B * K * (n : ℝ) ^ (β * 4 + 8) * (n : ℝ) ^ (-α + β + 2 * (j : ℝ))
        = B * K * ((n : ℝ) ^ (β * 4 + 8) * (n : ℝ) ^ (-α + β + 2 * (j : ℝ))) := by ring
      _ = B * K * ((n : ℝ) ^ (-α + 3 * β + 4) *
            (n : ℝ) ^ (2 * (β + (1 : ℕ) + (j : ℝ) + 1))) := by rw [hpowL, hpowR]
      _ = B * (n : ℝ) ^ (-α + 3 * β + 4) * K *
            (n : ℝ) ^ (2 * (β + (1 : ℕ) + (j : ℝ) + 1)) := by ring

/-- Analytic `iteratedDeriv` formulation of the `j`-th derivative ratio limit at `x = -1`:
for `-1 < α`, `-1 < β`, `0 < M`, `0 < N`, and `j : ℕ`,
`iteratedDeriv j (scaledSobolevJacobiPoly α β M N n).eval (-1) /
  iteratedDeriv j (scaledJacobiPoly α β n).eval (-1) →
  j * (j - 1) / ((β + j + 1) * (β + j + 2))` as `n → ∞`. -/
theorem tendsto_iteratedDeriv_scaledSobolevJacobiPoly_ratio {α β M N : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hM : 0 < M) (hN : 0 < N) (j : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        iteratedDeriv j (fun x : ℝ ↦ (scaledSobolevJacobiPoly α β M N n).eval x) (-1) /
          iteratedDeriv j (fun x : ℝ ↦ (scaledJacobiPoly α β n).eval x) (-1))
      atTop
      (𝓝 ((j : ℝ) * ((j : ℝ) - 1) / ((β + (j : ℝ) + 1) * (β + (j : ℝ) + 2)))) := by
  simp_rw [iteratedDeriv_eval_eq_eval_iterate_derivative]
  exact tendsto_scaledSobolevJacobiPoly_deriv_ratio hα hβ hM hN j

/-- Large-degree limit of the `j`-th derivative ratio at `x = -1` for monic Sobolev–Jacobi
polynomials: for `-1 < α`, `-1 < β`, `0 < M`, `0 < N`, and `j : ℕ`,
`(monicSobolevJacobiPoly α β M N n)^{(j)}(-1) / (monicJacobiPoly α β n)^{(j)}(-1) →
  j * (j - 1) / ((β + j + 1) * (β + j + 2))` as `n → ∞`. -/
theorem tendsto_monicSobolevJacobiPoly_deriv_ratio {α β M N : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hM : 0 < M) (hN : 0 < N) (j : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (Polynomial.derivative^[j] (monicSobolevJacobiPoly α β M N n)).eval (-1) /
          (Polynomial.derivative^[j] (monicJacobiPoly α β n)).eval (-1))
      atTop
      (𝓝 ((j : ℝ) * ((j : ℝ) - 1) / ((β + (j : ℝ) + 1) * (β + (j : ℝ) + 2)))) := by
  simp_rw [monicSobolevJacobiPoly_deriv_ratio_eq_scaled hα hβ M N j]
  exact tendsto_scaledSobolevJacobiPoly_deriv_ratio hα hβ hM hN j

/-- Boundary-regime sharpness (`M > 0, N = 0`): when only the point-mass perturbation is active,
the `j`-th derivative ratio at `-1` converges to `j / (β + j + 1)`. -/
theorem tendsto_scaledSobolevJacobiPoly_deriv_ratio_zero_right {α β M : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hM : 0 < M) (j : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (Polynomial.derivative^[j] (scaledSobolevJacobiPoly α β M 0 n)).eval (-1) /
          (Polynomial.derivative^[j] (scaledJacobiPoly α β n)).eval (-1))
      atTop (𝓝 ((j : ℝ) / (β + (j : ℝ) + 1))) := by
  have hP0 := tendsto_scaledJacobiPoly_iteratedDeriv_neg_one hα hβ 0
  have hPj := tendsto_scaledJacobiPoly_iteratedDeriv_neg_one hα hβ j
  have hK00 := tendsto_jacobiCDKernelDeriv_neg_one hα hβ 0 0
  have hK0j := tendsto_jacobiCDKernelDeriv_neg_one hα hβ 0 j
  have hd := tendsto_one_div_rpow_nat_zero (show 0 < 2 * β + 2 by linarith)
  have hD : Tendsto (fun n : ℕ ↦ (1 + M * jacobiCDKernelDeriv α β n 0 0 (-1) (-1)) /
      (n : ℝ) ^ (2 * β + 2)) atTop
      (𝓝 (M * ((-1 : ℝ) ^ (0 + 0) / ((2 : ℝ) ^ (α + β + (0 : ℕ) + (0 : ℕ) + 1) *
        (β + (0 : ℕ) + (0 : ℕ) + 1) * Real.Gamma (β + (0 : ℕ) + 1) *
        Real.Gamma (β + (0 : ℕ) + 1))))) := by
    have h := hd.add (tendsto_const_nhds (x := M) |>.mul hK00)
    rw [zero_add] at h
    exact h.congr fun n ↦ by simp [add_div, mul_div_assoc]
  have h2αβ1 : (2 : ℝ) ^ (α + β + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hGα : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG1 : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGj : Real.Gamma (β + (j : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
  have hb1 : β + 1 ≠ 0 := by linarith
  have hbj1 : β + (j : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hm2j : (-2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have hDlim_ne :
      M * ((-1 : ℝ) ^ (0 + 0) / ((2 : ℝ) ^ (α + β + (0 : ℕ) + (0 : ℕ) + 1) *
          (β + (0 : ℕ) + (0 : ℕ) + 1) * Real.Gamma (β + (0 : ℕ) + 1) *
          Real.Gamma (β + (0 : ℕ) + 1))) *
        (Real.Gamma (α + 1) / ((-2 : ℝ) ^ j * Real.Gamma (β + (j : ℝ) + 1))) ≠ 0 := by
    simp only [Nat.cast_zero, add_zero, pow_zero]
    exact mul_ne_zero (mul_ne_zero hM.ne' (div_ne_zero one_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero h2αβ1 hb1) hG1) hG1))) (div_ne_zero hGα (mul_ne_zero hm2j hGj))
  have hterm := ((tendsto_const_nhds (x := M) |>.mul hP0).mul hK0j).div (hD.mul hPj) hDlim_ne
  have hlim :
      M * (Real.Gamma (α + 1) / ((-2 : ℝ) ^ 0 * Real.Gamma (β + (0 : ℕ) + 1))) *
          ((-1 : ℝ) ^ (0 + j) / ((2 : ℝ) ^ (α + β + (0 : ℕ) + (j : ℝ) + 1) *
            (β + (0 : ℕ) + (j : ℝ) + 1) * Real.Gamma (β + (0 : ℕ) + 1) *
            Real.Gamma (β + (j : ℝ) + 1))) /
        (M * ((-1 : ℝ) ^ (0 + 0) / ((2 : ℝ) ^ (α + β + (0 : ℕ) + (0 : ℕ) + 1) *
            (β + (0 : ℕ) + (0 : ℕ) + 1) * Real.Gamma (β + (0 : ℕ) + 1) *
            Real.Gamma (β + (0 : ℕ) + 1))) *
          (Real.Gamma (α + 1) / ((-2 : ℝ) ^ j * Real.Gamma (β + (j : ℝ) + 1)))) =
      (β + 1) / (β + (j : ℝ) + 1) := by
    simp only [Nat.cast_zero, zero_add, add_zero, pow_zero]
    have hneg2 : (-2 : ℝ) ^ j = (-1 : ℝ) ^ j * (2 : ℝ) ^ j := by rw [← mul_pow]; norm_num
    have hpow : (2 : ℝ) ^ (α + β + (j : ℝ) + 1) = (2 : ℝ) ^ (α + β + 1) * (2 : ℝ) ^ j := by
      rw [show α + β + (j : ℝ) + 1 = (α + β + 1) + (j : ℝ) by ring,
        Real.rpow_add two_pos, Real.rpow_natCast]
    have hsq1 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow]
    have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
    have hm1j : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    rw [hneg2, hpow]
    field_simp [hM.ne', h2αβ1, hGα, hG1, hGj, hb1, hbj1, h2j, hm1j]
    simp [hsq1]
  rw [hlim] at hterm
  have hcomb := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hterm
  have hfinal : (1 : ℝ) - (β + 1) / (β + (j : ℝ) + 1) = (j : ℝ) / (β + (j : ℝ) + 1) := by
    field_simp [hbj1]; ring
  rw [hfinal] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (max j 1)] with n hn
  have hjn : j ≤ n := (le_max_left j 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right j 1).trans hn)
  rw [scaledSobolevJacobiPoly_deriv_ratio_eq hα hβ hM.le le_rfl hjn]
  simp only [zero_mul, mul_zero, add_zero, sub_zero, mul_one, zero_div, sobolevDet_scaledJacobi_eq]
  have hne_s : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hne_D : 1 + M * jacobiCDKernelDeriv α β n 0 0 (-1) (-1) ≠ 0 := by
    have h0 := jacobiCDKernelDeriv_diag_nonneg hα hβ n 0 (-1); nlinarith
  have hne_Pj : (Polynomial.derivative^[j] (scaledJacobiPoly α β n)).eval (-1) ≠ 0 :=
    eval_neg_one_iterate_derivative_scaledJacobiPoly_ne_zero hα hβ hjn
  have hp1 : (n : ℝ) ^ (-α + β + 2 * (0 : ℕ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hp2 : (n : ℝ) ^ (2 * β + 2 * (0 : ℕ) + 2 * (j : ℝ) + 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hn_pos _).ne'
  have hp3 : (n : ℝ) ^ (2 * β + 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hp4 : (n : ℝ) ^ (-α + β + 2 * (j : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  dsimp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply]
  congr 1
  simp only [Function.iterate_zero, id_eq]
  field_simp [hne_s, hne_D, hne_Pj, hp1, hp2, hp3, hp4]
  have hpowL : (n : ℝ) ^ (2 * (β + 1)) * (n : ℝ) ^ (-α + β + 2 * (j : ℝ)) =
      (n : ℝ) ^ (-α + 3 * β + 2 * (j : ℝ) + 2) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hpowR : (n : ℝ) ^ (-α + β + 2 * (0 : ℕ)) *
      (n : ℝ) ^ (2 * (β + (0 : ℕ) + (j : ℝ) + 1)) =
      (n : ℝ) ^ (-α + 3 * β + 2 * (j : ℝ) + 2) := by
    rw [← Real.rpow_add hn_pos]; congr 1; simp; ring
  set A := (scaledJacobiPoly α β n).eval (-1)
  set K := jacobiCDKernelDeriv α β n 0 j (-1) (-1)
  calc A * K * (n : ℝ) ^ (2 * (β + 1)) * (n : ℝ) ^ (-α + β + 2 * (j : ℝ))
      = A * K * ((n : ℝ) ^ (2 * (β + 1)) * (n : ℝ) ^ (-α + β + 2 * (j : ℝ))) := by ring
    _ = A * K * ((n : ℝ) ^ (-α + β + 2 * (0 : ℕ)) *
          (n : ℝ) ^ (2 * (β + (0 : ℕ) + (j : ℝ) + 1))) := by rw [hpowL, hpowR]
    _ = A * (n : ℝ) ^ (-α + β + 2 * (0 : ℕ)) * K *
          (n : ℝ) ^ (2 * (β + (0 : ℕ) + (j : ℝ) + 1)) := by ring

/-- Boundary-regime sharpness (`M = 0, N > 0`): when only the derivative perturbation is active,
the `j`-th derivative ratio at `-1` converges to `(j - 1) / (β + j + 2)`. -/
theorem tendsto_scaledSobolevJacobiPoly_deriv_ratio_zero_left {α β N : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hN : 0 < N) (j : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (Polynomial.derivative^[j] (scaledSobolevJacobiPoly α β 0 N n)).eval (-1) /
          (Polynomial.derivative^[j] (scaledJacobiPoly α β n)).eval (-1))
      atTop (𝓝 (((j : ℝ) - 1) / (β + (j : ℝ) + 2))) := by
  have hP1 := tendsto_scaledJacobiPoly_iteratedDeriv_neg_one hα hβ 1
  have hPj := tendsto_scaledJacobiPoly_iteratedDeriv_neg_one hα hβ j
  have hK11 := tendsto_jacobiCDKernelDeriv_neg_one hα hβ 1 1
  have hK1j := tendsto_jacobiCDKernelDeriv_neg_one hα hβ 1 j
  have hd := tendsto_one_div_rpow_nat_zero (show 0 < 2 * β + 6 by linarith)
  have hD : Tendsto (fun n : ℕ ↦ (1 + N * jacobiCDKernelDeriv α β n 1 1 (-1) (-1)) /
      (n : ℝ) ^ (2 * β + 6)) atTop
      (𝓝 (N * ((-1 : ℝ) ^ (1 + 1) / ((2 : ℝ) ^ (α + β + (1 : ℕ) + (1 : ℕ) + 1) *
        (β + (1 : ℕ) + (1 : ℕ) + 1) * Real.Gamma (β + (1 : ℕ) + 1) *
        Real.Gamma (β + (1 : ℕ) + 1))))) := by
    have h := hd.add (tendsto_const_nhds (x := N) |>.mul hK11)
    rw [zero_add] at h
    exact h.congr fun n ↦ by
      have hexp : 2 * β + 2 * ((1 : ℕ) : ℝ) + 2 * ((1 : ℕ) : ℝ) + 2 = 2 * β + 6 := by
        norm_num; ring
      rw [hexp, add_div, mul_div_assoc]
  have h2αβ3 : (2 : ℝ) ^ (α + β + 3) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hGα : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (β + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGj : Real.Gamma (β + (j : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
  have hb3 : β + 3 ≠ 0 := by linarith
  have hbj2 : β + (j : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hm2j : (-2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have hDlim_ne :
      N * ((-1 : ℝ) ^ (1 + 1) / ((2 : ℝ) ^ (α + β + (1 : ℕ) + (1 : ℕ) + 1) *
          (β + (1 : ℕ) + (1 : ℕ) + 1) * Real.Gamma (β + (1 : ℕ) + 1) *
          Real.Gamma (β + (1 : ℕ) + 1))) *
        (Real.Gamma (α + 1) / ((-2 : ℝ) ^ j * Real.Gamma (β + (j : ℝ) + 1))) ≠ 0 := by
    simp only [Nat.cast_one]
    rw [show α + β + 1 + 1 + 1 = α + β + 3 by ring, show β + 1 + 1 + 1 = β + 3 by ring,
      show β + 1 + 1 = β + 2 by ring]
    exact mul_ne_zero (mul_ne_zero hN.ne' (div_ne_zero (by norm_num) (mul_ne_zero
      (mul_ne_zero (mul_ne_zero h2αβ3 hb3) hG2) hG2))) (div_ne_zero hGα (mul_ne_zero hm2j hGj))
  have hterm := ((tendsto_const_nhds (x := N) |>.mul hP1).mul hK1j).div (hD.mul hPj) hDlim_ne
  have hlim :
      N * (Real.Gamma (α + 1) / ((-2 : ℝ) ^ 1 * Real.Gamma (β + (1 : ℕ) + 1))) *
          ((-1 : ℝ) ^ (1 + j) / ((2 : ℝ) ^ (α + β + (1 : ℕ) + (j : ℝ) + 1) *
            (β + (1 : ℕ) + (j : ℝ) + 1) * Real.Gamma (β + (1 : ℕ) + 1) *
            Real.Gamma (β + (j : ℝ) + 1))) /
        (N * ((-1 : ℝ) ^ (1 + 1) / ((2 : ℝ) ^ (α + β + (1 : ℕ) + (1 : ℕ) + 1) *
            (β + (1 : ℕ) + (1 : ℕ) + 1) * Real.Gamma (β + (1 : ℕ) + 1) *
            Real.Gamma (β + (1 : ℕ) + 1))) *
          (Real.Gamma (α + 1) / ((-2 : ℝ) ^ j * Real.Gamma (β + (j : ℝ) + 1)))) =
      (β + 3) / (β + (j : ℝ) + 2) := by
    simp only [Nat.cast_one, pow_one]
    have hneg2 : (-2 : ℝ) ^ j = (-1 : ℝ) ^ j * (2 : ℝ) ^ j := by rw [← mul_pow]; norm_num
    have hpow : (2 : ℝ) ^ (α + β + 1 + (j : ℝ) + 1) =
        (2 : ℝ) ^ (α + β + 3) * (2 : ℝ) ^ j / 2 := by
      rw [show α + β + 1 + (j : ℝ) + 1 = (α + β + 3) + (j : ℝ) - 1 by ring,
        Real.rpow_sub two_pos, Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_one]
    have hsign : (-1 : ℝ) ^ (1 + j) = -((-1 : ℝ) ^ j) := by rw [pow_add, pow_one]; ring
    have hsq1 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow]
    have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
    have hm1j : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    rw [hneg2, hpow, hsign, show α + β + 1 + 1 + 1 = α + β + 3 by ring,
      show β + 1 + 1 + 1 = β + 3 by ring, show β + 1 + 1 = β + 2 by ring,
      show β + 1 + (j : ℝ) + 1 = β + (j : ℝ) + 2 by ring]
    norm_num
    field_simp [hN.ne', h2αβ3, hGα, hG2, hGj, hb3, hbj2, h2j, hm1j]
    simp [hsq1]
  rw [hlim] at hterm
  have hcomb := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hterm
  have hfinal : (1 : ℝ) - (β + 3) / (β + (j : ℝ) + 2) = ((j : ℝ) - 1) / (β + (j : ℝ) + 2) := by
    field_simp [hbj2]; ring
  rw [hfinal] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (max j 1)] with n hn
  have hjn : j ≤ n := (le_max_left j 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right j 1).trans hn)
  rw [scaledSobolevJacobiPoly_deriv_ratio_eq hα hβ le_rfl hN.le hjn]
  simp only [zero_mul, add_zero, sub_zero, one_mul, zero_div, sobolevDet_scaledJacobi_eq]
  have hne_s : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hne_D : 1 + N * jacobiCDKernelDeriv α β n 1 1 (-1) (-1) ≠ 0 := by
    have h1 := jacobiCDKernelDeriv_diag_nonneg hα hβ n 1 (-1); nlinarith
  have hne_Pj : (Polynomial.derivative^[j] (scaledJacobiPoly α β n)).eval (-1) ≠ 0 :=
    eval_neg_one_iterate_derivative_scaledJacobiPoly_ne_zero hα hβ hjn
  have hp1 : (n : ℝ) ^ (-α + β + 2 * (1 : ℕ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hp2 : (n : ℝ) ^ (2 * β + 2 * (1 : ℕ) + 2 * (j : ℝ) + 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hn_pos _).ne'
  have hp3 : (n : ℝ) ^ (2 * β + 6) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hp4 : (n : ℝ) ^ (-α + β + 2 * (j : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  dsimp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply]
  congr 1
  simp only [Function.iterate_one]
  field_simp [hne_s, hne_D, hne_Pj, hp1, hp2, hp3, hp4]
  have hpowL : (n : ℝ) ^ (β * 2 + 6) * (n : ℝ) ^ (-α + β + 2 * (j : ℝ)) =
      (n : ℝ) ^ (-α + 3 * β + 2 * (j : ℝ) + 6) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hpowR : (n : ℝ) ^ (-α + β + 2 * (1 : ℕ)) *
      (n : ℝ) ^ (2 * (β + (1 : ℕ) + (j : ℝ) + 1)) =
      (n : ℝ) ^ (-α + 3 * β + 2 * (j : ℝ) + 6) := by
    rw [← Real.rpow_add hn_pos]; congr 1; simp; ring
  set B := (scaledJacobiPoly α β n).derivative.eval (-1)
  set K := jacobiCDKernelDeriv α β n 1 j (-1) (-1)
  calc B * K * (n : ℝ) ^ (β * 2 + 6) * (n : ℝ) ^ (-α + β + 2 * (j : ℝ))
      = B * K * ((n : ℝ) ^ (β * 2 + 6) * (n : ℝ) ^ (-α + β + 2 * (j : ℝ))) := by ring
    _ = B * K * ((n : ℝ) ^ (-α + β + 2 * (1 : ℕ)) *
          (n : ℝ) ^ (2 * (β + (1 : ℕ) + (j : ℝ) + 1))) := by rw [hpowL, hpowR]
    _ = B * (n : ℝ) ^ (-α + β + 2 * (1 : ℕ)) * K *
          (n : ℝ) ^ (2 * (β + (1 : ℕ) + (j : ℝ) + 1)) := by ring

/-- Boundary-regime sharpness (`M = 0, N = 0`): with no Sobolev perturbation, the derivative ratio
is eventually `1` and converges to `1`. -/
theorem tendsto_scaledSobolevJacobiPoly_deriv_ratio_zero_zero {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (j : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (Polynomial.derivative^[j] (scaledSobolevJacobiPoly α β 0 0 n)).eval (-1) /
          (Polynomial.derivative^[j] (scaledJacobiPoly α β n)).eval (-1))
      atTop (𝓝 (1 : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop j] with n hjn
  rw [scaledSobolevJacobiPoly_deriv_ratio_eq hα hβ le_rfl le_rfl hjn]
  simp

/-- Specialization of the derivative ratio limit at `α = 0`, `β = 1`, `j = 2` (for any `0 < M`,
`0 < N`): `(Q̃_n^{M,N})''(-1) / (P̃_n^{(0,1)})''(-1) → 1 / 10` as `n → ∞`. -/
theorem tendsto_scaledSobolevJacobiPoly_deriv_ratio_fig1 {M N : ℝ} (hM : 0 < M) (hN : 0 < N) :
    Tendsto
      (fun n : ℕ ↦
        (Polynomial.derivative^[2] (scaledSobolevJacobiPoly 0 1 M N n)).eval (-1) /
          (Polynomial.derivative^[2] (scaledJacobiPoly 0 1 n)).eval (-1))
      atTop (𝓝 (1 / 10 : ℝ)) := by
  have h := tendsto_scaledSobolevJacobiPoly_deriv_ratio
    (show (-1 : ℝ) < 0 by norm_num) (show (-1 : ℝ) < 1 by norm_num) hM hN 2
  have hval : ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) /
      ((1 + ((2 : ℕ) : ℝ) + 1) * (1 + ((2 : ℕ) : ℝ) + 2)) = (1 / 10 : ℝ) := by norm_num
  rwa [hval] at h

/-- Explicit boundary-regime counterexample at `α = 0`, `β = 1`, `j = 2`: when `M` or `N` is zero,
the second-derivative ratio at `-1` converges to `1 / 2` (`M = 1, N = 0`), `1 / 5`
(`M = 0, N = 1`), or `1` (`M = 0, N = 0`), and therefore does not converge to `1 / 10`. -/
theorem erratum_prop41_boundary_counterexample :
    (Tendsto
        (fun n : ℕ ↦
          (Polynomial.derivative^[2] (scaledSobolevJacobiPoly 0 1 1 0 n)).eval (-1) /
            (Polynomial.derivative^[2] (scaledJacobiPoly 0 1 n)).eval (-1))
        atTop (𝓝 (1 / 2 : ℝ)) ∧
      ¬ Tendsto
        (fun n : ℕ ↦
          (Polynomial.derivative^[2] (scaledSobolevJacobiPoly 0 1 1 0 n)).eval (-1) /
            (Polynomial.derivative^[2] (scaledJacobiPoly 0 1 n)).eval (-1))
        atTop (𝓝 (1 / 10 : ℝ))) ∧
    (Tendsto
        (fun n : ℕ ↦
          (Polynomial.derivative^[2] (scaledSobolevJacobiPoly 0 1 0 1 n)).eval (-1) /
            (Polynomial.derivative^[2] (scaledJacobiPoly 0 1 n)).eval (-1))
        atTop (𝓝 (1 / 5 : ℝ)) ∧
      ¬ Tendsto
        (fun n : ℕ ↦
          (Polynomial.derivative^[2] (scaledSobolevJacobiPoly 0 1 0 1 n)).eval (-1) /
            (Polynomial.derivative^[2] (scaledJacobiPoly 0 1 n)).eval (-1))
        atTop (𝓝 (1 / 10 : ℝ))) ∧
    (Tendsto
        (fun n : ℕ ↦
          (Polynomial.derivative^[2] (scaledSobolevJacobiPoly 0 1 0 0 n)).eval (-1) /
            (Polynomial.derivative^[2] (scaledJacobiPoly 0 1 n)).eval (-1))
        atTop (𝓝 (1 : ℝ)) ∧
      ¬ Tendsto
        (fun n : ℕ ↦
          (Polynomial.derivative^[2] (scaledSobolevJacobiPoly 0 1 0 0 n)).eval (-1) /
            (Polynomial.derivative^[2] (scaledJacobiPoly 0 1 n)).eval (-1))
        atTop (𝓝 (1 / 10 : ℝ))) := by
  have hα : (-1 : ℝ) < 0 := by norm_num
  have hβ : (-1 : ℝ) < 1 := by norm_num
  have h10 : Tendsto
      (fun n : ℕ ↦
        (Polynomial.derivative^[2] (scaledSobolevJacobiPoly 0 1 1 0 n)).eval (-1) /
          (Polynomial.derivative^[2] (scaledJacobiPoly 0 1 n)).eval (-1))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have h := tendsto_scaledSobolevJacobiPoly_deriv_ratio_zero_right hα hβ zero_lt_one 2
    have hv : ((2 : ℕ) : ℝ) / (1 + ((2 : ℕ) : ℝ) + 1) = (1 / 2 : ℝ) := by norm_num
    rwa [hv] at h
  have h01 : Tendsto
      (fun n : ℕ ↦
        (Polynomial.derivative^[2] (scaledSobolevJacobiPoly 0 1 0 1 n)).eval (-1) /
          (Polynomial.derivative^[2] (scaledJacobiPoly 0 1 n)).eval (-1))
      atTop (𝓝 (1 / 5 : ℝ)) := by
    have h := tendsto_scaledSobolevJacobiPoly_deriv_ratio_zero_left hα hβ zero_lt_one 2
    have hv : (((2 : ℕ) : ℝ) - 1) / (1 + ((2 : ℕ) : ℝ) + 2) = (1 / 5 : ℝ) := by norm_num
    rwa [hv] at h
  have h00 := tendsto_scaledSobolevJacobiPoly_deriv_ratio_zero_zero hα hβ 2
  refine ⟨⟨h10, fun hbad ↦ by have h := tendsto_nhds_unique h10 hbad; norm_num at h⟩,
    ⟨h01, fun hbad ↦ by have h := tendsto_nhds_unique h01 hbad; norm_num at h⟩,
    ⟨h00, fun hbad ↦ by have h := tendsto_nhds_unique h00 hbad; norm_num at h⟩⟩

/-! ### Sobolev norm ratio asymptotics -/

/-- Large-degree limit of the squared Sobolev norm ratio for all `-1 < α`, `-1 < β`, `0 ≤ M`,
and `0 ≤ N`: `‖Q̃_n^{M,N}‖_S^2 / ‖P̃_n^{(α,β)}‖_μ^2 → 1` as `n → ∞`. -/
theorem tendsto_scaledSobolevJacobiNormSq_div {α β M N : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    Tendsto
      (fun n : ℕ ↦
        sobolevNormSq (jacobiMeasure α β) (-1) M N (scaledSobolevJacobiPoly α β M N n) /
          scaledJacobiNormSq α β n)
      atTop (𝓝 (1 : ℝ)) := by
  have hP0 := tendsto_scaledJacobiPoly_iteratedDeriv_neg_one hα hβ 0
  have hP1 := tendsto_scaledJacobiPoly_iteratedDeriv_neg_one hα hβ 1
  have hV := tendsto_rpow_mul_scaledJacobiNormSq hα hβ
  have hV_ne : (2 : ℝ) ^ (α + β) * (Real.Gamma (α + 1)) ^ 2 ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos two_pos _).ne'
      (pow_ne_zero 2 (Real.Gamma_pos_of_pos (by linarith)).ne')
  have hinv_n : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  rcases hM.eq_or_lt with rfl | hM_pos <;> rcases hN.eq_or_lt with rfl | hN_pos
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [sobolevNormSq_scaledSobolevJacobiPoly_div_eq hα hβ le_rfl le_rfl n]; simp
  · have hK11 := tendsto_jacobiCDKernelDeriv_neg_one hα hβ 1 1
    have hd := tendsto_one_div_rpow_nat_zero (show 0 < 2 * β + 6 by linarith)
    have hD : Tendsto (fun n : ℕ ↦ (1 + N * jacobiCDKernelDeriv α β n 1 1 (-1) (-1)) /
        (n : ℝ) ^ (2 * β + 6)) atTop
        (𝓝 (N * ((-1 : ℝ) ^ (1 + 1) / ((2 : ℝ) ^ (α + β + (1 : ℕ) + (1 : ℕ) + 1) *
          (β + (1 : ℕ) + (1 : ℕ) + 1) * Real.Gamma (β + (1 : ℕ) + 1) *
          Real.Gamma (β + (1 : ℕ) + 1))))) := by
      have h := hd.add (tendsto_const_nhds (x := N) |>.mul hK11)
      rw [zero_add] at h
      exact h.congr fun n ↦ by
        have hexp : 2 * β + 2 * ((1 : ℕ) : ℝ) + 2 * ((1 : ℕ) : ℝ) + 2 = 2 * β + 6 := by
          norm_num; ring
        rw [hexp, add_div, mul_div_assoc]
    have hD_ne :
        N * ((-1 : ℝ) ^ (1 + 1) / ((2 : ℝ) ^ (α + β + (1 : ℕ) + (1 : ℕ) + 1) *
          (β + (1 : ℕ) + (1 : ℕ) + 1) * Real.Gamma (β + (1 : ℕ) + 1) *
          Real.Gamma (β + (1 : ℕ) + 1))) ≠ 0 := by
      simp only [Nat.cast_one]
      exact mul_ne_zero hN_pos.ne' (div_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (Real.rpow_pos_of_pos two_pos _).ne' (by linarith))
        (Real.Gamma_pos_of_pos (by linarith)).ne') (Real.Gamma_pos_of_pos (by linarith)).ne'))
    have hterm : Tendsto (fun n : ℕ ↦
        N * ((((-1 : ℝ) ^ n * (scaledJacobiPoly α β n).derivative.eval (-1) /
              (n : ℝ) ^ (-α + β + 2 * (1 : ℕ))) ^ 2) /
          (((1 + N * jacobiCDKernelDeriv α β n 1 1 (-1) (-1)) / (n : ℝ) ^ (2 * β + 6)) *
            ((n : ℝ) ^ (2 * α + 1) * scaledJacobiNormSq α β n))) * (n : ℝ)⁻¹)
        atTop (𝓝 0) := by
      have hq := (tendsto_const_nhds (x := N) |>.mul
        ((hP1.pow 2).div (hD.mul hV) (mul_ne_zero hD_ne hV_ne))).mul hinv_n
      simpa using hq
    have hcomb := tendsto_const_nhds (x := (1 : ℝ)) |>.add hterm
    rw [add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [sobolevNormSq_scaledSobolevJacobiPoly_div_eq hα hβ le_rfl hN_pos.le n, sobolevDerivAt_def,
      sobolevDet_scaledJacobi_eq]
    simp only [zero_mul, zero_div, add_zero, sub_zero, one_mul]
    have hsq1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow]
    have hr : ((n : ℝ) ^ (-α + β + 2 * (1 : ℕ))) ^ 2 * (n : ℝ) ^ (2 * α + 1) * (n : ℝ) =
        (n : ℝ) ^ (2 * β + 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos,
        ← Real.rpow_add_one hn_pos.ne']
      congr 1; simp; ring
    have hne_D : 1 + N * jacobiCDKernelDeriv α β n 1 1 (-1) (-1) ≠ 0 := by
      have h1 := jacobiCDKernelDeriv_diag_nonneg hα hβ n 1 (-1); nlinarith
    have hne_V := scaledJacobiNormSq_ne_zero hα hβ n
    have hp1 : (n : ℝ) ^ (-α + β + 2 * (1 : ℕ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hp2 : (n : ℝ) ^ (2 * β + 6) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hp3 : (n : ℝ) ^ (2 * α + 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    congr 1
    rw [← hr]
    field_simp [hne_D, hne_V, hp1, hp3, hn_pos.ne']
    rw [hsq1, one_mul]
  · have hK00 := tendsto_jacobiCDKernelDeriv_neg_one hα hβ 0 0
    have hd := tendsto_one_div_rpow_nat_zero (show 0 < 2 * β + 2 by linarith)
    have hD : Tendsto (fun n : ℕ ↦ (1 + M * jacobiCDKernelDeriv α β n 0 0 (-1) (-1)) /
        (n : ℝ) ^ (2 * β + 2)) atTop
        (𝓝 (M * ((-1 : ℝ) ^ (0 + 0) / ((2 : ℝ) ^ (α + β + (0 : ℕ) + (0 : ℕ) + 1) *
          (β + (0 : ℕ) + (0 : ℕ) + 1) * Real.Gamma (β + (0 : ℕ) + 1) *
          Real.Gamma (β + (0 : ℕ) + 1))))) := by
      have h := hd.add (tendsto_const_nhds (x := M) |>.mul hK00)
      rw [zero_add] at h
      exact h.congr fun n ↦ by simp [add_div, mul_div_assoc]
    have hD_ne :
        M * ((-1 : ℝ) ^ (0 + 0) / ((2 : ℝ) ^ (α + β + (0 : ℕ) + (0 : ℕ) + 1) *
          (β + (0 : ℕ) + (0 : ℕ) + 1) * Real.Gamma (β + (0 : ℕ) + 1) *
          Real.Gamma (β + (0 : ℕ) + 1))) ≠ 0 := by
      simp only [Nat.cast_zero, add_zero, pow_zero]
      exact mul_ne_zero hM_pos.ne' (div_ne_zero one_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (Real.rpow_pos_of_pos two_pos _).ne' (by linarith))
        (Real.Gamma_pos_of_pos (by linarith)).ne') (Real.Gamma_pos_of_pos (by linarith)).ne'))
    have hterm : Tendsto (fun n : ℕ ↦
        M * ((((-1 : ℝ) ^ n * (scaledJacobiPoly α β n).eval (-1) /
              (n : ℝ) ^ (-α + β + 2 * (0 : ℕ))) ^ 2) /
          (((1 + M * jacobiCDKernelDeriv α β n 0 0 (-1) (-1)) / (n : ℝ) ^ (2 * β + 2)) *
            ((n : ℝ) ^ (2 * α + 1) * scaledJacobiNormSq α β n))) * (n : ℝ)⁻¹)
        atTop (𝓝 0) := by
      have hq := (tendsto_const_nhds (x := M) |>.mul
        ((hP0.pow 2).div (hD.mul hV) (mul_ne_zero hD_ne hV_ne))).mul hinv_n
      simpa using hq
    have hcomb := tendsto_const_nhds (x := (1 : ℝ)) |>.add hterm
    rw [add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [sobolevNormSq_scaledSobolevJacobiPoly_div_eq hα hβ hM_pos.le le_rfl n, sobolevEvalAt_def,
      sobolevDet_scaledJacobi_eq]
    simp only [zero_mul, mul_zero, zero_div, add_zero, sub_zero, mul_one]
    have hsq1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow]
    have hr : ((n : ℝ) ^ (-α + β + 2 * (0 : ℕ))) ^ 2 * (n : ℝ) ^ (2 * α + 1) * (n : ℝ) =
        (n : ℝ) ^ (2 * β + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos,
        ← Real.rpow_add_one hn_pos.ne']
      congr 1; simp; ring
    have hne_D : 1 + M * jacobiCDKernelDeriv α β n 0 0 (-1) (-1) ≠ 0 := by
      have h0 := jacobiCDKernelDeriv_diag_nonneg hα hβ n 0 (-1); nlinarith
    have hne_V := scaledJacobiNormSq_ne_zero hα hβ n
    have hp1 : (n : ℝ) ^ (-α + β + 2 * (0 : ℕ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hp3 : (n : ℝ) ^ (2 * α + 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    congr 1
    rw [← hr]
    field_simp [hne_D, hne_V, hp1, hp3, hn_pos.ne']
    rw [hsq1, one_mul]
  · have hD := tendsto_sobolevDet_div_rpow (M := M) (N := N) hα hβ
    have hE := tendsto_eval_num_div_rpow (N := N) hα hβ
    have hF := tendsto_deriv_num_div_rpow (M := M) hα hβ
    have hD_ne :
        M * N / (((2 : ℝ) ^ (α + β + 2) * Real.Gamma (β + 1) * Real.Gamma (β + 2)) ^ 2 *
          (β + 1) * (β + 3) * (β + 2) ^ 2) ≠ 0 := by
      refine div_ne_zero (mul_ne_zero hM_pos.ne' hN_pos.ne') ?_
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero
        (Real.rpow_pos_of_pos two_pos _).ne' (Real.Gamma_pos_of_pos (by linarith)).ne')
        (Real.Gamma_pos_of_pos (by linarith)).ne')) (by linarith)) (by linarith))
        (pow_ne_zero 2 (by linarith))
    have ht1 : Tendsto (fun n : ℕ ↦
        M * (((-1 : ℝ) ^ n *
              ((scaledJacobiPoly α β n).eval (-1) *
                  (1 + N * jacobiCDKernelDeriv α β n 1 1 (-1) (-1)) -
                N * (scaledJacobiPoly α β n).derivative.eval (-1) *
                  jacobiCDKernelDeriv α β n 1 0 (-1) (-1)) /
              (n : ℝ) ^ (-α + 3 * β + 6)) *
            ((-1 : ℝ) ^ n * (scaledJacobiPoly α β n).eval (-1) /
              (n : ℝ) ^ (-α + β + 2 * (0 : ℕ))) /
          ((sobolevDet (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n /
              (n : ℝ) ^ (4 * β + 8)) *
            ((n : ℝ) ^ (2 * α + 1) * scaledJacobiNormSq α β n))) * (n : ℝ)⁻¹)
        atTop (𝓝 0) := by
      have hq := (tendsto_const_nhds (x := M) |>.mul
        ((hE.mul hP0).div (hD.mul hV) (mul_ne_zero hD_ne hV_ne))).mul hinv_n
      simpa using hq
    have ht2 : Tendsto (fun n : ℕ ↦
        N * (((-1 : ℝ) ^ n *
              ((1 + M * jacobiCDKernelDeriv α β n 0 0 (-1) (-1)) *
                  (scaledJacobiPoly α β n).derivative.eval (-1) -
                M * jacobiCDKernelDeriv α β n 1 0 (-1) (-1) *
                  (scaledJacobiPoly α β n).eval (-1)) /
              (n : ℝ) ^ (-α + 3 * β + 4)) *
            ((-1 : ℝ) ^ n * (scaledJacobiPoly α β n).derivative.eval (-1) /
              (n : ℝ) ^ (-α + β + 2 * (1 : ℕ))) /
          ((sobolevDet (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n /
              (n : ℝ) ^ (4 * β + 8)) *
            ((n : ℝ) ^ (2 * α + 1) * scaledJacobiNormSq α β n))) * (n : ℝ)⁻¹)
        atTop (𝓝 0) := by
      have hq := (tendsto_const_nhds (x := N) |>.mul
        ((hF.mul hP1).div (hD.mul hV) (mul_ne_zero hD_ne hV_ne))).mul hinv_n
      simpa using hq
    have hcomb := (tendsto_const_nhds (x := (1 : ℝ)) |>.add ht1).add ht2
    rw [add_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [sobolevNormSq_scaledSobolevJacobiPoly_div_eq hα hβ hM_pos.le hN_pos.le n,
      sobolevEvalAt_def, sobolevDerivAt_def,
      cdKernelDeriv_scaledJacobi_eq_jacobiCDKernelDeriv,
      cdKernelDeriv_scaledJacobi_eq_jacobiCDKernelDeriv,
      cdKernelDeriv_scaledJacobi_eq_jacobiCDKernelDeriv,
      cdKernelDeriv_scaledJacobi_eq_jacobiCDKernelDeriv,
      jacobiCDKernelDeriv_diag_comm α β n 0 1 (-1)]
    have hsq1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow]
    have hr1 : (n : ℝ) ^ (-α + 3 * β + 6) * (n : ℝ) ^ (-α + β + 2 * (0 : ℕ)) *
        (n : ℝ) ^ (2 * α + 1) * (n : ℝ) = (n : ℝ) ^ (4 * β + 8) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add_one hn_pos.ne']
      congr 1; simp; ring
    have hr2 : (n : ℝ) ^ (-α + 3 * β + 4) * (n : ℝ) ^ (-α + β + 2 * (1 : ℕ)) *
        (n : ℝ) ^ (2 * α + 1) * (n : ℝ) = (n : ℝ) ^ (4 * β + 8) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add_one hn_pos.ne']
      congr 1; simp; ring
    have hne_D : sobolevDet (jacobiMeasure α β) (scaledJacobiPoly α β) (-1) M N n ≠ 0 :=
      sobolevDet_ne_zero hM_pos.le hN_pos.le n
    have hne_V := scaledJacobiNormSq_ne_zero hα hβ n
    have hp1 : (n : ℝ) ^ (-α + 3 * β + 6) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hp2 : (n : ℝ) ^ (-α + β + 2 * (0 : ℕ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hp3 : (n : ℝ) ^ (-α + 3 * β + 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hp4 : (n : ℝ) ^ (-α + β + 2 * (1 : ℕ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hp5 : (n : ℝ) ^ (2 * α + 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    congr 1
    · congr 1
      rw [← hr1]
      field_simp [hne_D, hne_V, hp1, hp2, hp5, hn_pos.ne']
      simp [hsq1]
    · rw [← hr2]
      field_simp [hne_D, hne_V, hp3, hp4, hp5, hn_pos.ne']
      simp [hsq1]

/-- Large-degree limit of the scaled Sobolev norm ratio: for `-1 < α`, `-1 < β`, `0 ≤ M`, and
`0 ≤ N`, `‖Q̃_n^{M,N}‖_S / ‖P̃_n^{(α,β)}‖_μ → 1` as `n → ∞`. -/
theorem tendsto_scaledSobolevJacobiNorm_div {α β M N : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    Tendsto
      (fun n : ℕ ↦
        Real.sqrt
            (sobolevNormSq (jacobiMeasure α β) (-1) M N (scaledSobolevJacobiPoly α β M N n)) /
          Real.sqrt (scaledJacobiNormSq α β n))
      atTop (𝓝 (1 : ℝ)) := by
  have hsq := (Real.continuous_sqrt.continuousAt.tendsto).comp
    (tendsto_scaledSobolevJacobiNormSq_div hα hβ hM hN)
  rw [Real.sqrt_one] at hsq
  refine hsq.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  exact Real.sqrt_div (sobolevNormSq_scaledSobolevJacobiPoly_pos hα hβ hM hN n).le _

/-- Large-degree limit of the monic Sobolev norm ratio: for `-1 < α`, `-1 < β`, `0 ≤ M`, and
`0 ≤ N`, `‖Q_n^{M,N}‖_S / ‖P_n^{(α,β)}‖_μ → 1` as `n → ∞`. -/
theorem tendsto_monicSobolevJacobiNorm_div {α β M N : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    Tendsto
      (fun n : ℕ ↦
        Real.sqrt
            (sobolevNormSq (jacobiMeasure α β) (-1) M N (monicSobolevJacobiPoly α β M N n)) /
          Real.sqrt (measurePolyNormSq (jacobiMeasure α β) (monicJacobiPoly α β n)))
      atTop (𝓝 (1 : ℝ)) := by
  have hQ := sobolevPoly_jacobi_instantiation hα hβ hM hN
  refine (tendsto_scaledSobolevJacobiNorm_div hα hβ hM hN).congr fun n ↦ ?_
  rw [← Real.sqrt_div (sobolevNormSq_scaledSobolevJacobiPoly_pos hα hβ hM hN n).le,
    ← sobolevNormSq_monicSobolevJacobiPoly_div_eq_scaled hα hβ M N n,
    Real.sqrt_div (by simpa [monicSobolevJacobiPoly_def] using (hQ.normSq_pos n).le)]

/-- Specialization of the Sobolev norm ratio limit at `α = 0`, `β = 1`, for all `0 ≤ M`, `0 ≤ N`:
`‖Q̃_n^{M,N}‖_S / ‖P̃_n^{(0,1)}‖_μ → 1` as `n → ∞`. -/
theorem tendsto_scaledSobolevJacobiNorm_div_fig2 {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) :
    Tendsto
      (fun n : ℕ ↦
        Real.sqrt
            (sobolevNormSq (jacobiMeasure 0 1) (-1) M N (scaledSobolevJacobiPoly 0 1 M N n)) /
          Real.sqrt (scaledJacobiNormSq 0 1 n))
      atTop (𝓝 (1 : ℝ)) :=
  tendsto_scaledSobolevJacobiNorm_div
    (show (-1 : ℝ) < 0 by norm_num) (show (-1 : ℝ) < 1 by norm_num) hM hN

end Papers.arxiv_2604_10276

end
