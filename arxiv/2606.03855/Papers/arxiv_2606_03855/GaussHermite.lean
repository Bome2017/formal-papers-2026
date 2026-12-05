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

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import PaperLib.Analysis.OrthogonalPolynomials.HermiteZeros
public import PaperLib.NumericalAnalysis.Quadrature.PhysicistsGaussHermite
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2606_03855.GaussLaguerre

/-!
# Gauss–Hermite Quadrature Rule, Peano Remainder, and Stirling Ratio Bound

Develops the `N`-point Gauss–Hermite quadrature rule on the canonical `PaperLib` physicists'
Hermite quadrature carriers (`Quadrature.physicistsGaussHermiteNode`,
`Quadrature.physicistsGaussHermiteWeight`, `Quadrature.physicistsGaussHermiteEval`,
`Polynomial.physicistsHermiteR N`, `Polynomial.hermiteZero N`, and `Polynomial.christoffelNumber`),
including symmetric nodes, positive symmetric weights summing to `√π`, the closed-form weight
formula (Eq. (3.1)), degree-`(2N - 1)` polynomial exactness, the Peano mean-value remainder
identity and bound (Eq. (3.2)), and the Stirling ratio bound (used in Eq. (3.4)).

## Main declarations

* `Papers.arxiv_2606_03855.hermiteNode`, `Papers.arxiv_2606_03855.hermiteWeight`,
  `Papers.arxiv_2606_03855.hermiteWeight_eq`, `Papers.arxiv_2606_03855.hermiteWeight_rev`,
  `Papers.arxiv_2606_03855.integral_poly_mul_exp_neg_sq_eq_sum_hermiteWeight`:
  Gauss–Hermite nodes, positive symmetric weights summing to `√π`, closed-form weight formula,
  and degree-`(2N - 1)` exactness.
* `Papers.arxiv_2606_03855.gaussHermiteRemainder`,
  `Papers.arxiv_2606_03855.gaussHermiteRemainder_eq_mean_value`,
  `Papers.arxiv_2606_03855.abs_gaussHermiteRemainder_le`:
  Gauss–Hermite quadrature remainder, Peano mean-value identity, and derivative bound.
* `Papers.arxiv_2606_03855.factorial_div_two_mul_factorial_le`:
  Stirling factorial ratio inequality `N! / (2N)! ≤ √((2N + 1) / (4N)) * (e / (4N)) ^ N`.

## Source correspondence (`arXiv:2606.03855v2`, `Exponential_quadrature_revisedb.tex`)

* Section 3.1, Eqs. (3.1)–(3.2) & (3.4).
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Nat

namespace Papers.arxiv_2606_03855

/-- The `N` real symmetric Gauss–Hermite quadrature nodes `t_{N,k}^{(H)}`, defined as the strictly
increasing roots of the physicists' Hermite polynomial `Polynomial.physicistsHermiteR N`. -/
@[expose] def hermiteNode (N : ℕ) (k : Fin N) : ℝ :=
  Quadrature.physicistsGaussHermiteNode N k

/-- Defining formula for `hermiteNode`. -/
theorem hermiteNode_def (N : ℕ) (k : Fin N) :
    hermiteNode N k = Polynomial.hermiteZero N k :=
  rfl

/-- The Gauss–Hermite nodes are strictly increasing. -/
theorem strictMono_hermiteNode (N : ℕ) : StrictMono (hermiteNode N) :=
  Quadrature.physicistsGaussHermiteNode_strictMono N

/-- Each Gauss–Hermite node is a root of `PaperLib.Polynomial.physicistsHermite N`
(simp-normal form). -/
@[simp]
theorem eval_hermiteNode (N : ℕ) (k : Fin N) :
    Polynomial.aeval (hermiteNode N k) (PaperLib.Polynomial.physicistsHermite N) = 0 := by
  have h := Quadrature.eval_physicistsHermiteR_physicistsGaussHermiteNode N k
  rw [Polynomial.physicistsHermiteR_def, Polynomial.eval_map] at h
  rw [Polynomial.aeval_def, RingHom.ext_int (algebraMap ℤ ℝ) (Int.castRingHom ℝ)]
  exact h

/-- Each Gauss–Hermite node is a root of `Polynomial.physicistsHermiteR N`. -/
theorem eval_physicistsHermiteR_hermiteNode (N : ℕ) (k : Fin N) :
    (Polynomial.physicistsHermiteR N).eval (hermiteNode N k) = 0 :=
  Quadrature.eval_physicistsHermiteR_physicistsGaussHermiteNode N k

/-- Reflection symmetry of the Gauss–Hermite nodes: `t_{N, rev k}^{(H)} = -t_{N,k}^{(H)}`. -/
theorem hermiteNode_rev (N : ℕ) (k : Fin N) :
    hermiteNode N (Fin.rev k) = -hermiteNode N k :=
  Quadrature.physicistsGaussHermiteNode_rev N k

/-- For even `N = 2 * M`, the upper half of the Gauss–Hermite nodes (`Fin.natAdd M k`) are
strictly positive. -/
theorem hermiteNode_natAdd_pos (M : ℕ) (k : Fin M) :
    0 < hermiteNode (2 * M) (Fin.cast (by omega) (Fin.natAdd M k)) := by
  let idx : Fin (2 * M) := Fin.cast (by omega) (Fin.natAdd M k)
  have hrev : Fin.rev idx < idx := by
    rw [Fin.lt_def, Fin.val_rev]
    dsimp only [idx]
    rw [Fin.val_cast, Fin.val_natAdd]
    omega
  have hlt := strictMono_hermiteNode (2 * M) hrev
  rw [hermiteNode_rev] at hlt
  linarith

/-- The `N`-point Gauss–Hermite quadrature weights `w_{N,k}^{(H)}`, defined as the Christoffel
numbers of `Polynomial.hermiteIntegralLinearMap` at `hermiteNode N`. -/
@[expose] def hermiteWeight (N : ℕ) (k : Fin N) : ℝ :=
  Quadrature.physicistsGaussHermiteWeight N k

/-- Defining formula for `hermiteWeight`. -/
theorem hermiteWeight_def (N : ℕ) (k : Fin N) :
    hermiteWeight N k =
      Polynomial.christoffelNumber Polynomial.hermiteIntegralLinearMap (hermiteNode N) k :=
  rfl

/-- Every Gauss–Hermite quadrature weight is strictly positive. -/
theorem hermiteWeight_pos (N : ℕ) (k : Fin N) : 0 < hermiteWeight N k :=
  Quadrature.physicistsGaussHermiteWeight_pos k

/-- **Exactness of `N`-point Gauss–Hermite quadrature** up to degree `2 * N - 1`:
for any `p : ℝ[X]` with `p.natDegree ≤ 2 * N - 1` (`1 ≤ N`),
`∫ s : ℝ, p.eval s * exp (-s ^ 2) = ∑ k : Fin N, hermiteWeight N k * p.eval (hermiteNode N k)`.
-/
theorem integral_poly_mul_exp_neg_sq_eq_sum_hermiteWeight {N : ℕ} (hN : 1 ≤ N) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * N - 1) :
    ∫ s : ℝ, p.eval s * Real.exp (-s ^ 2) =
      ∑ k : Fin N, hermiteWeight N k * p.eval (hermiteNode N k) :=
  (Quadrature.physicistsGaussHermiteEval_eq_integral_of_natDegree_le hN hp).symm

/-- The Gauss–Hermite weights sum to `√π` for every `N ≥ 1`. -/
theorem sum_hermiteWeight_eq_sqrt_pi {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin N, hermiteWeight N k = Real.sqrt Real.pi :=
  Quadrature.sum_physicistsGaussHermiteWeight N hN

/-- **Closed-form Gauss–Hermite weight formula** (Eq. (3.1)):
`w_{N,k}^{(H)} = 2^{N-1} N! √π / (N^2 * (H_{N-1}(t_{N,k}^{(H)}))^2)` for `1 ≤ N`. -/
theorem hermiteWeight_eq {N : ℕ} (hN : 1 ≤ N) (k : Fin N) :
    hermiteWeight N k =
      2 ^ (N - 1) * (N.factorial : ℝ) * Real.sqrt Real.pi /
        ((N : ℝ) ^ 2 *
          ((Polynomial.physicistsHermiteR (N - 1)).eval (hermiteNode N k)) ^ 2) := by
  change Quadrature.physicistsGaussHermiteWeight N k = _
  rw [Quadrature.physicistsGaussHermiteWeight_eq_div_deriv_sq k,
    Quadrature.eval_derivative_physicistsHermiteR_at_node k]
  have hpow : (2 : ℝ) ^ (N + 1) = 4 * 2 ^ (N - 1) := by
    rw [show N + 1 = (N - 1) + 2 by omega, pow_add]
    ring
  rw [hpow]
  change (4 * 2 ^ (N - 1) * (N.factorial : ℝ) * Real.sqrt Real.pi) /
      (2 * (N : ℝ) * (Polynomial.physicistsHermiteR (N - 1)).eval (hermiteNode N k)) ^ 2 = _
  rw [show (2 * (N : ℝ) * (Polynomial.physicistsHermiteR (N - 1)).eval (hermiteNode N k)) ^ 2 =
      4 * ((N : ℝ) ^ 2 *
        ((Polynomial.physicistsHermiteR (N - 1)).eval (hermiteNode N k)) ^ 2) by ring,
    show 4 * 2 ^ (N - 1) * (N.factorial : ℝ) * Real.sqrt Real.pi =
      4 * (2 ^ (N - 1) * (N.factorial : ℝ) * Real.sqrt Real.pi) by ring,
    mul_div_mul_left _ _ four_ne_zero]

/-- Symmetry of Gauss–Hermite weights: `w_{N, rev k}^{(H)} = w_{N,k}^{(H)}`. -/
theorem hermiteWeight_rev {N : ℕ} (hN : 1 ≤ N) (k : Fin N) :
    hermiteWeight N (Fin.rev k) = hermiteWeight N k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  exact Quadrature.physicistsGaussHermiteWeight_rev (m + 1) k

/-- The `N`-point Gauss–Hermite quadrature remainder `R_N^{(H)}(g)`. -/
@[expose] def gaussHermiteRemainder (N : ℕ) (g : ℝ → ℝ) : ℝ :=
  (∫ s : ℝ, g s * Real.exp (-s ^ 2)) -
    ∑ k : Fin N, hermiteWeight N k * g (hermiteNode N k)

/-- Definitional expansion of `gaussHermiteRemainder`. -/
theorem gaussHermiteRemainder_def (N : ℕ) (g : ℝ → ℝ) :
    gaussHermiteRemainder N g =
      (∫ s : ℝ, g s * Real.exp (-s ^ 2)) -
        ∑ k : Fin N, hermiteWeight N k * g (hermiteNode N k) :=
  rfl

/-- **Peano mean-value representation of the Gauss–Hermite quadrature remainder** (Eq. (3.2)):
for `g ∈ C^{2N}(ℝ)` integrable against `exp (-s ^ 2)`, there exists `ξ : ℝ` such that
`R_N^{(H)}(g) = (N! * √π / (2^N * (2N)!)) * g^{(2N)}(ξ)`. -/
theorem gaussHermiteRemainder_eq_mean_value {N : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ (2 * N) g)
    (hint : Integrable (fun s : ℝ ↦ g s * Real.exp (-s ^ 2))) :
    ∃ ξ : ℝ, gaussHermiteRemainder N g =
      ((N.factorial : ℝ) * Real.sqrt Real.pi / (2 ^ N * ((2 * N).factorial : ℝ))) *
        iteratedDeriv (2 * N) g ξ := by
  obtain ⟨ξ, hξ⟩ :=
    Quadrature.integral_mul_exp_neg_sq_eq_physicistsGaussHermiteEval_add N hg hint
  refine ⟨ξ, ?_⟩
  change (∫ s : ℝ, g s * Real.exp (-s ^ 2)) - Quadrature.physicistsGaussHermiteEval N g = _
  rw [hξ, add_sub_cancel_left]

/-- **Peano / Hermite-interpolation remainder bound for Gauss–Hermite quadrature** (Eq. (3.2)):
for `1 ≤ N`, `g ∈ C^{2N}(ℝ)` integrable against `exp (-s ^ 2)`, and `|g^{(2N)}(s)| ≤ M` on `ℝ`,
`|R_N^{(H)}(g)| ≤ (N! * √π / (2^N * (2N)!)) * M`. -/
theorem abs_gaussHermiteRemainder_le {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (2 * N) g) (hint : Integrable (fun s : ℝ ↦ g s * Real.exp (-s ^ 2)))
    {M : ℝ} (hM : ∀ s : ℝ, |iteratedDeriv (2 * N) g s| ≤ M) :
    |gaussHermiteRemainder N g| ≤
      ((N.factorial : ℝ) * Real.sqrt Real.pi / (2 ^ N * ((2 * N).factorial : ℝ))) * M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  exact Quadrature.abs_integral_mul_exp_neg_sq_sub_physicistsGaussHermiteEval_le (m + 1) hg hint hM

/-- **Stirling ratio bound for Gauss–Hermite quadrature error** (Eq. (3.4)):
`N! / (2N)! ≤ √((2N + 1) / (4N)) * (e / (4N)) ^ N` for `1 ≤ N`. -/
theorem factorial_div_two_mul_factorial_le {N : ℕ} (hN : 1 ≤ N) :
    (N.factorial : ℝ) / ((2 * N).factorial : ℝ) ≤
      Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) * (Real.exp 1 / (4 * (N : ℝ))) ^ N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hcb := (factorial_sq_div_two_mul_factorial_lt N).le
  have hst := Real.sqrt_two_pi_mul_rpow_le_Gamma (t := (N : ℝ)) hN_pos
  have hfac_N : (N.factorial : ℝ) = (N : ℝ) * Real.Gamma (N : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial N, Real.Gamma_add_one hN_pos.ne']
  have hrpow_N : (N : ℝ) * (N : ℝ) ^ ((N : ℝ) - 1 / 2) = Real.sqrt (N : ℝ) * (N : ℝ) ^ N := by
    have h1 : (N : ℝ) ^ ((N : ℝ) - 1 / 2) = (N : ℝ) ^ ((N : ℝ) - 1 + 1 / 2) := by congr 1; ring
    rw [h1, Real.rpow_add hN_pos, ← Real.sqrt_eq_rpow]
    have hsub1 : (N : ℝ) ^ ((N : ℝ) - 1) * (N : ℝ) = (N : ℝ) ^ N := by
      calc (N : ℝ) ^ ((N : ℝ) - 1) * (N : ℝ)
          = (N : ℝ) ^ ((N : ℝ) - 1) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((N : ℝ) - 1 + 1) := (Real.rpow_add hN_pos _ _).symm
        _ = (N : ℝ) ^ N := by simp only [sub_add_cancel, Real.rpow_natCast]
    calc (N : ℝ) * ((N : ℝ) ^ ((N : ℝ) - 1) * Real.sqrt (N : ℝ))
        = ((N : ℝ) ^ ((N : ℝ) - 1) * (N : ℝ)) * Real.sqrt (N : ℝ) := by ring
      _ = Real.sqrt (N : ℝ) * (N : ℝ) ^ N := by rw [hsub1]; ring
  have hfac_lb : Real.sqrt (2 * Real.pi * (N : ℝ)) * ((N : ℝ) / Real.exp 1) ^ N ≤
      (N.factorial : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hst hN_pos.le
    rw [← hfac_N] at hmul
    refine (le_of_eq ?_).trans hmul
    have hexp_inv : (Real.exp 1 ^ N)⁻¹ = Real.exp (-(N : ℝ)) := by
      rw [← inv_pow, ← Real.exp_neg 1, ← Real.exp_nat_mul]
      congr 1; ring
    rw [div_pow, div_eq_mul_inv ((N : ℝ) ^ N), hexp_inv, Real.sqrt_mul (by positivity), mul_assoc,
      ← mul_assoc (Real.sqrt (N : ℝ)), ← hrpow_N]
    ring
  have hsplit : (N.factorial : ℝ) / ((2 * N).factorial : ℝ) =
      (((N.factorial : ℝ) ^ 2) / ((2 * N).factorial : ℝ)) / (N.factorial : ℝ) := by
    field_simp [hfac_pos.ne']
  rw [hsplit]
  have h1 : (((N.factorial : ℝ) ^ 2) / ((2 * N).factorial : ℝ)) / (N.factorial : ℝ) ≤
      (Real.sqrt (Real.pi * ((N : ℝ) + 1 / 2)) / 4 ^ N) /
        (Real.sqrt (2 * Real.pi * (N : ℝ)) * ((N : ℝ) / Real.exp 1) ^ N) :=
    div_le_div₀ (by positivity) hcb (by positivity) hfac_lb
  refine h1.trans_eq ?_
  have hsqrt_eq : Real.sqrt (Real.pi * ((N : ℝ) + 1 / 2)) / Real.sqrt (2 * Real.pi * (N : ℝ)) =
      Real.sqrt ((2 * (N : ℝ) + 1) / (4 * (N : ℝ))) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [Real.pi_pos.ne', hN_pos.ne']
    ring
  have hpow_eq : ((4 : ℝ) ^ N * ((N : ℝ) / Real.exp 1) ^ N)⁻¹ =
      (Real.exp 1 / (4 * (N : ℝ))) ^ N := by
    rw [← mul_pow, ← inv_pow]
    congr 1
    field_simp [hN_pos.ne', Real.exp_ne_zero]
  rw [div_div,
    show (4 : ℝ) ^ N * (Real.sqrt (2 * Real.pi * (N : ℝ)) * ((N : ℝ) / Real.exp 1) ^ N) =
      Real.sqrt (2 * Real.pi * (N : ℝ)) * ((4 : ℝ) ^ N * ((N : ℝ) / Real.exp 1) ^ N) by ring,
    div_mul_eq_div_div, div_eq_mul_inv _ ((4 : ℝ) ^ N * _), hpow_eq, hsqrt_eq]

end Papers.arxiv_2606_03855
