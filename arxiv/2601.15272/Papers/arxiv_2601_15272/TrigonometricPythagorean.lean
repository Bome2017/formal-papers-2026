module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Lucas-Pantograph
   Type Exponential, Trigonometric, and Hyperbolic Functions", arXiv:2601.15272,
   https://arxiv.org/abs/2601.15272. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15272.TrigonometricIdentities
public import TauCeti.Analysis.Complex.Sqrt

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sections 5.5–5.8: Pythagorean, Double-Angle, and `\pi_u`-Periodicity Identities

This file formalizes Sections 5.5–5.8 of Ronald Orozco López, *Lucas-Pantograph Type
Exponential, Trigonometric, and Hyperbolic Functions* (`arXiv:2601.15272`, v1, 2026-01-21):

* Section 5.5, Corollary 3: Lucas-Pantograph-Pythagorean identities
  `\sin_{s,t}(x, u) \sin_{s,t}(x, v) + \cos_{s,t}(x, u) \cos_{s,t}(x, v) =`
  `\cos_{s,t}(\overline{0}_{u,v} x)`, `\sin_{s,t}^2(x, u) + \cos_{s,t}^2(x, u) =`
  `\cos_{s,t}(\overline{0}_{u,u} x)`, and `\varphi S_{s,t}(x) \phi S_{s,t}(x) +`
  `\varphi C_{s,t}(x) \phi C_{s,t}(x) = 1`;
* Section 5.5, normalized tilde functions (`\label{eqn_trigo_wt1}`–`\label{eqn_trigo_wt3}`) via
  `Complex.sqrt` and their unit-sum Pythagorean identities
  (`\label{eqn_pytha1}`–`\label{eqn_pytha3}`);
* Section 5.6, Corollary 4: all six Lucas-Pantograph double-angle
  identities for `\sin_{s,t}(\overline{2}_{u,v} x)`, `\cos_{s,t}(\overline{2}_{u,v} x)`, and
  `\tan_{s,t}(\overline{2}_{u,v} x)` and their `v = u` specializations;
* Section 5.7, Theorem 17: special values at zeros `\pi_u` of `\sin_{s,t}(\cdot, u)` satisfying
  `\cos_{s,t}(\overline{0}_{u,u} \pi_u) \neq 0`, together with a genuine non-classical joint
  non-vacuity witness `exists_lucasPi_three_neg_two` at `(s, t, u) = (3, -2, 1)`
  (`\pi_1 \in (4, 5)`);
* Section 5.8, Corollary 5: `\pi_u`-translation identities for `\sin_{s,t}`, `\cos_{s,t}`,
  `\tan_{s,t}`, and `\cot_{s,t}` (repairing the omitted sign of `\cos_{s,t}(\pi_u, u)^n` in
  items 1 and 2).

## Source correspondence

* `main.tex` (Sections 5.5–5.8, lines 974–1088):
  * Corollary 3 (`\label{coro_pytha}`, lines 977–984): `lucasSin_mul_sin_add_cos_mul_cos`,
    `lucasSin_sq_add_cos_sq`, `lucasSinPlus_mul_sinMinus_add_cosPlus_mul_cosMinus`
  * Normalized tilde functions & Eqs. (68)–(73) (`\label{eqn_trigo_wt1}`–`\label{eqn_pytha3}`,
    lines 986–1002): `lucasSinTilde`, `lucasCosTilde`, `lucasTanTilde`, `lucasCotTilde`,
    `lucasSecTilde`, `lucasCscTilde`, `lucasSinTilde_sq_add_cosTilde_sq`,
    `lucasTanTilde_sq_add_one`, `one_add_lucasCotTilde_sq`
  * Corollary 4 (`\label{coro_double-angle}`, lines 1009–1019):
    `lucasSinMultinom_pair_eq_binomAdd`, `lucasCosMultinom_pair_eq_binomAdd`,
    `lucasTanMultinom_pair_eq_binomAdd`, `lucasSinMultinom_pair_eq`,
    `lucasSinMultinomConst_two_eq`, `lucasCosMultinom_pair_eq`, `lucasCosMultinomConst_two_eq`,
    `lucasTanMultinom_pair_eq`, `lucasTanMultinomConst_two_eq`
  * Theorem 17 (lines 1025–1063) & joint non-vacuity witness: `lucasCos_sq_eq_of_sin_eq_zero`,
    `lucasCos_ne_zero_of_sin_eq_zero`, `lucasCos_eq_sqrt_or_neg_sqrt`,
    `lucasSinMultinomConst_eq_zero_of_sin_eq_zero`,
    `lucasCosMultinomConst_eq_pow_of_sin_eq_zero`,
    `lucasCosMultinomConst_ne_zero_of_sin_eq_zero`,
    `lucasCosMultinomConst_eq_pm_sqrt_pow`,
    `lucasTanMultinomConst_eq_zero_of_sin_eq_zero`, `exists_lucasPi_three_neg_two`
  * Corollary 5 (lines 1080–1087): `lucasSinMultinomBinomAdd_lucasPi_eq`,
    `lucasCosMultinomBinomAdd_lucasPi_eq`, `lucasSinMultinomBinomAdd_lucasPi_eq_pm_sqrt`,
    `lucasCosMultinomBinomAdd_lucasPi_eq_pm_sqrt`, `lucasTanMultinomBinomAdd_lucasPi_eq`,
    `lucasCotMultinomBinomAdd_lucasPi_eq`

## Formalization Notes

* Section 5.8, Corollary 5 items 1 and 2 (lines 1082–1083) write the unsigned prefactor
  `\cos_{s,t}^{n/2}(\overline{0}_{u,u} \pi_u)` instead of `\cos_{s,t}(\overline{n}_u \pi_u) =`
  `(\cos_{s,t}(\pi_u, u))^n = \pm \cos_{s,t}^{n/2}(\overline{0}_{u,u} \pi_u)` (from Theorem 17
  item 2). At `(s, t, u) = (3, -2, 1)` and `n = 1`, `exists_lucasPi_three_neg_two` exhibits a
  genuine root `\pi_1 \in (4, 5)` where `\cos_{3,-2}(\pi_1, 1) < 0` while the principal square
  root `\sqrt{\cos_{3,-2}(\overline{0}_{1,1} \pi_1)} > 0`, so the odd-`n` sign is negative;
  `lucasSinMultinomBinomAdd_lucasPi_eq` and `lucasCosMultinomBinomAdd_lucasPi_eq` record the
  exact `(\cos_{s,t}(\pi_u, u))^n` prefactor, and `lucasSinMultinomBinomAdd_lucasPi_eq_pm_sqrt` /
  `lucasCosMultinomBinomAdd_lucasPi_eq_pm_sqrt` record the `\pm` principal-root form. Items 3
  and 4 (`\tan_{s,t}` and `\cot_{s,t}`) are unaffected because the nonzero
  `(\cos_{s,t}(\pi_u, u))^n` factors cancel in numerator and denominator. See
  `README.md#formalization-notes` and
  `Errata.lean`.
-/

public section

namespace Papers.arxiv_2601_15272

open LinearRecurrence

/-! ### 1. Section 5.5: Lucas-Pantograph-Pythagorean Identities -/

section PythagoreanIdentities

/-- Two-parameter Lucas-Pantograph-Pythagorean identity:
`\sin_{s,t}(x, u) \sin_{s,t}(x, v) + \cos_{s,t}(x, u) \cos_{s,t}(x, v) =`
`\cos_{s,t}(\overline{0}_{u,v} x)`. -/
theorem lucasSin_mul_sin_add_cos_mul_cos {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (x : ℂ) :
    lucasSin s t u x * lucasSin s t v x + lucasCos s t u x * lucasCos s t v x =
      lucasCosBinomZero s t u v x := by
  rw [lucasCosBinomZero_def, lucasCosBinomSub_eq hsum hprod hφ hlt hu hv x x]
  ring

/-- Diagonal Lucas-Pantograph-Pythagorean identity:
`\sin_{s,t}^2(x, u) + \cos_{s,t}^2(x, u) = \cos_{s,t}(\overline{0}_{u,u} x)`. -/
theorem lucasSin_sq_add_cos_sq {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (x : ℂ) :
    lucasSin s t u x ^ 2 + lucasCos s t u x ^ 2 = lucasCosBinomZero s t u u x := by
  simpa only [sq] using lucasSin_mul_sin_add_cos_mul_cos hsum hprod hφ hlt hu hu x

/-- Characteristic-root Lucas-Pantograph-Pythagorean identity on the convergence disk:
`\varphi S_{s,t}(x) \phi S_{s,t}(x) + \varphi C_{s,t}(x) \phi C_{s,t}(x) = 1`. -/
theorem lucasSinPlus_mul_sinMinus_add_cosPlus_mul_cosMinus {s t : ℂ}
    (hφ : lucasRootPlus s t ≠ 0)
    (hlt : ‖lucasRootMinus s t‖ < ‖lucasRootPlus s t‖) {x : ℂ}
    (hx : ‖x‖ < (1 - ‖lucasRootMinus s t / lucasRootPlus s t‖) /
      ‖1 - lucasRootMinus s t / lucasRootPlus s t‖) :
    lucasSinPlus s t x * lucasSinMinus s t x +
      lucasCosPlus s t x * lucasCosMinus s t x = 1 := by
  have hsum := lucasRootPlus_add_lucasRootMinus s t
  have hprod := lucasRootPlus_mul_lucasRootMinus s t
  rw [lucasSinPlus_apply, lucasSinMinus_apply, lucasCosPlus_apply, lucasCosMinus_apply, add_comm,
    ← lucasCosBinomSub_roots_eq hsum hprod hφ hlt hx hx, lucasCosBinomSub_def,
    lucasCosBinomAdd_def, tsum_eq_single 0]
  · simp
  · intro n hn
    have hreg : ∀ m, m ≤ 2 * n → lucasFactorial s (-t) m ≠ 0 := fun m _ ↦
      (regularLucasParams_iff_lucasFactorial_ne_zero s t).mp
        (regularLucasParams_of_norm_lt hsum hprod hlt) m
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero two_ne_zero hn)
    rw [lucasBinomAdd_roots_eq_prod hsum hprod hreg, hk, Finset.prod_range_succ']
    simp

/-- Normalized Lucas-Pantograph sine `\widetilde{\sin}_{s,t}(x, u) =`
`\sin_{s,t}(x, u) / \sqrt{\cos_{s,t}(\overline{0}_{u,u} x)}`. -/
noncomputable def lucasSinTilde (s t u x : ℂ) : ℂ :=
  lucasSin s t u x / Complex.sqrt (lucasCosBinomZero s t u u x)

/-- Normalized Lucas-Pantograph cosine `\widetilde{\cos}_{s,t}(x, u) =`
`\cos_{s,t}(x, u) / \sqrt{\cos_{s,t}(\overline{0}_{u,u} x)}`. -/
noncomputable def lucasCosTilde (s t u x : ℂ) : ℂ :=
  lucasCos s t u x / Complex.sqrt (lucasCosBinomZero s t u u x)

/-- Normalized Lucas-Pantograph tangent `\widetilde{\tan}_{s,t}(x, u) = \tan_{s,t}(x, u)`. -/
noncomputable def lucasTanTilde (s t u x : ℂ) : ℂ :=
  lucasTan s t u x

/-- Normalized Lucas-Pantograph cotangent `\widetilde{\cot}_{s,t}(x, u) = \cot_{s,t}(x, u)`. -/
noncomputable def lucasCotTilde (s t u x : ℂ) : ℂ :=
  lucasCot s t u x

/-- Normalized Lucas-Pantograph secant `\widetilde{\sec}_{s,t}(x, u) =`
`\sqrt{\cos_{s,t}(\overline{0}_{u,u} x)} / \cos_{s,t}(x, u)`. -/
noncomputable def lucasSecTilde (s t u x : ℂ) : ℂ :=
  Complex.sqrt (lucasCosBinomZero s t u u x) / lucasCos s t u x

/-- Normalized Lucas-Pantograph cosecant `\widetilde{\csc}_{s,t}(x, u) =`
`\sqrt{\cos_{s,t}(\overline{0}_{u,u} x)} / \sin_{s,t}(x, u)`. -/
noncomputable def lucasCscTilde (s t u x : ℂ) : ℂ :=
  Complex.sqrt (lucasCosBinomZero s t u u x) / lucasSin s t u x

/-- Definitional formula for `lucasSinTilde`. -/
theorem lucasSinTilde_def (s t u x : ℂ) :
    lucasSinTilde s t u x = lucasSin s t u x / Complex.sqrt (lucasCosBinomZero s t u u x) := by
  unfold lucasSinTilde; rfl

/-- Definitional formula for `lucasCosTilde`. -/
theorem lucasCosTilde_def (s t u x : ℂ) :
    lucasCosTilde s t u x = lucasCos s t u x / Complex.sqrt (lucasCosBinomZero s t u u x) := by
  unfold lucasCosTilde; rfl

/-- Definitional formula for `lucasTanTilde`. -/
theorem lucasTanTilde_def (s t u x : ℂ) :
    lucasTanTilde s t u x = lucasTan s t u x := by
  unfold lucasTanTilde; rfl

/-- Definitional formula for `lucasCotTilde`. -/
theorem lucasCotTilde_def (s t u x : ℂ) :
    lucasCotTilde s t u x = lucasCot s t u x := by
  unfold lucasCotTilde; rfl

/-- Definitional formula for `lucasSecTilde`. -/
theorem lucasSecTilde_def (s t u x : ℂ) :
    lucasSecTilde s t u x = Complex.sqrt (lucasCosBinomZero s t u u x) / lucasCos s t u x := by
  unfold lucasSecTilde; rfl

/-- Definitional formula for `lucasCscTilde`. -/
theorem lucasCscTilde_def (s t u x : ℂ) :
    lucasCscTilde s t u x = Complex.sqrt (lucasCosBinomZero s t u u x) / lucasSin s t u x := by
  unfold lucasCscTilde; rfl

/-- Normalized Pythagorean identity `\widetilde{\sin}_{s,t}(x, u)^2 +`
`\widetilde{\cos}_{s,t}(x, u)^2 = 1` when `\cos_{s,t}(\overline{0}_{u,u} x) \neq 0`. -/
theorem lucasSinTilde_sq_add_cosTilde_sq {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) {x : ℂ}
    (hc0 : lucasCosBinomZero s t u u x ≠ 0) :
    lucasSinTilde s t u x ^ 2 + lucasCosTilde s t u x ^ 2 = 1 := by
  rw [lucasSinTilde_def, lucasCosTilde_def, div_pow, div_pow, ← add_div,
    lucasSin_sq_add_cos_sq hsum hprod hφ hlt hu x, Complex.sq_sqrt, div_self hc0]

/-- Normalized tangent-secant Pythagorean identity
`\widetilde{\tan}_{s,t}^2(x, u) + 1 = \widetilde{\sec}_{s,t}^2(x, u)`. -/
theorem lucasTanTilde_sq_add_one {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) {x : ℂ}
    (hcos : lucasCos s t u x ≠ 0) :
    lucasTanTilde s t u x ^ 2 + 1 = lucasSecTilde s t u x ^ 2 := by
  have hsq : lucasCos s t u x ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  rw [lucasTanTilde_def, lucasSecTilde_def, lucasTan_eq_div, div_pow, div_pow, Complex.sq_sqrt,
    div_add_one hsq, lucasSin_sq_add_cos_sq hsum hprod hφ hlt hu x]

/-- Normalized cotangent-cosecant Pythagorean identity
`1 + \widetilde{\cot}_{s,t}^2(x, u) = \widetilde{\csc}_{s,t}^2(x, u)`. -/
theorem one_add_lucasCotTilde_sq {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) {x : ℂ}
    (hsin : lucasSin s t u x ≠ 0) :
    1 + lucasCotTilde s t u x ^ 2 = lucasCscTilde s t u x ^ 2 := by
  have hsq : lucasSin s t u x ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  rw [lucasCotTilde_def, lucasCscTilde_def, lucasCot_eq_div, div_pow, div_pow, Complex.sq_sqrt,
    one_add_div hsq, lucasSin_sq_add_cos_sq hsum hprod hφ hlt hu x]

end PythagoreanIdentities

/-! ### 2. Section 5.6: Double-Angle Identities -/

section DoubleAngleIdentities

/-- Diagonal bridge identifying the two-parameter multinomial sine
`\sin_{s,t}(\overline{2}_{u,v} x)` with `\sin_{s,t}(x \oplus_{u,v} x)`. -/
theorem lucasSinMultinom_pair_eq_binomAdd {s t : ℂ} (hreg : RegularLucasParams s t)
    (u v x : ℂ) :
    lucasSinMultinom s t [v, u] x = lucasSinBinomAdd s t u v x x := by
  have hfac := (regularLucasParams_iff_lucasFactorial_ne_zero s t).mp hreg
  rw [lucasSinMultinom_def, lucasSinBinomAdd_def]
  refine tsum_congr fun n ↦ ?_
  have hmul :
      lucasMultinom s t [v, u] (2 * n + 1) * x ^ (2 * n + 1) =
        lucasBinomAdd s t u v x x (2 * n + 1) := by
    rw [lucasMultinom_pair (fun m _ ↦ hfac m) u v, mul_comm, lucasBinomAdd_mul_left, mul_one]
  rw [← hmul]
  ring

/-- Diagonal bridge identifying the two-parameter multinomial cosine
`\cos_{s,t}(\overline{2}_{u,v} x)` with `\cos_{s,t}(x \oplus_{u,v} x)`. -/
theorem lucasCosMultinom_pair_eq_binomAdd {s t : ℂ} (hreg : RegularLucasParams s t)
    (u v x : ℂ) :
    lucasCosMultinom s t [v, u] x = lucasCosBinomAdd s t u v x x := by
  have hfac := (regularLucasParams_iff_lucasFactorial_ne_zero s t).mp hreg
  rw [lucasCosMultinom_def, lucasCosBinomAdd_def]
  refine tsum_congr fun n ↦ ?_
  have hmul :
      lucasMultinom s t [v, u] (2 * n) * x ^ (2 * n) =
        lucasBinomAdd s t u v x x (2 * n) := by
    rw [lucasMultinom_pair (fun m _ ↦ hfac m) u v, mul_comm, lucasBinomAdd_mul_left, mul_one]
  rw [← hmul]
  ring

/-- Diagonal bridge identifying the two-parameter multinomial tangent
`\tan_{s,t}(\overline{2}_{u,v} x)` with `\tan_{s,t}(x \oplus_{u,v} x)`. -/
theorem lucasTanMultinom_pair_eq_binomAdd {s t : ℂ} (hreg : RegularLucasParams s t)
    (u v x : ℂ) :
    lucasTanMultinom s t [v, u] x = lucasTanBinomAdd s t u v x x := by
  rw [lucasTanMultinom_def, lucasTanBinomAdd_def, lucasSinMultinom_pair_eq_binomAdd hreg,
    lucasCosMultinom_pair_eq_binomAdd hreg]

/-- Two-parameter double-angle identity for `lucasSinMultinom`:
`\sin_{s,t}(\overline{2}_{u,v} x) = \sin_{s,t}(x, u) \cos_{s,t}(x, v) +`
`\cos_{s,t}(x, u) \sin_{s,t}(x, v)`. -/
theorem lucasSinMultinom_pair_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖) (x : ℂ) :
    lucasSinMultinom s t [v, u] x =
      lucasSin s t u x * lucasCos s t v x + lucasCos s t u x * lucasSin s t v x := by
  rw [lucasSinMultinom_pair_eq_binomAdd (regularLucasParams_of_norm_lt hsum hprod hlt),
    lucasSinBinomAdd_eq hsum hprod hφ hlt hu hv x x]

/-- Diagonal double-angle identity for `lucasSinMultinomConst`:
`\sin_{s,t}(\overline{2}_{u,u} x) = 2 \sin_{s,t}(x, u) \cos_{s,t}(x, u)`. -/
theorem lucasSinMultinomConst_two_eq {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (x : ℂ) :
    lucasSinMultinomConst s t u 2 x = 2 * lucasSin s t u x * lucasCos s t u x := by
  rw [lucasSinMultinomConst_def, show List.replicate 2 u = [u, u] from rfl,
    lucasSinMultinom_pair_eq hsum hprod hφ hlt hu hu x]
  ring

/-- Two-parameter double-angle identity for `lucasCosMultinom`:
`\cos_{s,t}(\overline{2}_{u,v} x) = \cos_{s,t}(x, u) \cos_{s,t}(x, v) -`
`\sin_{s,t}(x, u) \sin_{s,t}(x, v)`. -/
theorem lucasCosMultinom_pair_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖) (x : ℂ) :
    lucasCosMultinom s t [v, u] x =
      lucasCos s t u x * lucasCos s t v x - lucasSin s t u x * lucasSin s t v x := by
  rw [lucasCosMultinom_pair_eq_binomAdd (regularLucasParams_of_norm_lt hsum hprod hlt),
    lucasCosBinomAdd_eq hsum hprod hφ hlt hu hv x x]

/-- Diagonal double-angle identity for `lucasCosMultinomConst`:
`\cos_{s,t}(\overline{2}_{u,u} x) = \cos_{s,t}^2(x, u) - \sin_{s,t}^2(x, u)`. -/
theorem lucasCosMultinomConst_two_eq {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (x : ℂ) :
    lucasCosMultinomConst s t u 2 x = lucasCos s t u x ^ 2 - lucasSin s t u x ^ 2 := by
  rw [lucasCosMultinomConst_def, show List.replicate 2 u = [u, u] from rfl,
    lucasCosMultinom_pair_eq hsum hprod hφ hlt hu hu x]
  ring

/-- Two-parameter double-angle identity for `lucasTanMultinom`:
`\tan_{s,t}(\overline{2}_{u,v} x) = (\tan_{s,t}(x, u) + \tan_{s,t}(x, v)) /`
`(1 - \tan_{s,t}(x, u) \tan_{s,t}(x, v))`. -/
theorem lucasTanMultinom_pair_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖) {x : ℂ}
    (hcu : lucasCos s t u x ≠ 0) (hcv : lucasCos s t v x ≠ 0)
    (hden : 1 - lucasTan s t u x * lucasTan s t v x ≠ 0) :
    lucasTanMultinom s t [v, u] x =
      (lucasTan s t u x + lucasTan s t v x) /
        (1 - lucasTan s t u x * lucasTan s t v x) := by
  rw [lucasTanMultinom_pair_eq_binomAdd (regularLucasParams_of_norm_lt hsum hprod hlt),
    lucasTanBinomAdd_eq hsum hprod hφ hlt hu hv hcu hcv hden]

/-- Diagonal double-angle identity for `lucasTanMultinomConst`:
`\tan_{s,t}(\overline{2}_{u,u} x) = 2 \tan_{s,t}(x, u) / (1 - \tan_{s,t}^2(x, u))`. -/
theorem lucasTanMultinomConst_two_eq {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) {x : ℂ}
    (hcu : lucasCos s t u x ≠ 0) (hden : 1 - lucasTan s t u x ^ 2 ≠ 0) :
    lucasTanMultinomConst s t u 2 x =
      (2 * lucasTan s t u x) / (1 - lucasTan s t u x ^ 2) := by
  have hden' : 1 - lucasTan s t u x * lucasTan s t u x ≠ 0 := by rwa [← sq]
  rw [lucasTanMultinomConst_def, show List.replicate 2 u = [u, u] from rfl,
    lucasTanMultinom_pair_eq hsum hprod hφ hlt hu hu hcu hcu hden']
  ring

end DoubleAngleIdentities

/-! ### 3. Section 5.7: Special Values at `x = \pi_u` and Non-Classical Root Witness -/

section SpecialValuesLucasPi

/-- At any zero `\pi_u` of `\sin_{s,t}(\cdot, u)`, `\cos_{s,t}(\pi_u, u)^2 =`
`\cos_{s,t}(\overline{0}_{u,u} \pi_u)`. -/
theorem lucasCos_sq_eq_of_sin_eq_zero {s t φ ϕ u πu : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖)
    (hsin : lucasSin s t u πu = 0) :
    lucasCos s t u πu ^ 2 = lucasCosBinomZero s t u u πu := by
  have h := lucasSin_sq_add_cos_sq hsum hprod hφ hlt hu πu
  rw [hsin, zero_pow two_ne_zero, zero_add] at h
  exact h

/-- At any zero `\pi_u` of `\sin_{s,t}(\cdot, u)` with
`\cos_{s,t}(\overline{0}_{u,u} \pi_u) \neq 0`, `\cos_{s,t}(\pi_u, u) \neq 0`. -/
theorem lucasCos_ne_zero_of_sin_eq_zero {s t φ ϕ u πu : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖)
    (hsin : lucasSin s t u πu = 0) (hc0 : lucasCosBinomZero s t u u πu ≠ 0) :
    lucasCos s t u πu ≠ 0 := by
  intro hz
  apply hc0
  rw [← lucasCos_sq_eq_of_sin_eq_zero hsum hprod hφ hlt hu hsin, hz, zero_pow two_ne_zero]

/-- At any zero `\pi_u` of `\sin_{s,t}(\cdot, u)` with
`\cos_{s,t}(\overline{0}_{u,u} \pi_u) \neq 0`,
`\cos_{s,t}(\pi_u, u) = \pm \sqrt{\cos_{s,t}(\overline{0}_{u,u} \pi_u)}`. -/
theorem lucasCos_eq_sqrt_or_neg_sqrt {s t φ ϕ u πu : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖)
    (hsin : lucasSin s t u πu = 0) (hc0 : lucasCosBinomZero s t u u πu ≠ 0) :
    lucasCos s t u πu = Complex.sqrt (lucasCosBinomZero s t u u πu) ∨
      lucasCos s t u πu = -Complex.sqrt (lucasCosBinomZero s t u u πu) := by
  have hpyth := lucasSinTilde_sq_add_cosTilde_sq hsum hprod hφ hlt hu hc0
  rw [lucasSinTilde_def, hsin, zero_div, zero_pow two_ne_zero, zero_add] at hpyth
  have hsqrt_ne : Complex.sqrt (lucasCosBinomZero s t u u πu) ≠ 0 := by
    intro hz
    apply hc0
    rw [← Complex.sq_sqrt (lucasCosBinomZero s t u u πu), hz, zero_pow two_ne_zero]
  rcases sq_eq_one_iff.mp hpyth with hpos | hneg
  · left
    rw [lucasCosTilde_def, div_eq_iff hsqrt_ne, one_mul] at hpos
    exact hpos
  · right
    rw [lucasCosTilde_def, div_eq_iff hsqrt_ne, neg_one_mul] at hneg
    exact hneg

/-- Vanishing of all multinomial multiples `\sin_{s,t}(\overline{n}_u \pi_u) = 0` when
`\sin_{s,t}(\pi_u, u) = 0`. -/
theorem lucasSinMultinomConst_eq_zero_of_sin_eq_zero {s t φ ϕ u πu : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖)
    (hsin : lucasSin s t u πu = 0) (n : ℕ) :
    lucasSinMultinomConst s t u n πu = 0 := by
  have hreg := regularLucasParams_of_norm_lt hsum hprod hlt
  induction n with
  | zero => exact lucasSinMultinomConst_zero s t u πu
  | succ m ih =>
    rw [lucasSinMultinomConst_def, List.replicate_succ', ← lucasSinMultinomBinomAdd_diag hreg,
      lucasSinMultinomBinomAdd_const_one_eq hsum hprod hφ hlt hu hu m πu πu, ih, hsin]
    ring

/-- Exact power formula `\cos_{s,t}(\overline{n}_u \pi_u) = \cos_{s,t}(\pi_u, u)^n` when
`\sin_{s,t}(\pi_u, u) = 0`. -/
theorem lucasCosMultinomConst_eq_pow_of_sin_eq_zero {s t φ ϕ u πu : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖)
    (hsin : lucasSin s t u πu = 0) (n : ℕ) :
    lucasCosMultinomConst s t u n πu = lucasCos s t u πu ^ n := by
  have hreg := regularLucasParams_of_norm_lt hsum hprod hlt
  induction n with
  | zero => simp [lucasCosMultinomConst_zero]
  | succ m ih =>
    rw [lucasCosMultinomConst_def, List.replicate_succ', ← lucasCosMultinomBinomAdd_diag hreg,
      lucasCosMultinomBinomAdd_const_one_eq hsum hprod hφ hlt hu hu m πu πu, ih, hsin, pow_succ]
    ring

/-- Nonvanishing `\cos_{s,t}(\overline{n}_u \pi_u) \neq 0` when `\sin_{s,t}(\pi_u, u) = 0` and
`\cos_{s,t}(\overline{0}_{u,u} \pi_u) \neq 0`. -/
theorem lucasCosMultinomConst_ne_zero_of_sin_eq_zero {s t φ ϕ u πu : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖)
    (hsin : lucasSin s t u πu = 0) (hc0 : lucasCosBinomZero s t u u πu ≠ 0) (n : ℕ) :
    lucasCosMultinomConst s t u n πu ≠ 0 := by
  rw [lucasCosMultinomConst_eq_pow_of_sin_eq_zero hsum hprod hφ hlt hu hsin n]
  exact pow_ne_zero n (lucasCos_ne_zero_of_sin_eq_zero hsum hprod hφ hlt hu hsin hc0)

/-- Principal-root power form `\cos_{s,t}(\overline{n}_u \pi_u) =`
`\pm \sqrt{\cos_{s,t}(\overline{0}_{u,u} \pi_u)}^n` at zeros `\pi_u` of `\sin_{s,t}(\cdot, u)`. -/
theorem lucasCosMultinomConst_eq_pm_sqrt_pow {s t φ ϕ u πu : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖)
    (hsin : lucasSin s t u πu = 0) (hc0 : lucasCosBinomZero s t u u πu ≠ 0) (n : ℕ) :
    lucasCosMultinomConst s t u n πu =
        Complex.sqrt (lucasCosBinomZero s t u u πu) ^ n ∨
      lucasCosMultinomConst s t u n πu =
        -(Complex.sqrt (lucasCosBinomZero s t u u πu) ^ n) := by
  rw [lucasCosMultinomConst_eq_pow_of_sin_eq_zero hsum hprod hφ hlt hu hsin n]
  rcases lucasCos_eq_sqrt_or_neg_sqrt hsum hprod hφ hlt hu hsin hc0 with hpos | hneg
  · left
    rw [hpos]
  · rw [hneg]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      rw [← two_mul, pow_mul, neg_sq, ← pow_mul]
    · right
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
      ring

/-- Vanishing of `\tan_{s,t}(\overline{n}_u \pi_u) = 0` at zeros `\pi_u` of `\sin_{s,t}(\cdot, u)`
with `\cos_{s,t}(\overline{0}_{u,u} \pi_u) \neq 0`. -/
theorem lucasTanMultinomConst_eq_zero_of_sin_eq_zero {s t φ ϕ u πu : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖)
    (hsin : lucasSin s t u πu = 0) (hc0 : lucasCosBinomZero s t u u πu ≠ 0) (n : ℕ) :
    lucasTanMultinomConst s t u n πu = 0 := by
  rw [lucasTanMultinomConst_def, lucasTanMultinom_def, ← lucasSinMultinomConst_def,
    ← lucasCosMultinomConst_def,
    div_eq_iff (lucasCosMultinomConst_ne_zero_of_sin_eq_zero hsum hprod hφ hlt hu hsin hc0 n),
    zero_mul]
  exact lucasSinMultinomConst_eq_zero_of_sin_eq_zero hsum hprod hφ hlt hu hsin n

end SpecialValuesLucasPi

/-! ### 4. Non-Classical Joint Non-Vacuity Witness at `(s, t, u) = (3, -2, 1)` -/

section LucasPiWitness

private lemma lucasU_three_two_real : ∀ m : ℕ, lucasU (3 : ℝ) 2 m = (2 : ℝ) ^ m - 1
  | 0 => by simp [lucasU_zero]
  | 1 => by norm_num [lucasU_one]
  | m + 2 => by
    rw [lucasU_add_two, lucasU_three_two_real (m + 1), lucasU_three_two_real m]
    simp only [pow_succ]
    ring

private lemma lucasU_three_two_succ_pos (m : ℕ) : 0 < lucasU (3 : ℝ) 2 (m + 1) := by
  rw [lucasU_three_two_real]
  have hp : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

private lemma lucasFactorial_three_two_pos : ∀ n : ℕ, 0 < lucasFactorial (3 : ℝ) 2 n
  | 0 => by simp [lucasFactorial_zero]
  | n + 1 => by
    rw [lucasFactorial_succ]
    exact mul_pos (lucasFactorial_three_two_pos n) (lucasU_three_two_succ_pos n)

private lemma lucasFactorial_three_two_vals :
    lucasFactorial (3 : ℝ) 2 0 = 1 ∧
      lucasFactorial (3 : ℝ) 2 1 = 1 ∧
      lucasFactorial (3 : ℝ) 2 2 = 3 ∧
      lucasFactorial (3 : ℝ) 2 3 = 21 ∧
      lucasFactorial (3 : ℝ) 2 4 = 315 ∧
      lucasFactorial (3 : ℝ) 2 5 = 9765 ∧
      lucasFactorial (3 : ℝ) 2 6 = 615195 := by
  have h2 : lucasFactorial (3 : ℝ) 2 2 = 3 := by
    rw [lucasFactorial_succ, lucasFactorial_one, lucasU_three_two_real]; norm_num
  have h3 : lucasFactorial (3 : ℝ) 2 3 = 21 := by
    rw [lucasFactorial_succ, h2, lucasU_three_two_real]; norm_num
  have h4 : lucasFactorial (3 : ℝ) 2 4 = 315 := by
    rw [lucasFactorial_succ, h3, lucasU_three_two_real]; norm_num
  have h5 : lucasFactorial (3 : ℝ) 2 5 = 9765 := by
    rw [lucasFactorial_succ, h4, lucasU_three_two_real]; norm_num
  have h6 : lucasFactorial (3 : ℝ) 2 6 = 615195 := by
    rw [lucasFactorial_succ, h5, lucasU_three_two_real]; norm_num
  exact ⟨lucasFactorial_zero _ _, lucasFactorial_one _ _, h2, h3, h4, h5, h6⟩

private lemma lucasFactorial_three_two_ge_six_add :
    ∀ j : ℕ, (615195 : ℝ) * (63 : ℝ) ^ j ≤ lucasFactorial (3 : ℝ) 2 (6 + j)
  | 0 => by simp [lucasFactorial_three_two_vals.2.2.2.2.2.2]
  | j + 1 => by
    rw [show 6 + (j + 1) = (6 + j) + 1 by omega, lucasFactorial_succ, pow_succ]
    have hu : (63 : ℝ) ≤ lucasU (3 : ℝ) 2 (6 + j + 1) := by
      rw [lucasU_three_two_real]
      have hp : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ (6 + j + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
    have hih := lucasFactorial_three_two_ge_six_add j
    calc
      (615195 : ℝ) * ((63 : ℝ) ^ j * 63)
        = ((615195 : ℝ) * (63 : ℝ) ^ j) * 63 := by ring
      _ ≤ lucasFactorial (3 : ℝ) 2 (6 + j) * lucasU (3 : ℝ) 2 (6 + j + 1) :=
        mul_le_mul hih hu (by positivity) (lucasFactorial_three_two_pos (6 + j)).le

private noncomputable def sinTermThreeNegTwo (x : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * x ^ (2 * n + 1) / lucasFactorial (3 : ℝ) 2 (2 * n + 1)

private noncomputable def cosTermThreeNegTwo (x : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * x ^ (2 * n) / lucasFactorial (3 : ℝ) 2 (2 * n)

private lemma lucasFactorial_three_two_cast (k : ℕ) :
    lucasFactorial (3 : ℂ) (-(-2 : ℂ)) k = ((lucasFactorial (3 : ℝ) 2 k : ℝ) : ℂ) := by
  have h := (map_lucasFactorial Complex.ofRealHom (3 : ℝ) 2 k).symm
  simpa using h

private lemma lucasSin_three_neg_two_ofReal (x : ℝ) :
    lucasSin 3 (-2) 1 (x : ℂ) = ((∑' n : ℕ, sinTermThreeNegTwo x n : ℝ) : ℂ) := by
  rw [lucasSin_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [one_pow, mul_one, lucasFactorial_three_two_cast]
  unfold sinTermThreeNegTwo
  push_cast
  ring

private lemma lucasCos_three_neg_two_ofReal (x : ℝ) :
    lucasCos 3 (-2) 1 (x : ℂ) = ((∑' n : ℕ, cosTermThreeNegTwo x n : ℝ) : ℂ) := by
  rw [lucasCos_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [one_pow, mul_one, lucasFactorial_three_two_cast]
  unfold cosTermThreeNegTwo
  push_cast
  ring

private lemma norm_sinTermThreeNegTwo_tail_le {x : ℝ} (hx : |x| ≤ 5) (i : ℕ) :
    ‖sinTermThreeNegTwo x (i + 3)‖ ≤
      (78125 / 38757285 : ℝ) * (25 / 3969 : ℝ) ^ i := by
  have hfac_pos := lucasFactorial_three_two_pos (2 * (i + 3) + 1)
  have hfac_ge :
      (38757285 : ℝ) * (3969 : ℝ) ^ i ≤ lucasFactorial (3 : ℝ) 2 (2 * (i + 3) + 1) := by
    have h := lucasFactorial_three_two_ge_six_add (2 * i + 1)
    rw [show 6 + (2 * i + 1) = 2 * (i + 3) + 1 by omega, pow_succ, pow_mul] at h
    calc
      (38757285 : ℝ) * (3969 : ℝ) ^ i
        = (615195 : ℝ) * (((63 : ℝ) ^ 2) ^ i * 63) := by norm_num; ring
      _ ≤ lucasFactorial (3 : ℝ) 2 (2 * (i + 3) + 1) := h
  have hxpow : |x| ^ (2 * (i + 3) + 1) ≤ (78125 : ℝ) * (25 : ℝ) ^ i := by
    have hp : |x| ^ (2 * (i + 3) + 1) ≤ (5 : ℝ) ^ (2 * (i + 3) + 1) :=
      pow_le_pow_left₀ (abs_nonneg x) hx _
    have h5 : (5 : ℝ) ^ (2 * (i + 3) + 1) = (78125 : ℝ) * (25 : ℝ) ^ i := by
      rw [show 2 * (i + 3) + 1 = 7 + 2 * i by omega, pow_add, pow_mul]
      norm_num
    linarith
  rw [Real.norm_eq_abs, sinTermThreeNegTwo, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_pow, abs_of_pos hfac_pos]
  calc
    |x| ^ (2 * (i + 3) + 1) / lucasFactorial (3 : ℝ) 2 (2 * (i + 3) + 1)
      ≤ ((78125 : ℝ) * (25 : ℝ) ^ i) / ((38757285 : ℝ) * (3969 : ℝ) ^ i) := by
        exact div_le_div₀ (by positivity) hxpow (by positivity) hfac_ge
    _ = (78125 / 38757285 : ℝ) * (25 / 3969 : ℝ) ^ i := by
        rw [div_pow]
        ring

private lemma sinTermThreeNegTwo_tail_abs_le {x : ℝ} (hx : |x| ≤ 5) :
    Summable (fun i : ℕ ↦ sinTermThreeNegTwo x (i + 3)) ∧
      |∑' i : ℕ, sinTermThreeNegTwo x (i + 3)| ≤ 1 / 100 := by
  have hgeom : Summable (fun i : ℕ ↦ (78125 / 38757285 : ℝ) * (25 / 3969 : ℝ) ^ i) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnorm_summ : Summable (fun i : ℕ ↦ ‖sinTermThreeNegTwo x (i + 3)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_sinTermThreeNegTwo_tail_le hx) hgeom
  refine ⟨hnorm_summ.of_norm, ?_⟩
  rw [← Real.norm_eq_abs]
  calc
    ‖∑' i : ℕ, sinTermThreeNegTwo x (i + 3)‖
      ≤ ∑' i : ℕ, ‖sinTermThreeNegTwo x (i + 3)‖ := norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' i : ℕ, (78125 / 38757285 : ℝ) * (25 / 3969 : ℝ) ^ i :=
      hnorm_summ.tsum_le_tsum (norm_sinTermThreeNegTwo_tail_le hx) hgeom
    _ = (78125 / 38757285 : ℝ) * (1 - 25 / 3969 : ℝ)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ ≤ 1 / 100 := by norm_num

private lemma norm_cosTermThreeNegTwo_tail_le {x : ℝ} (hx : |x| ≤ 5) (i : ℕ) :
    ‖cosTermThreeNegTwo x (i + 3)‖ ≤
      (15625 / 615195 : ℝ) * (25 / 3969 : ℝ) ^ i := by
  have hfac_pos := lucasFactorial_three_two_pos (2 * (i + 3))
  have hfac_ge :
      (615195 : ℝ) * (3969 : ℝ) ^ i ≤ lucasFactorial (3 : ℝ) 2 (2 * (i + 3)) := by
    have h := lucasFactorial_three_two_ge_six_add (2 * i)
    rw [show 6 + 2 * i = 2 * (i + 3) by omega, pow_mul] at h
    simpa [show (63 : ℝ) ^ 2 = 3969 by norm_num] using h
  have hxpow : |x| ^ (2 * (i + 3)) ≤ (15625 : ℝ) * (25 : ℝ) ^ i := by
    have hp : |x| ^ (2 * (i + 3)) ≤ (5 : ℝ) ^ (2 * (i + 3)) :=
      pow_le_pow_left₀ (abs_nonneg x) hx _
    have h5 : (5 : ℝ) ^ (2 * (i + 3)) = (15625 : ℝ) * (25 : ℝ) ^ i := by
      rw [show 2 * (i + 3) = 6 + 2 * i by omega, pow_add, pow_mul]
      norm_num
    linarith
  rw [Real.norm_eq_abs, cosTermThreeNegTwo, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_pow, abs_of_pos hfac_pos]
  calc
    |x| ^ (2 * (i + 3)) / lucasFactorial (3 : ℝ) 2 (2 * (i + 3))
      ≤ ((15625 : ℝ) * (25 : ℝ) ^ i) / ((615195 : ℝ) * (3969 : ℝ) ^ i) := by
        exact div_le_div₀ (by positivity) hxpow (by positivity) hfac_ge
    _ = (15625 / 615195 : ℝ) * (25 / 3969 : ℝ) ^ i := by
        rw [div_pow]
        ring

private lemma cosTermThreeNegTwo_tail_abs_le {x : ℝ} (hx : |x| ≤ 5) :
    Summable (fun i : ℕ ↦ cosTermThreeNegTwo x (i + 3)) ∧
      |∑' i : ℕ, cosTermThreeNegTwo x (i + 3)| ≤ 1 / 10 := by
  have hgeom : Summable (fun i : ℕ ↦ (15625 / 615195 : ℝ) * (25 / 3969 : ℝ) ^ i) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnorm_summ : Summable (fun i : ℕ ↦ ‖cosTermThreeNegTwo x (i + 3)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cosTermThreeNegTwo_tail_le hx) hgeom
  refine ⟨hnorm_summ.of_norm, ?_⟩
  rw [← Real.norm_eq_abs]
  calc
    ‖∑' i : ℕ, cosTermThreeNegTwo x (i + 3)‖
      ≤ ∑' i : ℕ, ‖cosTermThreeNegTwo x (i + 3)‖ := norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' i : ℕ, (15625 / 615195 : ℝ) * (25 / 3969 : ℝ) ^ i :=
      hnorm_summ.tsum_le_tsum (norm_cosTermThreeNegTwo_tail_le hx) hgeom
    _ = (15625 / 615195 : ℝ) * (1 - 25 / 3969 : ℝ)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ ≤ 1 / 10 := by norm_num

private lemma lucasSin_three_neg_two_four_pos :
    0 < (lucasSin 3 (-2) 1 (4 : ℂ)).re := by
  obtain ⟨_, hf1, _, hf3, _, hf5, _⟩ := lucasFactorial_three_two_vals
  obtain ⟨hsumm, htail⟩ := sinTermThreeNegTwo_tail_abs_le (x := 4) (by norm_num)
  have hcast : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
  have hhead : ∑ i ∈ Finset.range 3, sinTermThreeNegTwo 4 i = 10324 / 9765 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    unfold sinTermThreeNegTwo
    rw [hf1, hf3, hf5]
    norm_num
  rw [hcast, lucasSin_three_neg_two_ofReal, Complex.ofReal_re, ← hsumm.sum_add_tsum_nat_add',
    hhead]
  have hlow := neg_abs_le (∑' i : ℕ, sinTermThreeNegTwo 4 (i + 3))
  linarith

private lemma lucasSin_three_neg_two_five_neg :
    (lucasSin 3 (-2) 1 (5 : ℂ)).re < 0 := by
  obtain ⟨_, hf1, _, hf3, _, hf5, _⟩ := lucasFactorial_three_two_vals
  obtain ⟨hsumm, htail⟩ := sinTermThreeNegTwo_tail_abs_le (x := 5) (by norm_num)
  have hcast : (5 : ℂ) = ((5 : ℝ) : ℂ) := by norm_num
  have hhead : ∑ i ∈ Finset.range 3, sinTermThreeNegTwo 5 i = -1235 / 1953 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    unfold sinTermThreeNegTwo
    rw [hf1, hf3, hf5]
    norm_num
  rw [hcast, lucasSin_three_neg_two_ofReal, Complex.ofReal_re, ← hsumm.sum_add_tsum_nat_add',
    hhead]
  have hhigh := le_abs_self (∑' i : ℕ, sinTermThreeNegTwo 5 (i + 3))
  linarith

private lemma lucasCos_three_neg_two_neg_on_Icc {x : ℝ} (hx4 : 4 ≤ x) (hx5 : x ≤ 5) :
    (lucasCos 3 (-2) 1 (x : ℂ)).re < 0 := by
  obtain ⟨hf0, _, hf2, _, hf4, _, _⟩ := lucasFactorial_three_two_vals
  have hxabs : |x| ≤ 5 := abs_le.mpr ⟨by linarith, hx5⟩
  obtain ⟨hsumm, htail⟩ := cosTermThreeNegTwo_tail_abs_le hxabs
  have hhead : ∑ i ∈ Finset.range 3, cosTermThreeNegTwo x i = 1 - x ^ 2 / 3 + x ^ 4 / 315 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    unfold cosTermThreeNegTwo
    rw [hf0, hf2, hf4]
    ring
  rw [lucasCos_three_neg_two_ofReal, Complex.ofReal_re, ← hsumm.sum_add_tsum_nat_add', hhead]
  have hx2 : (16 : ℝ) ≤ x ^ 2 := by nlinarith
  have hx2_le : x ^ 2 ≤ 25 := by nlinarith
  have hx4_le : x ^ 4 ≤ 625 := by nlinarith
  have hhigh := le_abs_self (∑' i : ℕ, cosTermThreeNegTwo x (i + 3))
  linarith

/-- Non-classical joint non-vacuity witness at `(s, t, u) = (3, -2, 1)` (`\varphi = 2`,
`\phi = 1`, `\{m\}_{3,-2} = 2^m - 1`): there exists `\pi_1 \in (4, 5)` such that
`\sin_{3,-2}(\pi_1, 1) = 0`, `\mathrm{Re}\,\cos_{3,-2}(\pi_1, 1) < 0`,
`\cos_{3,-2}(\overline{0}_{1,1} \pi_1) \neq 0`, and
`\mathrm{Re}\,\sqrt{\cos_{3,-2}(\overline{0}_{1,1} \pi_1)} > 0`. -/
theorem exists_lucasPi_three_neg_two :
    ∃ π₁ : ℝ, 4 < π₁ ∧ π₁ < 5 ∧
      lucasSin 3 (-2) 1 (π₁ : ℂ) = 0 ∧
      (lucasCos 3 (-2) 1 (π₁ : ℂ)).re < 0 ∧
      lucasCosBinomZero 3 (-2) 1 1 (π₁ : ℂ) ≠ 0 ∧
      0 < (Complex.sqrt (lucasCosBinomZero 3 (-2) 1 1 (π₁ : ℂ))).re := by
  let f : ℝ → ℝ := fun x ↦ (lucasSin 3 (-2) 1 (x : ℂ)).re
  have hdiff := differentiable_lucasSin (s := 3) (t := -2) (φ := 2) (ϕ := 1) (u := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcont : Continuous f :=
    Complex.continuous_re.comp (hdiff.continuous.comp Complex.continuous_ofReal)
  have hf4 : 0 < f 4 := by
    simpa [f] using lucasSin_three_neg_two_four_pos
  have hf5 : f 5 < 0 := by
    simpa [f] using lucasSin_three_neg_two_five_neg
  obtain ⟨π₁, ⟨h4le, hle5⟩, hroot⟩ :=
    intermediate_value_Icc' (by norm_num : (4 : ℝ) ≤ 5) hcont.continuousOn ⟨hf5.le, hf4.le⟩
  have h4lt : 4 < π₁ := lt_of_le_of_ne h4le fun h ↦ by subst h; linarith
  have hlt5 : π₁ < 5 := lt_of_le_of_ne hle5 fun h ↦ by subst h; linarith
  have hsin0 : lucasSin 3 (-2) 1 (π₁ : ℂ) = 0 := by
    have hre : (∑' n : ℕ, sinTermThreeNegTwo π₁ n) = 0 := by
      simpa [f, lucasSin_three_neg_two_ofReal] using hroot
    rw [lucasSin_three_neg_two_ofReal, hre, Complex.ofReal_zero]
  have hcos_re : (lucasCos 3 (-2) 1 (π₁ : ℂ)).re < 0 :=
    lucasCos_three_neg_two_neg_on_Icc h4le hle5
  have hcos_real : lucasCos 3 (-2) 1 (π₁ : ℂ) = (((lucasCos 3 (-2) 1 (π₁ : ℂ)).re : ℝ) : ℂ) := by
    rw [lucasCos_three_neg_two_ofReal]
    simp
  have hc0_eq :
      lucasCosBinomZero 3 (-2) 1 1 (π₁ : ℂ) =
        ((((lucasCos 3 (-2) 1 (π₁ : ℂ)).re ^ 2 : ℝ)) : ℂ) := by
    rw [← lucasCos_sq_eq_of_sin_eq_zero (φ := 2) (ϕ := 1) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hsin0,
      hcos_real]
    push_cast
    rfl
  have hsq_pos : 0 < (lucasCos 3 (-2) 1 (π₁ : ℂ)).re ^ 2 := sq_pos_of_neg hcos_re
  have hc0_ne : lucasCosBinomZero 3 (-2) 1 1 (π₁ : ℂ) ≠ 0 := by
    rw [hc0_eq]
    exact Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  have hsqrt_pos : 0 < (Complex.sqrt (lucasCosBinomZero 3 (-2) 1 1 (π₁ : ℂ))).re := by
    rw [Complex.sqrt_re_pos_iff, Complex.mem_slitPlane_iff, hc0_eq, Complex.ofReal_re]
    exact Or.inl hsq_pos
  exact ⟨π₁, h4lt, hlt5, hsin0, hcos_re, hc0_ne, hsqrt_pos⟩

end LucasPiWitness

/-! ### 5. Section 5.8: `\pi_u`-Translation Identities -/

section PeriodicIdentities

/-- Repaired `\pi_u`-translation identity for `lucasSinMultinomBinomAdd`:
`\sin_{s,t}(\overline{n}_u \pi_u \oplus_{1,v} x) = \cos_{s,t}(\pi_u, u)^n \sin_{s,t}(x, v)`. -/
theorem lucasSinMultinomBinomAdd_lucasPi_eq {s t φ ϕ u v πu : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (hsin : lucasSin s t u πu = 0) (n : ℕ) (x : ℂ) :
    lucasSinMultinomBinomAdd s t (List.replicate n u) [v] πu x =
      lucasCos s t u πu ^ n * lucasSin s t v x := by
  rw [lucasSinMultinomBinomAdd_const_one_eq hsum hprod hφ hlt hu hv n πu x,
    lucasSinMultinomConst_eq_zero_of_sin_eq_zero hsum hprod hφ hlt hu hsin n,
    lucasCosMultinomConst_eq_pow_of_sin_eq_zero hsum hprod hφ hlt hu hsin n]
  ring

/-- Repaired `\pi_u`-translation identity for `lucasCosMultinomBinomAdd`:
`\cos_{s,t}(\overline{n}_u \pi_u \oplus_{1,v} x) = \cos_{s,t}(\pi_u, u)^n \cos_{s,t}(x, v)`. -/
theorem lucasCosMultinomBinomAdd_lucasPi_eq {s t φ ϕ u v πu : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (hsin : lucasSin s t u πu = 0) (n : ℕ) (x : ℂ) :
    lucasCosMultinomBinomAdd s t (List.replicate n u) [v] πu x =
      lucasCos s t u πu ^ n * lucasCos s t v x := by
  rw [lucasCosMultinomBinomAdd_const_one_eq hsum hprod hφ hlt hu hv n πu x,
    lucasSinMultinomConst_eq_zero_of_sin_eq_zero hsum hprod hφ hlt hu hsin n,
    lucasCosMultinomConst_eq_pow_of_sin_eq_zero hsum hprod hφ hlt hu hsin n]
  ring

/-- Principal-root `\pm` corollary for `\sin_{s,t}(\overline{n}_u \pi_u \oplus_{1,v} x)`. -/
theorem lucasSinMultinomBinomAdd_lucasPi_eq_pm_sqrt {s t φ ϕ u v πu : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (hsin : lucasSin s t u πu = 0) (hc0 : lucasCosBinomZero s t u u πu ≠ 0) (n : ℕ) (x : ℂ) :
    lucasSinMultinomBinomAdd s t (List.replicate n u) [v] πu x =
        Complex.sqrt (lucasCosBinomZero s t u u πu) ^ n * lucasSin s t v x ∨
      lucasSinMultinomBinomAdd s t (List.replicate n u) [v] πu x =
        -(Complex.sqrt (lucasCosBinomZero s t u u πu) ^ n * lucasSin s t v x) := by
  rw [lucasSinMultinomBinomAdd_lucasPi_eq hsum hprod hφ hlt hu hv hsin n x,
    ← lucasCosMultinomConst_eq_pow_of_sin_eq_zero hsum hprod hφ hlt hu hsin n]
  rcases lucasCosMultinomConst_eq_pm_sqrt_pow hsum hprod hφ hlt hu hsin hc0 n with hpos | hneg
  · left
    rw [hpos]
  · right
    rw [hneg, neg_mul]

/-- Principal-root `\pm` corollary for `\cos_{s,t}(\overline{n}_u \pi_u \oplus_{1,v} x)`. -/
theorem lucasCosMultinomBinomAdd_lucasPi_eq_pm_sqrt {s t φ ϕ u v πu : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (hsin : lucasSin s t u πu = 0) (hc0 : lucasCosBinomZero s t u u πu ≠ 0) (n : ℕ) (x : ℂ) :
    lucasCosMultinomBinomAdd s t (List.replicate n u) [v] πu x =
        Complex.sqrt (lucasCosBinomZero s t u u πu) ^ n * lucasCos s t v x ∨
      lucasCosMultinomBinomAdd s t (List.replicate n u) [v] πu x =
        -(Complex.sqrt (lucasCosBinomZero s t u u πu) ^ n * lucasCos s t v x) := by
  rw [lucasCosMultinomBinomAdd_lucasPi_eq hsum hprod hφ hlt hu hv hsin n x,
    ← lucasCosMultinomConst_eq_pow_of_sin_eq_zero hsum hprod hφ hlt hu hsin n]
  rcases lucasCosMultinomConst_eq_pm_sqrt_pow hsum hprod hφ hlt hu hsin hc0 n with hpos | hneg
  · left
    rw [hpos]
  · right
    rw [hneg, neg_mul]

/-- Exact `\pi_u`-periodicity of `lucasTanMultinomBinomAdd`:
`\tan_{s,t}(\overline{n}_u \pi_u \oplus_{1,v} x) = \tan_{s,t}(x, v)`. -/
theorem lucasTanMultinomBinomAdd_lucasPi_eq {s t φ ϕ u v πu : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (hsin : lucasSin s t u πu = 0) (hc0 : lucasCosBinomZero s t u u πu ≠ 0) (n : ℕ) (x : ℂ) :
    lucasTanMultinomBinomAdd s t (List.replicate n u) [v] πu x = lucasTan s t v x := by
  have hc_ne : lucasCos s t u πu ^ n ≠ 0 :=
    pow_ne_zero n (lucasCos_ne_zero_of_sin_eq_zero hsum hprod hφ hlt hu hsin hc0)
  rw [lucasTanMultinomBinomAdd_def,
    lucasSinMultinomBinomAdd_lucasPi_eq hsum hprod hφ hlt hu hv hsin n x,
    lucasCosMultinomBinomAdd_lucasPi_eq hsum hprod hφ hlt hu hv hsin n x,
    mul_div_mul_left _ _ hc_ne, ← lucasTan_eq_div]

/-- Exact `\pi_u`-periodicity of `lucasCotMultinomBinomAdd`:
`\cot_{s,t}(\overline{n}_u \pi_u \oplus_{1,v} x) = \cot_{s,t}(x, v)`. -/
theorem lucasCotMultinomBinomAdd_lucasPi_eq {s t φ ϕ u v πu : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (hsin : lucasSin s t u πu = 0) (hc0 : lucasCosBinomZero s t u u πu ≠ 0) (n : ℕ) (x : ℂ) :
    lucasCotMultinomBinomAdd s t (List.replicate n u) [v] πu x = lucasCot s t v x := by
  have hc_ne : lucasCos s t u πu ^ n ≠ 0 :=
    pow_ne_zero n (lucasCos_ne_zero_of_sin_eq_zero hsum hprod hφ hlt hu hsin hc0)
  rw [lucasCotMultinomBinomAdd_def,
    lucasCosMultinomBinomAdd_lucasPi_eq hsum hprod hφ hlt hu hv hsin n x,
    lucasSinMultinomBinomAdd_lucasPi_eq hsum hprod hφ hlt hu hv hsin n x,
    mul_div_mul_left _ _ hc_ne, ← lucasCot_eq_div]

end PeriodicIdentities

end Papers.arxiv_2601_15272
