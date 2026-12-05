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

public import Papers.arxiv_2601_15272.Exponential

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Section 4 (Part II): Binomial & Multinomial Lucas Exponentials (`arXiv:2601.15272`)

This file formalizes Sections 4 (lines 486–596) of Ronald Orozco López, *Lucas-Pantograph Type
Exponential, Trigonometric, and Hyperbolic Functions* (`arXiv:2601.15272`, v1, 2026-01-21):

* Definition 6 (`\label{def_expbin}`, Eqs. (42)–(43)): the `(u, v)`-binomial Lucas exponential
  `lucasExpBinomAdd s t u v x y`, its factorization `lucasExp s t u x * lucasExp s t v y`, and
  the characteristic-root specialization `lucasExpPlus s t x * lucasExpMinus s t y`;
* Proposition 1 (Eqs. (44)–(45)): repaired Eq. (44) via `lucasExpBinomZero` and Eq. (45)
  `lucasExpPlus s t z * lucasExpMinus s t (-z) = 1` on the convergence disk;
* Theorem 5 (lines 508–516): Lucas derivatives and definite Lucas-integrals of
  `lucasExpBinomAdd`;
* Theorem 6 (`\label{prop_exp_prod}`, Eqs. (46)–(50)): proportional FDE on the convergence disk
  (Eqs. (46)–(48)), Lucas integration by parts (Eq. (49)), and repaired root-parameter
  antiderivative and definite integral (Eq. (50));
* Definition 7 and Proposition 2 (`\label{prop_prod_nexp}`, Eqs. (51)–(52)): the `u`-multinomial
  Lucas exponential `lucasExpMultinom s t us z` and its `n`-fold product identity.

## Source correspondence

* `main.tex` (Section 4, lines 486–596):
  * Definition 6 (`\label{def_expbin}`, Eqs. (42)–(43)): `lucasExpBinomAdd`,
    `lucasExpBinomSub`, `lucasExpBinomAdd_eq_mul`, `lucasExpBinomAdd_eq_mul_of_norm_lt`,
    `lucasExpBinomAdd_roots_eq_mul`, `lucasExpBinomAdd_roots_eq_lucasExpPlus_mul_minus`
  * Proposition 1 (Eqs. (44)–(45), lines 497–506): `lucasExpBinomZero`,
    `lucasExp_neg_eq_div_lucasExpBinomZero_right`,
    `lucasExp_neg_eq_div_lucasExpBinomZero_left`, `lucasExp_roots_mul_neg_eq_one`,
    `lucasExpPlus_mul_lucasExpMinus_neg_eq_one`
  * Theorem 5 (lines 508–516): `lucasDerivST_lucasExpBinomAdd_left`,
    `lucasDerivST_lucasExpBinomAdd_right`, `lucasIntegral_lucasExpBinomAdd_left`,
    `lucasIntegral_lucasExpBinomAdd_right`
  * Theorem 6 (`\label{prop_exp_prod}`, Eqs. (46)–(50), lines 518–544):
    `lucasDerivST_lucasExpBinomAdd_diag`, `lucasDerivST_lucasExpBinomAdd_roots_diag`,
    `lucasIntegral_lucasExpBinomAdd_ibp`, `lucasDerivST_lucasExpBinomAdd_roots_antideriv`,
    `lucasIntegral_lucasExpBinomAdd_roots_diag`
  * Definition 7 & Proposition 2 (`\label{prop_prod_nexp}`, Eqs. (51)–(52), lines 583–595):
    `lucasExpMultinom`, `lucasExpMultinom_eq_prod`

## Formalization Notes

* Proposition 1, Eq. (44) (line 500) states
  `exp_{s,t}(-x, u) = exp_{s,t}(\overline{0}_{u,v} x) / exp_{s,t}(x, v)`; since
  `(\overline{0}_{u,v} x)^{(n)} = (x ⊖_{u,v} x)^{(n)}`, the numerator factors as
  `exp_{s,t}(x, u) * exp_{s,t}(-x, v)`, giving
  `exp_{s,t}(-x, v) = exp_{s,t}(\overline{0}_{u,v} x) / exp_{s,t}(x, u)` (equivalently
  `exp_{s,t}(-x, u) = exp_{s,t}(\overline{0}_{v,u} x) / exp_{s,t}(x, v)`).
* Theorem 6 item 2, Eq. (50) (lines 539–542) writes prefactor `(α * ϕ) / (α * ϕ + β * φ)` under
  `α ≠ φ, β ≠ -ϕ`; solving Eq. (47) at `(u, v) = (φ, ϕ)` multiplies `(φ / α)` by
  `(α * ϕ) / (α * ϕ + β * φ)`, yielding true prefactor
  `(φ * ϕ) / (α * ϕ + β * φ) = -t / (α * ϕ + β * φ)` whenever `α * ϕ + β * φ ≠ 0`.
  See `README.md#formalization-notes` and `Errata.lean`.
-/

public section

namespace Papers.arxiv_2601_15272

open LinearRecurrence

/-! ### 1. Binomial Lucas Exponentials, Proposition 1, and Theorems 5–6 -/

section BinomialLucasExp

/-- The `(u, v)`-binomial Lucas exponential
`exp_{s,t}(x ⊕_{u,v} y) = ∑' n : ℕ, (x ⊕_{u,v} y)_{s,t}^{(n)} / {n}_{s,t}!`. -/
noncomputable def lucasExpBinomAdd (s t u v x y : ℂ) : ℂ :=
  ∑' n : ℕ, lucasBinomAdd s t u v x y n / lucasFactorial s (-t) n

/-- Difference variant `exp_{s,t}(x ⊖_{u,v} y) = exp_{s,t}(x ⊕_{u,v} (-y))`. -/
noncomputable def lucasExpBinomSub (s t u v x y : ℂ) : ℂ :=
  lucasExpBinomAdd s t u v x (-y)

/-- Definitional series formula for `lucasExpBinomAdd`. -/
theorem lucasExpBinomAdd_def (s t u v x y : ℂ) :
    lucasExpBinomAdd s t u v x y =
      ∑' n : ℕ, lucasBinomAdd s t u v x y n / lucasFactorial s (-t) n := by
  unfold lucasExpBinomAdd
  rfl

/-- Definitional formula for `lucasExpBinomSub`. -/
theorem lucasExpBinomSub_def (s t u v x y : ℂ) :
    lucasExpBinomSub s t u v x y = lucasExpBinomAdd s t u v x (-y) := by
  unfold lucasExpBinomSub
  rfl

/-- Binomial exponential factorization:
`exp_{s,t}(x ⊕_{u,v} y) = exp_{s,t}(x, u) * exp_{s,t}(y, v)` under norm-summability. -/
theorem lucasExpBinomAdd_eq_mul {s t : ℂ} (hreg : RegularLucasParams s t) {u v x y : ℂ}
    (hu : Summable fun n : ℕ ↦ ‖u ^ (n.choose 2) * (x ^ n / lucasFactorial s (-t) n)‖)
    (hv : Summable fun n : ℕ ↦ ‖v ^ (n.choose 2) * (y ^ n / lucasFactorial s (-t) n)‖) :
    lucasExpBinomAdd s t u v x y = lucasExp s t u x * lucasExp s t v y := by
  rw [lucasExp_eq_tsum, lucasExp_eq_tsum]
  have hconv := lucasSeqExp_mul_lucasSeqExp hreg hu hv
  simp only [lucasSeqExp_def] at hconv
  rw [hconv, lucasExpBinomAdd]
  refine tsum_congr fun n ↦ ?_
  rw [lucasBinomAdd_def, div_eq_mul_inv, Finset.sum_mul]
  simp only [one_pow, one_div]
  rw [Finset.sum_mul]

/-- Entire-parameter specialization of binomial exponential factorization (`‖u‖, ‖v‖ < ‖φ‖`). -/
theorem lucasExpBinomAdd_eq_mul_of_norm_lt {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (x y : ℂ) :
    lucasExpBinomAdd s t u v x y = lucasExp s t u x * lucasExp s t v y :=
  lucasExpBinomAdd_eq_mul (regularLucasParams_of_norm_lt hsum hprod hlt)
    (summable_norm_lucasExp_entire hsum hprod hφ hlt hu)
    (summable_norm_lucasExp_entire hsum hprod hφ hlt hv)

/-- Characteristic-root specialization (`u = φ, v = ϕ`):
`exp_{s,t}(x ⊕_{φ,ϕ} y) = exp_{s,t}(x, φ) * exp_{s,t}(y, ϕ)` on the convergence disk. -/
theorem lucasExpBinomAdd_roots_eq_mul {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖)
    {x y : ℂ}
    (hx : ‖x‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖)
    (hy : ‖y‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖) :
    lucasExpBinomAdd s t φ ϕ x y = lucasExp s t φ x * lucasExp s t ϕ y :=
  lucasExpBinomAdd_eq_mul (regularLucasParams_of_norm_lt hsum hprod hlt)
    (summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) hx)
    (summable_norm_lucasExp_disk hsum hprod hφ hlt hlt.le hy)

/-- Named-specialization factorization:
`exp_{s,t}(x ⊕_{φ,ϕ} y) = lucasExpPlus s t x * lucasExpMinus s t y` on the convergence disk. -/
theorem lucasExpBinomAdd_roots_eq_lucasExpPlus_mul_minus {s t : ℂ}
    (hφ : lucasRootPlus s t ≠ 0) (hlt : ‖lucasRootMinus s t‖ < ‖lucasRootPlus s t‖) {x y : ℂ}
    (hx : ‖x‖ < (1 - ‖lucasRootMinus s t / lucasRootPlus s t‖) /
      ‖1 - lucasRootMinus s t / lucasRootPlus s t‖)
    (hy : ‖y‖ < (1 - ‖lucasRootMinus s t / lucasRootPlus s t‖) /
      ‖1 - lucasRootMinus s t / lucasRootPlus s t‖) :
    lucasExpBinomAdd s t (lucasRootPlus s t) (lucasRootMinus s t) x y =
      lucasExpPlus s t x * lucasExpMinus s t y := by
  rw [lucasExpPlus_apply, lucasExpMinus_apply]
  exact lucasExpBinomAdd_roots_eq_mul
    (lucasRootPlus_add_lucasRootMinus s t) (lucasRootPlus_mul_lucasRootMinus s t) hφ hlt hx hy

/-- Diagonal `(u, v)`-binomial zero Lucas exponential `exp_{s,t}(\overline{0}_{u,v} x)`:
`lucasExpBinomZero s t u v x = lucasExpBinomSub s t u v x x`. -/
noncomputable def lucasExpBinomZero (s t u v x : ℂ) : ℂ :=
  lucasExpBinomSub s t u v x x

/-- Definitional formula for `lucasExpBinomZero`. -/
theorem lucasExpBinomZero_def (s t u v x : ℂ) :
    lucasExpBinomZero s t u v x = lucasExpBinomSub s t u v x x := by
  unfold lucasExpBinomZero
  rfl

/-- Series expansion of `lucasExpBinomZero` via `lucasBinomZero`:
`exp_{s,t}(\overline{0}_{u,v} x) = ∑' n : ℕ, \overline{0}_{u,v}^{(n)} * (x ^ n / {n}_{s,t}!)`. -/
theorem lucasExpBinomZero_eq_tsum (s t u v x : ℂ) :
    lucasExpBinomZero s t u v x =
      ∑' n : ℕ, lucasBinomZero s t u v n * (x ^ n / lucasFactorial s (-t) n) := by
  rw [lucasExpBinomZero, lucasExpBinomSub, lucasExpBinomAdd]
  refine tsum_congr fun n ↦ ?_
  have hmul : x ^ n * lucasBinomZero s t u v n = lucasBinomAdd s t u v x (-x) n := by
    rw [lucasBinomZero_def, lucasBinomSub_def, lucasBinomAdd_mul_left]
    simp
  rw [← hmul]
  ring

/-- Factorization `exp_{s,t}(\overline{0}_{u,v} x) = exp_{s,t}(x, u) * exp_{s,t}(-x, v)`. -/
theorem lucasExpBinomZero_eq_mul {s t : ℂ} (hreg : RegularLucasParams s t) {u v x : ℂ}
    (hu : Summable fun n : ℕ ↦ ‖u ^ (n.choose 2) * (x ^ n / lucasFactorial s (-t) n)‖)
    (hv : Summable fun n : ℕ ↦ ‖v ^ (n.choose 2) * ((-x) ^ n / lucasFactorial s (-t) n)‖) :
    lucasExpBinomZero s t u v x = lucasExp s t u x * lucasExp s t v (-x) :=
  lucasExpBinomAdd_eq_mul hreg hu hv

/-- Quotient relation between `exp_{s,t}(-x, v)` and `exp_{s,t}(\overline{0}_{u,v} x)`:
`exp_{s,t}(-x, v) = exp_{s,t}(\overline{0}_{u,v} x) / exp_{s,t}(x, u)` when
`exp_{s,t}(x, u) ≠ 0`. -/
theorem lucasExp_neg_eq_div_lucasExpBinomZero_right {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    {x : ℂ} (hne : lucasExp s t u x ≠ 0) :
    lucasExp s t v (-x) = lucasExpBinomZero s t u v x / lucasExp s t u x := by
  rw [lucasExpBinomZero_eq_mul (regularLucasParams_of_norm_lt hsum hprod hlt)
    (summable_norm_lucasExp_entire hsum hprod hφ hlt hu)
    (summable_norm_lucasExp_entire hsum hprod hφ hlt hv), mul_div_cancel_left₀ _ hne]

/-- Swapped-parameter quotient relation:
`exp_{s,t}(-x, u) = exp_{s,t}(\overline{0}_{v,u} x) / exp_{s,t}(x, v)` when
`exp_{s,t}(x, v) ≠ 0`. -/
theorem lucasExp_neg_eq_div_lucasExpBinomZero_left {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    {x : ℂ} (hne : lucasExp s t v x ≠ 0) :
    lucasExp s t u (-x) = lucasExpBinomZero s t v u x / lucasExp s t v x :=
  lucasExp_neg_eq_div_lucasExpBinomZero_right hsum hprod hφ hlt hv hu hne

/-- Product form `exp_{s,t}(-x, u) * exp_{s,t}(x, v) = exp_{s,t}(\overline{0}_{u,v} (-x))`. -/
theorem lucasExp_neg_mul_lucasExp {s t : ℂ} (hreg : RegularLucasParams s t) {u v x : ℂ}
    (hu : Summable fun n : ℕ ↦ ‖u ^ (n.choose 2) * ((-x) ^ n / lucasFactorial s (-t) n)‖)
    (hv : Summable fun n : ℕ ↦ ‖v ^ (n.choose 2) * (x ^ n / lucasFactorial s (-t) n)‖) :
    lucasExp s t u (-x) * lucasExp s t v x =
      ∑' n : ℕ, lucasBinomZero s t u v n * ((-x) ^ n / lucasFactorial s (-t) n) := by
  rw [← lucasExpBinomAdd_eq_mul hreg hu hv, lucasExpBinomAdd]
  refine tsum_congr fun n ↦ ?_
  have hmul : (-x) ^ n * lucasBinomZero s t u v n = lucasBinomAdd s t u v (-x) x n := by
    rw [lucasBinomZero_def, lucasBinomSub_def, lucasBinomAdd_mul_left]
    simp
  rw [← hmul]
  ring

/-- Reciprocal root identity `exp_{s,t}(z, φ) * exp_{s,t}(-z, ϕ) = 1` on the disk
`‖z‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖`. -/
theorem lucasExp_roots_mul_neg_eq_one {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) {z : ℂ}
    (hz : ‖z‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖) :
    lucasExp s t φ z * lucasExp s t ϕ (-z) = 1 := by
  have hz' : ‖-z‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖ := by simpa using hz
  rw [← lucasExpBinomAdd_roots_eq_mul hsum hprod hφ hlt hz hz', lucasExpBinomAdd,
    tsum_eq_single 0]
  · simp [lucasBinomAdd_zero]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    have hreg : ∀ k, k ≤ m + 1 → lucasFactorial s (-t) k ≠ 0 := fun k _ ↦
      (regularLucasParams_iff_lucasFactorial_ne_zero s t).mp
        (regularLucasParams_of_norm_lt hsum hprod hlt) k
    rw [lucasBinomAdd_roots_eq_prod hsum hprod hreg, Finset.prod_range_succ']
    simp

/-- Named-specialization reciprocal root identity `lucasExpPlus s t z * lucasExpMinus s t (-z) = 1`
on the convergence disk. -/
theorem lucasExpPlus_mul_lucasExpMinus_neg_eq_one {s t : ℂ} (hφ : lucasRootPlus s t ≠ 0)
    (hlt : ‖lucasRootMinus s t‖ < ‖lucasRootPlus s t‖) {z : ℂ}
    (hz : ‖z‖ < (1 - ‖lucasRootMinus s t / lucasRootPlus s t‖) /
      ‖1 - lucasRootMinus s t / lucasRootPlus s t‖) :
    lucasExpPlus s t z * lucasExpMinus s t (-z) = 1 := by
  rw [lucasExpPlus_apply, lucasExpMinus_apply]
  exact lucasExp_roots_mul_neg_eq_one
    (lucasRootPlus_add_lucasRootMinus s t) (lucasRootPlus_mul_lucasRootMinus s t) hφ hlt hz

/-- Lucas derivative of `x ↦ exp_{s,t}(a * x ⊕_{u,v} c)` with respect to `x`. -/
theorem lucasDerivST_lucasExpBinomAdd_left {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (a c x : ℂ) :
    lucasDerivST s t (fun w : ℂ ↦ lucasExpBinomAdd s t u v (a * w) c) x =
      a * lucasExpBinomAdd s t u v (a * u * x) c := by
  have hfun : (fun w : ℂ ↦ lucasExpBinomAdd s t u v (a * w) c) =
      fun w : ℂ ↦ lucasExp s t v c * lucasExp s t u (a * w) := by
    funext w
    rw [lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv, mul_comm]
  rw [hfun, lucasDerivST_def, lucasDeriv_const_mul, ← lucasDerivST_def,
    lucasDerivST_lucasExp_mul hsum hprod hφ hlt hu a x,
    lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv]
  ring

/-- Lucas derivative of `x ↦ exp_{s,t}(a ⊕_{u,v} c * x)` with respect to `x`. -/
theorem lucasDerivST_lucasExpBinomAdd_right {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (a c x : ℂ) :
    lucasDerivST s t (fun w : ℂ ↦ lucasExpBinomAdd s t u v a (c * w)) x =
      c * lucasExpBinomAdd s t u v a (c * v * x) := by
  have hfun : (fun w : ℂ ↦ lucasExpBinomAdd s t u v a (c * w)) =
      fun w : ℂ ↦ lucasExp s t u a * lucasExp s t v (c * w) := by
    funext w
    exact lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv a (c * w)
  rw [hfun, lucasDerivST_def, lucasDeriv_const_mul, ← lucasDerivST_def,
    lucasDerivST_lucasExp_mul hsum hprod hφ hlt hv c x,
    lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv]
  ring

/-- Definite Lucas integral of `w ↦ exp_{s,t}(a * w ⊕_{u,v} c)` over `[0, x]` for
`a ≠ 0` and `u ≠ 0`. -/
theorem lucasIntegral_lucasExpBinomAdd_left {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    {a : ℂ} (ha : a ≠ 0) (hu0 : u ≠ 0) (c x : ℂ) :
    lucasIntegral φ ϕ (fun w : ℂ ↦ lucasExpBinomAdd s t u v (a * w) c) x =
      (u / a) * (lucasExpBinomAdd s t u v ((a / u) * x) c - lucasExpBinomAdd s t u v 0 c) := by
  have hfun : (fun w : ℂ ↦ lucasExpBinomAdd s t u v (a * w) c) =
      fun w : ℂ ↦ lucasExp s t v c * lucasExp s t u (a * w) := by
    funext w
    rw [lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv, mul_comm]
  rw [hfun, lucasIntegral_const_mul,
    lucasIntegral_lucasExp_mul hsum hprod hφ hlt ha hu0 hu x,
    lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv,
    lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv]
  simp only [lucasExp_zero]
  ring

/-- Definite Lucas integral of `w ↦ exp_{s,t}(a ⊕_{u,v} c * w)` over `[0, x]` for
`c ≠ 0` and `v ≠ 0`. -/
theorem lucasIntegral_lucasExpBinomAdd_right {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    {c : ℂ} (hc : c ≠ 0) (hv0 : v ≠ 0) (a x : ℂ) :
    lucasIntegral φ ϕ (fun w : ℂ ↦ lucasExpBinomAdd s t u v a (c * w)) x =
      (v / c) * (lucasExpBinomAdd s t u v a ((c / v) * x) - lucasExpBinomAdd s t u v a 0) := by
  have hfun : (fun w : ℂ ↦ lucasExpBinomAdd s t u v a (c * w)) =
      fun w : ℂ ↦ lucasExp s t u a * lucasExp s t v (c * w) := by
    funext w
    exact lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv a (c * w)
  rw [hfun, lucasIntegral_const_mul,
    lucasIntegral_lucasExp_mul hsum hprod hφ hlt hc hv0 hv x,
    lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv,
    lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv]
  simp only [lucasExp_zero]
  ring

/-- Lucas derivative of `x ↦ exp_{s,t}((α ⊕_{u,v} β) x)` equals
`α * exp_{s,t}((α * u ⊕_{u,v} β * φ) x) + β * exp_{s,t}((α * ϕ ⊕_{u,v} β * v) x)`. -/
theorem lucasDerivST_lucasExpBinomAdd_diag {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (α β x : ℂ) :
    lucasDerivST s t (fun w : ℂ ↦ lucasExpBinomAdd s t u v (α * w) (β * w)) x =
      α * lucasExpBinomAdd s t u v (α * u * x) (β * φ * x) +
        β * lucasExpBinomAdd s t u v (α * ϕ * x) (β * v * x) := by
  have hfun : (fun w : ℂ ↦ lucasExpBinomAdd s t u v (α * w) (β * w)) =
      fun w : ℂ ↦ lucasExp s t u (α * w) * lucasExp s t v (β * w) := by
    funext w
    exact lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv (α * w) (β * w)
  have hf_diff : DifferentiableAt ℂ (fun w : ℂ ↦ lucasExp s t u (α * w)) 0 :=
    ((differentiable_lucasExp hsum hprod hφ hlt hu).comp (differentiable_id.const_mul α)) 0
  have hg_diff : DifferentiableAt ℂ (fun w : ℂ ↦ lucasExp s t v (β * w)) 0 :=
    ((differentiable_lucasExp hsum hprod hφ hlt hv).comp (differentiable_id.const_mul β)) 0
  rw [hfun, ← lucasDeriv_eq_lucasDerivST hsum hprod,
    lucasDeriv_mul_snd φ ϕ hf_diff hg_diff x,
    lucasDeriv_eq_lucasDerivST hsum hprod, lucasDeriv_eq_lucasDerivST hsum hprod,
    lucasDerivST_lucasExp_mul hsum hprod hφ hlt hv β x,
    lucasDerivST_lucasExp_mul hsum hprod hφ hlt hu α x,
    lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv,
    lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv]
  simp only [mul_assoc, mul_left_comm, mul_comm]
  ring

/-- Positivity of the characteristic-root convergence-disk radius `(1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖`
together with `‖ϕ / φ‖ < 1`. -/
private theorem disk_radius_pos {φ ϕ : ℂ} (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) :
    ‖ϕ / φ‖ < 1 ∧ 0 < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖ := by
  have hq_lt : ‖ϕ / φ‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hφ)).mpr hlt
  have hq_ne1 : ϕ / φ ≠ 1 := fun h1 ↦ by rw [h1, norm_one] at hq_lt; exact lt_irrefl 1 hq_lt
  exact ⟨hq_lt, div_pos (sub_pos.mpr hq_lt) (norm_pos_iff.mpr (sub_ne_zero.mpr hq_ne1.symm))⟩

/-- Local factorization of `lucasExpBinomAdd s t φ ϕ (γ * w) (δ * w)` near `0`. -/
private theorem eventuallyEq_lucasExpBinomAdd_roots_zero {s t φ ϕ : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (γ δ : ℂ) :
    (fun w : ℂ ↦ lucasExpBinomAdd s t φ ϕ (γ * w) (δ * w)) =ᶠ[nhds 0]
      fun w : ℂ ↦ lucasExp s t φ (γ * w) * lucasExp s t ϕ (δ * w) := by
  have hreg : RegularLucasParams s t := regularLucasParams_of_norm_lt hsum hprod hlt
  have hR_pos : 0 < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖ := (disk_radius_pos hφ hlt).2
  set R_disk : ℝ := (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ)
    (show 0 < R_disk / (‖γ‖ + 1) by positivity)] with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hw_disk : ‖γ * w‖ < R_disk := by
    rw [norm_mul]
    calc
      ‖γ‖ * ‖w‖ ≤ (‖γ‖ + 1) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)
      _ < (‖γ‖ + 1) * (R_disk / (‖γ‖ + 1)) :=
        mul_lt_mul_of_pos_left hw (by positivity)
      _ = R_disk := mul_div_cancel₀ _ (by positivity)
  exact lucasExpBinomAdd_eq_mul hreg
    (summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) hw_disk)
    (summable_norm_lucasExp_entire hsum hprod hφ hlt hlt)

/-- Complex derivative `α` at `0` of `w ↦ lucasExp s t φ (α * w)` on the convergence disk. -/
private theorem hasDerivAt_lucasExp_root_zero {s t φ ϕ : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (α : ℂ) :
    HasDerivAt (fun w : ℂ ↦ lucasExp s t φ (α * w)) α 0 := by
  have hR_pos : 0 < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖ := (disk_radius_pos hφ hlt).2
  set R_disk : ℝ := (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖
  set r₀ : ℝ := R_disk / (2 * (‖α‖ + 1))
  have hr₀ : 0 < r₀ := by positivity
  have hnorm : ‖α * (r₀ : ℂ)‖ < R_disk := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
    dsimp only [r₀]
    calc
      ‖α‖ * (R_disk / (2 * (‖α‖ + 1)))
        ≤ (‖α‖ + 1) * (R_disk / (2 * (‖α‖ + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = R_disk / 2 := by field_simp [show ‖α‖ + 1 ≠ 0 by positivity]
      _ < R_disk := half_lt_self hR_pos
  have hsumm :
      Summable fun n : ℕ ↦ ‖φ ^ (n.choose 2) * α ^ n / lucasFactorial s (-t) n‖ * r₀ ^ n := by
    have h := summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) hnorm
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) h
    simp only [norm_div, norm_mul, norm_pow, mul_pow,
      Complex.norm_real, Real.norm_of_nonneg hr₀.le]
    ring_nf
    exact le_refl _
  have heq : (fun w : ℂ ↦ lucasExp s t φ (α * w)) =
      fun w : ℂ ↦ ∑' n : ℕ, (φ ^ (n.choose 2) * α ^ n / lucasFactorial s (-t) n) * w ^ n := by
    funext w
    rw [lucasExp_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [mul_pow]
    ring
  rw [heq]
  have hd := hasDerivAt_powerSeries_zero_of_summable hr₀ hsumm
  simpa [lucasFactorial_one] using hd

/-- Disk Lucas derivative `D_{s,t}(w ↦ lucasExp s t φ (α * w)) x = α * lucasExp s t φ (α * φ * x)`
whenever `‖α * φ * x‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖`. -/
theorem lucasDerivST_lucasExp_root_mul {s t φ ϕ : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) {α x : ℂ}
    (hαx : ‖α * φ * x‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖) :
    lucasDerivST s t (fun w : ℂ ↦ lucasExp s t φ (α * w)) x =
      α * lucasExp s t φ (α * φ * x) := by
  by_cases hx : x = 0
  · subst hx
    rw [lucasDerivST_zero, (hasDerivAt_lucasExp_root_zero hsum hprod hφ hlt α).deriv]
    simp
  · have hne : φ ≠ ϕ := fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
    have hreg : ∀ n : ℕ, lucasFactorial s (-t) n ≠ 0 :=
      (regularLucasParams_iff_lucasFactorial_ne_zero s t).mp
        (regularLucasParams_of_norm_lt hsum hprod hlt)
    rw [← lucasDeriv_eq_lucasDerivST hsum hprod, lucasDeriv_of_ne_zero φ ϕ _ hx]
    have hαφx : ‖α * (φ * x)‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖ := by
      simpa [mul_assoc] using hαx
    have hαϕx : ‖α * (ϕ * x)‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖ := by
      calc
        ‖α * (ϕ * x)‖ = ‖α‖ * ‖ϕ‖ * ‖x‖ := by rw [norm_mul, norm_mul]; ring
        _ ≤ ‖α‖ * ‖φ‖ * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlt.le (norm_nonneg α)) (norm_nonneg x)
        _ = ‖α * φ * x‖ := by rw [norm_mul, norm_mul]
        _ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖ := hαx
    have hs1 := (summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) hαφx).of_norm
    have hs2 := (summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) hαϕx).of_norm
    rw [lucasExp_eq_tsum s t φ (α * (φ * x)), lucasExp_eq_tsum s t φ (α * (ϕ * x)),
      ← hs1.tsum_sub hs2, ← tsum_div_const, ((hs1.sub hs2).div_const _).tsum_eq_zero_add]
    simp only [pow_zero, sub_self, zero_div, zero_add]
    rw [lucasExp_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hch : (n + 1).choose 2 = n.choose 2 + n := by rw [choose_two_add n 1]; norm_num
    have hbinet := lucasU_binet_distinct hsum hprod hne (n + 1)
    have hdiff :
        (φ ^ (n + 1).choose 2 * ((α * (φ * x)) ^ (n + 1) / lucasFactorial s (-t) (n + 1)) -
            φ ^ (n + 1).choose 2 * ((α * (ϕ * x)) ^ (n + 1) / lucasFactorial s (-t) (n + 1))) /
          ((φ - ϕ) * x) =
        ((φ ^ (n + 1) - ϕ ^ (n + 1)) / (φ - ϕ)) *
          (φ ^ (n + 1).choose 2 * α ^ (n + 1) * x ^ n / lucasFactorial s (-t) (n + 1)) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, pow_succ x]
      field_simp [sub_ne_zero.mpr hne, hx, hreg (n + 1)]
    rw [hdiff, ← hbinet, lucasFactorial_succ, hch, pow_add φ, pow_succ α, mul_pow, mul_pow]
    have hu_ne : lucasU s (-t) (n + 1) ≠ 0 := fun hz ↦
      hreg (n + 1) (by rw [lucasFactorial_succ, hz, mul_zero])
    field_simp [hu_ne, hreg n]

/-- Characteristic-root proportional functional-differential equation:
`f x := exp_{s,t}((α ⊕_{φ,ϕ} β) x)` solves `D_{s,t} f x = α * f (φ * x) + β * f (ϕ * x)` on the
convergence disk `‖α * φ * x‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖`. -/
theorem lucasDerivST_lucasExpBinomAdd_roots_diag {s t φ ϕ : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (α β : ℂ) {x : ℂ}
    (hαx : ‖α * φ * x‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖) :
    lucasDerivST s t (fun w : ℂ ↦ lucasExpBinomAdd s t φ ϕ (α * w) (β * w)) x =
      α * lucasExpBinomAdd s t φ ϕ (α * (φ * x)) (β * (φ * x)) +
        β * lucasExpBinomAdd s t φ ϕ (α * (ϕ * x)) (β * (ϕ * x)) := by
  have hreg : RegularLucasParams s t := regularLucasParams_of_norm_lt hsum hprod hlt
  set R_disk : ℝ := (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖
  have hf_diff : DifferentiableAt ℂ (fun w : ℂ ↦ lucasExp s t φ (α * w)) 0 :=
    (hasDerivAt_lucasExp_root_zero hsum hprod hφ hlt α).differentiableAt
  have hg_diff : DifferentiableAt ℂ (fun w : ℂ ↦ lucasExp s t ϕ (β * w)) 0 :=
    ((differentiable_lucasExp hsum hprod hφ hlt hlt).comp (differentiable_id.const_mul β)) 0
  have hαφx : ‖α * (φ * x)‖ < R_disk := by simpa [mul_assoc, R_disk] using hαx
  have hαϕx : ‖α * (ϕ * x)‖ < R_disk := by
    calc
      ‖α * (ϕ * x)‖ = ‖α‖ * ‖ϕ‖ * ‖x‖ := by rw [norm_mul, norm_mul]; ring
      _ ≤ ‖α‖ * ‖φ‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlt.le (norm_nonneg α)) (norm_nonneg x)
      _ = ‖α * φ * x‖ := by rw [norm_mul, norm_mul]
      _ < R_disk := hαx
  have hprod_eq :
      lucasDeriv φ ϕ (fun w : ℂ ↦ lucasExpBinomAdd s t φ ϕ (α * w) (β * w)) x =
        lucasDeriv φ ϕ (fun w : ℂ ↦ lucasExp s t φ (α * w) * lucasExp s t ϕ (β * w)) x := by
    by_cases hx0 : x = 0
    · subst hx0
      rw [lucasDeriv_zero, lucasDeriv_zero]
      exact (eventuallyEq_lucasExpBinomAdd_roots_zero hsum hprod hφ hlt α β).deriv_eq
    · rw [lucasDeriv_of_ne_zero _ _ _ hx0, lucasDeriv_of_ne_zero _ _ _ hx0,
        lucasExpBinomAdd_eq_mul hreg
          (summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) hαφx)
          (summable_norm_lucasExp_entire hsum hprod hφ hlt hlt),
        lucasExpBinomAdd_eq_mul hreg
          (summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) hαϕx)
          (summable_norm_lucasExp_entire hsum hprod hφ hlt hlt)]
  rw [← lucasDeriv_eq_lucasDerivST hsum hprod, hprod_eq,
    lucasDeriv_mul_snd φ ϕ hf_diff hg_diff x,
    lucasDeriv_eq_lucasDerivST hsum hprod, lucasDeriv_eq_lucasDerivST hsum hprod,
    lucasDerivST_lucasExp_root_mul hsum hprod hφ hlt hαx,
    lucasDerivST_lucasExp_mul hsum hprod hφ hlt hlt β x,
    lucasExpBinomAdd_eq_mul hreg
      (summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) hαφx)
      (summable_norm_lucasExp_entire hsum hprod hφ hlt hlt),
    lucasExpBinomAdd_eq_mul hreg
      (summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) hαϕx)
      (summable_norm_lucasExp_entire hsum hprod hφ hlt hlt)]
  simp only [mul_assoc, mul_left_comm, mul_comm]
  ring

/-- Antiderivative formula for `exp_{s,t}((α ⊕_{φ,ϕ} β) x)`: for `ϕ ≠ 0`,
`α * ϕ + β * φ ≠ 0`, and `‖α * x‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖`, the Lucas derivative of
`(φ * ϕ / (α * ϕ + β * φ)) * exp_{s,t}((α / φ ⊕_{φ,ϕ} β / ϕ) x)` equals
`exp_{s,t}((α ⊕_{φ,ϕ} β) x)`. -/
theorem lucasDerivST_lucasExpBinomAdd_roots_antideriv {s t φ ϕ : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hϕ0 : ϕ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) {α β : ℂ}
    (hden : α * ϕ + β * φ ≠ 0) {x : ℂ}
    (hαx : ‖α * x‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖) :
    lucasDerivST s t
        (fun w : ℂ ↦
          ((φ * ϕ) / (α * ϕ + β * φ)) *
            lucasExpBinomAdd s t φ ϕ ((α / φ) * w) ((β / ϕ) * w)) x =
      lucasExpBinomAdd s t φ ϕ (α * x) (β * x) := by
  have hreg : RegularLucasParams s t := regularLucasParams_of_norm_lt hsum hprod hlt
  have hq_lt : ‖ϕ / φ‖ < 1 := (disk_radius_pos hφ hlt).1
  set R_disk : ℝ := (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖
  have hf_diff : DifferentiableAt ℂ (fun w : ℂ ↦ lucasExp s t φ ((α / φ) * w)) 0 :=
    (hasDerivAt_lucasExp_root_zero hsum hprod hφ hlt (α / φ)).differentiableAt
  have hg_diff : DifferentiableAt ℂ (fun w : ℂ ↦ lucasExp s t ϕ ((β / ϕ) * w)) 0 :=
    ((differentiable_lucasExp hsum hprod hφ hlt hlt).comp
      (differentiable_id.const_mul (β / ϕ))) 0
  have harg_φ : (α / φ) * (φ * x) = α * x := by field_simp [hφ]
  have harg_ϕ_g : (β / ϕ) * (ϕ * x) = β * x := by field_simp [hϕ0]
  have hdisk_ϕ : ‖(α / φ) * (ϕ * x)‖ < R_disk := by
    have hrew : (α / φ) * (ϕ * x) = (ϕ / φ) * (α * x) := by ring
    rw [hrew, norm_mul]
    calc
      ‖ϕ / φ‖ * ‖α * x‖ ≤ 1 * ‖α * x‖ :=
        mul_le_mul_of_nonneg_right hq_lt.le (norm_nonneg _)
      _ < R_disk := by simpa [R_disk] using hαx
  rw [lucasDerivST_def, lucasDeriv_const_mul]
  have hprod_eq :
      lucasDeriv (lucasRootPlus s t) (lucasRootMinus s t)
          (fun w : ℂ ↦ lucasExpBinomAdd s t φ ϕ ((α / φ) * w) ((β / ϕ) * w)) x =
        lucasDeriv φ ϕ
          (fun w : ℂ ↦ lucasExp s t φ ((α / φ) * w) * lucasExp s t ϕ ((β / ϕ) * w)) x := by
    rw [← lucasDerivST_def, ← lucasDeriv_eq_lucasDerivST hsum hprod]
    by_cases hx0 : x = 0
    · subst hx0
      rw [lucasDeriv_zero, lucasDeriv_zero]
      exact (eventuallyEq_lucasExpBinomAdd_roots_zero hsum hprod hφ hlt (α / φ) (β / ϕ)).deriv_eq
    · rw [lucasDeriv_of_ne_zero _ _ _ hx0, lucasDeriv_of_ne_zero _ _ _ hx0,
        lucasExpBinomAdd_eq_mul hreg
          (by rw [harg_φ]; exact summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) hαx)
          (summable_norm_lucasExp_entire hsum hprod hφ hlt hlt),
        lucasExpBinomAdd_eq_mul hreg
          (summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) hdisk_ϕ)
          (summable_norm_lucasExp_entire hsum hprod hφ hlt hlt)]
  have hαx' : ‖(α / φ) * φ * x‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖ := by
    rwa [div_mul_cancel₀ _ hφ]
  rw [hprod_eq, lucasDeriv_mul_fst φ ϕ hf_diff hg_diff x,
    lucasDeriv_eq_lucasDerivST hsum hprod, lucasDeriv_eq_lucasDerivST hsum hprod,
    lucasDerivST_lucasExp_mul hsum hprod hφ hlt hlt (β / ϕ) x,
    lucasDerivST_lucasExp_root_mul hsum hprod hφ hlt hαx',
    harg_φ, harg_ϕ_g, div_mul_cancel₀ β hϕ0, div_mul_cancel₀ α hφ,
    lucasExpBinomAdd_eq_mul hreg
      (summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) hαx)
      (summable_norm_lucasExp_entire hsum hprod hφ hlt hlt)]
  have hfrac : ((φ * ϕ) / (α * ϕ + β * φ)) * (β / ϕ + α / φ) = 1 := by
    rw [div_add_div _ _ hϕ0 hφ, div_mul_div_comm,
      div_eq_one_iff_eq (mul_ne_zero hden (mul_ne_zero hϕ0 hφ))]
    ring
  calc
    (φ * ϕ / (α * ϕ + β * φ)) *
        (lucasExp s t φ (α * x) * ((β / ϕ) * lucasExp s t ϕ (β * x)) +
          lucasExp s t ϕ (β * x) * ((α / φ) * lucasExp s t φ (α * x)))
      = ((φ * ϕ / (α * ϕ + β * φ)) * (β / ϕ + α / φ)) *
          (lucasExp s t φ (α * x) * lucasExp s t ϕ (β * x)) := by ring
    _ = lucasExp s t φ (α * x) * lucasExp s t ϕ (β * x) := by rw [hfrac, one_mul]

/-- Definite Lucas integral of `exp_{s,t}((α ⊕_{φ,ϕ} β) y)`: for `ϕ ≠ 0`, `α * ϕ + β * φ ≠ 0`,
and `‖(α / φ) * x‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖`,
`lucasIntegral φ ϕ (fun y ↦ exp_{s,t}((α ⊕_{φ,ϕ} β) y)) x` equals
`(φ * ϕ / (α * ϕ + β * φ)) * (exp_{s,t}((α / φ ⊕_{φ,ϕ} β / ϕ) x) - 1)`. -/
theorem lucasIntegral_lucasExpBinomAdd_roots_diag {s t φ ϕ : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hϕ0 : ϕ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) {α β : ℂ}
    (hden : α * ϕ + β * φ ≠ 0) {x : ℂ}
    (hαφx : ‖(α / φ) * x‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖) :
    lucasIntegral φ ϕ (fun y : ℂ ↦ lucasExpBinomAdd s t φ ϕ (α * y) (β * y)) x =
      ((φ * ϕ) / (α * ϕ + β * φ)) *
        (lucasExpBinomAdd s t φ ϕ ((α / φ) * x) ((β / ϕ) * x) - 1) := by
  have hreg : RegularLucasParams s t := regularLucasParams_of_norm_lt hsum hprod hlt
  have hq_lt : ‖ϕ / φ‖ < 1 := (disk_radius_pos hφ hlt).1
  set F : ℂ → ℂ := fun w : ℂ ↦
    ((φ * ϕ) / (α * ϕ + β * φ)) *
      (lucasExp s t φ ((α / φ) * w) * lucasExp s t ϕ ((β / ϕ) * w))
  have hF_diff : DifferentiableAt ℂ F 0 :=
    (((hasDerivAt_lucasExp_root_zero hsum hprod hφ hlt (α / φ)).differentiableAt).mul
      (((differentiable_lucasExp hsum hprod hφ hlt hlt).comp
        (differentiable_id.const_mul (β / ϕ))) 0)).const_mul _
  have hftc := lucasIntegral_lucasDeriv_of_differentiableAt_zero hlt hF_diff x
  have hgrid :
      lucasIntegral φ ϕ (lucasDeriv φ ϕ F) x =
        lucasIntegral φ ϕ (fun y : ℂ ↦ lucasExpBinomAdd s t φ ϕ (α * y) (β * y)) x := by
    rw [lucasIntegral_def, lucasIntegral_def]
    congr 1
    refine tsum_congr fun k ↦ ?_
    congr 1
    set yk : ℂ := (ϕ ^ k / φ ^ (k + 1)) * x
    have hyk_norm : ‖α * yk‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖ := by
      have hyk_eq : α * yk = (ϕ / φ) ^ k * ((α / φ) * x) := by
        dsimp only [yk]
        rw [div_pow, pow_succ]
        field_simp [hφ]
      rw [hyk_eq, norm_mul, norm_pow]
      have hpow1 : ‖ϕ / φ‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hq_lt.le
      calc
        ‖ϕ / φ‖ ^ k * ‖(α / φ) * x‖ ≤ 1 * ‖(α / φ) * x‖ :=
          mul_le_mul_of_nonneg_right hpow1 (norm_nonneg _)
        _ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖ := by simpa using hαφx
    have hFeq :
        lucasDeriv φ ϕ F yk =
          lucasDerivST s t
            (fun w : ℂ ↦
              ((φ * ϕ) / (α * ϕ + β * φ)) *
                lucasExpBinomAdd s t φ ϕ ((α / φ) * w) ((β / ϕ) * w)) yk := by
      rw [← lucasDeriv_eq_lucasDerivST hsum hprod]
      by_cases hy0 : yk = 0
      · rw [hy0, lucasDeriv_zero, lucasDeriv_zero]
        exact ((eventuallyEq_lucasExpBinomAdd_roots_zero hsum hprod hφ hlt
          (α / φ) (β / ϕ)).symm.fun_comp (fun z ↦ ((φ * ϕ) / (α * ϕ + β * φ)) * z)).deriv_eq
      · rw [lucasDeriv_of_ne_zero _ _ _ hy0, lucasDeriv_of_ne_zero _ _ _ hy0]
        dsimp only [F]
        have h1 : ‖(α / φ) * (φ * yk)‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖ := by
          simpa [show (α / φ) * (φ * yk) = α * yk by field_simp [hφ]] using hyk_norm
        have h2 : ‖(α / φ) * (ϕ * yk)‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖ := by
          rw [show (α / φ) * (ϕ * yk) = (ϕ / φ) * (α * yk) by ring, norm_mul]
          calc
            ‖ϕ / φ‖ * ‖α * yk‖ ≤ 1 * ‖α * yk‖ :=
              mul_le_mul_of_nonneg_right hq_lt.le (norm_nonneg _)
            _ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖ := by simpa using hyk_norm
        rw [lucasExpBinomAdd_eq_mul hreg
            (summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) h1)
            (summable_norm_lucasExp_entire hsum hprod hφ hlt hlt),
          lucasExpBinomAdd_eq_mul hreg
            (summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) h2)
            (summable_norm_lucasExp_entire hsum hprod hφ hlt hlt)]
    rw [hFeq]
    exact lucasDerivST_lucasExpBinomAdd_roots_antideriv hsum hprod hφ hϕ0 hlt hden hyk_norm
  rw [← hgrid, hftc]
  dsimp only [F]
  rw [← lucasExpBinomAdd_eq_mul hreg
    (summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) hαφx)
    (summable_norm_lucasExp_entire hsum hprod hφ hlt hlt)]
  simp only [mul_zero, lucasExp_zero, mul_one]
  ring

/-- Lucas integration by parts on `[0, x]` for `exp_{s,t}(α * y, u) * exp_{s,t}(β * y, v)`. -/
theorem lucasIntegral_lucasExpBinomAdd_ibp {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    {α : ℂ} (hα : α ≠ 0) (hu0 : u ≠ 0) (hϕ0 : ϕ ≠ 0) (β x : ℂ) :
    lucasIntegral φ ϕ (fun y : ℂ ↦ lucasExpBinomAdd s t u v (α * y) (β * y)) x =
      (u / α) * (lucasExp s t u ((α / u) * x) * lucasExp s t v ((β / ϕ) * x) - 1) -
        ((u * β) / (α * ϕ)) *
          lucasIntegral φ ϕ
            (fun y : ℂ ↦
              lucasExp s t u ((φ * α / u) * y) * lucasExp s t v ((v * β / ϕ) * y)) x := by
  set f : ℂ → ℂ := fun y : ℂ ↦ (u / α) * lucasExp s t u ((α / u) * y)
  set g : ℂ → ℂ := fun y : ℂ ↦ lucasExp s t v ((β / ϕ) * y)
  have hf_diff : DifferentiableAt ℂ f 0 :=
    ((differentiable_lucasExp hsum hprod hφ hlt hu).comp
      (differentiable_id.const_mul (α / u))).const_mul (u / α) 0
  have hg_diff : DifferentiableAt ℂ g 0 :=
    ((differentiable_lucasExp hsum hprod hφ hlt hv).comp (differentiable_id.const_mul (β / ϕ))) 0
  have hDf : ∀ y : ℂ, lucasDeriv φ ϕ f y = lucasExp s t u (α * y) := by
    intro y
    dsimp only [f]
    rw [lucasDeriv_eq_lucasDerivST hsum hprod, lucasDerivST_def, lucasDeriv_const_mul,
      ← lucasDerivST_def, lucasDerivST_lucasExp_mul hsum hprod hφ hlt hu (α / u) y]
    have harg : (α / u) * u * y = α * y := by field_simp [hu0]
    rw [harg]
    field_simp [hα, hu0]
  have hDg : ∀ y : ℂ, lucasDeriv φ ϕ g y = (β / ϕ) * lucasExp s t v ((v * β / ϕ) * y) := by
    intro y
    rw [lucasDeriv_eq_lucasDerivST hsum hprod,
      lucasDerivST_lucasExp_mul hsum hprod hφ hlt hv (β / ϕ) y]
    have harg : (β / ϕ) * v * y = (v * β / ϕ) * y := by ring
    rw [harg]
  have hlhs :
      lucasIntegral φ ϕ (fun y : ℂ ↦ lucasExpBinomAdd s t u v (α * y) (β * y)) x =
        lucasIntegral φ ϕ (fun y : ℂ ↦ lucasDeriv φ ϕ f y * g (ϕ * y)) x := by
    refine congrArg (fun fn ↦ lucasIntegral φ ϕ fn x) ?_
    funext y
    rw [lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv, hDf]
    have hgϕ : g (ϕ * y) = lucasExp s t v (β * y) := by
      dsimp [g]
      have harg : (β / ϕ) * (ϕ * y) = β * y := by field_simp [hϕ0]
      rw [harg]
    rw [hgϕ]
  have hrhs_int :
      lucasIntegral φ ϕ (fun y : ℂ ↦ f (φ * y) * lucasDeriv φ ϕ g y) x =
        ((u * β) / (α * ϕ)) *
          lucasIntegral φ ϕ
            (fun y : ℂ ↦
              lucasExp s t u ((φ * α / u) * y) * lucasExp s t v ((v * β / ϕ) * y)) x := by
    have hfn :
        (fun y : ℂ ↦ f (φ * y) * lucasDeriv φ ϕ g y) =
          fun y : ℂ ↦ ((u * β) / (α * ϕ)) *
            (lucasExp s t u ((φ * α / u) * y) * lucasExp s t v ((v * β / ϕ) * y)) := by
      funext y
      rw [hDg]
      dsimp [f]
      have harg : (α / u) * (φ * y) = (φ * α / u) * y := by ring
      rw [harg]
      ring
    rw [hfn, lucasIntegral_const_mul]
  rw [hlhs, lucasIntegral_ibp hlt hf_diff hg_diff x, hrhs_int]
  dsimp [f, g]
  simp only [mul_zero, lucasExp_zero, mul_one]
  ring

end BinomialLucasExp

/-! ### 2. Multinomial Lucas Exponential Functions -/

section MultinomialLucasExp

/-- The `u`-multinomial Lucas exponential function
`exp_{s,t}(\overline{k}_{\mathbf{u}} z) =`
`∑' n : ℕ, \overline{k}_{\mathbf{u}}^{(n)} * (z ^ n / {n}_{s,t}!)`. -/
noncomputable def lucasExpMultinom (s t : ℂ) (us : List ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, lucasMultinom s t us n * (z ^ n / lucasFactorial s (-t) n)

/-- Definitional series formula for `lucasExpMultinom`. -/
theorem lucasExpMultinom_def (s t : ℂ) (us : List ℂ) (z : ℂ) :
    lucasExpMultinom s t us z =
      ∑' n : ℕ, lucasMultinom s t us n * (z ^ n / lucasFactorial s (-t) n) := by
  unfold lucasExpMultinom
  rfl

/-- Base case `us = []`: `exp_{s,t}(\overline{0} z) = 1`. -/
@[simp]
theorem lucasExpMultinom_nil (s t z : ℂ) : lucasExpMultinom s t [] z = 1 := by
  rw [lucasExpMultinom, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [lucasMultinom_nil]
    simp [hn]

/-- The `n`-fold product `∏_{k=1}^n exp_{s,t}(z, u_k)` equals
`exp_{s,t}(\overline{n}_{\mathbf{u}} z)`. -/
theorem lucasExpMultinom_eq_prod {s t : ℂ} (hreg : RegularLucasParams s t) (us : List ℂ) (z : ℂ)
    (hsumm : ∀ u ∈ us,
      Summable fun n : ℕ ↦ ‖u ^ (n.choose 2) * (z ^ n / lucasFactorial s (-t) n)‖) :
    lucasExpMultinom s t us z = (us.map (fun u ↦ lucasExp s t u z)).prod := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.map_cons, List.prod_cons, ← ih (fun v hv ↦ hsumm v (List.mem_cons_of_mem u hv))]
    have hu_summ : Summable fun n : ℕ ↦ ‖u ^ (n.choose 2) * (z ^ n / lucasFactorial s (-t) n)‖ :=
      hsumm u List.mem_cons_self
    have hus_summ :
        Summable fun n : ℕ ↦
          ‖lucasMultinom s t us n * (z ^ n / lucasFactorial s (-t) n)‖ := by
      clear ih
      induction us with
      | nil =>
        refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
        simp only [Finset.mem_singleton] at hn
        rw [lucasMultinom_nil]
        simp [hn]
      | cons w ws ihw =>
        have hw := hsumm w (List.mem_cons_of_mem u List.mem_cons_self)
        have hws := ihw fun v hv ↦ by
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact hsumm v List.mem_cons_self
          · exact hsumm v (List.mem_cons_of_mem u (List.mem_cons_of_mem w hv'))
        have hprod_summ := summable_norm_sum_mul_range_of_summable_norm hw hws
        have hfac : ∀ n : ℕ, lucasFactorial s (-t) n ≠ 0 :=
          (regularLucasParams_iff_lucasFactorial_ne_zero s t).mp hreg
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hprod_summ
        have hterm_eq :
            ‖lucasMultinom s t (w :: ws) n * (z ^ n / lucasFactorial s (-t) n)‖ =
              ‖∑ k ∈ Finset.range (n + 1),
                w ^ (k.choose 2) * (z ^ k / lucasFactorial s (-t) k) *
                  (lucasMultinom s t ws (n - k) *
                    (z ^ (n - k) / lucasFactorial s (-t) (n - k)))‖ := by
          refine congrArg norm ?_
          rw [lucasMultinom_cons, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [lucasBinom_def]
          simp only [hkn, ↓reduceIte]
          have hfk : lucasFactorial s (-t) k ≠ 0 := hfac k
          have hfnk : lucasFactorial s (-t) (n - k) ≠ 0 := hfac (n - k)
          have hfn : lucasFactorial s (-t) n ≠ 0 := hfac n
          have hzpow : z ^ n = z ^ k * z ^ (n - k) := by
            rw [← pow_add, Nat.add_sub_cancel' hkn]
          rw [hzpow]
          field_simp [hfk, hfnk, hfn]
        rw [hterm_eq]
    have hmul := lucasSeqExp_mul_lucasSeqExp hreg hu_summ hus_summ
    simp only [lucasSeqExp_def] at hmul
    rw [lucasExp_eq_tsum, lucasExpMultinom, lucasExpMultinom, hmul]
    refine tsum_congr fun n ↦ ?_
    rw [lucasMultinom_cons, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
    simp only [one_pow, one_div]
    rw [← Finset.sum_range_reflect
      (fun k ↦ lucasBinom s (-t) n k * u ^ (n - k).choose 2 * lucasMultinom s t us k *
        z ^ (n - k) * z ^ k * (lucasFactorial s (-t) n)⁻¹) (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n + 1 - 1 - k = n - k := by omega
    have hzpow : z ^ n = z ^ k * z ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    rw [hsub, Nat.sub_sub_self hkn, hzpow, lucasBinom_sub_self s (-t) hkn]
    ring

end MultinomialLucasExp

end Papers.arxiv_2601_15272
