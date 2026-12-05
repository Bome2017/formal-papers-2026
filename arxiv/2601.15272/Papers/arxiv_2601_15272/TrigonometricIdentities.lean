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

public import Papers.arxiv_2601_15272.Trigonometric

/-!
# Section 5.4: Binomial & Multinomial Trigonometric Addition Identities

This file formalizes Section 5.4 of Ronald Orozco López, *Lucas-Pantograph Type
Exponential, Trigonometric, and Hyperbolic Functions* (`arXiv:2601.15272`, v1, 2026-01-21):

* `(u, v)`-binomial trigonometric-Lucas functions `sin_{s,t}(x ⊕_{u,v} y)`,
  `cos_{s,t}(x ⊕_{u,v} y)`, `tan_{s,t}(x ⊕_{u,v} y)`, `cot_{s,t}(x ⊕_{u,v} y)`,
  `sec_{s,t}(x ⊕_{u,v} y)`, `csc_{s,t}(x ⊕_{u,v} y)` and difference variants `x ⊖_{u,v} y`
  (lines 831–842);
* Theorem 10 (Eq. (58)):
  `exp_{s,t}(x ⊕_{-u,-v} y) = cos_{s,t}(x ⊖_{u,v} y) + sin_{s,t}(x ⊕_{u,v} y)`;
* Theorem 11 (`\label{theo_rep_trigobin}`, Eqs. (59)–(60)) and Theorem 12: addition and
  subtraction formulas for `sin_{s,t}` and `cos_{s,t}`;
* Theorem 13: addition and subtraction formulas for `tan_{s,t}`;
* Corollary 2: cross-difference identities at `y = -x`, including
  `φS_{s,t}(x) * ϕC_{s,t}(x) - φC_{s,t}(x) * ϕS_{s,t}(x) = 0`;
* `u`-multinomial trigonometric functions (Eqs. (61)–(64)), Theorem 14 (`\label{theo_EL_multi}`,
  Eqs. (65)–(67)), Theorem 15, and Theorem 16
  (`\label{theo_add_sincos_nm}`, repairing the omitted `x` factor in item 4).

## Source correspondence

* `main.tex` (Section 5.4, lines 828–970):
  * `(u, v)`-binomial trigonometric definitions (lines 831–842): `lucasSinBinomAdd`,
    `lucasCosBinomAdd`, `lucasTanBinomAdd`, `lucasCotBinomAdd`, `lucasSecBinomAdd`,
    `lucasCscBinomAdd`, `lucasSinBinomSub`, `lucasCosBinomSub`, `lucasTanBinomSub`,
    `lucasCotBinomSub`, `lucasSecBinomSub`, `lucasCscBinomSub`
  * Theorem 10 (lines 844–849, Eq. (58)): `lucasExpBinomAdd_neg_params`
  * Theorem 11 (`\label{theo_rep_trigobin}`, Eqs. (59)–(60), lines 860–868):
    `lucasSinBinomAdd_eq_sub_lucasExpBinomAdd`, `lucasCosBinomAdd_eq_add_lucasExpBinomAdd`
  * Theorem 12 (`\label{theo_add_sincos}`, lines 876–884): `lucasSinBinomAdd_eq`,
    `lucasSinBinomSub_eq`, `lucasCosBinomAdd_eq`, `lucasCosBinomSub_eq`
  * Theorem 13 (`\label{theo_add_tan}`, lines 889–901): `lucasTanBinomAdd_eq`,
    `lucasTanBinomSub_eq`
  * Corollary 2 (`\label{coro_4}`, lines 903–909): `lucasSin_mul_cos_sub_cos_mul_sin`,
    `lucasSinPlus_mul_cosMinus_sub_cosPlus_mul_sinMinus`
  * Multinomial trigonometric definitions (Eqs. (61)–(64), lines 911–928): `lucasSinMultinom`,
    `lucasCosMultinom`, `lucasTanMultinom`, `lucasCotMultinom`, `lucasSecMultinom`,
    `lucasCscMultinom`
  * Theorem 14 (`\label{theo_EL_multi}`, Eqs. (65)–(67), lines 931–944): `lucasExpMultinom_I_mul`,
    `lucasSinMultinom_eq_sub_lucasExpMultinom`, `lucasCosMultinom_eq_add_lucasExpMultinom`
  * Theorem 15 (`\label{theo_add_sincos_n1}`, lines 946–954):
    `lucasSinMultinomBinomAdd_const_one_eq`, `lucasSinMultinomBinomSub_const_one_eq`,
    `lucasCosMultinomBinomAdd_const_one_eq`, `lucasCosMultinomBinomSub_const_one_eq`
  * Theorem 16 (`\label{theo_add_sincos_nm}`, lines 959–967):
    `lucasSinMultinomBinomAdd_eq`, `lucasSinMultinomBinomSub_eq`,
    `lucasCosMultinomBinomAdd_eq`, `lucasCosMultinomBinomSub_eq`

## Formalization Notes

* Theorem 16 item 4 (`\label{theo_add_sincos_nm}`, line 965) prints
  `\cos_{s,t}(\overline{n}_{\mathbf{u}} \ominus_{1,1} \overline{m}_{\mathbf{v}} y)` on the
  left-hand side, omitting the variable `x` after `\overline{n}_{\mathbf{u}}`;
  `lucasCosMultinomBinomSub_eq` and `lucasCosMultinomConst_binomSub_eq` restore `x`.
  See `README.md#formalization-notes` and `Errata.lean`.
-/

public section

namespace Papers.arxiv_2601_15272

open LinearRecurrence

/-! ### 1. `(u, v)`-Binomial Trigonometric Functions & Addition Identities -/

section BinomialTrig

/-- `(u, v)`-binomial sine-Lucas function `sin_{s,t}(x ⊕_{u,v} y)`. -/
noncomputable def lucasSinBinomAdd (s t u v x y : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n *
    (lucasBinomAdd s t u v x y (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1))

/-- `(u, v)`-binomial cosine-Lucas function `cos_{s,t}(x ⊕_{u,v} y)`. -/
noncomputable def lucasCosBinomAdd (s t u v x y : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * (lucasBinomAdd s t u v x y (2 * n) / lucasFactorial s (-t) (2 * n))

/-- `(u, v)`-binomial tangent-Lucas function `tan_{s,t}(x ⊕_{u,v} y)`. -/
noncomputable def lucasTanBinomAdd (s t u v x y : ℂ) : ℂ :=
  lucasSinBinomAdd s t u v x y / lucasCosBinomAdd s t u v x y

/-- `(u, v)`-binomial cotangent-Lucas function `cot_{s,t}(x ⊕_{u,v} y)`. -/
noncomputable def lucasCotBinomAdd (s t u v x y : ℂ) : ℂ :=
  lucasCosBinomAdd s t u v x y / lucasSinBinomAdd s t u v x y

/-- `(u, v)`-binomial secant-Lucas function `sec_{s,t}(x ⊕_{u,v} y)`. -/
noncomputable def lucasSecBinomAdd (s t u v x y : ℂ) : ℂ :=
  1 / lucasCosBinomAdd s t u v x y

/-- `(u, v)`-binomial cosecant-Lucas function `csc_{s,t}(x ⊕_{u,v} y)`. -/
noncomputable def lucasCscBinomAdd (s t u v x y : ℂ) : ℂ :=
  1 / lucasSinBinomAdd s t u v x y

/-- `(u, v)`-binomial difference sine-Lucas function `sin_{s,t}(x ⊖_{u,v} y)`. -/
noncomputable def lucasSinBinomSub (s t u v x y : ℂ) : ℂ :=
  lucasSinBinomAdd s t u v x (-y)

/-- `(u, v)`-binomial difference cosine-Lucas function `cos_{s,t}(x ⊖_{u,v} y)`. -/
noncomputable def lucasCosBinomSub (s t u v x y : ℂ) : ℂ :=
  lucasCosBinomAdd s t u v x (-y)

/-- `(u, v)`-binomial difference tangent-Lucas function `tan_{s,t}(x ⊖_{u,v} y)`. -/
noncomputable def lucasTanBinomSub (s t u v x y : ℂ) : ℂ :=
  lucasTanBinomAdd s t u v x (-y)

/-- `(u, v)`-binomial difference cotangent-Lucas function `cot_{s,t}(x ⊖_{u,v} y)`. -/
noncomputable def lucasCotBinomSub (s t u v x y : ℂ) : ℂ :=
  lucasCotBinomAdd s t u v x (-y)

/-- `(u, v)`-binomial difference secant-Lucas function `sec_{s,t}(x ⊖_{u,v} y)`. -/
noncomputable def lucasSecBinomSub (s t u v x y : ℂ) : ℂ :=
  lucasSecBinomAdd s t u v x (-y)

/-- `(u, v)`-binomial difference cosecant-Lucas function `csc_{s,t}(x ⊖_{u,v} y)`. -/
noncomputable def lucasCscBinomSub (s t u v x y : ℂ) : ℂ :=
  lucasCscBinomAdd s t u v x (-y)

/-- Diagonal difference sine `sin_{s,t}(\overline{0}_{u,v} x)`. -/
noncomputable def lucasSinBinomZero (s t u v x : ℂ) : ℂ :=
  lucasSinBinomSub s t u v x x

/-- Diagonal difference cosine `cos_{s,t}(\overline{0}_{u,v} x)`. -/
noncomputable def lucasCosBinomZero (s t u v x : ℂ) : ℂ :=
  lucasCosBinomSub s t u v x x

/-- Definitional formula for `lucasSinBinomAdd`. -/
theorem lucasSinBinomAdd_def (s t u v x y : ℂ) :
    lucasSinBinomAdd s t u v x y =
      ∑' n : ℕ, (-1 : ℂ) ^ n *
        (lucasBinomAdd s t u v x y (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1)) := by
  unfold lucasSinBinomAdd; rfl

/-- Definitional formula for `lucasCosBinomAdd`. -/
theorem lucasCosBinomAdd_def (s t u v x y : ℂ) :
    lucasCosBinomAdd s t u v x y =
      ∑' n : ℕ, (-1 : ℂ) ^ n *
        (lucasBinomAdd s t u v x y (2 * n) / lucasFactorial s (-t) (2 * n)) := by
  unfold lucasCosBinomAdd; rfl

/-- Definitional formula for `lucasTanBinomAdd`. -/
theorem lucasTanBinomAdd_def (s t u v x y : ℂ) :
    lucasTanBinomAdd s t u v x y =
      lucasSinBinomAdd s t u v x y / lucasCosBinomAdd s t u v x y := by
  unfold lucasTanBinomAdd; rfl

/-- Definitional formula for `lucasCotBinomAdd`. -/
theorem lucasCotBinomAdd_def (s t u v x y : ℂ) :
    lucasCotBinomAdd s t u v x y =
      lucasCosBinomAdd s t u v x y / lucasSinBinomAdd s t u v x y := by
  unfold lucasCotBinomAdd; rfl

/-- Definitional formula for `lucasSecBinomAdd`. -/
theorem lucasSecBinomAdd_def (s t u v x y : ℂ) :
    lucasSecBinomAdd s t u v x y = 1 / lucasCosBinomAdd s t u v x y := by
  unfold lucasSecBinomAdd; rfl

/-- Definitional formula for `lucasCscBinomAdd`. -/
theorem lucasCscBinomAdd_def (s t u v x y : ℂ) :
    lucasCscBinomAdd s t u v x y = 1 / lucasSinBinomAdd s t u v x y := by
  unfold lucasCscBinomAdd; rfl

/-- Definitional formula for `lucasSinBinomSub`. -/
theorem lucasSinBinomSub_def (s t u v x y : ℂ) :
    lucasSinBinomSub s t u v x y = lucasSinBinomAdd s t u v x (-y) := by
  unfold lucasSinBinomSub; rfl

/-- Definitional formula for `lucasCosBinomSub`. -/
theorem lucasCosBinomSub_def (s t u v x y : ℂ) :
    lucasCosBinomSub s t u v x y = lucasCosBinomAdd s t u v x (-y) := by
  unfold lucasCosBinomSub; rfl

/-- Definitional formula for `lucasTanBinomSub`. -/
theorem lucasTanBinomSub_def (s t u v x y : ℂ) :
    lucasTanBinomSub s t u v x y = lucasTanBinomAdd s t u v x (-y) := by
  unfold lucasTanBinomSub; rfl

/-- Definitional formula for `lucasCotBinomSub`. -/
theorem lucasCotBinomSub_def (s t u v x y : ℂ) :
    lucasCotBinomSub s t u v x y = lucasCotBinomAdd s t u v x (-y) := by
  unfold lucasCotBinomSub; rfl

/-- Definitional formula for `lucasSecBinomSub`. -/
theorem lucasSecBinomSub_def (s t u v x y : ℂ) :
    lucasSecBinomSub s t u v x y = lucasSecBinomAdd s t u v x (-y) := by
  unfold lucasSecBinomSub; rfl

/-- Definitional formula for `lucasCscBinomSub`. -/
theorem lucasCscBinomSub_def (s t u v x y : ℂ) :
    lucasCscBinomSub s t u v x y = lucasCscBinomAdd s t u v x (-y) := by
  unfold lucasCscBinomSub; rfl

/-- Definitional formula for `lucasSinBinomZero`. -/
theorem lucasSinBinomZero_def (s t u v x : ℂ) :
    lucasSinBinomZero s t u v x = lucasSinBinomSub s t u v x x := by
  unfold lucasSinBinomZero; rfl

/-- Definitional formula for `lucasCosBinomZero`. -/
theorem lucasCosBinomZero_def (s t u v x : ℂ) :
    lucasCosBinomZero s t u v x = lucasCosBinomSub s t u v x x := by
  unfold lucasCosBinomZero; rfl

private lemma even_index_injective : Function.Injective (fun n : ℕ ↦ 2 * n) :=
  fun a b (h : 2 * a = 2 * b) ↦ by omega

private lemma odd_index_injective : Function.Injective (fun n : ℕ ↦ 2 * n + 1) :=
  fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega

/-- Negative-parameter binomial Euler decomposition:
`exp_{s,t}(x ⊕_{-u,-v} y) = cos_{s,t}(x ⊖_{u,v} y) + sin_{s,t}(x ⊕_{u,v} y)`. -/
theorem lucasExpBinomAdd_neg_params {s t u v x y : ℂ}
    (hsumm : Summable fun n : ℕ ↦ ‖lucasBinomAdd s t (-u) (-v) x y n / lucasFactorial s (-t) n‖) :
    lucasExpBinomAdd s t (-u) (-v) x y =
      lucasCosBinomSub s t u v x y + lucasSinBinomAdd s t u v x y := by
  have hpt : Summable fun n : ℕ ↦ lucasBinomAdd s t (-u) (-v) x y n / lucasFactorial s (-t) n :=
    Summable.of_norm hsumm
  rw [lucasExpBinomAdd_def, lucasCosBinomSub, lucasCosBinomAdd, lucasSinBinomAdd,
    ← tsum_even_add_odd
      (hpt.comp_injective even_index_injective)
      (hpt.comp_injective odd_index_injective)]
  congr 1
  · refine tsum_congr fun n ↦ ?_
    rw [lucasBinomAdd_neg_even, lucasBinomSub_def]
    ring
  · refine tsum_congr fun n ↦ ?_
    rw [lucasBinomAdd_neg_odd]
    ring

/-- Auxiliary Euler identity for the `(u, v)`-binomial exponential:
`exp_{s,t}((I * x) ⊕_{u,v} (I * y)) = cos_{s,t}(x ⊕_{u,v} y) + I * sin_{s,t}(x ⊕_{u,v} y)`. -/
theorem lucasExpBinomAdd_I_mul_both {s t u v x y : ℂ}
    (hsumm : Summable fun n : ℕ ↦
      ‖lucasBinomAdd s t u v (Complex.I * x) (Complex.I * y) n / lucasFactorial s (-t) n‖) :
    lucasExpBinomAdd s t u v (Complex.I * x) (Complex.I * y) =
      lucasCosBinomAdd s t u v x y + Complex.I * lucasSinBinomAdd s t u v x y := by
  have hpt : Summable fun n : ℕ ↦
      lucasBinomAdd s t u v (Complex.I * x) (Complex.I * y) n / lucasFactorial s (-t) n :=
    Summable.of_norm hsumm
  rw [lucasExpBinomAdd_def, lucasCosBinomAdd, lucasSinBinomAdd, ← tsum_mul_left,
    ← tsum_even_add_odd
      (hpt.comp_injective even_index_injective)
      (hpt.comp_injective odd_index_injective)]
  congr 1
  · refine tsum_congr fun n ↦ ?_
    rw [← lucasBinomAdd_mul_left, pow_mul, Complex.I_sq]
    ring
  · refine tsum_congr fun n ↦ ?_
    rw [← lucasBinomAdd_mul_left, pow_succ, pow_mul, Complex.I_sq]
    ring

/-- Private term-rewriting helper for binomial Cauchy-product summability. -/
private theorem lucasBinomAdd_div_lucasFactorial_eq_sum {s t u v a b : ℂ}
    (hreg : ∀ n : ℕ, lucasFactorial s (-t) n ≠ 0) (n : ℕ) :
    lucasBinomAdd s t u v a b n / lucasFactorial s (-t) n =
      ∑ k ∈ Finset.range (n + 1),
        u ^ (k.choose 2) * (a ^ k / lucasFactorial s (-t) k) *
          (v ^ ((n - k).choose 2) * (b ^ (n - k) / lucasFactorial s (-t) (n - k))) := by
  rw [lucasBinomAdd_def, div_eq_mul_inv, Finset.sum_mul,
    ← Finset.sum_range_reflect
      (fun k ↦ u ^ (k.choose 2) * (a ^ k / lucasFactorial s (-t) k) *
        (v ^ ((n - k).choose 2) * (b ^ (n - k) / lucasFactorial s (-t) (n - k)))) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub, Nat.sub_sub_self hkn, lucasBinom_def]
  simp only [hkn, ↓reduceIte]
  have hfk : lucasFactorial s (-t) k ≠ 0 := hreg k
  have hfnk : lucasFactorial s (-t) (n - k) ≠ 0 := hreg (n - k)
  have hfn : lucasFactorial s (-t) n ≠ 0 := hreg n
  field_simp [hfk, hfnk, hfn]

/-- Norm summability of `lucasExpBinomAdd s t u v a b` when `‖u‖, ‖v‖ < ‖φ‖`. -/
theorem summable_norm_lucasExpBinomAdd_entire {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (a b : ℂ) :
    Summable fun n : ℕ ↦ ‖lucasBinomAdd s t u v a b n / lucasFactorial s (-t) n‖ := by
  have hreg : ∀ n : ℕ, lucasFactorial s (-t) n ≠ 0 :=
    (regularLucasParams_iff_lucasFactorial_ne_zero s t).mp
      (regularLucasParams_of_norm_lt hsum hprod hlt)
  have ha := summable_norm_lucasExp_entire (z := a) hsum hprod hφ hlt hu
  have hb := summable_norm_lucasExp_entire (z := b) hsum hprod hφ hlt hv
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_norm_sum_mul_range_of_summable_norm ha hb)
  rw [lucasBinomAdd_div_lucasFactorial_eq_sum hreg n]

/-- Norm summability of `lucasExpBinomAdd s t φ ϕ a b` on the convergence disk. -/
theorem summable_norm_lucasExpBinomAdd_disk {s t φ ϕ a b : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖)
    (ha : ‖a‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖)
    (hb : ‖b‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖) :
    Summable fun n : ℕ ↦ ‖lucasBinomAdd s t φ ϕ a b n / lucasFactorial s (-t) n‖ := by
  have hreg : ∀ n : ℕ, lucasFactorial s (-t) n ≠ 0 :=
    (regularLucasParams_iff_lucasFactorial_ne_zero s t).mp
      (regularLucasParams_of_norm_lt hsum hprod hlt)
  have ha_s := summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) ha
  have hb_s := summable_norm_lucasExp_disk hsum hprod hφ hlt hlt.le hb
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_norm_sum_mul_range_of_summable_norm ha_s hb_s)
  rw [lucasBinomAdd_div_lucasFactorial_eq_sum hreg n]

/-- Parity of `(u, v)`-binomial sine under `(x, y) ↦ (-x, -y)`. -/
theorem lucasSinBinomAdd_neg_neg (s t u v x y : ℂ) :
    lucasSinBinomAdd s t u v (-x) (-y) = -lucasSinBinomAdd s t u v x y := by
  rw [lucasSinBinomAdd, lucasSinBinomAdd, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have hmul := (lucasBinomAdd_mul_left s t u v x y (-1 : ℂ) (2 * n + 1)).symm
  simp only [neg_one_mul] at hmul
  rw [hmul, pow_succ, pow_mul, neg_sq, one_pow]
  ring

/-- Even parity of `lucasCosBinomAdd` under `(x, y) ↦ (-x, -y)`. -/
theorem lucasCosBinomAdd_neg_neg (s t u v x y : ℂ) :
    lucasCosBinomAdd s t u v (-x) (-y) = lucasCosBinomAdd s t u v x y := by
  rw [lucasCosBinomAdd, lucasCosBinomAdd]
  refine tsum_congr fun n ↦ ?_
  have hmul := (lucasBinomAdd_mul_left s t u v x y (-1 : ℂ) (2 * n)).symm
  simp only [neg_one_mul] at hmul
  rw [hmul, pow_mul, neg_sq, one_pow]
  ring

/-- Complex exponential representation of `(u, v)`-binomial sine `sin_{s,t}(x ⊕_{u,v} y)`. -/
theorem lucasSinBinomAdd_eq_sub_lucasExpBinomAdd {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (x y : ℂ) :
    lucasSinBinomAdd s t u v x y =
      (lucasExpBinomAdd s t u v (Complex.I * x) (Complex.I * y) -
        lucasExpBinomAdd s t u v (-(Complex.I * x)) (-(Complex.I * y))) / (2 * Complex.I) := by
  have hx : -(Complex.I * x) = Complex.I * (-x) := by ring
  have hy : -(Complex.I * y) = Complex.I * (-y) := by ring
  rw [hx, hy,
    lucasExpBinomAdd_I_mul_both
      (summable_norm_lucasExpBinomAdd_entire hsum hprod hφ hlt hu hv _ _),
    lucasExpBinomAdd_I_mul_both
      (summable_norm_lucasExpBinomAdd_entire hsum hprod hφ hlt hu hv _ _),
    lucasCosBinomAdd_neg_neg, lucasSinBinomAdd_neg_neg]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- Complex exponential representation of `(u, v)`-binomial cosine `cos_{s,t}(x ⊕_{u,v} y)`. -/
theorem lucasCosBinomAdd_eq_add_lucasExpBinomAdd {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (x y : ℂ) :
    lucasCosBinomAdd s t u v x y =
      (lucasExpBinomAdd s t u v (Complex.I * x) (Complex.I * y) +
        lucasExpBinomAdd s t u v (-(Complex.I * x)) (-(Complex.I * y))) / 2 := by
  have hx : -(Complex.I * x) = Complex.I * (-x) := by ring
  have hy : -(Complex.I * y) = Complex.I * (-y) := by ring
  rw [hx, hy,
    lucasExpBinomAdd_I_mul_both
      (summable_norm_lucasExpBinomAdd_entire hsum hprod hφ hlt hu hv _ _),
    lucasExpBinomAdd_I_mul_both
      (summable_norm_lucasExpBinomAdd_entire hsum hprod hφ hlt hu hv _ _),
    lucasCosBinomAdd_neg_neg, lucasSinBinomAdd_neg_neg]
  ring

/-- Addition formula for `(u, v)`-binomial sine `sin_{s,t}(x ⊕_{u,v} y)`. -/
theorem lucasSinBinomAdd_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖) (x y : ℂ) :
    lucasSinBinomAdd s t u v x y =
      lucasSin s t u x * lucasCos s t v y + lucasCos s t u x * lucasSin s t v y := by
  have hnegx : -(Complex.I * x) = Complex.I * (-x) := by ring
  have hnegy : -(Complex.I * y) = Complex.I * (-y) := by ring
  rw [lucasSinBinomAdd_eq_sub_lucasExpBinomAdd hsum hprod hφ hlt hu hv,
    hnegx, hnegy,
    lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv,
    lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv,
    lucasExp_I_mul_of_norm_lt hsum hprod hφ hlt hu x,
    lucasExp_I_mul_of_norm_lt hsum hprod hφ hlt hv y,
    lucasExp_I_mul_of_norm_lt hsum hprod hφ hlt hu (-x),
    lucasExp_I_mul_of_norm_lt hsum hprod hφ hlt hv (-y),
    lucasCos_neg, lucasSin_neg, lucasCos_neg, lucasSin_neg]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- Subtraction formula for `(u, v)`-binomial sine `sin_{s,t}(x ⊖_{u,v} y)`. -/
theorem lucasSinBinomSub_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖) (x y : ℂ) :
    lucasSinBinomSub s t u v x y =
      lucasSin s t u x * lucasCos s t v y - lucasCos s t u x * lucasSin s t v y := by
  rw [lucasSinBinomSub, lucasSinBinomAdd_eq hsum hprod hφ hlt hu hv, lucasCos_neg, lucasSin_neg]
  ring

/-- Addition formula for `(u, v)`-binomial cosine `cos_{s,t}(x ⊕_{u,v} y)`. -/
theorem lucasCosBinomAdd_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖) (x y : ℂ) :
    lucasCosBinomAdd s t u v x y =
      lucasCos s t u x * lucasCos s t v y - lucasSin s t u x * lucasSin s t v y := by
  have hnegx : -(Complex.I * x) = Complex.I * (-x) := by ring
  have hnegy : -(Complex.I * y) = Complex.I * (-y) := by ring
  rw [lucasCosBinomAdd_eq_add_lucasExpBinomAdd hsum hprod hφ hlt hu hv,
    hnegx, hnegy,
    lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv,
    lucasExpBinomAdd_eq_mul_of_norm_lt hsum hprod hφ hlt hu hv,
    lucasExp_I_mul_of_norm_lt hsum hprod hφ hlt hu x,
    lucasExp_I_mul_of_norm_lt hsum hprod hφ hlt hv y,
    lucasExp_I_mul_of_norm_lt hsum hprod hφ hlt hu (-x),
    lucasExp_I_mul_of_norm_lt hsum hprod hφ hlt hv (-y),
    lucasCos_neg, lucasSin_neg, lucasCos_neg, lucasSin_neg]
  calc
    ((lucasCos s t u x + Complex.I * lucasSin s t u x) *
        (lucasCos s t v y + Complex.I * lucasSin s t v y) +
      (lucasCos s t u x + Complex.I * -lucasSin s t u x) *
        (lucasCos s t v y + Complex.I * -lucasSin s t v y)) / 2
      = lucasCos s t u x * lucasCos s t v y +
          Complex.I ^ 2 * lucasSin s t u x * lucasSin s t v y := by ring
    _ = lucasCos s t u x * lucasCos s t v y - lucasSin s t u x * lucasSin s t v y := by
        rw [Complex.I_sq]
        ring

/-- Subtraction formula for `(u, v)`-binomial cosine `cos_{s,t}(x ⊖_{u,v} y)`. -/
theorem lucasCosBinomSub_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖) (x y : ℂ) :
    lucasCosBinomSub s t u v x y =
      lucasCos s t u x * lucasCos s t v y + lucasSin s t u x * lucasSin s t v y := by
  rw [lucasCosBinomSub, lucasCosBinomAdd_eq hsum hprod hφ hlt hu hv, lucasCos_neg, lucasSin_neg]
  ring

/-- Characteristic-root disk subtraction formulas for `sin_{s,t}` and `cos_{s,t}`. -/
private theorem lucasSinCosBinomSub_roots_eq {s t φ ϕ : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) {x y : ℂ}
    (hx : ‖x‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖)
    (hy : ‖y‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖) :
    lucasSinBinomSub s t φ ϕ x y =
        lucasSin s t φ x * lucasCos s t ϕ y - lucasCos s t φ x * lucasSin s t ϕ y ∧
      lucasCosBinomSub s t φ ϕ x y =
        lucasCos s t φ x * lucasCos s t ϕ y + lucasSin s t φ x * lucasSin s t ϕ y := by
  have hx' : ‖Complex.I * x‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖ := by
    simpa [Complex.norm_I] using hx
  have hy' : ‖Complex.I * (-y)‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖ := by
    simpa [Complex.norm_I] using hy
  have hnx : ‖Complex.I * (-x)‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖ := by
    simpa [Complex.norm_I] using hx
  have hny : ‖Complex.I * y‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖ := by
    simpa [Complex.norm_I] using hy
  have hplus := lucasExpBinomAdd_I_mul_both
    (summable_norm_lucasExpBinomAdd_disk hsum hprod hφ hlt hx' hy')
  have hminus := lucasExpBinomAdd_I_mul_both
    (summable_norm_lucasExpBinomAdd_disk hsum hprod hφ hlt hnx hny)
  rw [lucasExpBinomAdd_roots_eq_mul hsum hprod hφ hlt hx' hy',
    lucasExp_I_mul (summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) hx'),
    lucasExp_I_mul (summable_norm_lucasExp_disk hsum hprod hφ hlt hlt.le hy'),
    lucasCos_neg, lucasSin_neg] at hplus
  rw [lucasExpBinomAdd_roots_eq_mul hsum hprod hφ hlt hnx hny,
    lucasExp_I_mul (summable_norm_lucasExp_disk hsum hprod hφ hlt (le_refl _) hnx),
    lucasExp_I_mul (summable_norm_lucasExp_disk hsum hprod hφ hlt hlt.le hny),
    lucasCos_neg, lucasSin_neg] at hminus
  have hneg_eq : lucasCosBinomAdd s t φ ϕ (-x) y = lucasCosBinomAdd s t φ ϕ x (-y) := by
    simpa using lucasCosBinomAdd_neg_neg s t φ ϕ x (-y)
  have hneg_sin : lucasSinBinomAdd s t φ ϕ (-x) y = -lucasSinBinomAdd s t φ ϕ x (-y) := by
    simpa using lucasSinBinomAdd_neg_neg s t φ ϕ x (-y)
  rw [hneg_eq, hneg_sin] at hminus
  rw [lucasSinBinomSub, lucasCosBinomSub]
  refine ⟨?_, ?_⟩
  · have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hdiff :
        2 * Complex.I * lucasSinBinomAdd s t φ ϕ x (-y) =
          2 * Complex.I *
            (lucasSin s t φ x * lucasCos s t ϕ y - lucasCos s t φ x * lucasSin s t ϕ y) := by
      linear_combination -hplus + hminus
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hI) hdiff
  · have hsum2 :
        2 * lucasCosBinomAdd s t φ ϕ x (-y) =
          2 * (lucasCos s t φ x * lucasCos s t ϕ y -
            Complex.I ^ 2 * lucasSin s t φ x * lucasSin s t ϕ y) := by
      calc
        2 * lucasCosBinomAdd s t φ ϕ x (-y)
          = (lucasCos s t φ x + Complex.I * lucasSin s t φ x) *
              (lucasCos s t ϕ y + Complex.I * -lucasSin s t ϕ y) +
            (lucasCos s t φ x + Complex.I * -lucasSin s t φ x) *
              (lucasCos s t ϕ y + Complex.I * lucasSin s t ϕ y) := by
            linear_combination -hplus - hminus
        _ = 2 * (lucasCos s t φ x * lucasCos s t ϕ y -
              Complex.I ^ 2 * lucasSin s t φ x * lucasSin s t ϕ y) := by ring
    rw [Complex.I_sq] at hsum2
    linear_combination hsum2 / 2

/-- Characteristic-root disk subtraction formula for `sin_{s,t}` (`u = φ, v = ϕ`). -/
theorem lucasSinBinomSub_roots_eq {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) {x y : ℂ}
    (hx : ‖x‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖)
    (hy : ‖y‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖) :
    lucasSinBinomSub s t φ ϕ x y =
      lucasSin s t φ x * lucasCos s t ϕ y - lucasCos s t φ x * lucasSin s t ϕ y :=
  (lucasSinCosBinomSub_roots_eq hsum hprod hφ hlt hx hy).1

/-- Characteristic-root disk subtraction formula for `cos_{s,t}` (`u = φ, v = ϕ`). -/
theorem lucasCosBinomSub_roots_eq {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) {x y : ℂ}
    (hx : ‖x‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖)
    (hy : ‖y‖ < (1 - ‖ϕ / φ‖) / ‖1 - ϕ / φ‖) :
    lucasCosBinomSub s t φ ϕ x y =
      lucasCos s t φ x * lucasCos s t ϕ y + lucasSin s t φ x * lucasSin s t ϕ y :=
  (lucasSinCosBinomSub_roots_eq hsum hprod hφ hlt hx hy).2

/-- Addition formula for `(u, v)`-binomial tangent `tan_{s,t}(x ⊕_{u,v} y)`. -/
theorem lucasTanBinomAdd_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖) {x y : ℂ}
    (hcx : lucasCos s t u x ≠ 0) (hcy : lucasCos s t v y ≠ 0)
    (hden : 1 - lucasTan s t u x * lucasTan s t v y ≠ 0) :
    lucasTanBinomAdd s t u v x y =
      (lucasTan s t u x + lucasTan s t v y) / (1 - lucasTan s t u x * lucasTan s t v y) := by
  rw [lucasTanBinomAdd, lucasSinBinomAdd_eq hsum hprod hφ hlt hu hv,
    lucasCosBinomAdd_eq hsum hprod hφ hlt hu hv, lucasTan_eq_div, lucasTan_eq_div]
  rw [lucasTan_eq_div, lucasTan_eq_div] at hden
  have hden' : lucasCos s t u x * lucasCos s t v y - lucasSin s t u x * lucasSin s t v y ≠ 0 := by
    intro hz
    apply hden
    field_simp [hcx, hcy]
    simp [hz]
  field_simp [hcx, hcy, hden, hden']

/-- Subtraction formula for `(u, v)`-binomial tangent `tan_{s,t}(x ⊖_{u,v} y)`. -/
theorem lucasTanBinomSub_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖) {x y : ℂ}
    (hcx : lucasCos s t u x ≠ 0) (hcy : lucasCos s t v y ≠ 0)
    (hden : 1 + lucasTan s t u x * lucasTan s t v y ≠ 0) :
    lucasTanBinomSub s t u v x y =
      (lucasTan s t u x - lucasTan s t v y) / (1 + lucasTan s t u x * lucasTan s t v y) := by
  rw [lucasTanBinomSub, lucasTanBinomAdd_eq hsum hprod hφ hlt hu hv hcx
    (by rwa [lucasCos_neg]) (by rwa [lucasTan_neg, mul_neg, sub_neg_eq_add]),
    lucasTan_neg]
  ring

/-- Cross-difference identity
`sin_{s,t}(x, u) * cos_{s,t}(x, v) - cos_{s,t}(x, u) * sin_{s,t}(x, v) =`
`sin_{s,t}(\overline{0}_{u,v} x)`. -/
theorem lucasSin_mul_cos_sub_cos_mul_sin {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (x : ℂ) :
    lucasSin s t u x * lucasCos s t v x - lucasCos s t u x * lucasSin s t v x =
      lucasSinBinomZero s t u v x :=
  (lucasSinBinomSub_eq hsum hprod hφ hlt hu hv x x).symm

/-- Characteristic-root cross-difference vanishing
`φS_{s,t}(x) * ϕC_{s,t}(x) - φC_{s,t}(x) * ϕS_{s,t}(x) = 0`. -/
theorem lucasSinPlus_mul_cosMinus_sub_cosPlus_mul_sinMinus {s t : ℂ}
    (hφ : lucasRootPlus s t ≠ 0)
    (hlt : ‖lucasRootMinus s t‖ < ‖lucasRootPlus s t‖) {x : ℂ}
    (hx : ‖x‖ < (1 - ‖lucasRootMinus s t / lucasRootPlus s t‖) /
      ‖1 - lucasRootMinus s t / lucasRootPlus s t‖) :
    lucasSinPlus s t x * lucasCosMinus s t x - lucasCosPlus s t x * lucasSinMinus s t x = 0 := by
  have hsum := lucasRootPlus_add_lucasRootMinus s t
  have hprod := lucasRootPlus_mul_lucasRootMinus s t
  rw [lucasSinPlus_apply, lucasCosMinus_apply, lucasCosPlus_apply, lucasSinMinus_apply,
    ← lucasSinBinomSub_roots_eq hsum hprod hφ hlt hx hx,
    lucasSinBinomSub, lucasSinBinomAdd]
  have h0 :
      (fun n : ℕ ↦ (-1 : ℂ) ^ n *
        (lucasBinomAdd s t (lucasRootPlus s t) (lucasRootMinus s t) x (-x) (2 * n + 1) /
          lucasFactorial s (-t) (2 * n + 1))) = fun _ ↦ 0 := by
    funext n
    have hreg : ∀ m, m ≤ 2 * n + 1 → lucasFactorial s (-t) m ≠ 0 := fun m _ ↦
      (regularLucasParams_iff_lucasFactorial_ne_zero s t).mp
        (regularLucasParams_of_norm_lt hsum hprod hlt) m
    rw [lucasBinomAdd_roots_eq_prod hsum hprod hreg, Finset.prod_range_succ']
    simp
  rw [h0, tsum_zero]

end BinomialTrig

/-! ### 2. Multinomial Trigonometric Functions & Euler / Addition Identities -/

section MultinomialTrig

/-- `u`-multinomial sine-Lucas function `sin_{s,t}(\overline{k}_{\mathbf{u}} x)`. -/
noncomputable def lucasSinMultinom (s t : ℂ) (us : List ℂ) (x : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * lucasMultinom s t us (2 * n + 1) *
    (x ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1))

/-- `u`-multinomial cosine-Lucas function `cos_{s,t}(\overline{k}_{\mathbf{u}} x)`. -/
noncomputable def lucasCosMultinom (s t : ℂ) (us : List ℂ) (x : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * lucasMultinom s t us (2 * n) *
    (x ^ (2 * n) / lucasFactorial s (-t) (2 * n))

/-- `u`-multinomial tangent-Lucas function `tan_{s,t}(\overline{k}_{\mathbf{u}} x)`. -/
noncomputable def lucasTanMultinom (s t : ℂ) (us : List ℂ) (x : ℂ) : ℂ :=
  lucasSinMultinom s t us x / lucasCosMultinom s t us x

/-- `u`-multinomial cotangent-Lucas function `cot_{s,t}(\overline{k}_{\mathbf{u}} x)`. -/
noncomputable def lucasCotMultinom (s t : ℂ) (us : List ℂ) (x : ℂ) : ℂ :=
  lucasCosMultinom s t us x / lucasSinMultinom s t us x

/-- `u`-multinomial secant-Lucas function `sec_{s,t}(\overline{k}_{\mathbf{u}} x)`. -/
noncomputable def lucasSecMultinom (s t : ℂ) (us : List ℂ) (x : ℂ) : ℂ :=
  1 / lucasCosMultinom s t us x

/-- `u`-multinomial cosecant-Lucas function `csc_{s,t}(\overline{k}_{\mathbf{u}} x)`. -/
noncomputable def lucasCscMultinom (s t : ℂ) (us : List ℂ) (x : ℂ) : ℂ :=
  1 / lucasSinMultinom s t us x

/-- Constant-list abbreviation `\sin_{s,t}(\overline{n}_u x)`. -/
noncomputable def lucasSinMultinomConst (s t u : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  lucasSinMultinom s t (List.replicate n u) x

/-- Constant-list abbreviation `\cos_{s,t}(\overline{n}_u x)`. -/
noncomputable def lucasCosMultinomConst (s t u : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  lucasCosMultinom s t (List.replicate n u) x

/-- Constant-list abbreviation `\tan_{s,t}(\overline{n}_u x)`. -/
noncomputable def lucasTanMultinomConst (s t u : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  lucasTanMultinom s t (List.replicate n u) x

/-- Constant-list abbreviation `\cot_{s,t}(\overline{n}_u x)`. -/
noncomputable def lucasCotMultinomConst (s t u : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  lucasCotMultinom s t (List.replicate n u) x

/-- Constant-list abbreviation `\sec_{s,t}(\overline{n}_u x)`. -/
noncomputable def lucasSecMultinomConst (s t u : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  lucasSecMultinom s t (List.replicate n u) x

/-- Constant-list abbreviation `\csc_{s,t}(\overline{n}_u x)`. -/
noncomputable def lucasCscMultinomConst (s t u : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  lucasCscMultinom s t (List.replicate n u) x

/-- Definitional formula for `lucasSinMultinom`. -/
theorem lucasSinMultinom_def (s t : ℂ) (us : List ℂ) (x : ℂ) :
    lucasSinMultinom s t us x =
      ∑' n : ℕ, (-1 : ℂ) ^ n * lucasMultinom s t us (2 * n + 1) *
        (x ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1)) := by
  unfold lucasSinMultinom; rfl

/-- Definitional formula for `lucasCosMultinom`. -/
theorem lucasCosMultinom_def (s t : ℂ) (us : List ℂ) (x : ℂ) :
    lucasCosMultinom s t us x =
      ∑' n : ℕ, (-1 : ℂ) ^ n * lucasMultinom s t us (2 * n) *
        (x ^ (2 * n) / lucasFactorial s (-t) (2 * n)) := by
  unfold lucasCosMultinom; rfl

/-- Definitional formula for `lucasTanMultinom`. -/
theorem lucasTanMultinom_def (s t : ℂ) (us : List ℂ) (x : ℂ) :
    lucasTanMultinom s t us x = lucasSinMultinom s t us x / lucasCosMultinom s t us x := by
  unfold lucasTanMultinom; rfl

/-- Definitional formula for `lucasCotMultinom`. -/
theorem lucasCotMultinom_def (s t : ℂ) (us : List ℂ) (x : ℂ) :
    lucasCotMultinom s t us x = lucasCosMultinom s t us x / lucasSinMultinom s t us x := by
  unfold lucasCotMultinom; rfl

/-- Definitional formula for `lucasSecMultinom`. -/
theorem lucasSecMultinom_def (s t : ℂ) (us : List ℂ) (x : ℂ) :
    lucasSecMultinom s t us x = 1 / lucasCosMultinom s t us x := by
  unfold lucasSecMultinom; rfl

/-- Definitional formula for `lucasCscMultinom`. -/
theorem lucasCscMultinom_def (s t : ℂ) (us : List ℂ) (x : ℂ) :
    lucasCscMultinom s t us x = 1 / lucasSinMultinom s t us x := by
  unfold lucasCscMultinom; rfl

/-- Definitional formula for `lucasSinMultinomConst`. -/
theorem lucasSinMultinomConst_def (s t u : ℂ) (n : ℕ) (x : ℂ) :
    lucasSinMultinomConst s t u n x = lucasSinMultinom s t (List.replicate n u) x := by
  unfold lucasSinMultinomConst; rfl

/-- Definitional formula for `lucasCosMultinomConst`. -/
theorem lucasCosMultinomConst_def (s t u : ℂ) (n : ℕ) (x : ℂ) :
    lucasCosMultinomConst s t u n x = lucasCosMultinom s t (List.replicate n u) x := by
  unfold lucasCosMultinomConst; rfl

/-- Definitional formula for `lucasTanMultinomConst`. -/
theorem lucasTanMultinomConst_def (s t u : ℂ) (n : ℕ) (x : ℂ) :
    lucasTanMultinomConst s t u n x = lucasTanMultinom s t (List.replicate n u) x := by
  unfold lucasTanMultinomConst; rfl

/-- Definitional formula for `lucasCotMultinomConst`. -/
theorem lucasCotMultinomConst_def (s t u : ℂ) (n : ℕ) (x : ℂ) :
    lucasCotMultinomConst s t u n x = lucasCotMultinom s t (List.replicate n u) x := by
  unfold lucasCotMultinomConst; rfl

/-- Definitional formula for `lucasSecMultinomConst`. -/
theorem lucasSecMultinomConst_def (s t u : ℂ) (n : ℕ) (x : ℂ) :
    lucasSecMultinomConst s t u n x = lucasSecMultinom s t (List.replicate n u) x := by
  unfold lucasSecMultinomConst; rfl

/-- Definitional formula for `lucasCscMultinomConst`. -/
theorem lucasCscMultinomConst_def (s t u : ℂ) (n : ℕ) (x : ℂ) :
    lucasCscMultinomConst s t u n x = lucasCscMultinom s t (List.replicate n u) x := by
  unfold lucasCscMultinomConst; rfl

/-- Odd parity of `lucasSinMultinom`. -/
theorem lucasSinMultinom_neg (s t : ℂ) (us : List ℂ) (x : ℂ) :
    lucasSinMultinom s t us (-x) = -lucasSinMultinom s t us x := by
  rw [lucasSinMultinom, lucasSinMultinom, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have hneg2n : (-x) ^ (2 * n) = x ^ (2 * n) := by rw [pow_mul, neg_sq, ← pow_mul]
  rw [pow_succ, hneg2n]
  ring

/-- Even parity of `lucasCosMultinom`. -/
theorem lucasCosMultinom_neg (s t : ℂ) (us : List ℂ) (x : ℂ) :
    lucasCosMultinom s t us (-x) = lucasCosMultinom s t us x := by
  rw [lucasCosMultinom, lucasCosMultinom]
  refine tsum_congr fun n ↦ ?_
  have hneg2n : (-x) ^ (2 * n) = x ^ (2 * n) := by rw [pow_mul, neg_sq, ← pow_mul]
  rw [hneg2n]

/-- Norm equivalence under multiplication by `Complex.I` for `lucasExpMultinom` terms. -/
private theorem summable_norm_lucasExpMultinom_I_mul {s t : ℂ} {us : List ℂ} {x : ℂ}
    (hsumm : Summable fun n : ℕ ↦
      ‖lucasMultinom s t us n * (x ^ n / lucasFactorial s (-t) n)‖) :
    Summable fun n : ℕ ↦
      ‖lucasMultinom s t us n * ((Complex.I * x) ^ n / lucasFactorial s (-t) n)‖ := by
  refine hsumm.congr fun n ↦ ?_
  simp [norm_pow, Complex.norm_I]

/-- Norm equivalence under negation for `lucasExpMultinom` terms. -/
private theorem summable_norm_lucasExpMultinom_neg {s t : ℂ} {us : List ℂ} {x : ℂ}
    (hsumm : Summable fun n : ℕ ↦
      ‖lucasMultinom s t us n * (x ^ n / lucasFactorial s (-t) n)‖) :
    Summable fun n : ℕ ↦
      ‖lucasMultinom s t us n * ((-x) ^ n / lucasFactorial s (-t) n)‖ := by
  refine hsumm.congr fun n ↦ ?_
  simp [norm_pow]

/-- General even/odd `Complex.I ^ r` series decomposition avoiding `Finset.sum` unfolding. -/
private theorem tsum_I_pow_even_add_odd {s t : ℂ} (a : ℕ → ℂ)
    (hsumm : Summable fun r : ℕ ↦ (Complex.I ^ r * a r) / lucasFactorial s (-t) r) :
    (∑' r : ℕ, (Complex.I ^ r * a r) / lucasFactorial s (-t) r) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * (a (2 * n) / lucasFactorial s (-t) (2 * n))) +
        Complex.I *
          ∑' n : ℕ, (-1 : ℂ) ^ n * (a (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1)) := by
  rw [← tsum_mul_left,
    ← tsum_even_add_odd
      (hsumm.comp_injective even_index_injective)
      (hsumm.comp_injective odd_index_injective)]
  congr 1
  · refine tsum_congr fun n ↦ ?_
    rw [pow_mul, Complex.I_sq]
    ring
  · refine tsum_congr fun n ↦ ?_
    rw [pow_succ, pow_mul, Complex.I_sq]
    ring

/-- Multinomial Lucas-Pantograph-Euler formula:
`exp_{s,t}(\overline{k}_{\mathbf{u}} (I * x)) =`
`cos_{s,t}(\overline{k}_{\mathbf{u}} x) + I * sin_{s,t}(\overline{k}_{\mathbf{u}} x)`. -/
theorem lucasExpMultinom_I_mul {s t : ℂ} {us : List ℂ} {x : ℂ}
    (hsumm : Summable fun n : ℕ ↦
      ‖lucasMultinom s t us n * ((Complex.I * x) ^ n / lucasFactorial s (-t) n)‖) :
    lucasExpMultinom s t us (Complex.I * x) =
      lucasCosMultinom s t us x + Complex.I * lucasSinMultinom s t us x := by
  have hpt : Summable fun n : ℕ ↦
      (Complex.I ^ n * (lucasMultinom s t us n * x ^ n)) / lucasFactorial s (-t) n :=
    (Summable.of_norm hsumm).congr fun n ↦ by rw [mul_pow]; ring
  have heq := tsum_I_pow_even_add_odd (fun n ↦ lucasMultinom s t us n * x ^ n) hpt
  rw [lucasExpMultinom_def, lucasCosMultinom, lucasSinMultinom,
    show (∑' n : ℕ, lucasMultinom s t us n * ((Complex.I * x) ^ n / lucasFactorial s (-t) n)) =
      ∑' n : ℕ, (Complex.I ^ n * (lucasMultinom s t us n * x ^ n)) / lucasFactorial s (-t) n from
      tsum_congr fun n ↦ by rw [mul_pow]; ring,
    heq]
  congr 1
  · refine tsum_congr fun n ↦ by ring
  · congr 1
    refine tsum_congr fun n ↦ by ring

/-- Multinomial Euler exponential representation of `sin_{s,t}(\overline{k}_{\mathbf{u}} x)`. -/
theorem lucasSinMultinom_eq_sub_lucasExpMultinom {s t : ℂ} {us : List ℂ} {x : ℂ}
    (hsumm : Summable fun n : ℕ ↦
      ‖lucasMultinom s t us n * (x ^ n / lucasFactorial s (-t) n)‖) :
    lucasSinMultinom s t us x =
      (lucasExpMultinom s t us (Complex.I * x) -
        lucasExpMultinom s t us (-(Complex.I * x))) / (2 * Complex.I) := by
  have hneg : -(Complex.I * x) = Complex.I * (-x) := by ring
  rw [hneg,
    lucasExpMultinom_I_mul (summable_norm_lucasExpMultinom_I_mul hsumm),
    lucasExpMultinom_I_mul
      (summable_norm_lucasExpMultinom_I_mul (summable_norm_lucasExpMultinom_neg hsumm)),
    lucasCosMultinom_neg, lucasSinMultinom_neg]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- Multinomial Euler exponential representation of `cos_{s,t}(\overline{k}_{\mathbf{u}} x)`. -/
theorem lucasCosMultinom_eq_add_lucasExpMultinom {s t : ℂ} {us : List ℂ} {x : ℂ}
    (hsumm : Summable fun n : ℕ ↦
      ‖lucasMultinom s t us n * (x ^ n / lucasFactorial s (-t) n)‖) :
    lucasCosMultinom s t us x =
      (lucasExpMultinom s t us (Complex.I * x) +
        lucasExpMultinom s t us (-(Complex.I * x))) / 2 := by
  have hneg : -(Complex.I * x) = Complex.I * (-x) := by ring
  rw [hneg,
    lucasExpMultinom_I_mul (summable_norm_lucasExpMultinom_I_mul hsumm),
    lucasExpMultinom_I_mul
      (summable_norm_lucasExpMultinom_I_mul (summable_norm_lucasExpMultinom_neg hsumm)),
    lucasCosMultinom_neg, lucasSinMultinom_neg]
  ring

/-- Summability of `lucasExpMultinom s t us z` when `∀ u ∈ us, ‖u‖ < ‖φ‖`. -/
theorem summable_norm_lucasExpMultinom_entire {s t φ ϕ : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (us : List ℂ)
    (hus : ∀ u ∈ us, ‖u‖ < ‖φ‖) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖lucasMultinom s t us n * (z ^ n / lucasFactorial s (-t) n)‖ := by
  have hreg : ∀ n : ℕ, lucasFactorial s (-t) n ≠ 0 :=
    (regularLucasParams_iff_lucasFactorial_ne_zero s t).mp
      (regularLucasParams_of_norm_lt hsum hprod hlt)
  induction us with
  | nil =>
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    rw [lucasMultinom_nil]
    simp [hn]
  | cons w ws ih =>
    have hw := summable_norm_lucasExp_entire (z := z) hsum hprod hφ hlt
      (hus w List.mem_cons_self)
    have hws := ih fun v hv ↦ hus v (List.mem_cons_of_mem w hv)
    have hprod_summ := summable_norm_sum_mul_range_of_summable_norm hw hws
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hprod_summ
    have hterm :
        lucasMultinom s t (w :: ws) n * (z ^ n / lucasFactorial s (-t) n) =
          ∑ k ∈ Finset.range (n + 1),
            w ^ (k.choose 2) * (z ^ k / lucasFactorial s (-t) k) *
              (lucasMultinom s t ws (n - k) * (z ^ (n - k) / lucasFactorial s (-t) (n - k))) := by
      rw [lucasMultinom_cons, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [lucasBinom_def]
      simp only [hkn, ↓reduceIte]
      have hfk : lucasFactorial s (-t) k ≠ 0 := hreg k
      have hfnk : lucasFactorial s (-t) (n - k) ≠ 0 := hreg (n - k)
      have hfn : lucasFactorial s (-t) n ≠ 0 := hreg n
      have hzpow : z ^ n = z ^ k * z ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hkn]
      rw [hzpow]
      field_simp [hfk, hfnk, hfn]
    rw [hterm]

/-- Base case `n = 0` for `lucasSinMultinomConst`. -/
@[simp]
theorem lucasSinMultinomConst_zero (s t u x : ℂ) : lucasSinMultinomConst s t u 0 x = 0 := by
  rw [lucasSinMultinomConst, List.replicate_zero, lucasSinMultinom]
  have h0 :
      (fun n : ℕ ↦ (-1 : ℂ) ^ n * lucasMultinom s t [] (2 * n + 1) *
        (x ^ (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1))) = fun _ ↦ 0 := by
    funext n
    rw [lucasMultinom_nil]
    simp
  rw [h0, tsum_zero]

/-- Base case `n = 0` for `lucasCosMultinomConst`. -/
@[simp]
theorem lucasCosMultinomConst_zero (s t u x : ℂ) : lucasCosMultinomConst s t u 0 x = 1 := by
  rw [lucasCosMultinomConst, List.replicate_zero, lucasCosMultinom, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [lucasMultinom_nil]
    simp [hn]

/-- Base case `n = 1` for `lucasSinMultinomConst`. -/
theorem lucasSinMultinomConst_one {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hlt : ‖ϕ‖ < ‖φ‖) (x : ℂ) :
    lucasSinMultinomConst s t u 1 x = lucasSin s t u x := by
  have hreg := (regularLucasParams_iff_lucasFactorial_ne_zero s t).mp
    (regularLucasParams_of_norm_lt hsum hprod hlt)
  rw [lucasSinMultinomConst, List.replicate_one, lucasSinMultinom, lucasSin_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [lucasMultinom_singleton (hreg (2 * n + 1))]

/-- Base case `n = 1` for `lucasCosMultinomConst`. -/
theorem lucasCosMultinomConst_one {s t φ ϕ u : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hlt : ‖ϕ‖ < ‖φ‖) (x : ℂ) :
    lucasCosMultinomConst s t u 1 x = lucasCos s t u x := by
  have hreg := (regularLucasParams_iff_lucasFactorial_ne_zero s t).mp
    (regularLucasParams_of_norm_lt hsum hprod hlt)
  rw [lucasCosMultinomConst, List.replicate_one, lucasCosMultinom, lucasCos_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [lucasMultinom_singleton (hreg (2 * n))]

/-! ### 3. Umbral Multinomial-Binomial Sums & Addition Identities -/

/-- Degree-`r` umbral polynomial
`(\overline{n}_{\mathbf{u}} x ⊕_{1,1} \overline{m}_{\mathbf{v}} y)_{s,t}^{(r)}`. -/
noncomputable def lucasMultinomBinomAdd (s t : ℂ) (us vs : List ℂ) (x y : ℂ) (r : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (r + 1),
    lucasBinom s (-t) r k * lucasMultinom s t us (r - k) * lucasMultinom s t vs k *
      x ^ (r - k) * y ^ k

/-- Difference variant
`(\overline{n}_{\mathbf{u}} x ⊖_{1,1} \overline{m}_{\mathbf{v}} y)_{s,t}^{(r)}`. -/
noncomputable def lucasMultinomBinomSub (s t : ℂ) (us vs : List ℂ) (x y : ℂ) (r : ℕ) : ℂ :=
  lucasMultinomBinomAdd s t us vs x (-y) r

/-- Exponential generating function
`exp_{s,t}(\overline{n}_{\mathbf{u}} x ⊕_{1,1} \overline{m}_{\mathbf{v}} y)`. -/
noncomputable def lucasExpMultinomBinomAdd (s t : ℂ) (us vs : List ℂ) (x y : ℂ) : ℂ :=
  ∑' r : ℕ, lucasMultinomBinomAdd s t us vs x y r / lucasFactorial s (-t) r

/-- Multinomial-binomial sine
`sin_{s,t}(\overline{n}_{\mathbf{u}} x ⊕_{1,1} \overline{m}_{\mathbf{v}} y)`. -/
noncomputable def lucasSinMultinomBinomAdd (s t : ℂ) (us vs : List ℂ) (x y : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n *
    (lucasMultinomBinomAdd s t us vs x y (2 * n + 1) / lucasFactorial s (-t) (2 * n + 1))

/-- Multinomial-binomial difference sine
`sin_{s,t}(\overline{n}_{\mathbf{u}} x ⊖_{1,1} \overline{m}_{\mathbf{v}} y)`. -/
noncomputable def lucasSinMultinomBinomSub (s t : ℂ) (us vs : List ℂ) (x y : ℂ) : ℂ :=
  lucasSinMultinomBinomAdd s t us vs x (-y)

/-- Multinomial-binomial cosine
`cos_{s,t}(\overline{n}_{\mathbf{u}} x ⊕_{1,1} \overline{m}_{\mathbf{v}} y)`. -/
noncomputable def lucasCosMultinomBinomAdd (s t : ℂ) (us vs : List ℂ) (x y : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n *
    (lucasMultinomBinomAdd s t us vs x y (2 * n) / lucasFactorial s (-t) (2 * n))

/-- Multinomial-binomial difference cosine
`cos_{s,t}(\overline{n}_{\mathbf{u}} x ⊖_{1,1} \overline{m}_{\mathbf{v}} y)`. -/
noncomputable def lucasCosMultinomBinomSub (s t : ℂ) (us vs : List ℂ) (x y : ℂ) : ℂ :=
  lucasCosMultinomBinomAdd s t us vs x (-y)

/-- Multinomial-binomial tangent
`tan_{s,t}(\overline{n}_{\mathbf{u}} x ⊕_{1,1} \overline{m}_{\mathbf{v}} y)`. -/
noncomputable def lucasTanMultinomBinomAdd (s t : ℂ) (us vs : List ℂ) (x y : ℂ) : ℂ :=
  lucasSinMultinomBinomAdd s t us vs x y / lucasCosMultinomBinomAdd s t us vs x y

/-- Multinomial-binomial difference tangent
`tan_{s,t}(\overline{n}_{\mathbf{u}} x ⊖_{1,1} \overline{m}_{\mathbf{v}} y)`. -/
noncomputable def lucasTanMultinomBinomSub (s t : ℂ) (us vs : List ℂ) (x y : ℂ) : ℂ :=
  lucasTanMultinomBinomAdd s t us vs x (-y)

/-- Multinomial-binomial cotangent
`cot_{s,t}(\overline{n}_{\mathbf{u}} x ⊕_{1,1} \overline{m}_{\mathbf{v}} y)`. -/
noncomputable def lucasCotMultinomBinomAdd (s t : ℂ) (us vs : List ℂ) (x y : ℂ) : ℂ :=
  lucasCosMultinomBinomAdd s t us vs x y / lucasSinMultinomBinomAdd s t us vs x y

/-- Multinomial-binomial difference cotangent
`cot_{s,t}(\overline{n}_{\mathbf{u}} x ⊖_{1,1} \overline{m}_{\mathbf{v}} y)`. -/
noncomputable def lucasCotMultinomBinomSub (s t : ℂ) (us vs : List ℂ) (x y : ℂ) : ℂ :=
  lucasCotMultinomBinomAdd s t us vs x (-y)

/-- Definitional formula for `lucasMultinomBinomAdd`. -/
theorem lucasMultinomBinomAdd_def (s t : ℂ) (us vs : List ℂ) (x y : ℂ) (r : ℕ) :
    lucasMultinomBinomAdd s t us vs x y r =
      ∑ k ∈ Finset.range (r + 1),
        lucasBinom s (-t) r k * lucasMultinom s t us (r - k) * lucasMultinom s t vs k *
          x ^ (r - k) * y ^ k := by
  unfold lucasMultinomBinomAdd; rfl

/-- Definitional formula for `lucasMultinomBinomSub`. -/
theorem lucasMultinomBinomSub_def (s t : ℂ) (us vs : List ℂ) (x y : ℂ) (r : ℕ) :
    lucasMultinomBinomSub s t us vs x y r = lucasMultinomBinomAdd s t us vs x (-y) r := by
  unfold lucasMultinomBinomSub; rfl

/-- Definitional formula for `lucasExpMultinomBinomAdd`. -/
theorem lucasExpMultinomBinomAdd_def (s t : ℂ) (us vs : List ℂ) (x y : ℂ) :
    lucasExpMultinomBinomAdd s t us vs x y =
      ∑' r : ℕ, lucasMultinomBinomAdd s t us vs x y r / lucasFactorial s (-t) r := by
  unfold lucasExpMultinomBinomAdd; rfl

/-- Definitional formula for `lucasSinMultinomBinomAdd`. -/
theorem lucasSinMultinomBinomAdd_def (s t : ℂ) (us vs : List ℂ) (x y : ℂ) :
    lucasSinMultinomBinomAdd s t us vs x y =
      ∑' n : ℕ, (-1 : ℂ) ^ n *
        (lucasMultinomBinomAdd s t us vs x y (2 * n + 1) /
          lucasFactorial s (-t) (2 * n + 1)) := by
  unfold lucasSinMultinomBinomAdd; rfl

/-- Definitional formula for `lucasSinMultinomBinomSub`. -/
theorem lucasSinMultinomBinomSub_def (s t : ℂ) (us vs : List ℂ) (x y : ℂ) :
    lucasSinMultinomBinomSub s t us vs x y = lucasSinMultinomBinomAdd s t us vs x (-y) := by
  unfold lucasSinMultinomBinomSub; rfl

/-- Definitional formula for `lucasCosMultinomBinomAdd`. -/
theorem lucasCosMultinomBinomAdd_def (s t : ℂ) (us vs : List ℂ) (x y : ℂ) :
    lucasCosMultinomBinomAdd s t us vs x y =
      ∑' n : ℕ, (-1 : ℂ) ^ n *
        (lucasMultinomBinomAdd s t us vs x y (2 * n) / lucasFactorial s (-t) (2 * n)) := by
  unfold lucasCosMultinomBinomAdd; rfl

/-- Definitional formula for `lucasCosMultinomBinomSub`. -/
theorem lucasCosMultinomBinomSub_def (s t : ℂ) (us vs : List ℂ) (x y : ℂ) :
    lucasCosMultinomBinomSub s t us vs x y = lucasCosMultinomBinomAdd s t us vs x (-y) := by
  unfold lucasCosMultinomBinomSub; rfl

/-- Definitional formula for `lucasTanMultinomBinomAdd`. -/
theorem lucasTanMultinomBinomAdd_def (s t : ℂ) (us vs : List ℂ) (x y : ℂ) :
    lucasTanMultinomBinomAdd s t us vs x y =
      lucasSinMultinomBinomAdd s t us vs x y / lucasCosMultinomBinomAdd s t us vs x y := by
  unfold lucasTanMultinomBinomAdd; rfl

/-- Definitional formula for `lucasTanMultinomBinomSub`. -/
theorem lucasTanMultinomBinomSub_def (s t : ℂ) (us vs : List ℂ) (x y : ℂ) :
    lucasTanMultinomBinomSub s t us vs x y = lucasTanMultinomBinomAdd s t us vs x (-y) := by
  unfold lucasTanMultinomBinomSub; rfl

/-- Definitional formula for `lucasCotMultinomBinomAdd`. -/
theorem lucasCotMultinomBinomAdd_def (s t : ℂ) (us vs : List ℂ) (x y : ℂ) :
    lucasCotMultinomBinomAdd s t us vs x y =
      lucasCosMultinomBinomAdd s t us vs x y / lucasSinMultinomBinomAdd s t us vs x y := by
  unfold lucasCotMultinomBinomAdd; rfl

/-- Definitional formula for `lucasCotMultinomBinomSub`. -/
theorem lucasCotMultinomBinomSub_def (s t : ℂ) (us vs : List ℂ) (x y : ℂ) :
    lucasCotMultinomBinomSub s t us vs x y = lucasCotMultinomBinomAdd s t us vs x (-y) := by
  unfold lucasCotMultinomBinomSub; rfl

/-- Singleton right-argument form `(\overline{n}_{\mathbf{u}} x ⊕_{1,v} y)_{s,t}^{(r)}`. -/
theorem lucasMultinomBinomAdd_singleton_right {s t : ℂ} (hreg : RegularLucasParams s t)
    (us : List ℂ) (v x y : ℂ) (r : ℕ) :
    lucasMultinomBinomAdd s t us [v] x y r =
      ∑ k ∈ Finset.range (r + 1),
        lucasBinom s (-t) r k * lucasMultinom s t us (r - k) * v ^ k.choose 2 *
          x ^ (r - k) * y ^ k := by
  have hfac := (regularLucasParams_iff_lucasFactorial_ne_zero s t).mp hreg
  rw [lucasMultinomBinomAdd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lucasMultinom_singleton (hfac k) v]

/-- Homogeneity of `lucasMultinomBinomAdd` in `(x, y)`. -/
theorem lucasMultinomBinomAdd_mul (s t : ℂ) (us vs : List ℂ) (c x y : ℂ) (r : ℕ) :
    lucasMultinomBinomAdd s t us vs (c * x) (c * y) r =
      c ^ r * lucasMultinomBinomAdd s t us vs x y r := by
  rw [lucasMultinomBinomAdd, lucasMultinomBinomAdd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcpow : c ^ r = c ^ (r - k) * c ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkr]
  rw [mul_pow, mul_pow, hcpow]
  ring

/-- Diagonal concatenation identity: at `y = x`, `lucasMultinomBinomAdd s t us vs x x r`
collapses to `lucasMultinom s t (us ++ vs) r * x ^ r`. -/
theorem lucasMultinomBinomAdd_diag {s t : ℂ} (hreg : RegularLucasParams s t)
    (us vs : List ℂ) (x : ℂ) (r : ℕ) :
    lucasMultinomBinomAdd s t us vs x x r = lucasMultinom s t (us ++ vs) r * x ^ r := by
  have hfac := (regularLucasParams_iff_lucasFactorial_ne_zero s t).mp hreg
  rw [lucasMultinom_append us vs (fun m _ ↦ hfac m), Finset.sum_mul,
    ← Finset.sum_range_reflect
      (fun k ↦ lucasBinom s (-t) r k * lucasMultinom s t us k *
        lucasMultinom s t vs (r - k) * x ^ r) (r + 1),
    lucasMultinomBinomAdd]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : r + 1 - 1 - k = r - k := by omega
  have hxpow : x ^ r = x ^ (r - k) * x ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkr]
  rw [hsub, Nat.sub_sub_self hkr, lucasBinom_sub_self s (-t) hkr, hxpow]
  ring

/-- Diagonal concatenation for `lucasSinMultinomBinomAdd`. -/
theorem lucasSinMultinomBinomAdd_diag {s t : ℂ} (hreg : RegularLucasParams s t)
    (us vs : List ℂ) (x : ℂ) :
    lucasSinMultinomBinomAdd s t us vs x x = lucasSinMultinom s t (us ++ vs) x := by
  rw [lucasSinMultinomBinomAdd, lucasSinMultinom]
  refine tsum_congr fun n ↦ ?_
  rw [lucasMultinomBinomAdd_diag hreg]
  ring

/-- Diagonal concatenation for `lucasCosMultinomBinomAdd`. -/
theorem lucasCosMultinomBinomAdd_diag {s t : ℂ} (hreg : RegularLucasParams s t)
    (us vs : List ℂ) (x : ℂ) :
    lucasCosMultinomBinomAdd s t us vs x x = lucasCosMultinom s t (us ++ vs) x := by
  rw [lucasCosMultinomBinomAdd, lucasCosMultinom]
  refine tsum_congr fun n ↦ ?_
  rw [lucasMultinomBinomAdd_diag hreg]
  ring

/-- Odd parity of `lucasSinMultinomBinomAdd` under `(x, y) ↦ (-x, -y)`. -/
theorem lucasSinMultinomBinomAdd_neg_neg (s t : ℂ) (us vs : List ℂ) (x y : ℂ) :
    lucasSinMultinomBinomAdd s t us vs (-x) (-y) =
      -lucasSinMultinomBinomAdd s t us vs x y := by
  rw [lucasSinMultinomBinomAdd, lucasSinMultinomBinomAdd, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have hmul := lucasMultinomBinomAdd_mul s t us vs (-1 : ℂ) x y (2 * n + 1)
  simp only [neg_one_mul] at hmul
  rw [hmul, pow_succ, pow_mul, neg_sq, one_pow]
  ring

/-- Even parity of `lucasCosMultinomBinomAdd` under `(x, y) ↦ (-x, -y)`. -/
theorem lucasCosMultinomBinomAdd_neg_neg (s t : ℂ) (us vs : List ℂ) (x y : ℂ) :
    lucasCosMultinomBinomAdd s t us vs (-x) (-y) =
      lucasCosMultinomBinomAdd s t us vs x y := by
  rw [lucasCosMultinomBinomAdd, lucasCosMultinomBinomAdd]
  refine tsum_congr fun n ↦ ?_
  have hmul := lucasMultinomBinomAdd_mul s t us vs (-1 : ℂ) x y (2 * n)
  simp only [neg_one_mul] at hmul
  rw [hmul, pow_mul, neg_sq, one_pow]
  ring

/-- Cauchy-product factorization
`exp_{s,t}(\overline{n}_{\mathbf{u}} x) * exp_{s,t}(\overline{m}_{\mathbf{v}} y)`
`= exp_{s,t}(\overline{n}_{\mathbf{u}} x ⊕_{1,1} \overline{m}_{\mathbf{v}} y)`. -/
theorem lucasExpMultinom_mul_eq {s t : ℂ} (hreg : RegularLucasParams s t)
    {us vs : List ℂ} {x y : ℂ}
    (hus : Summable fun n : ℕ ↦ ‖lucasMultinom s t us n * (x ^ n / lucasFactorial s (-t) n)‖)
    (hvs : Summable fun n : ℕ ↦ ‖lucasMultinom s t vs n * (y ^ n / lucasFactorial s (-t) n)‖) :
    lucasExpMultinom s t us x * lucasExpMultinom s t vs y =
      lucasExpMultinomBinomAdd s t us vs x y := by
  have hmul := lucasSeqExp_mul_lucasSeqExp hreg hus hvs
  simp only [lucasSeqExp_def, one_pow] at hmul
  rw [lucasExpMultinom_def, lucasExpMultinom_def, hmul, lucasExpMultinomBinomAdd]
  refine tsum_congr fun r ↦ ?_
  rw [lucasMultinomBinomAdd]
  ring

/-- Norm summability of `lucasExpMultinomBinomAdd` from norm summability of its factors. -/
theorem summable_norm_lucasExpMultinomBinomAdd {s t : ℂ} (hreg : RegularLucasParams s t)
    {us vs : List ℂ} {x y : ℂ}
    (hus : Summable fun n : ℕ ↦ ‖lucasMultinom s t us n * (x ^ n / lucasFactorial s (-t) n)‖)
    (hvs : Summable fun n : ℕ ↦ ‖lucasMultinom s t vs n * (y ^ n / lucasFactorial s (-t) n)‖) :
    Summable fun r : ℕ ↦ ‖lucasMultinomBinomAdd s t us vs x y r / lucasFactorial s (-t) r‖ := by
  have hfac := (regularLucasParams_iff_lucasFactorial_ne_zero s t).mp hreg
  have hprod_summ := summable_norm_sum_mul_range_of_summable_norm hus hvs
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hprod_summ
  have hterm :
      lucasMultinomBinomAdd s t us vs x y r / lucasFactorial s (-t) r =
        ∑ k ∈ Finset.range (r + 1),
          lucasMultinom s t us k * (x ^ k / lucasFactorial s (-t) k) *
            (lucasMultinom s t vs (r - k) * (y ^ (r - k) / lucasFactorial s (-t) (r - k))) := by
    rw [lucasMultinomBinomAdd, div_eq_mul_inv, Finset.sum_mul,
      ← Finset.sum_range_reflect
        (fun k ↦ lucasMultinom s t us k * (x ^ k / lucasFactorial s (-t) k) *
          (lucasMultinom s t vs (r - k) *
            (y ^ (r - k) / lucasFactorial s (-t) (r - k)))) (r + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : r + 1 - 1 - k = r - k := by omega
    rw [hsub, Nat.sub_sub_self hkr, lucasBinom_def]
    simp only [hkr, ↓reduceIte]
    have hfk : lucasFactorial s (-t) k ≠ 0 := hfac k
    have hfrk : lucasFactorial s (-t) (r - k) ≠ 0 := hfac (r - k)
    have hfr : lucasFactorial s (-t) r ≠ 0 := hfac r
    field_simp [hfk, hfrk, hfr]
  rw [hterm]

/-- Euler decomposition for `lucasExpMultinomBinomAdd` at `(I * x, I * y)`. -/
theorem lucasExpMultinomBinomAdd_I_mul_both {s t : ℂ} {us vs : List ℂ} {x y : ℂ}
    (hsumm : Summable fun r : ℕ ↦
      ‖lucasMultinomBinomAdd s t us vs (Complex.I * x) (Complex.I * y) r /
        lucasFactorial s (-t) r‖) :
    lucasExpMultinomBinomAdd s t us vs (Complex.I * x) (Complex.I * y) =
      lucasCosMultinomBinomAdd s t us vs x y +
        Complex.I * lucasSinMultinomBinomAdd s t us vs x y := by
  have hpt : Summable fun r : ℕ ↦
      (Complex.I ^ r * lucasMultinomBinomAdd s t us vs x y r) / lucasFactorial s (-t) r :=
    (Summable.of_norm hsumm).congr fun r ↦ by rw [lucasMultinomBinomAdd_mul]
  rw [lucasExpMultinomBinomAdd, lucasCosMultinomBinomAdd, lucasSinMultinomBinomAdd,
    show (∑' r : ℕ, lucasMultinomBinomAdd s t us vs (Complex.I * x) (Complex.I * y) r /
        lucasFactorial s (-t) r) =
      ∑' r : ℕ, (Complex.I ^ r * lucasMultinomBinomAdd s t us vs x y r) /
        lucasFactorial s (-t) r from
      tsum_congr fun r ↦ by rw [lucasMultinomBinomAdd_mul]]
  exact tsum_I_pow_even_add_odd (lucasMultinomBinomAdd s t us vs x y) hpt

/-- Joint proof of multinomial-binomial sine and cosine addition under norm summability. -/
private theorem lucasSinCosMultinomBinomAdd_eq_of_summable {s t : ℂ} (hreg : RegularLucasParams s t)
    {us vs : List ℂ} {x y : ℂ}
    (hus : Summable fun n : ℕ ↦ ‖lucasMultinom s t us n * (x ^ n / lucasFactorial s (-t) n)‖)
    (hvs : Summable fun n : ℕ ↦ ‖lucasMultinom s t vs n * (y ^ n / lucasFactorial s (-t) n)‖) :
    lucasSinMultinomBinomAdd s t us vs x y =
        lucasSinMultinom s t us x * lucasCosMultinom s t vs y +
          lucasCosMultinom s t us x * lucasSinMultinom s t vs y ∧
      lucasCosMultinomBinomAdd s t us vs x y =
        lucasCosMultinom s t us x * lucasCosMultinom s t vs y -
          lucasSinMultinom s t us x * lucasSinMultinom s t vs y := by
  have husI := summable_norm_lucasExpMultinom_I_mul hus
  have hvsI := summable_norm_lucasExpMultinom_I_mul hvs
  have husI_neg := summable_norm_lucasExpMultinom_I_mul (summable_norm_lucasExpMultinom_neg hus)
  have hvsI_neg := summable_norm_lucasExpMultinom_I_mul (summable_norm_lucasExpMultinom_neg hvs)
  have hplus := lucasExpMultinomBinomAdd_I_mul_both
    (summable_norm_lucasExpMultinomBinomAdd hreg husI hvsI)
  have hminus := lucasExpMultinomBinomAdd_I_mul_both
    (summable_norm_lucasExpMultinomBinomAdd hreg husI_neg hvsI_neg)
  rw [← lucasExpMultinom_mul_eq hreg husI hvsI,
    lucasExpMultinom_I_mul husI, lucasExpMultinom_I_mul hvsI] at hplus
  rw [← lucasExpMultinom_mul_eq hreg husI_neg hvsI_neg,
    lucasExpMultinom_I_mul husI_neg, lucasExpMultinom_I_mul hvsI_neg,
    lucasCosMultinom_neg, lucasSinMultinom_neg, lucasCosMultinom_neg, lucasSinMultinom_neg,
    lucasCosMultinomBinomAdd_neg_neg, lucasSinMultinomBinomAdd_neg_neg] at hminus
  refine ⟨?_, ?_⟩
  · have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hdiff :
        2 * Complex.I * lucasSinMultinomBinomAdd s t us vs x y =
          2 * Complex.I *
            (lucasSinMultinom s t us x * lucasCosMultinom s t vs y +
              lucasCosMultinom s t us x * lucasSinMultinom s t vs y) := by
      linear_combination -hplus + hminus
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hI) hdiff
  · have hsum2 :
        2 * lucasCosMultinomBinomAdd s t us vs x y =
          2 * (lucasCosMultinom s t us x * lucasCosMultinom s t vs y +
            Complex.I ^ 2 * lucasSinMultinom s t us x * lucasSinMultinom s t vs y) := by
      calc
        2 * lucasCosMultinomBinomAdd s t us vs x y
          = (lucasCosMultinom s t us x + Complex.I * lucasSinMultinom s t us x) *
              (lucasCosMultinom s t vs y + Complex.I * lucasSinMultinom s t vs y) +
            (lucasCosMultinom s t us x + Complex.I * -lucasSinMultinom s t us x) *
              (lucasCosMultinom s t vs y + Complex.I * -lucasSinMultinom s t vs y) := by
            linear_combination -hplus - hminus
        _ = 2 * (lucasCosMultinom s t us x * lucasCosMultinom s t vs y +
              Complex.I ^ 2 * lucasSinMultinom s t us x * lucasSinMultinom s t vs y) := by ring
    rw [Complex.I_sq] at hsum2
    linear_combination hsum2 / 2

/-- Addition formula for `lucasSinMultinomBinomAdd` under norm summability. -/
theorem lucasSinMultinomBinomAdd_eq_of_summable {s t : ℂ} (hreg : RegularLucasParams s t)
    {us vs : List ℂ} {x y : ℂ}
    (hus : Summable fun n : ℕ ↦ ‖lucasMultinom s t us n * (x ^ n / lucasFactorial s (-t) n)‖)
    (hvs : Summable fun n : ℕ ↦ ‖lucasMultinom s t vs n * (y ^ n / lucasFactorial s (-t) n)‖) :
    lucasSinMultinomBinomAdd s t us vs x y =
      lucasSinMultinom s t us x * lucasCosMultinom s t vs y +
        lucasCosMultinom s t us x * lucasSinMultinom s t vs y :=
  (lucasSinCosMultinomBinomAdd_eq_of_summable hreg hus hvs).1

/-- Addition formula for `lucasCosMultinomBinomAdd` under norm summability. -/
theorem lucasCosMultinomBinomAdd_eq_of_summable {s t : ℂ} (hreg : RegularLucasParams s t)
    {us vs : List ℂ} {x y : ℂ}
    (hus : Summable fun n : ℕ ↦ ‖lucasMultinom s t us n * (x ^ n / lucasFactorial s (-t) n)‖)
    (hvs : Summable fun n : ℕ ↦ ‖lucasMultinom s t vs n * (y ^ n / lucasFactorial s (-t) n)‖) :
    lucasCosMultinomBinomAdd s t us vs x y =
      lucasCosMultinom s t us x * lucasCosMultinom s t vs y -
        lucasSinMultinom s t us x * lucasSinMultinom s t vs y :=
  (lucasSinCosMultinomBinomAdd_eq_of_summable hreg hus hvs).2

/-- Addition formula for `lucasSinMultinomBinomAdd` on the entire convergence domain. -/
theorem lucasSinMultinomBinomAdd_eq {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) {us vs : List ℂ}
    (hus : ∀ w ∈ us, ‖w‖ < ‖φ‖) (hvs : ∀ w ∈ vs, ‖w‖ < ‖φ‖) (x y : ℂ) :
    lucasSinMultinomBinomAdd s t us vs x y =
      lucasSinMultinom s t us x * lucasCosMultinom s t vs y +
        lucasCosMultinom s t us x * lucasSinMultinom s t vs y :=
  lucasSinMultinomBinomAdd_eq_of_summable (regularLucasParams_of_norm_lt hsum hprod hlt)
    (summable_norm_lucasExpMultinom_entire hsum hprod hφ hlt us hus x)
    (summable_norm_lucasExpMultinom_entire hsum hprod hφ hlt vs hvs y)

/-- Subtraction formula for `lucasSinMultinomBinomSub` on the entire convergence domain. -/
theorem lucasSinMultinomBinomSub_eq {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) {us vs : List ℂ}
    (hus : ∀ w ∈ us, ‖w‖ < ‖φ‖) (hvs : ∀ w ∈ vs, ‖w‖ < ‖φ‖) (x y : ℂ) :
    lucasSinMultinomBinomSub s t us vs x y =
      lucasSinMultinom s t us x * lucasCosMultinom s t vs y -
        lucasCosMultinom s t us x * lucasSinMultinom s t vs y := by
  rw [lucasSinMultinomBinomSub, lucasSinMultinomBinomAdd_eq hsum hprod hφ hlt hus hvs,
    lucasCosMultinom_neg, lucasSinMultinom_neg]
  ring

/-- Addition formula for `lucasCosMultinomBinomAdd` on the entire convergence domain. -/
theorem lucasCosMultinomBinomAdd_eq {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) {us vs : List ℂ}
    (hus : ∀ w ∈ us, ‖w‖ < ‖φ‖) (hvs : ∀ w ∈ vs, ‖w‖ < ‖φ‖) (x y : ℂ) :
    lucasCosMultinomBinomAdd s t us vs x y =
      lucasCosMultinom s t us x * lucasCosMultinom s t vs y -
        lucasSinMultinom s t us x * lucasSinMultinom s t vs y :=
  lucasCosMultinomBinomAdd_eq_of_summable (regularLucasParams_of_norm_lt hsum hprod hlt)
    (summable_norm_lucasExpMultinom_entire hsum hprod hφ hlt us hus x)
    (summable_norm_lucasExpMultinom_entire hsum hprod hφ hlt vs hvs y)

/-- Repaired subtraction formula for `lucasCosMultinomBinomSub` (with `x` restored). -/
theorem lucasCosMultinomBinomSub_eq {s t φ ϕ : ℂ} (hsum : φ + ϕ = s) (hprod : φ * ϕ = -t)
    (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) {us vs : List ℂ}
    (hus : ∀ w ∈ us, ‖w‖ < ‖φ‖) (hvs : ∀ w ∈ vs, ‖w‖ < ‖φ‖) (x y : ℂ) :
    lucasCosMultinomBinomSub s t us vs x y =
      lucasCosMultinom s t us x * lucasCosMultinom s t vs y +
        lucasSinMultinom s t us x * lucasSinMultinom s t vs y := by
  rw [lucasCosMultinomBinomSub, lucasCosMultinomBinomAdd_eq hsum hprod hφ hlt hus hvs,
    lucasCosMultinom_neg, lucasSinMultinom_neg]
  ring

/-- Constant-tuple specialization of multinomial-binomial sine addition
(`\mathbf{u} = (u, …, u)`, `\mathbf{v} = (v, …, v)`). -/
theorem lucasSinMultinomConst_binomAdd_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (n m : ℕ) (x y : ℂ) :
    lucasSinMultinomBinomAdd s t (List.replicate n u) (List.replicate m v) x y =
      lucasSinMultinomConst s t u n x * lucasCosMultinomConst s t v m y +
        lucasCosMultinomConst s t u n x * lucasSinMultinomConst s t v m y :=
  lucasSinMultinomBinomAdd_eq hsum hprod hφ hlt
    (fun _ hw ↦ by rwa [List.eq_of_mem_replicate hw])
    (fun _ hw ↦ by rwa [List.eq_of_mem_replicate hw]) x y

/-- Constant-tuple specialization of multinomial-binomial sine subtraction. -/
theorem lucasSinMultinomConst_binomSub_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (n m : ℕ) (x y : ℂ) :
    lucasSinMultinomBinomSub s t (List.replicate n u) (List.replicate m v) x y =
      lucasSinMultinomConst s t u n x * lucasCosMultinomConst s t v m y -
        lucasCosMultinomConst s t u n x * lucasSinMultinomConst s t v m y :=
  lucasSinMultinomBinomSub_eq hsum hprod hφ hlt
    (fun _ hw ↦ by rwa [List.eq_of_mem_replicate hw])
    (fun _ hw ↦ by rwa [List.eq_of_mem_replicate hw]) x y

/-- Constant-tuple specialization of multinomial-binomial cosine addition. -/
theorem lucasCosMultinomConst_binomAdd_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (n m : ℕ) (x y : ℂ) :
    lucasCosMultinomBinomAdd s t (List.replicate n u) (List.replicate m v) x y =
      lucasCosMultinomConst s t u n x * lucasCosMultinomConst s t v m y -
        lucasSinMultinomConst s t u n x * lucasSinMultinomConst s t v m y :=
  lucasCosMultinomBinomAdd_eq hsum hprod hφ hlt
    (fun _ hw ↦ by rwa [List.eq_of_mem_replicate hw])
    (fun _ hw ↦ by rwa [List.eq_of_mem_replicate hw]) x y

/-- Repaired constant-tuple specialization of multinomial-binomial cosine subtraction
(with `x` restored). -/
theorem lucasCosMultinomConst_binomSub_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (n m : ℕ) (x y : ℂ) :
    lucasCosMultinomBinomSub s t (List.replicate n u) (List.replicate m v) x y =
      lucasCosMultinomConst s t u n x * lucasCosMultinomConst s t v m y +
        lucasSinMultinomConst s t u n x * lucasSinMultinomConst s t v m y :=
  lucasCosMultinomBinomSub_eq hsum hprod hφ hlt
    (fun _ hw ↦ by rwa [List.eq_of_mem_replicate hw])
    (fun _ hw ↦ by rwa [List.eq_of_mem_replicate hw]) x y

/-- Single-right addition identity for constant-tuple sine:
`\sin_{s,t}(\overline{n}_u x ⊕_{1,v} y) =`
`\sin_{s,t}(\overline{n}_u x) \cos_{s,t}(y, v) + \cos_{s,t}(\overline{n}_u x) \sin_{s,t}(y, v)`. -/
theorem lucasSinMultinomBinomAdd_const_one_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (n : ℕ) (x y : ℂ) :
    lucasSinMultinomBinomAdd s t (List.replicate n u) [v] x y =
      lucasSinMultinomConst s t u n x * lucasCos s t v y +
        lucasCosMultinomConst s t u n x * lucasSin s t v y := by
  simpa [List.replicate_one, lucasSinMultinomConst_one hsum hprod hlt,
    lucasCosMultinomConst_one hsum hprod hlt] using
    lucasSinMultinomConst_binomAdd_eq hsum hprod hφ hlt hu hv n 1 x y

/-- Single-right subtraction identity for constant-tuple sine:
`\sin_{s,t}(\overline{n}_u x ⊖_{1,v} y) =`
`\sin_{s,t}(\overline{n}_u x) \cos_{s,t}(y, v) - \cos_{s,t}(\overline{n}_u x) \sin_{s,t}(y, v)`. -/
theorem lucasSinMultinomBinomSub_const_one_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (n : ℕ) (x y : ℂ) :
    lucasSinMultinomBinomSub s t (List.replicate n u) [v] x y =
      lucasSinMultinomConst s t u n x * lucasCos s t v y -
        lucasCosMultinomConst s t u n x * lucasSin s t v y := by
  simpa [List.replicate_one, lucasSinMultinomConst_one hsum hprod hlt,
    lucasCosMultinomConst_one hsum hprod hlt] using
    lucasSinMultinomConst_binomSub_eq hsum hprod hφ hlt hu hv n 1 x y

/-- Single-right addition identity for constant-tuple cosine:
`\cos_{s,t}(\overline{n}_u x ⊕_{1,v} y) =`
`\cos_{s,t}(\overline{n}_u x) \cos_{s,t}(y, v) - \sin_{s,t}(\overline{n}_u x) \sin_{s,t}(y, v)`. -/
theorem lucasCosMultinomBinomAdd_const_one_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (n : ℕ) (x y : ℂ) :
    lucasCosMultinomBinomAdd s t (List.replicate n u) [v] x y =
      lucasCosMultinomConst s t u n x * lucasCos s t v y -
        lucasSinMultinomConst s t u n x * lucasSin s t v y := by
  simpa [List.replicate_one, lucasSinMultinomConst_one hsum hprod hlt,
    lucasCosMultinomConst_one hsum hprod hlt] using
    lucasCosMultinomConst_binomAdd_eq hsum hprod hφ hlt hu hv n 1 x y

/-- Single-right subtraction identity for constant-tuple cosine:
`\cos_{s,t}(\overline{n}_u x ⊖_{1,v} y) =`
`\cos_{s,t}(\overline{n}_u x) \cos_{s,t}(y, v) + \sin_{s,t}(\overline{n}_u x) \sin_{s,t}(y, v)`. -/
theorem lucasCosMultinomBinomSub_const_one_eq {s t φ ϕ u v : ℂ} (hsum : φ + ϕ = s)
    (hprod : φ * ϕ = -t) (hφ : φ ≠ 0) (hlt : ‖ϕ‖ < ‖φ‖) (hu : ‖u‖ < ‖φ‖) (hv : ‖v‖ < ‖φ‖)
    (n : ℕ) (x y : ℂ) :
    lucasCosMultinomBinomSub s t (List.replicate n u) [v] x y =
      lucasCosMultinomConst s t u n x * lucasCos s t v y +
        lucasSinMultinomConst s t u n x * lucasSin s t v y := by
  simpa [List.replicate_one, lucasSinMultinomConst_one hsum hprod hlt,
    lucasCosMultinomConst_one hsum hprod hlt] using
    lucasCosMultinomConst_binomSub_eq hsum hprod hφ hlt hu hv n 1 x y

end MultinomialTrig

end Papers.arxiv_2601_15272
