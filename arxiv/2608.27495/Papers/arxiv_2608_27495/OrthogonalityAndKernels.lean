module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anier Soria-Lorente and Junior Michel,
   "Mehler--Heine asymptotics for finite differences of mass-modified Charlier and Meixner
   polynomials", arXiv:2608.27495 (MHMP_full.tex), https://arxiv.org/abs/2608.27495.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.CharlierZeros
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import Papers.arxiv_2608_27495.ClassicalPolynomials

import PaperLib.Combinatorics.Enumerative.Charlier.Orthogonality
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Discrete Inner Products, Orthogonality, and Christoffel--Darboux Kernels

This module bridges `PaperLib`'s `Polynomial.poissonFunctional` to full Charlier orthogonality
of `Polynomial.monicCharlier`, defines the discrete Meixner inner product on `ℝ[X]` and proves full
orthogonality and squared-norm formulas for `monicMeixner`, and proves closed forms at `y = 0`,
numerical values at `(0, 0)`, and limiting values `e^μ` and `1` for `PaperLib`'s
`Polynomial.christoffelDarbouxKernel` (and its complex extensions `charlierKernelC`,
`meixnerKernelC`).

## Main declarations

* `Papers.arxiv_2608_27495.hasSum_charlier_origin_series`,
  `Papers.arxiv_2608_27495.hasSum_meixner_origin_series`: origin exponential and binomial
  series.
* `Papers.arxiv_2608_27495.meixnerInner`,
  `Papers.arxiv_2608_27495.poissonFunctional_monicCharlier_mul`,
  `Papers.arxiv_2608_27495.meixnerInner_monicMeixner`: Meixner discrete inner product and
  orthogonality relations.
* `Papers.arxiv_2608_27495.charlierKernelC`, `Papers.arxiv_2608_27495.meixnerKernelC`:
  complex-evaluated Christoffel--Darboux kernel polynomials.
* `Papers.arxiv_2608_27495.christoffelDarbouxKernel_monicCharlier_zero_right`,
  `Papers.arxiv_2608_27495.charlierKernelC_zero_right`,
  `Papers.arxiv_2608_27495.christoffelDarbouxKernel_monicMeixner_zero_right`,
  `Papers.arxiv_2608_27495.meixnerKernelC_zero_right`,
  `Papers.arxiv_2608_27495.christoffelDarbouxKernel_monicCharlier_zero_zero`,
  `Papers.arxiv_2608_27495.christoffelDarbouxKernel_monicMeixner_zero_zero`,
  `Papers.arxiv_2608_27495.tendsto_christoffelDarbouxKernel_monicCharlier_zero_zero`,
  `Papers.arxiv_2608_27495.tendsto_christoffelDarbouxKernel_monicMeixner_zero_zero`: kernel
  evaluations and limits.

## Source correspondence

* `MHMP_full.tex`:
  - `\label{tab:families}`: `poissonFunctional_monicCharlier_mul`, `meixnerInner_monicMeixner`.
  - `\label{prop:kernels}`: `charlierKernelC`,
    `meixnerKernelC`, `christoffelDarbouxKernel_monicCharlier_zero_right`,
    `christoffelDarbouxKernel_monicMeixner_zero_right`,
    `christoffelDarbouxKernel_monicCharlier_zero_zero`,
    `christoffelDarbouxKernel_monicMeixner_zero_zero`,
    `tendsto_christoffelDarbouxKernel_monicCharlier_zero_zero`,
    `tendsto_christoffelDarbouxKernel_monicMeixner_zero_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27495

open Finset Filter Topology Polynomial PaperLib.Polynomial
open scoped Nat

/-! ### Private Helpers -/

private lemma ascPochhammer_eval_add_eq_mul_real (a : ℝ) (k m : ℕ) :
    (ascPochhammer ℝ (k + m)).eval a =
      (ascPochhammer ℝ k).eval a * (ascPochhammer ℝ m).eval (a + (k : ℝ)) := by
  rw [← ascPochhammer_mul ℝ k m, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]

private lemma choose_mul_sub_eq_nat (n k : ℕ) :
    n.choose k * (n - k) = n.choose (k + 1) * (k + 1) := by
  by_cases hkn : k < n
  · have h1 := Nat.choose_mul_factorial_mul_factorial (le_of_lt hkn)
    have h2 := Nat.choose_mul_factorial_mul_factorial hkn
    have hfac1 : (n - k)! = (n - k) * (n - (k + 1))! := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
    apply Nat.mul_right_cancel (by positivity : k ! * (n - (k + 1))! > 0)
    calc n.choose k * (n - k) * (k ! * (n - (k + 1))!)
        = n.choose k * k ! * ((n - k) * (n - (k + 1))!) := by ring
      _ = n ! := by rw [← hfac1]; linear_combination h1
      _ = n.choose (k + 1) * (k + 1)! * (n - (k + 1))! := h2.symm
      _ = n.choose (k + 1) * (k + 1) * (k ! * (n - (k + 1))!) := by
          rw [Nat.factorial_succ]; ring
  · have hle : n ≤ k := not_lt.mp hkn
    rw [Nat.sub_eq_zero_of_le hle, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hle),
      mul_zero, zero_mul]

private lemma descFactorial_mul_sub_factorial_nat {n k : ℕ} (hk : k ≤ n) :
    n.descFactorial k * (n - k)! = n ! := by
  rw [mul_comm, Nat.factorial_mul_descFactorial hk]

private lemma choose_succ_succ_mul_nat {n k : ℕ} (hkn : k ≤ n) :
    (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hkn
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkn)
  rw [Nat.succ_sub_succ] at h2
  apply Nat.mul_right_cancel (by positivity : k ! * (n - k)! > 0)
  calc (n + 1).choose (k + 1) * (k + 1) * (k ! * (n - k)!)
      = (n + 1).choose (k + 1) * ((k + 1) * k !) * (n - k)! := by ring
    _ = (n + 1).choose (k + 1) * (k + 1)! * (n - k)! := by rw [Nat.factorial_succ]
    _ = (n + 1)! := h2
    _ = (n + 1) * (n.choose k * k ! * (n - k)!) := by rw [Nat.factorial_succ, h1]
    _ = (n + 1) * n.choose k * (k ! * (n - k)!) := by ring

private lemma orthog_of_ttrr (B : ℝ[X] → ℝ[X] → ℝ) (hSymm : ∀ p q, B p q = B q p)
    (hAdd : ∀ p₁ p₂ q, B (p₁ + p₂) q = B p₁ q + B p₂ q)
    (hMulC : ∀ c p q, B (C c * p) q = c * B p q) (hMulX : ∀ p q, B (X * p) q = B p (X * q))
    (P : ℕ → ℝ[X]) (α β d : ℕ → ℝ) (hP0 : P 0 = 1) (hβ0 : β 0 = 0)
    (hTtrr : ∀ n, X * P n = P (n + 1) + C (α n) * P n + C (β n) * P (n - 1))
    (hOne : ∀ n, 1 ≤ n → B (P n) 1 = 0)
    (hNorm0 : B 1 1 = d 0) (hNormSucc : ∀ n, d (n + 1) = β (n + 1) * d n) :
    ∀ n m, B (P n) (P m) = if n = m then d n else 0 := by
  have hSub : ∀ p₁ p₂ q, B (p₁ - p₂) q = B p₁ q - B p₂ q := fun p₁ p₂ q ↦ by
    rw [sub_eq_add_neg, hAdd, ← neg_one_mul p₂, ← C_1, ← C_neg, hMulC]; ring
  have hSubR : ∀ p q₁ q₂, B p (q₁ - q₂) = B p q₁ - B p q₂ := fun p q₁ q₂ ↦ by
    rw [hSymm, hSub, hSymm q₁, hSymm q₂]
  have hMulCR : ∀ c p q, B p (C c * q) = c * B p q := fun c p q ↦ by
    rw [hSymm, hMulC, hSymm]
  have hlt : ∀ m n, m < n → B (P n) (P m) = 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro n hmn; cases m with
      | zero => rw [hP0]; exact hOne n (by omega)
      | succ m =>
        have hPm1 : P (m + 1) = X * P m - C (α m) * P m - C (β m) * P (m - 1) := by
          linear_combination -(hTtrr m)
        rw [hPm1, hSubR, hSubR, hMulCR, hMulCR, ← hMulX, hTtrr n, hAdd, hAdd, hMulC, hMulC,
          ih m (by omega) (n + 1) (by omega), ih m (by omega) n (by omega),
          ih m (by omega) (n - 1) (by omega)]
        by_cases hm0 : m = 0
        · subst hm0; simp [hβ0]
        · rw [ih (m - 1) (by omega) n (by omega)]; ring
  have hdiag : ∀ n, B (P n) (P n) = d n := by
    intro n; induction n with
    | zero => rw [hP0, hNorm0]
    | succ n ih =>
      have hPn1 : P (n + 1) = X * P n - C (α n) * P n - C (β n) * P (n - 1) := by
        linear_combination -(hTtrr n)
      conv_lhs => rhs; rw [hPn1]
      rw [hSubR, hSubR, hMulCR, hMulCR, ← hMulX, hTtrr (n + 1), hAdd, hAdd, hMulC, hMulC,
        Nat.add_sub_cancel, hlt n (n + 2) (by omega), hlt n (n + 1) (by omega),
        hlt (n - 1) (n + 1) (by omega), ih, hNormSucc n]; ring
  intro n m; rcases lt_trichotomy n m with hnm | rfl | hmn
  · simp only [ne_of_lt hnm, ↓reduceIte]; rw [hSymm, hlt n m hnm]
  · simp [hdiag n]
  · simp only [ne_of_gt hmn, ↓reduceIte, hlt m n hmn]

/-! ### Discrete Inner Products and Orthogonality on `ℝ[X]` -/

section DiscreteInnerProducts

/-- Origin exponential series for the Charlier weight: `∑_{m=0}^∞ (μ^m / m!) = e^μ`. -/
theorem hasSum_charlier_origin_series (μ : ℝ) :
    HasSum (fun m : ℕ ↦ μ ^ m / (m.factorial : ℝ)) (Real.exp μ) := by
  simpa [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp μ

/-- Origin binomial series for the Meixner weight:
`∑_{x=0}^∞ ((γ)_x μ^x / x!) = (1 - μ)^{-γ}` for `|μ| < 1`. -/
theorem hasSum_meixner_origin_series {γ μ : ℝ} (hμ : |μ| < 1) :
    HasSum (fun x : ℕ ↦ (ascPochhammer ℝ x).eval γ * μ ^ x / (x.factorial : ℝ))
      ((1 - μ) ^ (-γ)) := by
  have h1m : 0 ≤ 1 - μ := by linarith [(abs_lt.mp hμ).2]
  have hbase := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := γ) hμ
  rw [one_div, ← Real.rpow_neg h1m] at hbase
  refine hbase.congr_fun fun x ↦ ?_
  have hxf : (x.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr x.factorial_ne_zero
  have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer γ x
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
  rw [← hm, mul_assoc, mul_div_cancel_left₀ _ hxf]

/-- The Meixner discrete weight `((γ)_x μ^x / x!) p(x) q(x)` is summable on `ℕ`. -/
theorem summable_meixnerWeight_mul_poly {γ μ : ℝ} (hγ : 0 < γ) (hμ : |μ| < 1) (p q : ℝ[X]) :
    Summable (fun x : ℕ ↦
      ((ascPochhammer ℝ x).eval γ * μ ^ x / (x.factorial : ℝ)) *
        p.eval (x : ℝ) * q.eval (x : ℝ)) := by
  have hdesc : ∀ k : ℕ, Summable (fun x : ℕ ↦
      ((ascPochhammer ℝ x).eval γ * |μ| ^ x / (x.factorial : ℝ)) *
        (descPochhammer ℝ k).eval (x : ℝ)) := by
    intro k; rw [← summable_nat_add_iff k]
    have hsum := (hasSum_meixner_origin_series (γ := γ + (k : ℝ)) (μ := |μ|)
      (by simpa [abs_abs] using hμ)).summable.mul_left ((ascPochhammer ℝ k).eval γ * |μ| ^ k)
    refine hsum.congr fun y ↦ ?_
    rw [descPochhammer_eval_eq_descFactorial, add_comm y k,
      ascPochhammer_eval_add_eq_mul_real, pow_add]
    have hfac : (((k + y).descFactorial k : ℕ) : ℝ) * (y.factorial : ℝ) =
        ((k + y).factorial : ℝ) := by
      exact_mod_cast (by simpa [Nat.add_sub_cancel_left] using
        descFactorial_mul_sub_factorial_nat (Nat.le_add_right k y))
    have hkyf : ((k + y).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + y).factorial_ne_zero
    have hyf : (y.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr y.factorial_ne_zero
    field_simp [hkyf, hyf]
    rw [← hfac]; ring
  have hpow : ∀ k : ℕ, Summable (fun x : ℕ ↦
      ((ascPochhammer ℝ x).eval γ * |μ| ^ x / (x.factorial : ℝ)) * (x : ℝ) ^ k) := fun k ↦ by
    have hst : ∀ x : ℕ, ((ascPochhammer ℝ x).eval γ * |μ| ^ x / (x.factorial : ℝ)) * (x : ℝ) ^ k =
        ∑ j ∈ range (k + 1), (k.stirlingSecond j : ℝ) *
          (((ascPochhammer ℝ x).eval γ * |μ| ^ x / (x.factorial : ℝ)) *
            (descPochhammer ℝ j).eval (x : ℝ)) := fun x ↦ by
      rw [TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval k (x : ℝ), Finset.mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    simp_rw [hst]; exact summable_sum fun j _ ↦ (hdesc j).mul_left _
  have hpoly : ∀ r : ℝ[X], Summable (fun x : ℕ ↦
      ((ascPochhammer ℝ x).eval γ * μ ^ x / (x.factorial : ℝ)) * r.eval (x : ℝ)) := by
    intro r; induction r using Polynomial.induction_on' with
    | add r₁ r₂ ih₁ ih₂ => simpa [mul_add] using ih₁.add ih₂
    | monomial k a =>
      refine Summable.of_norm_bounded ((hpow k).mul_left |a|) fun x ↦ ?_
      have hpos : 0 < (ascPochhammer ℝ x).eval γ := ascPochhammer_pos x γ hγ
      simp only [eval_monomial, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_pos hpos, Nat.abs_cast]
      exact le_of_eq (by ring)
  simpa only [eval_mul, mul_assoc] using hpoly (p * q)

/-- Genuine discrete Meixner inner product on `ℝ[X]`. -/
noncomputable def meixnerInner (γ μ : ℝ) (p q : ℝ[X]) : ℝ :=
  ∑' x : ℕ, ((ascPochhammer ℝ x).eval γ * μ ^ x / (x.factorial : ℝ)) *
    p.eval (x : ℝ) * q.eval (x : ℝ)

theorem meixnerInner_def (γ μ : ℝ) (p q : ℝ[X]) : meixnerInner γ μ p q =
    ∑' x : ℕ, ((ascPochhammer ℝ x).eval γ * μ ^ x / (x.factorial : ℝ)) *
      p.eval (x : ℝ) * q.eval (x : ℝ) := by rfl

theorem meixnerInner_symm (γ μ : ℝ) (p q : ℝ[X]) : meixnerInner γ μ p q = meixnerInner γ μ q p := by
  simp only [meixnerInner_def]; exact tsum_congr fun x ↦ by ring

theorem meixnerInner_add_left {γ μ : ℝ} (hγ : 0 < γ) (hμ : |μ| < 1) (p₁ p₂ q : ℝ[X]) :
    meixnerInner γ μ (p₁ + p₂) q = meixnerInner γ μ p₁ q + meixnerInner γ μ p₂ q := by
  simp only [meixnerInner_def, eval_add]
  rw [← (summable_meixnerWeight_mul_poly hγ hμ p₁ q).tsum_add
    (summable_meixnerWeight_mul_poly hγ hμ p₂ q)]
  exact tsum_congr fun x ↦ by ring

theorem meixnerInner_C_mul_left (γ μ c : ℝ) (p q : ℝ[X]) :
    meixnerInner γ μ (C c * p) q = c * meixnerInner γ μ p q := by
  simp only [meixnerInner_def, eval_mul, eval_C, ← tsum_mul_left]
  exact tsum_congr fun x ↦ by ring

theorem meixnerInner_mul_X (γ μ : ℝ) (p q : ℝ[X]) :
    meixnerInner γ μ (X * p) q = meixnerInner γ μ p (X * q) := by
  simp only [meixnerInner_def, eval_mul, eval_X]; exact tsum_congr fun x ↦ by ring

/-- Full orthogonality relation for the monic Charlier polynomials under
`Polynomial.poissonFunctional`. -/
theorem poissonFunctional_monicCharlier_mul (μ : ℝ) (n m : ℕ) :
    poissonFunctional ℝ μ (monicCharlier μ n * monicCharlier μ m) =
      if n = m then charlierNormSq μ n else 0 := by
  rw [monicCharlier_mul_monicCharlier_moment
    (fun k _ ↦ poissonFunctional_descPochhammer ℝ μ k) le_rfl]
  split_ifs <;> simp [charlierNormSq_def, mul_comm]

/-- Falling-factorial moments under the Meixner inner product. -/
theorem meixnerInner_descPochhammer_one {γ μ : ℝ} (hγ : 0 < γ) (hμ : |μ| < 1) (k : ℕ) :
    meixnerInner γ μ (descPochhammer ℝ k) 1 =
      (ascPochhammer ℝ k).eval γ * μ ^ k * (1 - μ) ^ (-(γ + (k : ℝ))) := by
  rw [meixnerInner_def,
    ← (summable_meixnerWeight_mul_poly hγ hμ (descPochhammer ℝ k) 1).sum_add_tsum_nat_add k]
  have hinit : ∑ x ∈ range k, ((ascPochhammer ℝ x).eval γ * μ ^ x / (x.factorial : ℝ)) *
      (descPochhammer ℝ k).eval (x : ℝ) * (1 : ℝ[X]).eval (x : ℝ) = 0 :=
    sum_eq_zero fun x hx ↦ by
      rw [descPochhammer_eval_natCast_of_lt (mem_range.mp hx), mul_zero, zero_mul]
  rw [hinit, zero_add]
  have hterm : ∀ y : ℕ,
      ((ascPochhammer ℝ (y + k)).eval γ * μ ^ (y + k) / ((y + k).factorial : ℝ)) *
          (descPochhammer ℝ k).eval ((y + k : ℕ) : ℝ) * (1 : ℝ[X]).eval ((y + k : ℕ) : ℝ) =
      ((ascPochhammer ℝ k).eval γ * μ ^ k) *
        ((ascPochhammer ℝ y).eval (γ + (k : ℝ)) * μ ^ y / (y.factorial : ℝ)) := fun y ↦ by
    rw [eval_one, mul_one, descPochhammer_eval_eq_descFactorial, add_comm y k,
      ascPochhammer_eval_add_eq_mul_real, pow_add]
    have hfac : (((k + y).descFactorial k : ℕ) : ℝ) * (y.factorial : ℝ) =
        ((k + y).factorial : ℝ) := by
      exact_mod_cast (by simpa [Nat.add_sub_cancel_left] using
        descFactorial_mul_sub_factorial_nat (Nat.le_add_right k y))
    have hkyf : ((k + y).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + y).factorial_ne_zero
    have hyf : (y.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr y.factorial_ne_zero
    field_simp [hkyf, hyf]
    calc (ascPochhammer ℝ k).eval γ * (ascPochhammer ℝ y).eval (γ + (k : ℝ)) * μ ^ k * μ ^ y *
            (((k + y).descFactorial k : ℕ) : ℝ) * (y.factorial : ℝ)
        = (ascPochhammer ℝ k).eval γ * (ascPochhammer ℝ y).eval (γ + (k : ℝ)) * μ ^ k * μ ^ y *
            ((((k + y).descFactorial k : ℕ) : ℝ) * (y.factorial : ℝ)) := by ring
      _ = (ascPochhammer ℝ k).eval γ * (ascPochhammer ℝ y).eval (γ + (k : ℝ)) * μ ^ k * μ ^ y *
            ((k + y).factorial : ℝ) := by rw [hfac]
  simp_rw [hterm, tsum_mul_left, (hasSum_meixner_origin_series (γ := γ + (k : ℝ)) hμ).tsum_eq]

/-- Full orthogonality relation for the monic Meixner polynomials under `meixnerInner`. -/
theorem meixnerInner_monicMeixner {γ μ : ℝ} (hγ : 0 < γ) (hμ : |μ| < 1) (n m : ℕ) :
    meixnerInner γ μ (monicMeixner ℝ γ μ n) (monicMeixner ℝ γ μ m) =
      if n = m then meixnerNormSq γ μ n else 0 := by
  have h1m : 0 < 1 - μ := by linarith [(abs_lt.mp hμ).2]
  have hμ1 : μ ≠ 1 := by linarith [(abs_lt.mp hμ).2]
  refine orthog_of_ttrr (meixnerInner γ μ) (meixnerInner_symm γ μ)
    (meixnerInner_add_left hγ hμ) (meixnerInner_C_mul_left γ μ) (meixnerInner_mul_X γ μ)
    (monicMeixner ℝ γ μ) (meixnerAlpha γ μ) (meixnerBeta γ μ) (meixnerNormSq γ μ)
    (monicMeixner_zero ℝ γ μ) (by simp [meixnerBeta_def]) (monicMeixner_ttrr_nat hμ1 γ)
    (fun k hk ↦ ?_) ?_ (fun k ↦ ?_) n m
  · have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]),
        meixnerInner γ μ (∑ j ∈ s, f j) 1 = ∑ j ∈ s, meixnerInner γ μ (f j) 1 := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (by simpa using meixnerInner_C_mul_left γ μ 0 0 1 :
          meixnerInner γ μ (0 : ℝ[X]) 1 = 0)
      | insert i s hi ih => simp [hi, meixnerInner_add_left hγ hμ, ih]
    rw [monicMeixner_def, hsum]
    have hterm : ∑ j ∈ range (k + 1), meixnerInner γ μ
          (C ((k.choose j : ℝ) * (ascPochhammer ℝ (k - j)).eval (γ + (j : ℝ)) *
            (μ / (μ - 1)) ^ (k - j)) * descPochhammer ℝ j) 1 =
        (ascPochhammer ℝ k).eval γ * μ ^ k * (1 - μ) ^ (-(γ + (k : ℝ))) *
          ∑ j ∈ range (k + 1), (1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [meixnerInner_C_mul_left, meixnerInner_descPochhammer_one hγ hμ j]
      have hpoch : (ascPochhammer ℝ j).eval γ *
          (ascPochhammer ℝ (k - j)).eval (γ + (j : ℝ)) = (ascPochhammer ℝ k).eval γ := by
        rw [← ascPochhammer_eval_add_eq_mul_real, Nat.add_sub_of_le hjk]
      have hrpow : (1 - μ) ^ (-(γ + (j : ℝ))) =
          (1 - μ) ^ (-(γ + (k : ℝ))) * (1 - μ) ^ (k - j) := by
        rw [← Real.rpow_natCast (1 - μ) (k - j), ← Real.rpow_add h1m, Nat.cast_sub hjk]
        congr 1; ring
      have hfrac : (μ / (μ - 1)) ^ (k - j) * (1 - μ) ^ (k - j) =
          (-1 : ℝ) ^ (k - j) * μ ^ (k - j) := by
        rw [← mul_pow, show μ / (μ - 1) * (1 - μ) = (-1 : ℝ) * μ by
          have hm1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1; field_simp [hm1]; ring, mul_pow]
      calc (k.choose j : ℝ) * (ascPochhammer ℝ (k - j)).eval (γ + (j : ℝ)) *
              (μ / (μ - 1)) ^ (k - j) *
              ((ascPochhammer ℝ j).eval γ * μ ^ j * (1 - μ) ^ (-(γ + (j : ℝ))))
          = (k.choose j : ℝ) *
              ((ascPochhammer ℝ j).eval γ * (ascPochhammer ℝ (k - j)).eval (γ + (j : ℝ))) *
              ((μ / (μ - 1)) ^ (k - j) * (1 - μ) ^ (k - j)) * μ ^ j *
              (1 - μ) ^ (-(γ + (k : ℝ))) := by rw [hrpow]; ring
        _ = (ascPochhammer ℝ k).eval γ * (μ ^ (k - j) * μ ^ j) * (1 - μ) ^ (-(γ + (k : ℝ))) *
              ((1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) := by
            rw [hpoch, hfrac, one_pow]; ring
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hjk]
    rw [hterm, ← add_pow, add_neg_cancel, zero_pow (by omega), mul_zero]
  · have h0 := meixnerInner_descPochhammer_one hγ hμ 0
    simp only [descPochhammer_zero, ascPochhammer_zero, eval_one, pow_zero, mul_one,
      Nat.cast_zero, add_zero] at h0
    rw [h0, meixnerNormSq_def, Real.rpow_neg h1m.le, ← div_eq_mul_inv]; simp
  · rw [meixnerBeta_def, meixnerNormSq_def, meixnerNormSq_def, Nat.factorial_succ, Nat.cast_mul,
      ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, pow_succ]
    have hrpow : (1 - μ) ^ (γ + 2 * ((k + 1 : ℕ) : ℝ)) =
        (1 - μ) ^ (γ + 2 * (k : ℝ)) * (μ - 1) ^ 2 := by
      rw [show (μ - 1) ^ 2 = (1 - μ) ^ (2 : ℝ) by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
        ← Real.rpow_add h1m]; congr 1; push_cast; ring
    rw [hrpow]
    have hden1 : (1 - μ) ^ (γ + 2 * (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos h1m _).ne'
    have hden2 : (μ - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hμ1)
    field_simp [hden1, hden2]; push_cast; ring

end DiscreteInnerProducts

/-! ### Christoffel--Darboux Kernel Polynomials and Limiting Values -/

section Kernels

/-- Complex-evaluated Christoffel–Darboux kernel for monic Charlier polynomials. -/
noncomputable def charlierKernelC (μ : ℝ) (n : ℕ) (z w : ℂ) : ℂ :=
  ∑ m ∈ range n, (monicCharlier (μ : ℂ) m).eval z * (monicCharlier (μ : ℂ) m).eval w /
    (charlierNormSq μ m : ℂ)
theorem charlierKernelC_def (μ : ℝ) (n : ℕ) (z w : ℂ) : charlierKernelC μ n z w =
    ∑ m ∈ range n, (monicCharlier (μ : ℂ) m).eval z * (monicCharlier (μ : ℂ) m).eval w /
      (charlierNormSq μ m : ℂ) := by rfl

/-- Complex-evaluated Christoffel–Darboux kernel for monic Meixner polynomials. -/
noncomputable def meixnerKernelC (γ μ : ℝ) (n : ℕ) (z w : ℂ) : ℂ :=
  ∑ m ∈ range n,
    (monicMeixner ℂ (γ : ℂ) (μ : ℂ) m).eval z * (monicMeixner ℂ (γ : ℂ) (μ : ℂ) m).eval w /
      (meixnerNormSq γ μ m : ℂ)
theorem meixnerKernelC_def (γ μ : ℝ) (n : ℕ) (z w : ℂ) : meixnerKernelC γ μ n z w =
    ∑ m ∈ range n,
      (monicMeixner ℂ (γ : ℂ) (μ : ℂ) m).eval z * (monicMeixner ℂ (γ : ℂ) (μ : ℂ) m).eval w /
        (meixnerNormSq γ μ m : ℂ) := by rfl

@[simp] theorem charlierKernelC_ofReal (μ : ℝ) (n : ℕ) (x y : ℝ) :
    charlierKernelC μ n (x : ℂ) (y : ℂ) =
      (christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n x y : ℂ) := by
  rw [charlierKernelC_def, christoffelDarbouxKernel_def, Complex.ofReal_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← eval_monicCharlier_ofReal, ← eval_monicCharlier_ofReal, Complex.ofReal_div,
    Complex.ofReal_mul, charlierNormSq_def, charlierNormSq_def]
  push_cast; rfl

@[simp] theorem meixnerKernelC_ofReal (γ μ : ℝ) (n : ℕ) (x y : ℝ) :
    meixnerKernelC γ μ n (x : ℂ) (y : ℂ) =
      (christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n x y : ℂ) := by
  rw [meixnerKernelC_def, christoffelDarbouxKernel_def, Complex.ofReal_sum]
  exact sum_congr rfl fun m _ ↦ by
    rw [← eval_monicMeixner_ofReal, ← eval_monicMeixner_ofReal, Complex.ofReal_div,
      Complex.ofReal_mul]

/-- Mixed contiguous identity for monic Meixner polynomials (`μ ≠ 1`). -/
theorem monicMeixner_contiguous_shift {K : Type*} [Field K] {μ : K} (hμ1 : μ ≠ 1) (γ : K)
    (m : ℕ) (z : K) :
    (1 - μ) * (monicMeixner K (γ + 1) μ m).eval (z - 1) +
        (m : K) * (if m = 0 then 0 else (monicMeixner K (γ + 1) μ (m - 1)).eval (z - 1)) =
      (1 - μ) * (monicMeixner K γ μ m).eval z := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hm1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
    have h1 : ∀ k : ℕ, (descPochhammer K k).eval z = (descPochhammer K k).eval (z - 1) +
        (k : K) * (if k = 0 then 0 else (descPochhammer K (k - 1)).eval (z - 1)) := fun k ↦ by
      cases k with
      | zero => simp
      | succ k =>
        have hb := congrArg (eval z) (bwdDiffPoly_descPochhammer_succ (R := K) k)
        simp only [eval_bwdDiffPoly, backwardDiff_apply, eval_mul, eval_C, eval_comp, eval_sub,
          eval_X, eval_one] at hb
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; linear_combination hb
    conv_rhs => rw [eval_monicMeixner, Finset.mul_sum]
    have hsplit : (∑ k ∈ range (m + 2),
        (1 - μ) * (((m + 1).choose k : K) * (ascPochhammer K (m + 1 - k)).eval (γ + (k : K)) *
          (μ / (μ - 1)) ^ (m + 1 - k) * (descPochhammer K k).eval z)) =
        (∑ k ∈ range (m + 2), (1 - μ) * (((m + 1).choose k : K) *
          (ascPochhammer K (m + 1 - k)).eval (γ + (k : K)) * (μ / (μ - 1)) ^ (m + 1 - k)) *
          (descPochhammer K k).eval (z - 1)) +
        (∑ k ∈ range (m + 1), (1 - μ) * (((m + 1).choose (k + 1) : K) * ((k + 1 : ℕ) : K) *
          (ascPochhammer K (m - k)).eval (γ + ((k + 1 : ℕ) : K)) * (μ / (μ - 1)) ^ (m - k)) *
          (descPochhammer K k).eval (z - 1)) := by
      simp_rw [h1, mul_add, sum_add_distrib]; congr 1
      · exact sum_congr rfl fun k _ ↦ by ring
      · rw [sum_range_succ']
        simp only [↓reduceIte, mul_zero, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel,
          Nat.add_sub_add_right]
        exact sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, eval_monicMeixner, eval_monicMeixner, Finset.mul_sum, Finset.mul_sum,
      sum_range_succ (n := m + 1), sum_range_succ (n := m + 1)]
    have htop : (1 - μ) * ((m + 1).choose (m + 1) * (ascPochhammer K 0).eval (γ + 1 + (m + 1 : ℕ)) *
          (μ / (μ - 1)) ^ 0 * (descPochhammer K (m + 1)).eval (z - 1)) =
        (1 - μ) * ((m + 1).choose (m + 1) * (ascPochhammer K 0).eval (γ + (m + 1 : ℕ)) *
          (μ / (μ - 1)) ^ 0) * (descPochhammer K (m + 1)).eval (z - 1) := by
      simp
    simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, ascPochhammer_zero, eval_one, pow_zero,
      mul_one, one_mul] at htop ⊢
    rw [add_right_comm _ ((1 - μ) * (descPochhammer K (m + 1)).eval (z - 1)),
      add_right_comm _ ((1 - μ) * (descPochhammer K (m + 1)).eval (z - 1)),
      ← sum_add_distrib, ← sum_add_distrib]
    congr 1; refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hch1 : ((m + 1 : ℕ) : K) * (m.choose k : K) =
        ((m + 1).choose k : K) * ((m + 1 - k : ℕ) : K) := by
      have h1 := choose_mul_sub_eq_nat (m + 1) k
      have h2 := choose_succ_succ_mul_nat hkm
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → K) (h1.trans h2).symm
    have hch2 : ((m + 1).choose (k + 1) : K) * ((k + 1 : ℕ) : K) =
        ((m + 1).choose k : K) * ((m + 1 - k : ℕ) : K) := by
      simpa only [Nat.cast_mul] using
        congrArg (Nat.cast : ℕ → K) (choose_mul_sub_eq_nat (m + 1) k).symm
    have hsub : m + 1 - k = (m - k) + 1 := by omega
    have harg : γ + 1 + (k : K) = γ + (k : K) + 1 := by ring
    have hasc1 : (ascPochhammer K (m + 1 - k)).eval (γ + 1 + (k : K)) =
        (ascPochhammer K (m - k)).eval (γ + 1 + (k : K)) *
          (γ + 1 + (k : K) + ((m - k : ℕ) : K)) := by
      rw [hsub, ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
    have hasc2 : (ascPochhammer K (m + 1 - k)).eval (γ + (k : K)) =
        (γ + (k : K)) * (ascPochhammer K (m - k)).eval (γ + 1 + (k : K)) := by
      rw [hsub, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
        ← harg]
    have hcancel : (1 - μ) * (μ / (μ - 1)) = -μ := by field_simp [hm1]; ring
    rw [harg, show γ + ((k + 1 : ℕ) : K) = γ + (k : K) + 1 by push_cast; ring, ← harg,
      hasc1, hasc2, hsub, pow_succ]
    set P : K := (ascPochhammer K (m - k)).eval (γ + 1 + (k : K))
    calc (1 - μ) * (((m + 1).choose k : K) * (P * (γ + 1 + (k : K) + ((m - k : ℕ) : K))) *
            ((μ / (μ - 1)) ^ (m - k) * (μ / (μ - 1))) * (descPochhammer K k).eval (z - 1)) +
          ((m + 1 : ℕ) : K) * ((m.choose k : K) * P * (μ / (μ - 1)) ^ (m - k) *
            (descPochhammer K k).eval (z - 1))
        = P * (μ / (μ - 1)) ^ (m - k) * (descPochhammer K k).eval (z - 1) *
            (((m + 1).choose k : K) * (γ + 1 + (k : K) + ((m - k : ℕ) : K)) *
              ((1 - μ) * (μ / (μ - 1))) + ((m + 1 : ℕ) : K) * (m.choose k : K)) := by ring
      _ = P * (μ / (μ - 1)) ^ (m - k) * (descPochhammer K k).eval (z - 1) *
            (((m + 1).choose k : K) * (γ + (k : K)) * ((1 - μ) * (μ / (μ - 1))) +
              (1 - μ) * (((m + 1).choose k : K) * ((m + 1 - k : ℕ) : K))) := by
          rw [hch1, hcancel]
          have hcast : ((m - k : ℕ) : K) + 1 = ((m + 1 - k : ℕ) : K) := by
            simpa only [Nat.cast_add, Nat.cast_one] using
              congrArg (Nat.cast : ℕ → K) hsub.symm
          linear_combination -P * (μ / (μ - 1)) ^ (m - k) * (descPochhammer K k).eval (z - 1) *
            ((m + 1).choose k : K) * μ * hcast
      _ = (1 - μ) * (((m + 1).choose k : K) * ((γ + (k : K)) * P) *
              ((μ / (μ - 1)) ^ (m - k) * (μ / (μ - 1)))) * (descPochhammer K k).eval (z - 1) +
            (1 - μ) * (((m + 1).choose (k + 1) : K) * ((k + 1 : ℕ) : K) * P *
              (μ / (μ - 1)) ^ (m - k)) * (descPochhammer K k).eval (z - 1) := by
          rw [hch2]; ring

/-- Closed form of the Charlier Christoffel–Darboux kernel at `y = 0` (`1 ≤ n`, `μ ≠ 0`). -/
theorem christoffelDarbouxKernel_monicCharlier_zero_right {μ : ℝ} (hμ : μ ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (x : ℝ) :
    christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n x 0 =
      (-1 : ℝ) ^ (n - 1) / (n.factorial : ℝ) *
        backwardDiff (1 : ℝ) (fun t ↦ (monicCharlier μ n).eval t) x := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  rw [Nat.succ_sub_one, christoffelDarbouxKernel_def]
  have hrhs : (-1 : ℝ) ^ N / ((N + 1).factorial : ℝ) *
      backwardDiff (1 : ℝ) (fun t ↦ (monicCharlier μ (N + 1)).eval t) x =
      (-1 : ℝ) ^ N / (N.factorial : ℝ) * (monicCharlier μ N).eval (x - 1) := by
    have hb := backwardDiff_iter_eval_monicCharlier (R := ℝ) μ 1 (N + 1) x
    simp only [Function.iterate_one, Nat.descFactorial_one, Nat.add_sub_cancel, Nat.cast_one] at hb
    rw [hb, Nat.factorial_succ, Nat.cast_mul]
    field_simp [(Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N) : ((N + 1 : ℕ) : ℝ) ≠ 0)]
  rw [hrhs]
  clear hrhs
  induction N with
  | zero => simp [charlierNormSq_def]
  | succ N ih =>
    rw [sum_range_succ, ih, eval_monicCharlier_zero, charlierNormSq_def]
    have hμp : μ ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hμ
    have hNf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    rw [show (monicCharlier μ (N + 1)).eval x * (-μ) ^ (N + 1) /
        (((N + 1).factorial : ℝ) * μ ^ (N + 1)) =
      (-1 : ℝ) ^ (N + 1) / ((N + 1).factorial : ℝ) * (monicCharlier μ (N + 1)).eval x by
        rw [neg_eq_neg_one_mul μ, mul_pow]; field_simp [hμp]]
    have hb := backwardDiff_iter_eval_monicCharlier (R := ℝ) μ 1 (N + 1) x
    simp only [Function.iterate_one, backwardDiff_apply, Nat.descFactorial_one, Nat.add_sub_cancel,
      Nat.cast_one] at hb
    rw [show (monicCharlier μ (N + 1)).eval x = (monicCharlier μ (N + 1)).eval (x - 1) +
        ((N + 1 : ℕ) : ℝ) * (monicCharlier μ N).eval (x - 1) by linarith,
      Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℝ) N]
    field_simp [hNf, hN1]; ring

/-- Complex-evaluated closed form of the Charlier Christoffel–Darboux kernel at `w = 0`. -/
theorem charlierKernelC_zero_right {μ : ℝ} (hμ : μ ≠ 0) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    charlierKernelC μ n z 0 =
      (-1 : ℂ) ^ (n - 1) / (n.factorial : ℂ) *
        backwardDiff (1 : ℂ) (fun t ↦ (monicCharlier (μ : ℂ) n).eval t) z := by
  let P : ℂ[X] := ∑ m ∈ range n,
    C ((monicCharlier (μ : ℂ) m).eval 0 / (charlierNormSq μ m : ℂ)) * monicCharlier (μ : ℂ) m
  let Q : ℂ[X] :=
    C ((-1 : ℂ) ^ (n - 1) / (n.factorial : ℂ)) * bwdDiffPoly (monicCharlier (μ : ℂ) n)
  have hP : ∀ w : ℂ, P.eval w = charlierKernelC μ n w 0 := fun w ↦ by
    simp only [P, charlierKernelC_def, eval_finsetSum, eval_mul, eval_C]
    exact sum_congr rfl fun m _ ↦ by ring
  have hQ : ∀ w : ℂ, Q.eval w = (-1 : ℂ) ^ (n - 1) / (n.factorial : ℂ) *
      backwardDiff (1 : ℂ) (fun t ↦ (monicCharlier (μ : ℂ) n).eval t) w := fun w ↦ by simp [Q]
  have hPQ : P = Q := by
    refine eq_of_infinite_eval_eq P Q (Set.infinite_of_injective_forall_mem
      (f := (Nat.cast : ℕ → ℂ)) Nat.cast_injective fun k ↦ ?_)
    simp only [Set.mem_ofPred_eq, hP, hQ]
    have hreal := congrArg Complex.ofReal
      (christoffelDarbouxKernel_monicCharlier_zero_right hμ hn (k : ℝ))
    have hbwd : backwardDiff (1 : ℂ) (fun t ↦ (monicCharlier (μ : ℂ) n).eval t) (k : ℂ) =
        Complex.ofReal (backwardDiff (1 : ℝ) (fun t ↦ (monicCharlier μ n).eval t) (k : ℝ)) := by
      simp only [backwardDiff_apply, Complex.ofReal_sub]
      rw [← Complex.ofReal_natCast,
        show ((k : ℝ) : ℂ) - 1 = (((k : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
        ← eval_monicCharlier_ofReal, ← eval_monicCharlier_ofReal]
    rw [show charlierKernelC μ n (k : ℂ) 0 =
        Complex.ofReal (christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n (k : ℝ) 0)
        by simpa using charlierKernelC_ofReal μ n (k : ℝ) 0,
      hbwd]
    simpa using hreal
  rw [← hP, ← hQ, hPQ]

/-- Closed form of the Meixner Christoffel–Darboux kernel at `y = 0` (`0 < γ`, `0 < μ < 1`,
`1 ≤ n`). -/
theorem christoffelDarbouxKernel_monicMeixner_zero_right {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n x 0 =
      (-1 : ℝ) ^ (n - 1) * (1 - μ) ^ ((n : ℝ) + γ - 1) / (n.factorial : ℝ) *
        backwardDiff (1 : ℝ) (fun t ↦ (monicMeixner ℝ γ μ n).eval t) x := by
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ1
  have hμne1 : μ ≠ 1 := ne_of_lt hμ1
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  rw [Nat.succ_sub_one, christoffelDarbouxKernel_def]
  have hrhs : (-1 : ℝ) ^ N * (1 - μ) ^ (((N + 1 : ℕ) : ℝ) + γ - 1) / ((N + 1).factorial : ℝ) *
      backwardDiff (1 : ℝ) (fun t ↦ (monicMeixner ℝ γ μ (N + 1)).eval t) x =
      (-1 : ℝ) ^ N * (1 - μ) ^ ((N : ℝ) + γ) / (N.factorial : ℝ) *
        (monicMeixner ℝ (γ + 1) μ N).eval (x - 1) := by
    have hb := backwardDiff_iter_eval_monicMeixner (K := ℝ) γ μ 1 (N + 1) x
    simp only [Function.iterate_one, Nat.descFactorial_one, Nat.add_sub_cancel, Nat.cast_one] at hb
    rw [hb, show ((N + 1 : ℕ) : ℝ) + γ - 1 = (N : ℝ) + γ by push_cast; ring,
      Nat.factorial_succ, Nat.cast_mul]
    field_simp [(Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N) : ((N + 1 : ℕ) : ℝ) ≠ 0)]
  rw [hrhs]
  clear hrhs
  induction N with
  | zero => simp [meixnerNormSq_def]
  | succ N ih =>
    rw [sum_range_succ, ih, eval_zero_monicMeixner, meixnerNormSq_def]
    have hμp : μ ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hμ0.ne'
    have hpoch : (ascPochhammer ℝ (N + 1)).eval γ ≠ 0 := (ascPochhammer_pos (N + 1) γ hγ).ne'
    have hNf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have hm1_ne : μ - 1 ≠ 0 := sub_ne_zero.mpr hμne1
    have hpow_r : (1 - μ) ^ (γ + 2 * ((N + 1 : ℕ) : ℝ)) =
        (1 - μ) ^ (((N + 1 : ℕ) : ℝ) + γ) * (1 - μ) ^ (N + 1) := by
      rw [← Real.rpow_natCast (1 - μ) (N + 1), ← Real.rpow_add h1m]; congr 1; ring
    have hfrac : (μ / (μ - 1)) ^ (N + 1) * (1 - μ) ^ (N + 1) =
        (-1 : ℝ) ^ (N + 1) * μ ^ (N + 1) := by
      rw [← mul_pow, show μ / (μ - 1) * (1 - μ) = (-1 : ℝ) * μ by field_simp [hm1_ne]; ring,
        mul_pow]
    have hterm : (monicMeixner ℝ γ μ (N + 1)).eval x *
          ((μ / (μ - 1)) ^ (N + 1) * (ascPochhammer ℝ (N + 1)).eval γ) /
          (((N + 1).factorial : ℝ) * (ascPochhammer ℝ (N + 1)).eval γ * μ ^ (N + 1) /
            (1 - μ) ^ (γ + 2 * ((N + 1 : ℕ) : ℝ))) =
        (-1 : ℝ) ^ (N + 1) * (1 - μ) ^ (((N + 1 : ℕ) : ℝ) + γ) / ((N + 1).factorial : ℝ) *
          (monicMeixner ℝ γ μ (N + 1)).eval x := by
      rw [hpow_r]
      have h1 : (monicMeixner ℝ γ μ (N + 1)).eval x *
            ((μ / (μ - 1)) ^ (N + 1) * (ascPochhammer ℝ (N + 1)).eval γ) /
            (((N + 1).factorial : ℝ) * (ascPochhammer ℝ (N + 1)).eval γ * μ ^ (N + 1) /
              ((1 - μ) ^ (((N + 1 : ℕ) : ℝ) + γ) * (1 - μ) ^ (N + 1))) =
          ((μ / (μ - 1)) ^ (N + 1) * (1 - μ) ^ (N + 1)) / μ ^ (N + 1) *
            ((1 - μ) ^ (((N + 1 : ℕ) : ℝ) + γ) / ((N + 1).factorial : ℝ)) *
            (monicMeixner ℝ γ μ (N + 1)).eval x := by field_simp [hpoch, hμp, hNf, hN1]
      rw [h1, hfrac]; field_simp [hμp]
    rw [hterm]
    have hcont := monicMeixner_contiguous_shift hμne1 γ (N + 1) x
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hcont
    have hrpow_step : (1 - μ) ^ (((N + 1 : ℕ) : ℝ) + γ) = (1 - μ) ^ ((N : ℝ) + γ) * (1 - μ) := by
      rw [show (((N + 1 : ℕ) : ℝ) + γ) = ((N : ℝ) + γ) + 1 by push_cast; ring,
        Real.rpow_add h1m, Real.rpow_one]
    rw [hrpow_step, Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℝ) N]
    calc (-1 : ℝ) ^ N * (1 - μ) ^ ((N : ℝ) + γ) / (N.factorial : ℝ) *
            (monicMeixner ℝ (γ + 1) μ N).eval (x - 1) +
          (-1 : ℝ) ^ N * -1 * ((1 - μ) ^ ((N : ℝ) + γ) * (1 - μ)) /
            (((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ)) * (monicMeixner ℝ γ μ (N + 1)).eval x
        = (-1 : ℝ) ^ N * (1 - μ) ^ ((N : ℝ) + γ) / (((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ)) *
            (((N + 1 : ℕ) : ℝ) * (monicMeixner ℝ (γ + 1) μ N).eval (x - 1) -
              (1 - μ) * (monicMeixner ℝ γ μ (N + 1)).eval x) := by
          field_simp [hNf, hN1]; ring
      _ = (-1 : ℝ) ^ N * (1 - μ) ^ ((N : ℝ) + γ) / (((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ)) *
            (-((1 - μ) * (monicMeixner ℝ (γ + 1) μ (N + 1)).eval (x - 1))) := by
          congr 1; linarith
      _ = (-1 : ℝ) ^ N * -1 * ((1 - μ) ^ ((N : ℝ) + γ) * (1 - μ)) /
            (((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ)) *
            (monicMeixner ℝ (γ + 1) μ (N + 1)).eval (x - 1) := by ring

/-- Complex-evaluated closed form of the Meixner Christoffel–Darboux kernel at `w = 0`. -/
theorem meixnerKernelC_zero_right {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    meixnerKernelC γ μ n z 0 =
      (-1 : ℂ) ^ (n - 1) * (((1 - μ) ^ ((n : ℝ) + γ - 1) : ℝ) : ℂ) / (n.factorial : ℂ) *
        backwardDiff (1 : ℂ) (fun t ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval t) z := by
  let P : ℂ[X] := ∑ m ∈ range n,
    C ((monicMeixner ℂ (γ : ℂ) (μ : ℂ) m).eval 0 / (meixnerNormSq γ μ m : ℂ)) *
      monicMeixner ℂ (γ : ℂ) (μ : ℂ) m
  let Q : ℂ[X] :=
    C ((-1 : ℂ) ^ (n - 1) * (((1 - μ) ^ ((n : ℝ) + γ - 1) : ℝ) : ℂ) / (n.factorial : ℂ)) *
      bwdDiffPoly (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n)
  have hP : ∀ w : ℂ, P.eval w = meixnerKernelC γ μ n w 0 := fun w ↦ by
    simp only [P, meixnerKernelC_def, eval_finsetSum, eval_mul, eval_C]
    exact sum_congr rfl fun m _ ↦ by ring
  have hQ : ∀ w : ℂ, Q.eval w =
      (-1 : ℂ) ^ (n - 1) * (((1 - μ) ^ ((n : ℝ) + γ - 1) : ℝ) : ℂ) / (n.factorial : ℂ) *
        backwardDiff (1 : ℂ) (fun t ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval t) w :=
    fun w ↦ by simp [Q]
  have hPQ : P = Q := by
    refine eq_of_infinite_eval_eq P Q (Set.infinite_of_injective_forall_mem
      (f := (Nat.cast : ℕ → ℂ)) Nat.cast_injective fun k ↦ ?_)
    simp only [Set.mem_ofPred_eq, hP, hQ]
    have hreal := congrArg Complex.ofReal
      (christoffelDarbouxKernel_monicMeixner_zero_right hγ hμ0 hμ1 hn (k : ℝ))
    have hbwd : backwardDiff (1 : ℂ) (fun t ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval t) (k : ℂ) =
        Complex.ofReal
          (backwardDiff (1 : ℝ) (fun t ↦ (monicMeixner ℝ γ μ n).eval t) (k : ℝ)) := by
      simp only [backwardDiff_apply, Complex.ofReal_sub]
      rw [← Complex.ofReal_natCast,
        show ((k : ℝ) : ℂ) - 1 = (((k : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
        ← eval_monicMeixner_ofReal, ← eval_monicMeixner_ofReal]
    rw [show meixnerKernelC γ μ n (k : ℂ) 0 =
        Complex.ofReal
          (christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n (k : ℝ) 0) by
        simpa using meixnerKernelC_ofReal γ μ n (k : ℝ) 0,
      hbwd]
    simpa using hreal
  rw [← hP, ← hQ, hPQ]

/-- Value of the Charlier Christoffel–Darboux kernel at `(0, 0)` (`μ ≠ 0`). -/
theorem christoffelDarbouxKernel_monicCharlier_zero_zero {μ : ℝ} (hμ : μ ≠ 0) (n : ℕ) :
    christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0 =
      ∑ m ∈ range n, μ ^ m / (m.factorial : ℝ) := by
  rw [christoffelDarbouxKernel_def]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [eval_monicCharlier_zero, charlierNormSq_def, neg_pow]
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℝ) ^ m * μ ^ m * ((-1 : ℝ) ^ m * μ ^ m) / ((m.factorial : ℝ) * μ ^ m)
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (μ ^ m * μ ^ m) / ((m.factorial : ℝ) * μ ^ m) := by ring
    _ = μ ^ m / (m.factorial : ℝ) := by rw [hsq]; field_simp [pow_ne_zero m hμ]

/-- Value of the Meixner Christoffel–Darboux kernel at `(0, 0)` (`0 < γ`, `0 < μ < 1`). -/
theorem christoffelDarbouxKernel_monicMeixner_zero_zero {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (n : ℕ) :
    christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0 =
      (1 - μ) ^ γ * ∑ m ∈ range n, (ascPochhammer ℝ m).eval γ * μ ^ m / (m.factorial : ℝ) := by
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ1
  have hm1 : μ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hμ1)
  rw [christoffelDarbouxKernel_def, Finset.mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
  rw [eval_zero_monicMeixner, meixnerNormSq_def]
  have hpoch : (ascPochhammer ℝ m).eval γ ≠ 0 := (ascPochhammer_pos m γ hγ).ne'
  have hrpow : (1 - μ) ^ (γ + 2 * (m : ℝ)) = (1 - μ) ^ γ * (μ - 1) ^ (2 * m) := by
    rw [show (μ - 1) ^ (2 * m) = (1 - μ) ^ (2 * m) by rw [pow_mul, pow_mul]; congr 1; ring,
      ← Real.rpow_natCast (1 - μ) (2 * m), ← Real.rpow_add h1m]; congr 1; push_cast; ring
  rw [hrpow, div_pow, show (μ - 1) ^ (2 * m) = (μ - 1) ^ m * (μ - 1) ^ m by rw [two_mul, pow_add]]
  field_simp [hpoch, pow_ne_zero m hμ0.ne',
    (Nat.cast_ne_zero.mpr m.factorial_ne_zero : (m.factorial : ℝ) ≠ 0), pow_ne_zero m hm1]

/-- Limiting value of the Charlier Christoffel–Darboux kernel at `(0, 0)`: `e^μ`. -/
theorem tendsto_christoffelDarbouxKernel_monicCharlier_zero_zero {μ : ℝ} (hμ : μ ≠ 0) :
    Tendsto (fun n ↦ christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0)
      atTop (𝓝 (Real.exp μ)) := by
  simp_rw [christoffelDarbouxKernel_monicCharlier_zero_zero hμ]
  exact (hasSum_charlier_origin_series μ).tendsto_sum_nat

/-- Limiting value of the Meixner Christoffel–Darboux kernel at `(0, 0)`: `1`. -/
theorem tendsto_christoffelDarbouxKernel_monicMeixner_zero_zero {γ μ : ℝ} (hγ : 0 < γ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    Tendsto (fun n ↦ christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0)
      atTop (𝓝 1) := by
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ1
  simp_rw [christoffelDarbouxKernel_monicMeixner_zero_zero hγ hμ0 hμ1]
  have hlim :=
    ((hasSum_meixner_origin_series (γ := γ) (abs_lt.mpr ⟨by linarith, hμ1⟩)).tendsto_sum_nat
      ).const_mul ((1 - μ) ^ γ)
  rwa [show (1 - μ) ^ γ * (1 - μ) ^ (-γ) = 1 by
    rw [← Real.rpow_add h1m, add_neg_cancel, Real.rpow_zero]] at hlim

end Kernels

end Papers.arxiv_2608_27495
