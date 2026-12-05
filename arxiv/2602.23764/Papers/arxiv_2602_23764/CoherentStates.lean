module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehasis Bera, Sourav Das, Abhijit
   Banerjee, "A new class of coherent states involving Fox-Wright functions and their
   generalization in the bicomplex framework", arXiv:2602.23764 (v1),
   https://arxiv.org/abs/2602.23764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23764.FoxWrightConvergence
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.RCLike.Sqrt

import Mathlib.Analysis.Complex.Exponential

/-!
# Discrete-Spectrum Fox–Wright Coherent States

This module formalizes the discrete-spectrum Fox–Wright coherent states constructed in Section 2
of Bera, Das, and Banerjee (`arXiv:2602.23764v1`), under standard Lean axioms:

- Normalization $\mathcal{N}^{(p,q)}(\zeta)$, parameter sequence $\rho^{(p,q)}(k)$, ladder
  coefficient $f^{(p,q)}(s)$, recurrence $\rho^{(p,q)}(k+1) = \rho^{(p,q)}(k)
  (f^{(p,q)}(k))^2$, product identity, and strict positivity for $a_l, b_r, A_l, B_r > 0$.
- Discrete Fock space $\ell^2(\mathbb{N}; \mathbb{C})$, orthonormal Fock basis $|k\rangle$, and
  square-summable Fox–Wright coherent states $|z\rangle$ for $\Delta > 0$ (and on $|z|^2 <
  \mathcal{V}$ when $\Delta = 0$).
- Overlap formula $\langle z | z' \rangle$, normalization $\langle z | z \rangle = 1$,
  non-orthogonality $\langle 0 | z \rangle \neq 0$, and norm-continuity in $z \in \mathbb{C}$
  when $\Delta > 0$.

## Source correspondence

- `main.tex`: Section 2 (`\label{eq:gh9}`, and lines 138–160).

## Formalization Notes

- In `\label{eq:xd6}`, the source prints $\sqrt{\mathcal{N}^{(p,q)}(|z'|)}$ in the denominator
  instead of $\sqrt{\mathcal{N}^{(p,q)}(|z'|^2)}$; `inner_foxWrightCoherentState` formalizes the
  exact overlap with $\mathcal{N}^{(p,q)}(\|z'\|^2)$.
-/

public section

namespace Papers.arxiv_2602_23764

open Complex Real Filter Set Topology
open scoped BigOperators Nat ComplexOrder

private lemma complex_sq_sqrt (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  rcases eq_or_ne z 0 with rfl | hz <;> [simp; rw [Complex.sqrt, sq, ← Complex.cpow_add _ _ hz]]
  norm_num

private lemma complex_sqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt_of_nonneg (by simpa using hx), Complex.ofReal_re]

private lemma gamma_ofReal_ne_zero {x : ℝ} (hx : 0 < x) : Complex.Gamma (x : ℂ) ≠ 0 := by
  rw [Complex.Gamma_ofReal]; exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hx).ne'

private lemma prod_gamma_pos {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    0 < ∏ i : Fin n, Real.Gamma (x i) :=
  Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hx i)

private lemma prod_gamma_ne_zero {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i, Complex.Gamma (z i) ≠ 0) :
    (∏ i : Fin n, Complex.Gamma (z i)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ hz i

private abbrev toComplexVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℂ := fun i ↦ (v i : ℂ)

/-! ### Normalization, Parameter Functions, and Ladder Coefficients -/

/-- Normalization function $\mathcal{N}^{(p,q)}(\zeta)$. -/
@[expose] noncomputable def foxWrightNormFactor {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (ζ : ℂ) : ℂ :=
  ((∏ r : Fin q, Complex.Gamma (b r)) / (∏ l : Fin p, Complex.Gamma (a l))) * foxWright a A b B ζ
/-- Unfolding formula for `foxWrightNormFactor`. -/
theorem foxWrightNormFactor_def {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (ζ : ℂ) :
    foxWrightNormFactor a A b B ζ =
      ((∏ r : Fin q, Complex.Gamma (b r)) / (∏ l : Fin p, Complex.Gamma (a l))) *
        foxWright a A b B ζ := rfl
/-- Parameter sequence $\rho^{(p,q)}(k)$. -/
@[expose] noncomputable def foxWrightParamRho {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (k : ℕ) : ℂ :=
  Complex.Gamma ((k : ℂ) + 1) *
    ((∏ l : Fin p, Complex.Gamma (a l)) / (∏ r : Fin q, Complex.Gamma (b r))) *
    ((∏ r : Fin q, Complex.Gamma (b r + (k : ℂ) * (B r : ℂ))) /
      (∏ l : Fin p, Complex.Gamma (a l + (k : ℂ) * (A l : ℂ))))
/-- Unfolding formula for `foxWrightParamRho`. -/
theorem foxWrightParamRho_def {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (k : ℕ) :
    foxWrightParamRho a A b B k =
      Complex.Gamma ((k : ℂ) + 1) *
        ((∏ l : Fin p, Complex.Gamma (a l)) / (∏ r : Fin q, Complex.Gamma (b r))) *
        ((∏ r : Fin q, Complex.Gamma (b r + (k : ℂ) * (B r : ℂ))) /
          (∏ l : Fin p, Complex.Gamma (a l + (k : ℂ) * (A l : ℂ)))) := rfl
/-- Ladder coefficient $f^{(p,q)}(s)$ (`main.tex` line 138). -/
@[expose] noncomputable def foxWrightLadderCoeff {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (s : ℝ) : ℂ :=
  Complex.sqrt
    (((∏ l : Fin p, Complex.Gamma (a l + (s : ℂ) * (A l : ℂ))) *
      (∏ r : Fin q, Complex.Gamma (b r + ((s : ℂ) + 1) * (B r : ℂ)))) /
      ((∏ l : Fin p, Complex.Gamma (a l + ((s : ℂ) + 1) * (A l : ℂ))) *
      (∏ r : Fin q, Complex.Gamma (b r + (s : ℂ) * (B r : ℂ)))) *
      ((s : ℂ) + 1))
/-- Unfolding formula for `foxWrightLadderCoeff`. -/
theorem foxWrightLadderCoeff_def {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (s : ℝ) :
    foxWrightLadderCoeff a A b B s =
      Complex.sqrt
        (((∏ l : Fin p, Complex.Gamma (a l + (s : ℂ) * (A l : ℂ))) *
          (∏ r : Fin q, Complex.Gamma (b r + ((s : ℂ) + 1) * (B r : ℂ)))) /
          ((∏ l : Fin p, Complex.Gamma (a l + ((s : ℂ) + 1) * (A l : ℂ))) *
          (∏ r : Fin q, Complex.Gamma (b r + (s : ℂ) * (B r : ℂ)))) *
          ((s : ℂ) + 1)) := rfl

/-- Base value $\rho^{(p,q)}(0) = 1$. -/
@[simp]
theorem foxWrightParamRho_zero {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ}
    (ha : ∀ l : Fin p, Complex.Gamma (a l) ≠ 0)
    (hb : ∀ r : Fin q, Complex.Gamma (b r) ≠ 0) :
    foxWrightParamRho a A b B 0 = 1 := by
  simp only [foxWrightParamRho_def, CharP.cast_eq_zero, zero_add, Complex.Gamma_one, zero_mul,
    add_zero, one_mul]
  field_simp [prod_gamma_ne_zero ha, prod_gamma_ne_zero hb]

/-- Recurrence relation $\rho^{(p,q)}(k+1) = \rho^{(p,q)}(k) (f^{(p,q)}(k))^2$. -/
theorem foxWrightParamRho_succ {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ}
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B) (k : ℕ) :
    foxWrightParamRho a A b B (k + 1) =
      foxWrightParamRho a A b B k * (foxWrightLadderCoeff a A b B (k : ℝ)) ^ 2 := by
  have hγA_k := prod_gamma_ne_zero fun l ↦ hnum.gamma_ne_zero l k
  have hγB_k := prod_gamma_ne_zero fun r ↦ hden.gamma_ne_zero r k
  have hγA_k1 := prod_gamma_ne_zero fun l ↦ hnum.gamma_ne_zero l (k + 1)
  have hk_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [foxWrightParamRho_def, foxWrightParamRho_def, foxWrightLadderCoeff_def, complex_sq_sqrt,
    show Complex.Gamma (((k + 1 : ℕ) : ℂ) + 1) = ((k : ℂ) + 1) * Complex.Gamma ((k : ℂ) + 1) from
      by rw [Nat.cast_add, Nat.cast_one, Complex.Gamma_add_one _ hk_ne]]
  push_cast at hγA_k1 ⊢; field_simp [hγA_k, hγB_k, hγA_k1]

/-- Finite product identity $(\prod_{s=0}^{k-1} f^{(p,q)}(s))^2 = \rho^{(p,q)}(k)$. -/
theorem prod_foxWrightLadderCoeff_sq {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ}
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B) (k : ℕ) :
    (∏ s ∈ Finset.range k, foxWrightLadderCoeff a A b B (s : ℝ)) ^ 2 =
      foxWrightParamRho a A b B k := by
  induction k with
  | zero => simp [foxWrightParamRho_zero hnum.gamma_base_ne_zero hden.gamma_base_ne_zero]
  | succ k ih => rw [Finset.prod_range_succ, mul_pow, ih, foxWrightParamRho_succ hnum hden k]

/-- Strict positivity of $\rho^{(p,q)}(k)$ for $a_l, b_r, A_l, B_r > 0$
(`main.tex` lines 148–150). -/
theorem foxWrightParamRho_real_pos {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧
      foxWrightParamRho (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B k = (r : ℂ) := by
  refine ⟨Real.Gamma ((k : ℝ) + 1) *
      ((∏ l : Fin p, Real.Gamma (a l)) / (∏ r : Fin q, Real.Gamma (b r))) *
      ((∏ r : Fin q, Real.Gamma (b r + (k : ℝ) * B r)) /
        (∏ l : Fin p, Real.Gamma (a l + (k : ℝ) * A l))), ?_, ?_⟩
  · have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)
    have := prod_gamma_pos ha; have := prod_gamma_pos hb
    have := prod_gamma_pos fun r ↦ add_pos_of_pos_of_nonneg (hb r)
      (mul_nonneg k.cast_nonneg (hB r).le)
    have := prod_gamma_pos fun l ↦ add_pos_of_pos_of_nonneg (ha l)
      (mul_nonneg k.cast_nonneg (hA l).le)
    positivity
  · simp only [foxWrightParamRho_def, ← Complex.Gamma_ofReal, ofReal_mul, ofReal_div, ofReal_prod,
      ofReal_add, ofReal_one, ofReal_natCast]

/-- Strict positivity of $f^{(p,q)}(s)$ for $a_l, b_r, A_l, B_r > 0$ and $s \ge 0$. -/
theorem foxWrightLadderCoeff_real_pos {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ u : ℝ, 0 < u ∧
      foxWrightLadderCoeff (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B s = (u : ℂ) := by
  set x : ℝ := ((∏ l : Fin p, Real.Gamma (a l + s * A l)) *
    (∏ r : Fin q, Real.Gamma (b r + (s + 1) * B r))) /
    ((∏ l : Fin p, Real.Gamma (a l + (s + 1) * A l)) *
    (∏ r : Fin q, Real.Gamma (b r + s * B r))) * (s + 1)
  have hx : 0 < x := by
    have hs1 : 0 < s + 1 := by linarith
    have := prod_gamma_pos fun l ↦ add_pos_of_pos_of_nonneg (ha l) (mul_nonneg hs (hA l).le)
    have := prod_gamma_pos fun r ↦ add_pos_of_pos_of_nonneg (hb r) (mul_nonneg hs1.le (hB r).le)
    have := prod_gamma_pos fun l ↦ add_pos_of_pos_of_nonneg (ha l) (mul_nonneg hs1.le (hA l).le)
    have := prod_gamma_pos fun r ↦ add_pos_of_pos_of_nonneg (hb r) (mul_nonneg hs (hB r).le)
    dsimp [x]; positivity
  refine ⟨Real.sqrt x, Real.sqrt_pos.mpr hx, ?_⟩
  rw [foxWrightLadderCoeff_def, show
      (((∏ l : Fin p, Complex.Gamma ((a l : ℂ) + (s : ℂ) * (A l : ℂ))) *
        (∏ r : Fin q, Complex.Gamma ((b r : ℂ) + ((s : ℂ) + 1) * (B r : ℂ)))) /
        ((∏ l : Fin p, Complex.Gamma ((a l : ℂ) + ((s : ℂ) + 1) * (A l : ℂ))) *
        (∏ r : Fin q, Complex.Gamma ((b r : ℂ) + (s : ℂ) * (B r : ℂ)))) *
        ((s : ℂ) + 1)) = (x : ℂ) from by
    dsimp [x]; simp only [← Complex.Gamma_ofReal, ofReal_mul, ofReal_div, ofReal_prod,
      ofReal_add, ofReal_one], complex_sqrt_ofReal_nonneg hx.le]

/-- Series expansion $\mathcal{N}^{(p,q)}(\zeta) = \sum_{k=0}^\infty \zeta^k / \rho^{(p,q)}(k)$. -/
theorem foxWrightNormFactor_eq_tsum_div_rho {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ}
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B) (ζ : ℂ) :
    foxWrightNormFactor a A b B ζ =
      ∑' k : ℕ, ζ ^ k / foxWrightParamRho a A b B k := by
  rw [foxWrightNormFactor_def, foxWright_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have ha0 := prod_gamma_ne_zero hnum.gamma_base_ne_zero
  have hb0 := prod_gamma_ne_zero hden.gamma_base_ne_zero
  have hAk := prod_gamma_ne_zero fun l ↦ hnum.gamma_ne_zero l k
  have hBk := prod_gamma_ne_zero fun r ↦ hden.gamma_ne_zero r k
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [foxWrightTerm_def, foxWrightParamRho_def, Complex.Gamma_nat_eq_factorial k]
  field_simp [ha0, hb0, hAk, hBk, hk_ne]

/-- Strict positivity of $\mathcal{N}^{(p,q)}(\zeta)$ for $a_l, b_r, A_l, B_r > 0$ and
$\zeta \ge 0$. -/
theorem foxWrightNormFactor_real_pos {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hsum : Summable fun k : ℕ ↦
      foxWrightTerm (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B (ζ : ℂ) k) :
    ∃ N : ℝ, 0 < N ∧
      foxWrightNormFactor (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B (ζ : ℂ) = (N : ℂ) := by
  let termR : ℕ → ℝ := fun k ↦
    ((∏ r : Fin q, Real.Gamma (b r)) / (∏ l : Fin p, Real.Gamma (a l))) *
      (((∏ l : Fin p, Real.Gamma (a l + (k : ℝ) * A l)) /
        (∏ r : Fin q, Real.Gamma (b r + (k : ℝ) * B r))) * (ζ ^ k / (k.factorial : ℝ)))
  have hcast : ∀ k : ℕ,
      (((∏ r : Fin q, Complex.Gamma (b r)) / (∏ l : Fin p, Complex.Gamma (a l))) *
        foxWrightTerm (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B (ζ : ℂ) k) =
      (termR k : ℂ) := fun k ↦ by
    dsimp [termR]
    simp only [foxWrightTerm_def, ← Complex.Gamma_ofReal, ofReal_mul, ofReal_div, ofReal_prod,
      ofReal_add, ofReal_natCast, ofReal_pow]
  have hsumR : Summable termR := Complex.summable_ofReal.mp (by
    convert hsum.mul_left ((∏ r : Fin q, Complex.Gamma (b r)) / (∏ l : Fin p, Complex.Gamma (a l)))
      using 1
    exact funext fun k ↦ (hcast k).symm)
  have htermR_nn : ∀ k : ℕ, 0 ≤ termR k := fun k ↦ by
    dsimp [termR]; have := prod_gamma_pos hb; have := prod_gamma_pos ha
    have := prod_gamma_pos fun l ↦ add_pos_of_pos_of_nonneg (ha l)
      (mul_nonneg k.cast_nonneg (hA l).le)
    have := prod_gamma_pos fun r ↦ add_pos_of_pos_of_nonneg (hb r)
      (mul_nonneg k.cast_nonneg (hB r).le)
    positivity
  have htermR_zero : termR 0 = 1 := by
    dsimp [termR]
    simp only [CharP.cast_eq_zero, zero_mul, add_zero, pow_zero, Nat.cast_one, div_one, mul_one]
    field_simp [(prod_gamma_pos hb).ne', (prod_gamma_pos ha).ne']
  refine ⟨∑' k : ℕ, termR k, by linarith [hsumR.le_tsum 0 (fun k _ ↦ htermR_nn k)], ?_⟩
  rw [foxWrightNormFactor_def, foxWright_def, ← tsum_mul_left, Complex.ofReal_tsum]
  exact tsum_congr hcast

private lemma rho_sqrt_spec {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r) (k : ℕ) :
    ∃ rk : ℝ, 0 < rk ∧
      foxWrightParamRho (toComplexVec a) A (toComplexVec b) B k = (rk : ℂ) ∧
      Complex.sqrt (foxWrightParamRho (toComplexVec a) A (toComplexVec b) B k) =
        (Real.sqrt rk : ℂ) := by
  obtain ⟨rk, hrk_pos, hrk⟩ := foxWrightParamRho_real_pos ha hb hA hB k
  exact ⟨rk, hrk_pos, hrk, by rw [hrk, complex_sqrt_ofReal_nonneg hrk_pos.le]⟩

private lemma normFactor_sqrt_spec {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hsum : Summable fun k : ℕ ↦
      foxWrightTerm (toComplexVec a) A (toComplexVec b) B (ζ : ℂ) k) :
    ∃ Nz : ℝ, 0 < Nz ∧
      foxWrightNormFactor (toComplexVec a) A (toComplexVec b) B (ζ : ℂ) = (Nz : ℂ) ∧
      Complex.sqrt (foxWrightNormFactor (toComplexVec a) A (toComplexVec b) B (ζ : ℂ)) =
        (Real.sqrt Nz : ℂ) := by
  obtain ⟨Nz, hNz_pos, hNz⟩ := foxWrightNormFactor_real_pos ha hb hA hB hζ hsum
  exact ⟨Nz, hNz_pos, hNz, by rw [hNz, complex_sqrt_ofReal_nonneg hNz_pos.le]⟩

/-! ### Discrete Fock Space and Fox–Wright Coherent States -/

/-- The discrete Fock Hilbert space $\ell^2(\mathbb{N}; \mathbb{C})$. -/
abbrev FockSpace : Type := lp (fun _ : ℕ ↦ ℂ) 2
/-- The `k`-th orthonormal Fock basis vector $|k\rangle \in \ell^2(\mathbb{N}; \mathbb{C})$. -/
@[expose] noncomputable def fockState (k : ℕ) : FockSpace := lp.single 2 k 1
/-- Unfolding formula for `fockState`. -/
theorem fockState_def (k : ℕ) : fockState k = lp.single 2 k 1 := rfl
/-- Embeds a square-summable complex sequence into `FockSpace` (returning `0` otherwise). -/
@[expose] noncomputable def ofSeq (x : ℕ → ℂ) : FockSpace := by
  classical
  exact if h : Memℓp x 2 then ⟨x, h⟩ else 0
/-- Coordinate evaluation of `ofSeq` on a square-summable sequence. -/
theorem ofSeq_apply {x : ℕ → ℂ} (h : Memℓp x 2) (k : ℕ) : (ofSeq x) k = x k := by
  classical
  simp only [ofSeq, h, ↓reduceDIte]
/-- `ofSeq` vanishes on sequences that are not square-summable. -/
theorem ofSeq_eq_zero {x : ℕ → ℂ} (h : ¬ Memℓp x 2) : ofSeq x = 0 := by
  classical
  simp only [ofSeq, h, ↓reduceDIte]
/-- `ofSeq x` equals `y` whenever `x` agrees pointwise with `y : FockSpace`. -/
theorem ofSeq_eq_of_mem {x : ℕ → ℂ} {y : FockSpace} (h : x = y) : ofSeq x = y := by
  have hm : Memℓp x 2 := h ▸ y.2; ext k; rw [ofSeq_apply hm k, h]
/-- Orthonormality of Fock basis states: $\langle m | n \rangle = \delta_{mn}$. -/
theorem inner_fockState (m n : ℕ) :
    inner ℂ (fockState m) (fockState n) = if m = n then 1 else 0 := by
  rw [fockState_def, fockState_def, lp.inner_single_left, lp.single_apply, RCLike.inner_apply']
  by_cases h : m = n <;> simp [h]
/-- Normalization of Fock basis states: $\||k\rangle\| = 1$. -/
theorem norm_fockState (k : ℕ) : ‖fockState k‖ = 1 := by simp [fockState_def, lp.norm_single]
/-- Coefficient sequence of the discrete Fox–Wright coherent state $|z\rangle$. -/
@[expose] noncomputable def foxWrightCoherentSeq {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  (Complex.sqrt (foxWrightNormFactor a A b B ((‖z‖ ^ 2 : ℝ) : ℂ)))⁻¹ *
    (z ^ k / Complex.sqrt (foxWrightParamRho a A b B k))
/-- Unfolding formula for `foxWrightCoherentSeq`. -/
theorem foxWrightCoherentSeq_def {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (z : ℂ) (k : ℕ) :
    foxWrightCoherentSeq a A b B z k =
      (Complex.sqrt (foxWrightNormFactor a A b B ((‖z‖ ^ 2 : ℝ) : ℂ)))⁻¹ *
        (z ^ k / Complex.sqrt (foxWrightParamRho a A b B k)) := rfl

private lemma norm_sq_div_sqrt_rho {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ}
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B) (z : ℂ) (k : ℕ) :
    ‖z ^ k / Complex.sqrt (foxWrightParamRho a A b B k)‖ ^ 2 =
      (‖∏ r : Fin q, Complex.Gamma (b r)‖ / ‖∏ l : Fin p, Complex.Gamma (a l)‖) *
        ‖foxWrightTerm a A b B ((‖z‖ ^ 2 : ℝ) : ℂ) k‖ := by
  have ha0 := norm_ne_zero_iff.mpr (prod_gamma_ne_zero hnum.gamma_base_ne_zero)
  have hb0 := norm_ne_zero_iff.mpr (prod_gamma_ne_zero hden.gamma_base_ne_zero)
  have hAk := norm_ne_zero_iff.mpr (prod_gamma_ne_zero fun l ↦ hnum.gamma_ne_zero l k)
  have hBk := norm_ne_zero_iff.mpr (prod_gamma_ne_zero fun r ↦ hden.gamma_ne_zero r k)
  have hk_ne : ‖(k.factorial : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hsq_sqrt : ‖Complex.sqrt (foxWrightParamRho a A b B k)‖ ^ 2 =
      ‖foxWrightParamRho a A b B k‖ := by rw [← norm_pow, complex_sq_sqrt]
  rw [norm_div, div_pow, hsq_sqrt, norm_pow, foxWrightTerm_def, foxWrightParamRho_def,
    Complex.Gamma_nat_eq_factorial k]
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖z‖)]
  rw [← pow_mul, mul_comm k 2, pow_mul]; field_simp [ha0, hb0, hAk, hBk, hk_ne]

/-- Square-summability of `foxWrightCoherentSeq` whenever the Fox–Wright series converges at
$\|z\|^2$. -/
theorem memℓp_foxWrightCoherentSeq {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ}
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B) (z : ℂ)
    (hsum : Summable fun k : ℕ ↦ ‖foxWrightTerm a A b B ((‖z‖ ^ 2 : ℝ) : ℂ) k‖) :
    Memℓp (foxWrightCoherentSeq a A b B z) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  set C : ℝ := ‖(Complex.sqrt (foxWrightNormFactor a A b B ((‖z‖ ^ 2 : ℝ) : ℂ)))⁻¹‖ ^ 2 *
    (‖∏ r : Fin q, Complex.Gamma (b r)‖ / ‖∏ l : Fin p, Complex.Gamma (a l)‖)
  rw [show (fun k : ℕ ↦ ‖foxWrightCoherentSeq a A b B z k‖ ^ 2) =
      fun k : ℕ ↦ C * ‖foxWrightTerm a A b B ((‖z‖ ^ 2 : ℝ) : ℂ) k‖ from funext fun k ↦ by
    simp only [foxWrightCoherentSeq_def, norm_mul, mul_pow, norm_sq_div_sqrt_rho hnum hden z k]
    dsimp [C]; ring]
  exact hsum.mul_left C

/-- Square-summability of `foxWrightCoherentSeq` on all of $\mathbb{C}$ when $\Delta > 0$. -/
theorem memℓp_foxWrightCoherentSeq_of_delta_pos {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ} (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B)
    (hΔ : 0 < foxWrightDelta A B) (z : ℂ) :
    Memℓp (foxWrightCoherentSeq a A b B z) 2 :=
  memℓp_foxWrightCoherentSeq hnum hden z
    (summable_norm_foxWrightTerm_of_delta_pos hA hB hnum hden hΔ _)

/-- Square-summability of `foxWrightCoherentSeq` on $\|z\|^2 < \mathcal{V}$ when $\Delta = 0$. -/
theorem memℓp_foxWrightCoherentSeq_of_delta_zero {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ} (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B)
    (hΔ : foxWrightDelta A B = 0) {z : ℂ} (hz : ‖z‖ ^ 2 < foxWrightRadius A B) :
    Memℓp (foxWrightCoherentSeq a A b B z) 2 := by
  refine memℓp_foxWrightCoherentSeq hnum hden z
    (summable_norm_foxWrightTerm_of_delta_zero_of_norm_lt hA hB hnum hden hΔ ?_)
  simpa [Real.norm_of_nonneg (sq_nonneg ‖z‖)] using hz

/-- Discrete-spectrum Fox–Wright coherent state $|z\rangle \in \ell^2(\mathbb{N}; \mathbb{C})$. -/
@[expose] noncomputable def foxWrightCoherentState {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (z : ℂ) : FockSpace :=
  ofSeq (foxWrightCoherentSeq a A b B z)

/-- Unfolding formula for `foxWrightCoherentState`. -/
theorem foxWrightCoherentState_def {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (z : ℂ) :
    foxWrightCoherentState a A b B z = ofSeq (foxWrightCoherentSeq a A b B z) := rfl

/-- Coordinate evaluation of `foxWrightCoherentState` when `Memℓp` holds. -/
theorem foxWrightCoherentState_apply {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ} {z : ℂ}
    (hmem : Memℓp (foxWrightCoherentSeq a A b B z) 2) (k : ℕ) :
    (foxWrightCoherentState a A b B z) k = foxWrightCoherentSeq a A b B z k := by
  rw [foxWrightCoherentState_def, ofSeq_apply hmem k]

/-- Inner product with a Fock basis state: $\langle k | z \rangle = (|z\rangle)_k$. -/
theorem inner_fockState_foxWrightCoherentState {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ} {z : ℂ}
    (hmem : Memℓp (foxWrightCoherentSeq a A b B z) 2) (k : ℕ) :
    inner ℂ (fockState k) (foxWrightCoherentState a A b B z) =
      foxWrightCoherentSeq a A b B z k := by
  rw [fockState_def, lp.inner_single_left, RCLike.inner_apply', foxWrightCoherentState_apply hmem k]
  simp

/-- Fock-state series expansion $|z\rangle = \frac{1}{\sqrt{\mathcal{N}^{(p,q)}(|z|^2)}}
\sum_{k=0}^\infty \frac{z^k}{\sqrt{\rho^{(p,q)}(k)}} |k\rangle$. -/
theorem hasSum_foxWrightCoherentState {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ} {z : ℂ}
    (hmem : Memℓp (foxWrightCoherentSeq a A b B z) 2) :
    HasSum (fun k : ℕ ↦
      ((Complex.sqrt (foxWrightNormFactor a A b B ((‖z‖ ^ 2 : ℝ) : ℂ)))⁻¹ *
        (z ^ k / Complex.sqrt (foxWrightParamRho a A b B k))) • fockState k)
      (foxWrightCoherentState a A b B z) := by
  have hsingle := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (by norm_num : (2 : ENNReal) ≠ ⊤)
    (foxWrightCoherentState a A b B z)
  refine hsingle.congr_fun fun k ↦ ?_
  rw [foxWrightCoherentState_apply hmem, fockState_def]; ext j
  simp only [foxWrightCoherentSeq_def, lp.coeFn_single, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = k <;> simp [hj]

/-! ### Overlap, Normalization, and Continuity (Properties (a) and (b)) -/

/-- Overlap formula between two Fox–Wright coherent states. -/
theorem inner_foxWrightCoherentState {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (z z' : ℂ)
    (hsum_z : Summable fun k : ℕ ↦
      foxWrightTerm (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B ((‖z‖ ^ 2 : ℝ) : ℂ) k)
    (hsum_z' : Summable fun k : ℕ ↦
      foxWrightTerm (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B ((‖z'‖ ^ 2 : ℝ) : ℂ) k) :
    inner ℂ (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z)
        (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z') =
      foxWrightNormFactor (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B (star z * z') /
        (Complex.sqrt (foxWrightNormFactor (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B
          ((‖z‖ ^ 2 : ℝ) : ℂ)) *
        Complex.sqrt (foxWrightNormFactor (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B
          ((‖z'‖ ^ 2 : ℝ) : ℂ))) := by
  have hnum := foxWrightNumerNonPole_of_pos ha hA; have hden := foxWrightDenomNonPole_of_pos hb hB
  have hmem_z := memℓp_foxWrightCoherentSeq hnum hden z hsum_z.norm
  have hmem_z' := memℓp_foxWrightCoherentSeq hnum hden z' hsum_z'.norm
  obtain ⟨Nz, _, _, hsqrt_Nz⟩ := normFactor_sqrt_spec ha hb hA hB (sq_nonneg ‖z‖) hsum_z
  obtain ⟨Nz', _, _, hsqrt_Nz'⟩ := normFactor_sqrt_spec ha hb hA hB (sq_nonneg ‖z'‖) hsum_z'
  rw [lp.inner_eq_tsum]
  have hterm_eq : ∀ k : ℕ,
      inner ℂ ((foxWrightCoherentState (toComplexVec a) A (toComplexVec b) B z) k)
          ((foxWrightCoherentState (toComplexVec a) A (toComplexVec b) B z') k) =
        ((Real.sqrt Nz : ℂ) * (Real.sqrt Nz' : ℂ))⁻¹ *
          ((star z * z') ^ k / foxWrightParamRho (toComplexVec a) A (toComplexVec b) B k) :=
            fun k ↦ by
    obtain ⟨rk, hrk_pos, hrk, hsqrt_rk⟩ := rho_sqrt_spec ha hb hA hB k
    have hsq_rk : (Real.sqrt rk : ℂ) * (Real.sqrt rk : ℂ) =
        foxWrightParamRho (toComplexVec a) A (toComplexVec b) B k := by
      rw [hrk, ← ofReal_mul, Real.mul_self_sqrt hrk_pos.le]
    rw [foxWrightCoherentState_apply hmem_z k, foxWrightCoherentState_apply hmem_z' k,
      foxWrightCoherentSeq_def, foxWrightCoherentSeq_def, hsqrt_Nz, hsqrt_Nz', hsqrt_rk,
      RCLike.inner_apply', map_mul (starRingEnd ℂ), map_inv₀ (starRingEnd ℂ),
      map_div₀ (starRingEnd ℂ), map_pow (starRingEnd ℂ), Complex.conj_ofReal,
      Complex.conj_ofReal, ← hsq_rk, mul_pow, ← Complex.star_def]; ring
  simp_rw [hterm_eq]
  rw [tsum_mul_left, ← foxWrightNormFactor_eq_tsum_div_rho hnum hden (star z * z'),
    hsqrt_Nz, hsqrt_Nz', div_eq_inv_mul]

/-- Normalization of Fox–Wright coherent states: $\langle z | z \rangle = 1$ (Property (b)). -/
theorem inner_foxWrightCoherentState_self {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (z : ℂ)
    (hsum : Summable fun k : ℕ ↦
      foxWrightTerm (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B ((‖z‖ ^ 2 : ℝ) : ℂ) k) :
    inner ℂ (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z)
        (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z) = 1 := by
  have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  rw [inner_foxWrightCoherentState ha hb hA hB z z hsum hsum, hzz, ← sq, complex_sq_sqrt]
  obtain ⟨Nz, hNz_pos, hNz⟩ := foxWrightNormFactor_real_pos ha hb hA hB (sq_nonneg ‖z‖) hsum
  rw [hNz]; exact div_self (Complex.ofReal_ne_zero.mpr hNz_pos.ne')

/-- Non-orthogonality of Fox–Wright coherent states (`main.tex` line 156): the overlap with the
vacuum state $|0\rangle$ equals $(\mathcal{N}^{(p,q)}(\|z\|^2))^{-1/2} \neq 0$. -/
theorem inner_foxWrightCoherentState_zero_ne_zero {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (z : ℂ)
    (hsum : Summable fun k : ℕ ↦
      foxWrightTerm (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B ((‖z‖ ^ 2 : ℝ) : ℂ) k) :
    inner ℂ (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B 0)
        (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z) =
      (Complex.sqrt (foxWrightNormFactor (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B
        ((‖z‖ ^ 2 : ℝ) : ℂ)))⁻¹ ∧
    inner ℂ (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B 0)
        (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z) ≠ 0 := by
  have hsum0 : Summable fun k : ℕ ↦
      foxWrightTerm (toComplexVec a) A (toComplexVec b) B ((‖(0 : ℂ)‖ ^ 2 : ℝ) : ℂ) k :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp only [Finset.mem_singleton] at hk; simp [foxWrightTerm_def, hk]
  have hN0 : foxWrightNormFactor (toComplexVec a) A (toComplexVec b) B 0 = 1 := by
    rw [foxWrightNormFactor_eq_tsum_div_rho (foxWrightNumerNonPole_of_pos ha hA)
      (foxWrightDenomNonPole_of_pos hb hB) 0, tsum_eq_single 0]
    · simp [foxWrightParamRho_zero (fun l ↦ gamma_ofReal_ne_zero (ha l))
        (fun r ↦ gamma_ofReal_ne_zero (hb r))]
    · intro k hk; simp [zero_pow hk]
  have heq : inner ℂ (foxWrightCoherentState (toComplexVec a) A (toComplexVec b) B 0)
        (foxWrightCoherentState (toComplexVec a) A (toComplexVec b) B z) =
      (Complex.sqrt (foxWrightNormFactor (toComplexVec a) A (toComplexVec b) B
        ((‖z‖ ^ 2 : ℝ) : ℂ)))⁻¹ := by
    rw [inner_foxWrightCoherentState ha hb hA hB 0 z hsum0 hsum]
    simp only [star_zero, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, ofReal_zero, hN0, Complex.sqrt_one, one_mul, one_div]
  obtain ⟨Nz, hNz_pos, _, hsqrt_Nz⟩ := normFactor_sqrt_spec ha hb hA hB (sq_nonneg ‖z‖) hsum
  refine ⟨heq, ?_⟩
  rw [heq, hsqrt_Nz]; exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hNz_pos).ne')

/-- Unit-norm property $\||z\rangle\| = 1$ (Property (b)). -/
theorem norm_foxWrightCoherentState {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (z : ℂ)
    (hsum : Summable fun k : ℕ ↦
      foxWrightTerm (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B ((‖z‖ ^ 2 : ℝ) : ℂ) k) :
    ‖foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z‖ = 1 := by
  have h1 := inner_foxWrightCoherentState_self ha hb hA hB z hsum
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z‖ ^ 2 = 1 :=
    Complex.ofReal_inj.mp (by simpa using h1)
  nlinarith [norm_nonneg (foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z)]

private lemma sum_fockState_apply (f : ℕ → ℂ) (M k : ℕ) :
    (∑ i ∈ Finset.range M, f i • fockState i) k = if k < M then f k else 0 := by
  induction M with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, lp.coeFn_add, Pi.add_apply, ih, lp.coeFn_smul, Pi.smul_apply,
      fockState_def, lp.single_apply, smul_eq_mul]
    rcases lt_trichotomy k K with hlt | rfl | hgt
    · simp [hlt, Nat.lt_succ_of_lt hlt, hlt.ne']
    · simp
    · simp [not_lt.mpr hgt.le, not_lt.mpr (Nat.succ_le_of_lt hgt), hgt.ne]

private lemma ofSeq_sub_approx_norm_sq (seq : ℕ → ℂ) (hmem : Memℓp seq 2) (M : ℕ) :
    ‖ofSeq seq - ∑ k ∈ Finset.range M, (seq k) • fockState k‖ ^ 2 =
      ∑' k : ℕ, ‖seq (k + M)‖ ^ 2 := by
  let approx := ∑ k ∈ Finset.range M, (seq k) • fockState k
  have hsum : Summable fun k : ℕ ↦ ‖seq k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      hmem.summable (by norm_num : 0 < (2 : ENNReal).toReal)
  have hinner : inner ℂ (ofSeq seq - approx) (ofSeq seq - approx) =
      ((∑' k : ℕ, ‖seq (k + M)‖ ^ 2 : ℝ) : ℂ) := by
    rw [lp.inner_eq_tsum, Complex.ofReal_tsum]
    have hterm : ∀ k : ℕ, inner ℂ ((ofSeq seq - approx) k) ((ofSeq seq - approx) k) =
        if M ≤ k then ((‖seq k‖ ^ 2 : ℝ) : ℂ) else 0 := fun k ↦ by
      have hcoord : (ofSeq seq - approx) k = if M ≤ k then seq k else 0 := by
        rw [lp.coeFn_sub, Pi.sub_apply, ofSeq_apply hmem k]
        dsimp [approx]; rw [sum_fockState_apply seq M k]
        by_cases hk : M ≤ k
        · simp [hk, show ¬ k < M by omega]
        · simp [hk, show k < M by omega]
      rw [hcoord]; split_ifs with hk
      · rw [RCLike.inner_apply', mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
      · simp
    simp_rw [hterm]
    have hsum_ite : Summable fun k : ℕ ↦ if M ≤ k then ((‖seq k‖ ^ 2 : ℝ) : ℂ) else 0 :=
      hsum.of_norm_bounded fun k ↦ by split_ifs <;> simp
    rw [← hsum_ite.sum_add_tsum_nat_add M, Finset.sum_eq_zero (fun k hk ↦
        ite_eq_right_iff.mpr fun _ ↦ False.elim (by have := Finset.mem_range.mp hk; omega)),
      zero_add]
    exact tsum_congr fun k ↦ ite_eq_left_iff.mpr fun _ ↦ False.elim (by omega)
  rw [inner_self_eq_norm_sq_to_K] at hinner; exact Complex.ofReal_inj.mp (by simpa using hinner)

/-- Norm-continuity of $z \mapsto |z\rangle$ on $\mathbb{C}$ when $\Delta > 0$ (Property (a)). -/
theorem continuous_foxWrightCoherentState {p q : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    {b : Fin q → ℝ} {B : Fin q → ℝ}
    (ha : ∀ l, 0 < a l) (hb : ∀ r, 0 < b r) (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hΔ : 0 < foxWrightDelta A B) :
    Continuous (fun z : ℂ ↦
      foxWrightCoherentState (fun l ↦ (a l : ℂ)) A (fun r ↦ (b r : ℂ)) B z) := by
  have hnum := foxWrightNumerNonPole_of_pos ha hA; have hden := foxWrightDenomNonPole_of_pos hb hB
  let N : ℂ → ℂ := fun z ↦
    foxWrightNormFactor (toComplexVec a) A (toComplexVec b) B ((‖z‖ ^ 2 : ℝ) : ℂ)
  have hsum_z : ∀ z : ℂ, Summable fun k : ℕ ↦
      foxWrightTerm (toComplexVec a) A (toComplexVec b) B ((‖z‖ ^ 2 : ℝ) : ℂ) k := fun z ↦
    (summable_norm_foxWrightTerm_of_delta_pos hA hB hnum hden hΔ _).of_norm
  let unnormSeq : ℂ → ℕ → ℂ := fun z k ↦
    z ^ k / Complex.sqrt (foxWrightParamRho (toComplexVec a) A (toComplexVec b) B k)
  have hmem_unnorm : ∀ z : ℂ, Memℓp (unnormSeq z) 2 := fun z ↦ by
    obtain ⟨Nz, hNz_pos, _, hsqrt_Nz⟩ := normFactor_sqrt_spec ha hb hA hB (sq_nonneg ‖z‖) (hsum_z z)
    have hsqrt_ne : Complex.sqrt (foxWrightNormFactor (toComplexVec a) A (toComplexVec b) B
        ((‖z‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
      rw [hsqrt_Nz]; exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hNz_pos).ne'
    rw [show unnormSeq z = Complex.sqrt (N z) • foxWrightCoherentSeq (toComplexVec a) A
        (toComplexVec b) B z from funext fun k ↦ by
      simp only [unnormSeq, foxWrightCoherentSeq_def, Pi.smul_apply, smul_eq_mul, N]
      field_simp [hsqrt_ne]]
    exact (memℓp_foxWrightCoherentSeq_of_delta_pos hA hB hnum hden hΔ z).const_smul _
  have hunnorm_cont : Continuous (fun z : ℂ ↦ ofSeq (unnormSeq z)) := by
    rw [continuous_iff_continuousAt]; intro z₀; set R : ℝ := ‖z₀‖ + 1
    obtain ⟨u, hu, hbound⟩ :=
      exists_summable_bound_foxWrightTerm_of_delta_pos hA hB hnum hden hΔ (R ^ 2)
    set C₀ : ℝ := ‖∏ r : Fin q, Complex.Gamma (toComplexVec b r)‖ /
      ‖∏ l : Fin p, Complex.Gamma (toComplexVec a l)‖
    have hC₀ : 0 ≤ C₀ := by positivity
    let approx : ℕ → ℂ → FockSpace := fun M z ↦ ∑ k ∈ Finset.range M, (unnormSeq z k) • fockState k
    have happrox_cont : ∀ M : ℕ, Continuous (approx M) := fun M ↦ by
      induction M with
      | zero => simpa [approx] using continuous_const
      | succ K ih =>
        rw [show approx (K + 1) = fun z ↦ approx K z + (unnormSeq z K) • fockState K from
          funext fun z ↦ by simp [approx, Finset.sum_range_succ]]
        exact ih.add ((by dsimp [unnormSeq]; fun_prop :
          Continuous (fun z ↦ unnormSeq z K)).smul continuous_const)
    have hunif : TendstoUniformlyOn approx (fun z ↦ ofSeq (unnormSeq z))
        atTop (Metric.closedBall 0 R) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      have htail_lim : Tendsto (fun M : ℕ ↦ C₀ * ∑' k : ℕ, u (k + M)) atTop (𝓝 0) := by
        simpa [fun M ↦ eq_sub_of_add_eq' (hu.sum_add_tsum_nat_add M)] using
          (tendsto_const_nhds (x := C₀)).mul
            ((tendsto_const_nhds (x := ∑' k : ℕ, u k)).sub hu.hasSum.tendsto_sum_nat)
      obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htail_lim (ε ^ 2) (sq_pos_of_pos hε)
      refine Filter.eventually_atTop.mpr ⟨M₀, fun M hM z hz ↦ ?_⟩
      have hzR : ‖z‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hz
      have hz2 : ‖((‖z‖ ^ 2 : ℝ) : ℂ)‖ ≤ R ^ 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖z‖)]; nlinarith [norm_nonneg z]
      have hsum_unnorm : Summable fun k : ℕ ↦ ‖unnormSeq z k‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (hmem_unnorm z).summable (by norm_num : 0 < (2 : ENNReal).toReal)
      have hdist_sq : dist (ofSeq (unnormSeq z)) (approx M z) ^ 2 < ε ^ 2 := by
        rw [dist_eq_norm, ofSeq_sub_approx_norm_sq (unnormSeq z) (hmem_unnorm z) M]
        calc ∑' k : ℕ, ‖unnormSeq z (k + M)‖ ^ 2 ≤ ∑' k : ℕ, C₀ * u (k + M) :=
              (hsum_unnorm.comp_injective (add_left_injective M)).tsum_mono
                ((hu.comp_injective (add_left_injective M)).mul_left C₀) fun k ↦ by
                  dsimp [unnormSeq, C₀]; rw [norm_sq_div_sqrt_rho hnum hden z (k + M)]
                  exact mul_le_mul_of_nonneg_left (hbound _ hz2 (k + M)) hC₀
          _ = C₀ * ∑' k : ℕ, u (k + M) := tsum_mul_left
          _ < ε ^ 2 := by
            have hd := hM₀ M hM
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC₀
              (tsum_nonneg fun k ↦ (norm_nonneg _).trans (hbound _ hz2 (k + M))))] at hd
            exact hd
      nlinarith [dist_nonneg (x := ofSeq (unnormSeq z)) (y := approx M z), hε]
    exact (hunif.continuousOn (Filter.Eventually.of_forall fun M ↦
      (happrox_cont M).continuousOn).frequently).continuousAt (Metric.closedBall_mem_nhds_of_mem
        (by simp [Metric.mem_ball, dist_zero_right, R]))
  have hN_cont : Continuous N :=
    continuous_const.mul ((differentiable_foxWright_of_delta_pos hA hB hnum hden hΔ).continuous.comp
      (Complex.continuous_ofReal.comp (continuous_norm.pow 2)))
  have hscalar_cont : Continuous (fun z : ℂ ↦ (Complex.sqrt (N z))⁻¹) := by
    rw [show (fun z : ℂ ↦ (Complex.sqrt (N z))⁻¹) = fun z : ℂ ↦ (((Real.sqrt (N z).re)⁻¹ : ℝ) : ℂ)
      from funext fun z ↦ by
        obtain ⟨Nz, _, hNz, hsqrt_Nz⟩ :=
          normFactor_sqrt_spec ha hb hA hB (sq_nonneg ‖z‖) (hsum_z z)
        dsimp [N]; rw [hsqrt_Nz, hNz, Complex.ofReal_re, Complex.ofReal_inv]]
    exact Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp
      (Complex.continuous_re.comp hN_cont)).inv₀ fun z ↦ by
      obtain ⟨Nz, hNz_pos, hNz⟩ :=
        foxWrightNormFactor_real_pos ha hb hA hB (sq_nonneg ‖z‖) (hsum_z z)
      dsimp [N]; rw [hNz, Complex.ofReal_re]; exact (Real.sqrt_pos.mpr hNz_pos).ne')
  rw [show (fun z : ℂ ↦ foxWrightCoherentState (toComplexVec a) A (toComplexVec b) B z) =
      fun z : ℂ ↦ (Complex.sqrt (N z))⁻¹ • ofSeq (unnormSeq z) from funext fun z ↦ by
    ext k; rw [foxWrightCoherentState_apply (memℓp_foxWrightCoherentSeq_of_delta_pos
      hA hB hnum hden hΔ z), lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      ofSeq_apply (hmem_unnorm z), foxWrightCoherentSeq_def]]
  exact hscalar_cont.smul hunnorm_cont
end Papers.arxiv_2602_23764
