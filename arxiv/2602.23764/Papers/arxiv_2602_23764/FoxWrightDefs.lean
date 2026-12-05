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

public import PaperLib.Analysis.FoxWright.GeneralizedWright
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Classical Fox–Wright Definitions, Indices, and Non-Pole Conditions

This module defines the classical Fox–Wright generalized hypergeometric function ${}_p\psi_q$ as
an explicit bridge to `Complex.genWright`, together with its series terms, convergence slope
$\Upsilon$, convergence index $\Delta$, critical radius $\mathcal{V}$, boundary exponent
$\lambda$, and parameter non-pole predicates.

## Main declarations

- `Papers.arxiv_2602_23764.foxWrightTerm`, `Papers.arxiv_2602_23764.foxWright`: series terms
  and sum of ${}_p\psi_q$ (via `Complex.genWright`).
- `Papers.arxiv_2602_23764.foxWrightUpsilon`, `Papers.arxiv_2602_23764.foxWrightDelta`,
  `Papers.arxiv_2602_23764.foxWrightRadius`, `Papers.arxiv_2602_23764.foxWrightLambda`:
  convergence slope, convergence index $\Delta$, critical radius $\mathcal{V}$, and boundary
  exponent $\lambda$.
- `Papers.arxiv_2602_23764.GammaNonPoleSeq`,
  `Papers.arxiv_2602_23764.FoxWrightNumerNonPole`,
  `Papers.arxiv_2602_23764.FoxWrightDenomNonPole`: Gamma non-pole predicates and positivity
  helpers.

## Source correspondence

- `main.tex`: `\label{eq:cfw1}` and `\label{eq:vt5}`.

## Formalization Notes

None.
-/

public section

open Complex Real
open scoped BigOperators Nat

namespace Papers.arxiv_2602_23764

/-! ### Core Definitions -/

/-- The `k`-th series term of the classical Fox–Wright function ${}_p\psi_q$. -/
noncomputable def foxWrightTerm {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  ((∏ l : Fin p, Complex.Gamma (a l + (k : ℂ) * (A l : ℂ))) /
    (∏ r : Fin q, Complex.Gamma (b r + (k : ℂ) * (B r : ℂ)))) *
    (z ^ k / (k.factorial : ℂ))

/-- The classical Fox–Wright generalized hypergeometric function ${}_p\psi_q$, defined via the
canonical `Complex.genWright` carrier. -/
noncomputable def foxWright {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (z : ℂ) : ℂ :=
  Complex.genWright p q a A b B z

/-- The slope parameter $\Upsilon = \sum_{r=1}^q B_r - \sum_{l=1}^p A_l$. -/
def foxWrightUpsilon {p q : ℕ} (A : Fin p → ℝ) (B : Fin q → ℝ) : ℝ :=
  (∑ r : Fin q, B r) - (∑ l : Fin p, A l)

/-- The convergence index $\Delta = 1 + \sum_{r=1}^q B_r - \sum_{l=1}^p A_l = 1 + \Upsilon$. -/
def foxWrightDelta {p q : ℕ} (A : Fin p → ℝ) (B : Fin q → ℝ) : ℝ :=
  1 + foxWrightUpsilon A B

/-- The critical radius $\mathcal{V} = \prod_{r=1}^q B_r^{B_r} / \prod_{l=1}^p A_l^{A_l}$ when
$\Delta = 0$. -/
noncomputable def foxWrightRadius {p q : ℕ} (A : Fin p → ℝ) (B : Fin q → ℝ) : ℝ :=
  (∏ r : Fin q, (B r) ^ (B r)) / (∏ l : Fin p, (A l) ^ (A l))

/-- The boundary exponent $\lambda = \sum_{r=1}^q b_r - \sum_{l=1}^p a_l - \frac{q - p}{2}$. -/
noncomputable def foxWrightLambda {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) : ℂ :=
  (∑ r : Fin q, b r) - (∑ l : Fin p, a l) - ((q : ℂ) - (p : ℂ)) / 2

/-- Non-pole condition ensuring `s + k * S` never hits a non-positive integer pole of `Gamma`. -/
def GammaNonPoleSeq (s : ℂ) (S : ℝ) : Prop :=
  ∀ (k m : ℕ), s + (k : ℂ) * (S : ℂ) ≠ -(m : ℂ)

/-- Non-pole condition on all upper parameters `(a_l, A_l)`. -/
def FoxWrightNumerNonPole {p : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ) : Prop :=
  ∀ l : Fin p, GammaNonPoleSeq (a l) (A l)

/-- Non-pole condition on all lower parameters `(b_r, B_r)`. -/
def FoxWrightDenomNonPole {q : ℕ} (b : Fin q → ℂ) (B : Fin q → ℝ) : Prop :=
  ∀ r : Fin q, GammaNonPoleSeq (b r) (B r)

/-! ### Unfolding Identities and Basic API -/

/-- Unfolding formula for `foxWrightTerm`. -/
theorem foxWrightTerm_def {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (z : ℂ) (k : ℕ) :
    foxWrightTerm a A b B z k =
      ((∏ l : Fin p, Complex.Gamma (a l + (k : ℂ) * (A l : ℂ))) /
        (∏ r : Fin q, Complex.Gamma (b r + (k : ℂ) * (B r : ℂ)))) *
        (z ^ k / (k.factorial : ℂ)) := by
  rfl

/-- Direct bridge between `foxWright` and `Complex.genWright`. -/
theorem foxWright_eq_genWright {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (z : ℂ) :
    foxWright a A b B z = Complex.genWright p q a A b B z := by
  rfl

/-- Series unfolding formula for `foxWright`. -/
theorem foxWright_def {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (z : ℂ) :
    foxWright a A b B z = ∑' k : ℕ, foxWrightTerm a A b B z k := by
  rw [foxWright_eq_genWright, Complex.genWright_def]
  refine tsum_congr fun k ↦ ?_
  simp only [foxWrightTerm_def, mul_comm (k : ℂ)]

/-- Unfolding formula for `foxWrightUpsilon`. -/
theorem foxWrightUpsilon_def {p q : ℕ} (A : Fin p → ℝ) (B : Fin q → ℝ) :
    foxWrightUpsilon A B = (∑ r : Fin q, B r) - (∑ l : Fin p, A l) := by
  rfl

/-- Unfolding formula for `foxWrightDelta` in terms of `foxWrightUpsilon`. -/
theorem foxWrightDelta_eq {p q : ℕ} (A : Fin p → ℝ) (B : Fin q → ℝ) :
    foxWrightDelta A B = 1 + foxWrightUpsilon A B := by
  rfl

/-- Unfolding formula for `foxWrightDelta`. -/
theorem foxWrightDelta_def {p q : ℕ} (A : Fin p → ℝ) (B : Fin q → ℝ) :
    foxWrightDelta A B = 1 + (∑ r : Fin q, B r) - (∑ l : Fin p, A l) := by
  rw [foxWrightDelta_eq, foxWrightUpsilon_def]
  ring

/-- Unfolding formula for `foxWrightRadius`. -/
theorem foxWrightRadius_def {p q : ℕ} (A : Fin p → ℝ) (B : Fin q → ℝ) :
    foxWrightRadius A B = (∏ r : Fin q, (B r) ^ (B r)) / (∏ l : Fin p, (A l) ^ (A l)) := by
  rfl

/-- Unfolding formula for `foxWrightLambda`. -/
theorem foxWrightLambda_def {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) :
    foxWrightLambda a b = (∑ r : Fin q, b r) - (∑ l : Fin p, a l) - ((q : ℂ) - (p : ℂ)) / 2 := by
  rfl

/-- Equivalence characterizing `GammaNonPoleSeq`. -/
@[simp, grind =]
theorem gammaNonPoleSeq_iff (s : ℂ) (S : ℝ) :
    GammaNonPoleSeq s S ↔ ∀ (k m : ℕ), s + (k : ℂ) * (S : ℂ) ≠ -(m : ℂ) := by
  rfl

/-- Equivalence characterizing `FoxWrightNumerNonPole`. -/
@[simp, grind =]
theorem foxWrightNumerNonPole_iff {p : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ) :
    FoxWrightNumerNonPole a A ↔ ∀ l : Fin p, GammaNonPoleSeq (a l) (A l) := by
  rfl

/-- Equivalence characterizing `FoxWrightDenomNonPole`. -/
@[simp, grind =]
theorem foxWrightDenomNonPole_iff {q : ℕ} (b : Fin q → ℂ) (B : Fin q → ℝ) :
    FoxWrightDenomNonPole b B ↔ ∀ r : Fin q, GammaNonPoleSeq (b r) (B r) := by
  rfl

/-- `foxWrightDelta A B > 0` iff `foxWrightUpsilon A B > -1`. -/
theorem foxWrightDelta_pos_iff {p q : ℕ} (A : Fin p → ℝ) (B : Fin q → ℝ) :
    0 < foxWrightDelta A B ↔ -1 < foxWrightUpsilon A B := by
  rw [foxWrightDelta_eq]
  constructor <;> intro h <;> linarith

/-- `foxWrightDelta A B = 0` iff `foxWrightUpsilon A B = -1`. -/
theorem foxWrightDelta_eq_zero_iff {p q : ℕ} (A : Fin p → ℝ) (B : Fin q → ℝ) :
    foxWrightDelta A B = 0 ↔ foxWrightUpsilon A B = -1 := by
  rw [foxWrightDelta_eq]
  constructor <;> intro h <;> linarith

/-- `foxWrightDelta A B < 0` iff `foxWrightUpsilon A B < -1`. -/
theorem foxWrightDelta_neg_iff {p q : ℕ} (A : Fin p → ℝ) (B : Fin q → ℝ) :
    foxWrightDelta A B < 0 ↔ foxWrightUpsilon A B < -1 := by
  rw [foxWrightDelta_eq]
  constructor <;> intro h <;> linarith

/-- Critical radius `foxWrightRadius A B` is strictly positive when `A_l > 0` and `B_r > 0`. -/
theorem foxWrightRadius_pos {p q : ℕ} {A : Fin p → ℝ} {B : Fin q → ℝ}
    (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r) :
    0 < foxWrightRadius A B := by
  rw [foxWrightRadius_def]
  exact div_pos (Finset.prod_pos fun r _ ↦ rpow_pos_of_pos (hB r) _)
    (Finset.prod_pos fun l _ ↦ rpow_pos_of_pos (hA l) _)

/-- Evaluation of `foxWrightTerm` at `k = 0`. -/
@[simp]
theorem foxWrightTerm_zero {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) (z : ℂ) :
    foxWrightTerm a A b B z 0 =
      (∏ l : Fin p, Complex.Gamma (a l)) / (∏ r : Fin q, Complex.Gamma (b r)) := by
  simp [foxWrightTerm_def]

/-- Evaluation of `foxWright` at `z = 0`. -/
@[simp]
theorem foxWright_zero {p q : ℕ} (a : Fin p → ℂ) (A : Fin p → ℝ)
    (b : Fin q → ℂ) (B : Fin q → ℝ) :
    foxWright a A b B 0 =
      (∏ l : Fin p, Complex.Gamma (a l)) / (∏ r : Fin q, Complex.Gamma (b r)) := by
  rw [foxWright_eq_genWright, Complex.genWright_zero]

/-! ### Non-Pole Helpers -/

/-- Non-pole avoidance gives `s + k * S ≠ -m`. -/
theorem GammaNonPoleSeq.ne_neg_nat {s : ℂ} {S : ℝ} (h : GammaNonPoleSeq s S) (k m : ℕ) :
    s + (k : ℂ) * (S : ℂ) ≠ -(m : ℂ) :=
  (gammaNonPoleSeq_iff s S).mp h k m

/-- Non-pole avoidance implies `Complex.Gamma (s + k * S) ≠ 0`. -/
theorem GammaNonPoleSeq.gamma_ne_zero {s : ℂ} {S : ℝ} (h : GammaNonPoleSeq s S) (k : ℕ) :
    Complex.Gamma (s + (k : ℂ) * (S : ℂ)) ≠ 0 :=
  Complex.Gamma_ne_zero (h.ne_neg_nat k)

/-- Numerator non-pole condition avoids negative-integer Gamma poles at step `k`. -/
theorem FoxWrightNumerNonPole.ne_neg_nat {p : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    (h : FoxWrightNumerNonPole a A) (l : Fin p) (k m : ℕ) :
    a l + (k : ℂ) * (A l : ℂ) ≠ -(m : ℂ) :=
  ((foxWrightNumerNonPole_iff a A).mp h l).ne_neg_nat k m

/-- Numerator non-pole condition gives non-vanishing Gamma factors at every index `k`. -/
theorem FoxWrightNumerNonPole.gamma_ne_zero {p : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    (h : FoxWrightNumerNonPole a A) (l : Fin p) (k : ℕ) :
    Complex.Gamma (a l + (k : ℂ) * (A l : ℂ)) ≠ 0 :=
  ((foxWrightNumerNonPole_iff a A).mp h l).gamma_ne_zero k

/-- Numerator non-pole condition gives non-vanishing base Gamma factors `Complex.Gamma (a l)`. -/
theorem FoxWrightNumerNonPole.gamma_base_ne_zero {p : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    (h : FoxWrightNumerNonPole a A) (l : Fin p) :
    Complex.Gamma (a l) ≠ 0 := by
  simpa using h.gamma_ne_zero l 0

/-- Denominator non-pole condition avoids negative-integer Gamma poles at step `k`. -/
theorem FoxWrightDenomNonPole.ne_neg_nat {q : ℕ} {b : Fin q → ℂ} {B : Fin q → ℝ}
    (h : FoxWrightDenomNonPole b B) (r : Fin q) (k m : ℕ) :
    b r + (k : ℂ) * (B r : ℂ) ≠ -(m : ℂ) :=
  ((foxWrightDenomNonPole_iff b B).mp h r).ne_neg_nat k m

/-- Denominator non-pole condition gives non-vanishing Gamma factors at every index `k`. -/
theorem FoxWrightDenomNonPole.gamma_ne_zero {q : ℕ} {b : Fin q → ℂ} {B : Fin q → ℝ}
    (h : FoxWrightDenomNonPole b B) (r : Fin q) (k : ℕ) :
    Complex.Gamma (b r + (k : ℂ) * (B r : ℂ)) ≠ 0 :=
  ((foxWrightDenomNonPole_iff b B).mp h r).gamma_ne_zero k

/-- Denominator non-pole condition gives non-vanishing base Gamma factors `Complex.Gamma (b r)`. -/
theorem FoxWrightDenomNonPole.gamma_base_ne_zero {q : ℕ} {b : Fin q → ℂ} {B : Fin q → ℝ}
    (h : FoxWrightDenomNonPole b B) (r : Fin q) :
    Complex.Gamma (b r) ≠ 0 := by
  simpa using h.gamma_ne_zero r 0

/-- Any parameter with strictly positive real part and non-negative step satisfies
`GammaNonPoleSeq`. -/
theorem gammaNonPoleSeq_of_re_pos {s : ℂ} {S : ℝ} (hs : 0 < s.re) (hS : 0 ≤ S) :
    GammaNonPoleSeq s S := by
  rw [gammaNonPoleSeq_iff]
  intro k m heq
  have hre := congrArg Complex.re heq
  simp only [add_re, mul_re, natCast_re, ofReal_re, natCast_im, ofReal_im, mul_zero, sub_zero,
    neg_re] at hre
  have hkS : 0 ≤ (k : ℝ) * S := mul_nonneg (Nat.cast_nonneg k) hS
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-- Positive-parameter non-pole helper for numerator sequences. -/
theorem foxWrightNumerNonPole_of_pos {p : ℕ} {a : Fin p → ℝ} {A : Fin p → ℝ}
    (ha : ∀ l, 0 < a l) (hA : ∀ l, 0 < A l) :
    FoxWrightNumerNonPole (fun l ↦ (a l : ℂ)) A :=
  foxWrightNumerNonPole_iff _ _ |>.mpr fun l ↦
    gammaNonPoleSeq_of_re_pos (by simp [ha l]) (hA l).le

/-- Positive-parameter non-pole helper for denominator sequences. -/
theorem foxWrightDenomNonPole_of_pos {q : ℕ} {b : Fin q → ℝ} {B : Fin q → ℝ}
    (hb : ∀ r, 0 < b r) (hB : ∀ r, 0 < B r) :
    FoxWrightDenomNonPole (fun r ↦ (b r : ℂ)) B :=
  foxWrightDenomNonPole_iff _ _ |>.mpr fun r ↦
    gammaNonPoleSeq_of_re_pos (by simp [hb r]) (hB r).le

end Papers.arxiv_2602_23764
