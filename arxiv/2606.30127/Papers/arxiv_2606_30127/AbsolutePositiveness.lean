module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carsten Fuhs, "Beyond Absolute Positiveness
   for Universally Quantified Non-Linear Polynomial Constraints", arXiv:2606.30127,
   https://arxiv.org/abs/2606.30127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute Positiveness and Threshold Case-Split Criterion

This module formalizes the absolute positiveness criterion for multivariate integer polynomials
over the natural numbers (Hong & Jakuš 1998; Contejean et al. 2005) together with the
threshold-`μ` case-split criterion introduced in Sections 1–3 of Carsten Fuhs,
"Beyond Absolute Positiveness for Universally Quantified Non-Linear Polynomial Constraints"
(`arXiv:2606.30127`, `main.tex` lines 134–150, 227–275, and 289–373).

## Main definitions

* `evalNat`: evaluation of an integer multivariate polynomial at natural-number inputs.
* `IsPosOnNat`, `IsNonnegOnNat`: universal strict positivity and non-negativity on `ℕ`.
* `IsAbsPosStrict`, `IsAbsPosWeak`: strict and weak absolute positiveness criteria.
* `CaseChoice`, `caseSplitPoly`: per-variable case split into `{0, …, μ - 1}` and `x_i + μ`.
* `IsAbsPosFromStrict`, `IsAbsPosFromWeak`: threshold-`μ` case-split absolute positiveness.

## Main results

* `IsAbsPosStrict.isPosOnNat`, `IsAbsPosWeak.isNonnegOnNat`: soundness of absolute positiveness.
* `isPosOnNat_iff_caseSplit`, `isNonnegOnNat_iff_caseSplit`: semantic equivalence of the
  threshold-`μ` case split (`main.tex`, equations (5)–(6)).
* `IsAbsPosFromStrict.isPosOnNat`, `IsAbsPosFromWeak.isNonnegOnNat`: soundness of the
  case-split criterion.
* `IsAbsPosFromStrict.mono`, `IsAbsPosFromWeak.mono`: monotonicity in the threshold `μ`.
* `card_caseSplitBranches`: the `(μ + 1) ^ n` branch count bound (`main.tex`, Section 3).
* `threshold_one_insufficient` and `not_isAbsPosFromWeak_shiftedSquarePoly_of_lt`: strict
  hierarchy showing `μ = 1` (and any fixed `μ`) is not universally sufficient.
* `parametric_caseSplit_sound_weak`, `parametric_caseSplit_sound_strict`: soundness of
  instantiating parametric polynomial constraints (Section 3, Steps 3–5).
-/

public section

namespace Papers.arxiv_2606_30127

open MvPolynomial

/-! ### Evaluation of multivariate integer polynomials over `ℕ` -/

/-- Evaluation of a multivariate polynomial `p ∈ ℤ[σ]` at a natural-number assignment
`x : σ → ℕ`. -/
noncomputable def evalNat {σ : Type*} (p : MvPolynomial σ ℤ) (x : σ → ℕ) : ℤ :=
  MvPolynomial.eval (fun i ↦ (x i : ℤ)) p

/-- `evalNat` agrees with `MvPolynomial.eval` composed with the coercion `ℕ → ℤ`. -/
theorem evalNat_eq_eval {σ : Type*} (p : MvPolynomial σ ℤ) (x : σ → ℕ) :
    evalNat p x = MvPolynomial.eval (fun i ↦ (x i : ℤ)) p := by
  rfl

@[simp]
theorem evalNat_zero {σ : Type*} (x : σ → ℕ) : evalNat (0 : MvPolynomial σ ℤ) x = 0 := by
  simp [evalNat]

@[simp]
theorem evalNat_one {σ : Type*} (x : σ → ℕ) : evalNat (1 : MvPolynomial σ ℤ) x = 1 := by
  simp [evalNat]

/-- Evaluation of a constant polynomial `C c` under `evalNat` returns `c`. -/
theorem evalNat_C {σ : Type*} (c : ℤ) (x : σ → ℕ) : evalNat (C c) x = c := by
  simp [evalNat]

@[simp]
theorem evalNat_intCast {σ : Type*} (c : ℤ) (x : σ → ℕ) :
    evalNat (c : MvPolynomial σ ℤ) x = c := by
  simp [evalNat]

@[simp]
theorem evalNat_natCast {σ : Type*} (n : ℕ) (x : σ → ℕ) :
    evalNat (n : MvPolynomial σ ℤ) x = (n : ℤ) := by
  simp [evalNat]

@[simp]
theorem evalNat_X {σ : Type*} (i : σ) (x : σ → ℕ) : evalNat (X i) x = (x i : ℤ) := by
  simp [evalNat]

@[simp]
theorem evalNat_add {σ : Type*} (p q : MvPolynomial σ ℤ) (x : σ → ℕ) :
    evalNat (p + q) x = evalNat p x + evalNat q x := by
  simp [evalNat]

@[simp]
theorem evalNat_sub {σ : Type*} (p q : MvPolynomial σ ℤ) (x : σ → ℕ) :
    evalNat (p - q) x = evalNat p x - evalNat q x := by
  simp [evalNat]

@[simp]
theorem evalNat_neg {σ : Type*} (p : MvPolynomial σ ℤ) (x : σ → ℕ) :
    evalNat (-p) x = -evalNat p x := by
  simp [evalNat]

@[simp]
theorem evalNat_mul {σ : Type*} (p q : MvPolynomial σ ℤ) (x : σ → ℕ) :
    evalNat (p * q) x = evalNat p x * evalNat q x := by
  simp [evalNat]

@[simp]
theorem evalNat_pow {σ : Type*} (p : MvPolynomial σ ℤ) (k : ℕ) (x : σ → ℕ) :
    evalNat (p ^ k) x = evalNat p x ^ k := by
  simp [evalNat]

@[simp]
theorem evalNat_sum {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (x : σ → ℕ) :
    evalNat (∑ i ∈ s, f i) x = ∑ i ∈ s, evalNat (f i) x := by
  simp [evalNat]

@[simp]
theorem evalNat_prod {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (x : σ → ℕ) :
    evalNat (∏ i ∈ s, f i) x = ∏ i ∈ s, evalNat (f i) x := by
  simp [evalNat]

@[simp]
theorem evalNat_monomial {σ : Type*} (d : σ →₀ ℕ) (c : ℤ) (x : σ → ℕ) :
    evalNat (monomial d c) x = c * d.prod fun i k ↦ (x i : ℤ) ^ k := by
  simp [evalNat, eval_monomial]

@[simp]
theorem evalNat_zero_arg {σ : Type*} (p : MvPolynomial σ ℤ) :
    evalNat p (fun _ ↦ 0) = p.coeff 0 := by
  rw [evalNat]
  have h : (fun _ : σ ↦ ((0 : ℕ) : ℤ)) = (0 : σ → ℤ) := rfl
  rw [h, eval_zero, constantCoeff_eq]

/-- Support-sum expansion of `evalNat`. -/
theorem evalNat_eq_sum {σ : Type*} (p : MvPolynomial σ ℤ) (x : σ → ℕ) :
    evalNat p x = ∑ d ∈ p.support, p.coeff d * ∏ i ∈ d.support, (x i : ℤ) ^ d i := by
  rw [evalNat, eval_eq]

/-- Composition of `evalNat` with `MvPolynomial.aeval` when each substituted polynomial evaluates
to a natural number `y i`. -/
theorem evalNat_aeval_of_eq {σ τ : Type*} (p : MvPolynomial σ ℤ)
    (g : σ → MvPolynomial τ ℤ) (α : τ → ℕ) (y : σ → ℕ)
    (hy : ∀ i, (y i : ℤ) = evalNat (g i) α) :
    evalNat (MvPolynomial.aeval g p) α = evalNat p y := by
  rw [evalNat, evalNat]
  have hcomp :
      (MvPolynomial.eval (fun j ↦ (α j : ℤ))).comp (MvPolynomial.aeval g).toRingHom =
      MvPolynomial.eval (fun i ↦ (y i : ℤ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simp [hy i, evalNat]
  exact DFunLike.congr_fun hcomp p

/-- Universal strict positivity of `p ∈ ℤ[σ]` over `ℕ`. -/
def IsPosOnNat {σ : Type*} (p : MvPolynomial σ ℤ) : Prop :=
  ∀ x : σ → ℕ, 0 < evalNat p x

/-- Universal non-negativity of `p ∈ ℤ[σ]` over `ℕ`. -/
def IsNonnegOnNat {σ : Type*} (p : MvPolynomial σ ℤ) : Prop :=
  ∀ x : σ → ℕ, 0 ≤ evalNat p x

/-- Semantic characterization of `IsPosOnNat`. -/
theorem isPosOnNat_iff {σ : Type*} (p : MvPolynomial σ ℤ) :
    IsPosOnNat p ↔ ∀ x : σ → ℕ, 0 < evalNat p x := by
  rfl

/-- Semantic characterization of `IsNonnegOnNat`. -/
theorem isNonnegOnNat_iff {σ : Type*} (p : MvPolynomial σ ℤ) :
    IsNonnegOnNat p ↔ ∀ x : σ → ℕ, 0 ≤ evalNat p x := by
  rfl

/-- Extract positivity at a concrete natural-number assignment from `IsPosOnNat`. -/
theorem IsPosOnNat.pos {σ : Type*} {p : MvPolynomial σ ℤ} (hp : IsPosOnNat p) (x : σ → ℕ) :
    0 < evalNat p x :=
  hp x

/-- Extract non-negativity at a concrete natural-number assignment from `IsNonnegOnNat`. -/
theorem IsNonnegOnNat.nonneg {σ : Type*} {p : MvPolynomial σ ℤ}
    (hp : IsNonnegOnNat p) (x : σ → ℕ) : 0 ≤ evalNat p x :=
  hp x

/-- Strict positivity on `ℕ` implies non-negativity on `ℕ`. -/
theorem IsPosOnNat.toNonneg {σ : Type*} {p : MvPolynomial σ ℤ} (hp : IsPosOnNat p) :
    IsNonnegOnNat p :=
  fun x ↦ le_of_lt (hp x)

/-- Over `ℤ`, strict positivity `p > 0` on `ℕ` is equivalent to `p - 1 ≥ 0` on `ℕ`
(`main.tex`, Section 3 Step 3, lines 317–318). -/
theorem isPosOnNat_iff_sub_one_nonneg {σ : Type*} (p : MvPolynomial σ ℤ) :
    IsPosOnNat p ↔ IsNonnegOnNat (p - 1) := by
  constructor <;> intro hp x
  · rw [evalNat_sub, evalNat_one]
    linarith [hp x]
  · have hx := hp x
    rw [evalNat_sub, evalNat_one] at hx
    linarith

/-! ### Strict and weak absolute positiveness criteria -/

/-- Strict absolute positiveness (Hong & Jakuš 1998; `main.tex`, lines 231–234):
the constant coefficient is strictly positive and every other monomial coefficient is
non-negative. -/
def IsAbsPosStrict {σ : Type*} (p : MvPolynomial σ ℤ) : Prop :=
  0 < p.coeff 0 ∧ ∀ d : σ →₀ ℕ, d ≠ 0 → 0 ≤ p.coeff d

/-- Weak absolute positiveness (Contejean et al. 2005; `main.tex`, lines 236–239):
every monomial coefficient (including the constant addend) is non-negative. -/
def IsAbsPosWeak {σ : Type*} (p : MvPolynomial σ ℤ) : Prop :=
  ∀ d : σ →₀ ℕ, 0 ≤ p.coeff d

/-- Semantic characterization of `IsAbsPosStrict`. -/
theorem isAbsPosStrict_iff {σ : Type*} (p : MvPolynomial σ ℤ) :
    IsAbsPosStrict p ↔ 0 < p.coeff 0 ∧ ∀ d : σ →₀ ℕ, d ≠ 0 → 0 ≤ p.coeff d := by
  rfl

/-- Semantic characterization of `IsAbsPosWeak`. -/
theorem isAbsPosWeak_iff {σ : Type*} (p : MvPolynomial σ ℤ) :
    IsAbsPosWeak p ↔ ∀ d : σ →₀ ℕ, 0 ≤ p.coeff d := by
  rfl

/-- Constant coefficient positivity for a strictly absolutely positive polynomial. -/
theorem IsAbsPosStrict.coeff_zero_pos {σ : Type*} {p : MvPolynomial σ ℤ}
    (hp : IsAbsPosStrict p) : 0 < p.coeff 0 :=
  hp.1

/-- Every coefficient of a strictly absolutely positive polynomial is non-negative. -/
theorem IsAbsPosStrict.coeff_nonneg {σ : Type*} {p : MvPolynomial σ ℤ}
    (hp : IsAbsPosStrict p) (d : σ →₀ ℕ) : 0 ≤ p.coeff d := by
  by_cases hd : d = 0
  · subst hd
    exact le_of_lt hp.1
  · exact hp.2 d hd

/-- Strict absolute positiveness implies weak absolute positiveness. -/
theorem IsAbsPosStrict.toWeak {σ : Type*} {p : MvPolynomial σ ℤ}
    (hp : IsAbsPosStrict p) : IsAbsPosWeak p :=
  hp.coeff_nonneg

/-- Extract coefficient non-negativity from `IsAbsPosWeak`. -/
theorem IsAbsPosWeak.coeff_nonneg {σ : Type*} {p : MvPolynomial σ ℤ}
    (hp : IsAbsPosWeak p) (d : σ →₀ ℕ) : 0 ≤ p.coeff d :=
  hp d

/-- Over `ℤ`, `p` is strictly absolutely positive iff `p - 1` is weakly absolutely positive. -/
theorem isAbsPosStrict_iff_sub_one_weak {σ : Type*} (p : MvPolynomial σ ℤ) :
    IsAbsPosStrict p ↔ IsAbsPosWeak (p - 1) := by
  classical
  constructor
  · intro hp d
    have hsub : (p - 1).coeff d = p.coeff d - (1 : MvPolynomial σ ℤ).coeff d := by simp
    rw [hsub, coeff_one]
    split_ifs with hd
    · subst hd
      linarith [hp.1]
    · linarith [hp.2 d (Ne.symm hd)]
  · intro hp
    refine ⟨?_, ?_⟩
    · have h0 := hp 0
      have hsub : (p - 1).coeff 0 = p.coeff 0 - (1 : MvPolynomial σ ℤ).coeff 0 := by simp
      rw [hsub, coeff_one] at h0
      simp only [↓reduceIte] at h0
      linarith
    · intro d hd
      have h := hp d
      have hsub : (p - 1).coeff d = p.coeff d - (1 : MvPolynomial σ ℤ).coeff d := by simp
      rw [hsub, coeff_one] at h
      simp only [Ne.symm hd, ↓reduceIte] at h
      linarith

/-- The zero polynomial is weakly absolutely positive. -/
theorem isAbsPosWeak_zero {σ : Type*} : IsAbsPosWeak (0 : MvPolynomial σ ℤ) := by
  intro d
  simp

/-- The constant polynomial `1` is weakly absolutely positive. -/
theorem isAbsPosWeak_one {σ : Type*} : IsAbsPosWeak (1 : MvPolynomial σ ℤ) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs <;> norm_num

/-- A constant polynomial `C c` is weakly absolutely positive when `0 ≤ c`. -/
theorem isAbsPosWeak_C {σ : Type*} {c : ℤ} (hc : 0 ≤ c) :
    IsAbsPosWeak (C c : MvPolynomial σ ℤ) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact le_rfl

/-- Every indeterminate `X i` is weakly absolutely positive. -/
theorem isAbsPosWeak_X {σ : Type*} (i : σ) : IsAbsPosWeak (X i : MvPolynomial σ ℤ) := by
  intro d
  classical
  rw [coeff_X]
  split_ifs <;> norm_num

/-- A monomial `monomial e c` with `0 ≤ c` is weakly absolutely positive. -/
theorem isAbsPosWeak_monomial {σ : Type*} (e : σ →₀ ℕ) {c : ℤ} (hc : 0 ≤ c) :
    IsAbsPosWeak (monomial e c) := by
  intro d
  classical
  rw [coeff_monomial]
  split_ifs
  · exact hc
  · exact le_rfl

/-- Weak absolute positiveness is closed under addition. -/
theorem IsAbsPosWeak.add {σ : Type*} {p q : MvPolynomial σ ℤ}
    (hp : IsAbsPosWeak p) (hq : IsAbsPosWeak q) : IsAbsPosWeak (p + q) := by
  intro d
  have hadd : (p + q).coeff d = p.coeff d + q.coeff d := by simp
  rw [hadd]
  exact add_nonneg (hp d) (hq d)

/-- Weak absolute positiveness is closed under multiplication. -/
theorem IsAbsPosWeak.mul {σ : Type*} {p q : MvPolynomial σ ℤ}
    (hp : IsAbsPosWeak p) (hq : IsAbsPosWeak q) : IsAbsPosWeak (p * q) := by
  intro d
  classical
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)

/-- Weak absolute positiveness is closed under natural-number powers. -/
theorem IsAbsPosWeak.pow {σ : Type*} {p : MvPolynomial σ ℤ}
    (hp : IsAbsPosWeak p) (k : ℕ) : IsAbsPosWeak (p ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact isAbsPosWeak_one
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hp

/-- Weak absolute positiveness is closed under finite sums. -/
theorem isAbsPosWeak_sum {σ ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ ℤ}
    (hf : ∀ i ∈ s, IsAbsPosWeak (f i)) : IsAbsPosWeak (∑ i ∈ s, f i) := by
  intro d
  rw [coeff_sum]
  exact Finset.sum_nonneg fun i hi ↦ hf i hi d

/-- Weak absolute positiveness is closed under finite products. -/
theorem isAbsPosWeak_prod {σ ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ ℤ}
    (hf : ∀ i ∈ s, IsAbsPosWeak (f i)) : IsAbsPosWeak (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    exact isAbsPosWeak_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Substituting weakly absolutely positive polynomials into a weakly absolutely positive
polynomial preserves weak absolute positiveness. -/
theorem IsAbsPosWeak.aeval {σ τ : Type*} {p : MvPolynomial σ ℤ} (hp : IsAbsPosWeak p)
    {f : σ → MvPolynomial τ ℤ} (hf : ∀ i, IsAbsPosWeak (f i)) :
    IsAbsPosWeak (MvPolynomial.aeval f p) := by
  rw [p.as_sum, map_sum]
  refine isAbsPosWeak_sum p.support fun d _ ↦ ?_
  rw [aeval_monomial]
  refine (isAbsPosWeak_C (hp d)).mul ?_
  exact isAbsPosWeak_prod d.support fun i _ ↦ (hf i).pow (d i)

/-- The constant polynomial `1` is strictly absolutely positive. -/
theorem isAbsPosStrict_one {σ : Type*} : IsAbsPosStrict (1 : MvPolynomial σ ℤ) := by
  rw [isAbsPosStrict_iff_sub_one_weak, sub_self]
  exact isAbsPosWeak_zero

/-- A constant polynomial `C c` is strictly absolutely positive when `0 < c`. -/
theorem isAbsPosStrict_C {σ : Type*} {c : ℤ} (hc : 0 < c) :
    IsAbsPosStrict (C c : MvPolynomial σ ℤ) := by
  refine ⟨by rw [coeff_zero_C]; exact hc, fun d hd ↦ ?_⟩
  rw [coeff_C_of_ne_zero hd]

/-- Adding a weakly absolutely positive polynomial to a strictly absolutely positive one
preserves strict absolute positiveness. -/
theorem IsAbsPosStrict.add_weak {σ : Type*} {p q : MvPolynomial σ ℤ}
    (hp : IsAbsPosStrict p) (hq : IsAbsPosWeak q) : IsAbsPosStrict (p + q) := by
  refine ⟨?_, ?_⟩
  · have hadd : (p + q).coeff 0 = p.coeff 0 + q.coeff 0 := by simp
    rw [hadd]
    linarith [hp.1, hq 0]
  · intro d hd
    have hadd : (p + q).coeff d = p.coeff d + q.coeff d := by simp
    rw [hadd]
    exact add_nonneg (hp.2 d hd) (hq d)

/-- Adding a strictly absolutely positive polynomial to a weakly absolutely positive one
preserves strict absolute positiveness. -/
theorem IsAbsPosWeak.add_strict {σ : Type*} {p q : MvPolynomial σ ℤ}
    (hp : IsAbsPosWeak p) (hq : IsAbsPosStrict q) : IsAbsPosStrict (p + q) := by
  rw [add_comm]
  exact hq.add_weak hp

/-- Strict absolute positiveness is closed under addition. -/
theorem IsAbsPosStrict.add {σ : Type*} {p q : MvPolynomial σ ℤ}
    (hp : IsAbsPosStrict p) (hq : IsAbsPosStrict q) : IsAbsPosStrict (p + q) :=
  hp.add_weak hq.toWeak

/-- Substituting weakly absolutely positive polynomials into a strictly absolutely positive
polynomial preserves strict absolute positiveness. -/
theorem IsAbsPosStrict.aeval {σ τ : Type*} {p : MvPolynomial σ ℤ} (hp : IsAbsPosStrict p)
    {f : σ → MvPolynomial τ ℤ} (hf : ∀ i, IsAbsPosWeak (f i)) :
    IsAbsPosStrict (MvPolynomial.aeval f p) := by
  rw [isAbsPosStrict_iff_sub_one_weak] at hp ⊢
  have hsub : MvPolynomial.aeval f p - 1 = MvPolynomial.aeval f (p - 1) := by
    rw [map_sub, map_one]
  rw [hsub]
  exact hp.aeval hf

/-- Soundness of weak absolute positiveness (Contejean et al. 2005; `main.tex`, lines 236–239):
if all coefficients of `p` are non-negative, then `p(x) ≥ 0` for all `x : σ → ℕ`. -/
theorem IsAbsPosWeak.isNonnegOnNat {σ : Type*} {p : MvPolynomial σ ℤ}
    (hp : IsAbsPosWeak p) : IsNonnegOnNat p := by
  intro x
  rw [evalNat_eq_sum]
  refine Finset.sum_nonneg fun d _ ↦ mul_nonneg (hp d) ?_
  exact Finset.prod_nonneg fun i _ ↦ pow_nonneg (Int.natCast_nonneg (x i)) (d i)

/-- Soundness of strict absolute positiveness (Hong & Jakuš 1998; `main.tex`, lines 234–236):
if `p` is strictly absolutely positive, then `p(x) > 0` for all `x : σ → ℕ`. -/
theorem IsAbsPosStrict.isPosOnNat {σ : Type*} {p : MvPolynomial σ ℤ}
    (hp : IsAbsPosStrict p) : IsPosOnNat p := by
  rw [isPosOnNat_iff_sub_one_nonneg]
  rw [isAbsPosStrict_iff_sub_one_weak] at hp
  exact hp.isNonnegOnNat

/-! ### Threshold `μ` case-split transformation -/

/-- A single-variable branch choice for the threshold-`μ` case split (`main.tex`, Section 3):
either instantiate `x_i` to a constant `c ∈ {0, …, μ - 1}` or shift `x_i ↦ x_i + μ`. -/
inductive CaseChoice (μ : ℕ) : Type
  | /-- Instantiate the variable to the constant `c < μ`. -/
    const (c : Fin μ)
  | /-- Shift the variable to `x + μ`. -/
    shift
  deriving DecidableEq

/-- Canonical equivalence between `CaseChoice μ` and `Option (Fin μ)`. -/
def caseChoiceEquivOption (μ : ℕ) : CaseChoice μ ≃ Option (Fin μ) where
  toFun
    | .const c => some c
    | .shift => none
  invFun
    | some c => .const c
    | none => .shift
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance instFintypeCaseChoice (μ : ℕ) : Fintype (CaseChoice μ) :=
  Fintype.ofEquiv (Option (Fin μ)) (caseChoiceEquivOption μ).symm

/-- There are exactly `μ + 1` case-split choices per variable. -/
@[simp]
theorem card_caseChoice (μ : ℕ) : Fintype.card (CaseChoice μ) = μ + 1 := by
  rw [Fintype.card_congr (caseChoiceEquivOption μ), Fintype.card_option, Fintype.card_fin]

/-- Number of case-split branches for `n` variables and threshold `μ` is `(μ + 1) ^ n`
(`main.tex`, Section 3, lines 365–367). -/
theorem card_caseSplitBranches (n μ : ℕ) :
    Fintype.card (Fin n → CaseChoice μ) = (μ + 1) ^ n := by
  rw [Fintype.card_fun, card_caseChoice, Fintype.card_fin]

/-- The polynomial `q_i ∈ {0, …, μ - 1} ∪ {x_i + μ}` substituted for variable `i` on a branch. -/
noncomputable def caseChoicePoly {σ R : Type*} [CommSemiring R]
    (μ : ℕ) (i : σ) : CaseChoice μ → MvPolynomial σ R
  | .const c => C (c.val : R)
  | .shift => X i + C (μ : R)

@[simp]
theorem caseChoicePoly_const {σ R : Type*} [CommSemiring R]
    (μ : ℕ) (i : σ) (c : Fin μ) :
    caseChoicePoly (R := R) μ i (.const c) = C (c.val : R) := by
  rfl

@[simp]
theorem caseChoicePoly_shift {σ R : Type*} [CommSemiring R] (μ : ℕ) (i : σ) :
    caseChoicePoly (R := R) μ i .shift = X i + C (μ : R) := by
  rfl

/-- Every substitution polynomial `q_i` in the threshold-`μ` case split is weakly absolutely
positive. -/
theorem isAbsPosWeak_caseChoicePoly {σ : Type*} (μ : ℕ) (i : σ) (c : CaseChoice μ) :
    IsAbsPosWeak (caseChoicePoly (R := ℤ) μ i c) := by
  cases c with
  | const k =>
    exact isAbsPosWeak_C (Int.natCast_nonneg k.val)
  | shift =>
    exact (isAbsPosWeak_X i).add (isAbsPosWeak_C (Int.natCast_nonneg μ))

/-- The natural-number value corresponding to applying a single-variable branch choice at `x`. -/
def caseChoiceEval (μ : ℕ) (x : ℕ) : CaseChoice μ → ℕ
  | .const c => c.val
  | .shift => x + μ

@[simp]
theorem caseChoiceEval_const (μ x : ℕ) (c : Fin μ) :
    caseChoiceEval μ x (.const c) = c.val := by
  rfl

@[simp]
theorem caseChoiceEval_shift (μ x : ℕ) :
    caseChoiceEval μ x .shift = x + μ := by
  rfl

/-- The substituted branch polynomial `p(q_1, …, q_n)` associated with branch `b : σ → CaseChoice μ`
(`main.tex`, Section 3, equations (5)–(6)). -/
noncomputable def caseSplitPoly {σ R : Type*} [CommSemiring R]
    (μ : ℕ) (b : σ → CaseChoice μ) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval (fun i ↦ caseChoicePoly (R := R) μ i (b i))

/-- `caseSplitPoly` fixes every constant polynomial `C r`. -/
theorem caseSplitPoly_C {σ R : Type*} [CommSemiring R]
    (μ : ℕ) (b : σ → CaseChoice μ) (r : R) :
    caseSplitPoly (R := R) μ b (C r) = C r := by
  simp [caseSplitPoly]

@[simp]
theorem caseSplitPoly_X {σ R : Type*} [CommSemiring R]
    (μ : ℕ) (b : σ → CaseChoice μ) (i : σ) :
    caseSplitPoly (R := R) μ b (X i) = caseChoicePoly (R := R) μ i (b i) := by
  simp [caseSplitPoly]

/-- At `μ = 0`, the unique branch is `shift` on every variable and `caseSplitPoly 0 b` is the
identity. -/
theorem caseSplitPoly_zero {σ R : Type*} [CommSemiring R]
    (b : σ → CaseChoice 0) (p : MvPolynomial σ R) :
    caseSplitPoly (R := R) 0 b p = p := by
  have hb : (fun i ↦ caseChoicePoly (R := R) 0 i (b i)) = (fun i ↦ X i) := by
    funext i
    cases h : b i with
    | const c => exact Fin.elim0 c
    | shift => simp [caseChoicePoly]
  rw [caseSplitPoly, hb]
  exact DFunLike.congr_fun aeval_X_left p

/-- Evaluating `caseSplitPoly μ b p` at `x` equals evaluating `p` at the shifted/clamped
assignment `fun i ↦ caseChoiceEval μ (x i) (b i)`. -/
theorem evalNat_caseSplitPoly {σ : Type*} (μ : ℕ) (b : σ → CaseChoice μ)
    (p : MvPolynomial σ ℤ) (x : σ → ℕ) :
    evalNat (caseSplitPoly μ b p) x =
      evalNat p (fun i ↦ caseChoiceEval μ (x i) (b i)) := by
  rw [caseSplitPoly]
  refine evalNat_aeval_of_eq p _ x _ fun i ↦ ?_
  cases hbi : b i with
  | const c =>
    rw [caseChoiceEval_const, caseChoicePoly_const, evalNat_C]
  | shift =>
    rw [caseChoiceEval_shift, caseChoicePoly_shift, evalNat_add, evalNat_X, evalNat_C]
    push_cast
    rfl

/-- Mapping polynomial coefficients along any ring homomorphism commutes with `caseSplitPoly`
(used to instantiate parametric polynomials in Section 3, Steps 3–5). -/
theorem map_caseSplitPoly {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (μ : ℕ) (b : σ → CaseChoice μ) (p : MvPolynomial σ R) :
    MvPolynomial.map φ (caseSplitPoly μ b p) = caseSplitPoly μ b (MvPolynomial.map φ p) := by
  have hcomp :
      (MvPolynomial.map φ).comp (caseSplitPoly (R := R) μ b).toRingHom =
      (caseSplitPoly (R := S) μ b).toRingHom.comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [caseSplitPoly]
    · intro i
      cases hbi : b i with
      | const c =>
        simp [caseSplitPoly, hbi, caseChoicePoly]
      | shift =>
        simp [caseSplitPoly, hbi, caseChoicePoly]
  exact DFunLike.congr_fun hcomp p

/-- Exact semantic equivalence of the threshold-`μ` case split for weak inequalities
(`main.tex`, Section 3, equations (5)–(6)). -/
theorem isNonnegOnNat_iff_caseSplit {σ : Type*} (μ : ℕ) (p : MvPolynomial σ ℤ) :
    IsNonnegOnNat p ↔ ∀ b : σ → CaseChoice μ, IsNonnegOnNat (caseSplitPoly μ b p) := by
  constructor
  · intro hp b x
    rw [evalNat_caseSplitPoly]
    exact hp _
  · intro h x
    let b : σ → CaseChoice μ := fun i ↦
      if hlt : x i < μ then .const ⟨x i, hlt⟩ else .shift
    let x' : σ → ℕ := fun i ↦ x i - μ
    have hrec : (fun i ↦ caseChoiceEval μ (x' i) (b i)) = x := by
      funext i
      dsimp only [b, x']
      split_ifs with hlt
      · rfl
      · simp only [caseChoiceEval_shift]
        exact Nat.sub_add_cancel (Nat.le_of_not_lt hlt)
    have hx := h b x'
    rw [evalNat_caseSplitPoly, hrec] at hx
    exact hx

/-- Exact semantic equivalence of the threshold-`μ` case split for strict inequalities
(`main.tex`, Section 2, lines 253–255; Section 3). -/
theorem isPosOnNat_iff_caseSplit {σ : Type*} (μ : ℕ) (p : MvPolynomial σ ℤ) :
    IsPosOnNat p ↔ ∀ b : σ → CaseChoice μ, IsPosOnNat (caseSplitPoly μ b p) := by
  rw [isPosOnNat_iff_sub_one_nonneg, isNonnegOnNat_iff_caseSplit μ (p - 1)]
  constructor <;> intro h b
  · rw [isPosOnNat_iff_sub_one_nonneg]
    have hb := h b
    rwa [map_sub, map_one] at hb
  · have hb := (isPosOnNat_iff_sub_one_nonneg _).mp (h b)
    rwa [map_sub, map_one]

/-! ### Case-split absolute positiveness criterion (absolute positiveness from `μ`) -/

/-- Strict threshold-`μ` case-split absolute positiveness criterion: every branch polynomial
`caseSplitPoly μ b p` is strictly absolutely positive. -/
def IsAbsPosFromStrict {σ : Type*} (μ : ℕ) (p : MvPolynomial σ ℤ) : Prop :=
  ∀ b : σ → CaseChoice μ, IsAbsPosStrict (caseSplitPoly μ b p)

/-- Weak threshold-`μ` case-split absolute positiveness criterion: every branch polynomial
`caseSplitPoly μ b p` is weakly absolutely positive (`main.tex`, Section 3, eqs. (5)–(6)). -/
def IsAbsPosFromWeak {σ : Type*} (μ : ℕ) (p : MvPolynomial σ ℤ) : Prop :=
  ∀ b : σ → CaseChoice μ, IsAbsPosWeak (caseSplitPoly μ b p)

/-- Semantic characterization of `IsAbsPosFromStrict`. -/
theorem isAbsPosFromStrict_iff {σ : Type*} (μ : ℕ) (p : MvPolynomial σ ℤ) :
    IsAbsPosFromStrict μ p ↔ ∀ b : σ → CaseChoice μ, IsAbsPosStrict (caseSplitPoly μ b p) := by
  rfl

/-- Semantic characterization of `IsAbsPosFromWeak`. -/
theorem isAbsPosFromWeak_iff {σ : Type*} (μ : ℕ) (p : MvPolynomial σ ℤ) :
    IsAbsPosFromWeak μ p ↔ ∀ b : σ → CaseChoice μ, IsAbsPosWeak (caseSplitPoly μ b p) := by
  rfl

/-- Strict threshold-`μ` absolute positiveness implies weak threshold-`μ` absolute positiveness. -/
theorem IsAbsPosFromStrict.toWeak {σ : Type*} {μ : ℕ} {p : MvPolynomial σ ℤ}
    (hp : IsAbsPosFromStrict μ p) : IsAbsPosFromWeak μ p :=
  fun b ↦ (hp b).toWeak

/-- Strict threshold-`μ` absolute positiveness for `p` is equivalent to weak threshold-`μ`
absolute positiveness for `p - 1`. -/
theorem isAbsPosFromStrict_iff_sub_one_weak {σ : Type*} (μ : ℕ) (p : MvPolynomial σ ℤ) :
    IsAbsPosFromStrict μ p ↔ IsAbsPosFromWeak μ (p - 1) := by
  constructor <;> intro hp b
  · rw [map_sub, map_one]
    exact (isAbsPosStrict_iff_sub_one_weak _).mp (hp b)
  · rw [isAbsPosStrict_iff_sub_one_weak]
    have hb := hp b
    rwa [map_sub, map_one] at hb

/-- Soundness of the strict threshold-`μ` case-split absolute positiveness criterion. -/
theorem IsAbsPosFromStrict.isPosOnNat {σ : Type*} {μ : ℕ} {p : MvPolynomial σ ℤ}
    (hp : IsAbsPosFromStrict μ p) : IsPosOnNat p :=
  (isPosOnNat_iff_caseSplit μ p).mpr fun b ↦ (hp b).isPosOnNat

/-- Soundness of the weak threshold-`μ` case-split absolute positiveness criterion. -/
theorem IsAbsPosFromWeak.isNonnegOnNat {σ : Type*} {μ : ℕ} {p : MvPolynomial σ ℤ}
    (hp : IsAbsPosFromWeak μ p) : IsNonnegOnNat p :=
  (isNonnegOnNat_iff_caseSplit μ p).mpr fun b ↦ (hp b).isNonnegOnNat

/-- At threshold `μ = 0`, `IsAbsPosFromStrict 0` coincides with conventional strict absolute
positiveness. -/
@[simp]
theorem isAbsPosFromStrict_zero_iff {σ : Type*} (p : MvPolynomial σ ℤ) :
    IsAbsPosFromStrict 0 p ↔ IsAbsPosStrict p := by
  constructor
  · intro hp
    have h := hp (fun _ ↦ .shift)
    rwa [caseSplitPoly_zero] at h
  · intro hp b
    rwa [caseSplitPoly_zero]

/-- At threshold `μ = 0`, `IsAbsPosFromWeak 0` coincides with conventional weak absolute
positiveness. -/
@[simp]
theorem isAbsPosFromWeak_zero_iff {σ : Type*} (p : MvPolynomial σ ℤ) :
    IsAbsPosFromWeak 0 p ↔ IsAbsPosWeak p := by
  constructor
  · intro hp
    have h := hp (fun _ ↦ .shift)
    rwa [caseSplitPoly_zero] at h
  · intro hp b
    rwa [caseSplitPoly_zero]

/-- Any branch at threshold `μ₂ ≥ μ₁` factors through a branch at threshold `μ₁` followed by a
weakly absolutely positive substitution. -/
private lemma caseSplitPoly_factor_of_le {σ : Type*} {μ₁ μ₂ : ℕ} (hμ : μ₁ ≤ μ₂)
    (b₂ : σ → CaseChoice μ₂) (p : MvPolynomial σ ℤ) :
    ∃ (b₁ : σ → CaseChoice μ₁) (f : σ → MvPolynomial σ ℤ),
      (∀ i, IsAbsPosWeak (f i)) ∧
      caseSplitPoly μ₂ b₂ p = MvPolynomial.aeval f (caseSplitPoly μ₁ b₁ p) := by
  let b₁ : σ → CaseChoice μ₁ := fun i ↦
    match b₂ i with
    | .const c =>
      if hlt : c.val < μ₁ then .const ⟨c.val, hlt⟩ else .shift
    | .shift => .shift
  let f : σ → MvPolynomial σ ℤ := fun i ↦
    match b₂ i with
    | .const c =>
      if _ : c.val < μ₁ then X i else C ((c.val - μ₁ : ℕ) : ℤ)
    | .shift => X i + C ((μ₂ - μ₁ : ℕ) : ℤ)
  refine ⟨b₁, f, ?_, ?_⟩
  · intro i
    cases hbi : b₂ i with
    | const c =>
      dsimp only [f]
      rw [hbi]
      dsimp only
      split_ifs
      · exact isAbsPosWeak_X i
      · exact isAbsPosWeak_C (Int.natCast_nonneg _)
    | shift =>
      dsimp only [f]
      rw [hbi]
      exact (isAbsPosWeak_X i).add (isAbsPosWeak_C (Int.natCast_nonneg _))
  · have hcomp :
        (caseSplitPoly (R := ℤ) μ₂ b₂).toRingHom =
        (MvPolynomial.aeval f).toRingHom.comp (caseSplitPoly (R := ℤ) μ₁ b₁).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [caseSplitPoly]
      · intro i
        dsimp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
          Function.comp_apply]
        rw [caseSplitPoly_X, caseSplitPoly_X]
        cases hbi : b₂ i with
        | const c =>
          have hb1 : b₁ i = if hlt : c.val < μ₁ then .const ⟨c.val, hlt⟩ else .shift := by
            simp [b₁, hbi]
          have hfi : f i = if _ : c.val < μ₁ then X i else C ((c.val - μ₁ : ℕ) : ℤ) := by
            simp [f, hbi]
          rw [hb1]
          split_ifs with hlt
          · simp [caseChoicePoly]
          · have hge : μ₁ ≤ c.val := Nat.le_of_not_lt hlt
            simp only [caseChoicePoly_const, caseChoicePoly_shift, map_add, aeval_X, aeval_C,
              algebraMap_eq, hfi, hlt, ↓reduceDIte]
            rw [← map_add]
            congr 1
            omega
        | shift =>
          have hb1 : b₁ i = .shift := by simp [b₁, hbi]
          have hfi : f i = X i + C ((μ₂ - μ₁ : ℕ) : ℤ) := by simp [f, hbi]
          rw [hb1]
          simp only [caseChoicePoly_shift, map_add, aeval_X, aeval_C, algebraMap_eq, hfi]
          rw [add_assoc, ← map_add]
          congr 2
          omega
    exact DFunLike.congr_fun hcomp p

/-- Monotonicity of the weak case-split criterion in the threshold `μ`: increasing `μ` only
strengthens the criterion. -/
theorem IsAbsPosFromWeak.mono {σ : Type*} {μ₁ μ₂ : ℕ} (hμ : μ₁ ≤ μ₂)
    {p : MvPolynomial σ ℤ} (hp : IsAbsPosFromWeak μ₁ p) : IsAbsPosFromWeak μ₂ p := by
  intro b₂
  obtain ⟨b₁, f, hf, hfac⟩ := caseSplitPoly_factor_of_le hμ b₂ p
  rw [hfac]
  exact (hp b₁).aeval hf

/-- Monotonicity of the strict case-split criterion in the threshold `μ`: increasing `μ` only
strengthens the criterion. -/
theorem IsAbsPosFromStrict.mono {σ : Type*} {μ₁ μ₂ : ℕ} (hμ : μ₁ ≤ μ₂)
    {p : MvPolynomial σ ℤ} (hp : IsAbsPosFromStrict μ₁ p) : IsAbsPosFromStrict μ₂ p := by
  intro b₂
  obtain ⟨b₁, f, hf, hfac⟩ := caseSplitPoly_factor_of_le hμ b₂ p
  rw [hfac]
  exact (hp b₁).aeval hf

/-! ### Strict hierarchy in `μ` (`main.tex`, Section 3, lines 350–351) -/

/-- The univariate quadratic polynomial `1 + (x - k)^2` over `ℤ`, which requires threshold
`μ ≥ k` for the case-split absolute positiveness criterion. -/
noncomputable def shiftedSquarePoly (k : ℕ) : MvPolynomial Unit ℤ :=
  1 + (X () - C (k : ℤ)) ^ 2

/-- For every `k : ℕ`, `shiftedSquarePoly k` satisfies the strict case-split criterion at
threshold `μ = k`. -/
theorem isAbsPosFromStrict_shiftedSquarePoly (k : ℕ) :
    IsAbsPosFromStrict k (shiftedSquarePoly k) := by
  intro b
  cases hb : b () with
  | const c =>
    have hpoly :
        caseSplitPoly k b (shiftedSquarePoly k) =
          C (1 + ((c.val : ℤ) - (k : ℤ)) ^ 2) := by
      simp [shiftedSquarePoly, caseSplitPoly, caseChoicePoly, hb]
    rw [hpoly]
    apply isAbsPosStrict_C
    positivity
  | shift =>
    have hpoly :
        caseSplitPoly k b (shiftedSquarePoly k) = 1 + (X () : MvPolynomial Unit ℤ) ^ 2 := by
      simp [shiftedSquarePoly, caseSplitPoly, caseChoicePoly, hb]
    rw [hpoly]
    exact isAbsPosStrict_one.add_weak ((isAbsPosWeak_X ()).pow 2)

/-- For every `μ < k`, `shiftedSquarePoly k` fails even the weak case-split criterion at
threshold `μ`, because its shift branch has linear coefficient `-2 * (k - μ) < 0`. -/
theorem not_isAbsPosFromWeak_shiftedSquarePoly_of_lt {k μ : ℕ} (hμ : μ < k) :
    ¬ IsAbsPosFromWeak μ (shiftedSquarePoly k) := by
  intro h
  have hshift := h (fun _ ↦ .shift) (Finsupp.single () 1)
  have hpoly :
      caseSplitPoly μ (fun _ ↦ .shift) (shiftedSquarePoly k) =
        C (1 + ((μ : ℤ) - (k : ℤ)) ^ 2) +
          C (2 * ((μ : ℤ) - (k : ℤ))) * X () +
          (X () : MvPolynomial Unit ℤ) ^ 2 := by
    simp only [shiftedSquarePoly, map_add, map_one, map_pow, map_sub, caseSplitPoly_X,
      caseChoicePoly_shift, caseSplitPoly_C, map_mul, map_ofNat]
    ring
  rw [hpoly] at hshift
  have hcoeff :
      (C (1 + ((μ : ℤ) - (k : ℤ)) ^ 2) +
          C (2 * ((μ : ℤ) - (k : ℤ))) * X () +
          (X () : MvPolynomial Unit ℤ) ^ 2).coeff (Finsupp.single () 1) =
      2 * ((μ : ℤ) - (k : ℤ)) := by
    have h1 : (C (1 + ((μ : ℤ) - (k : ℤ)) ^ 2) :
        MvPolynomial Unit ℤ).coeff (Finsupp.single () 1) = 0 := by
      apply coeff_C_of_ne_zero
      intro heq
      have := congrArg (fun f : Unit →₀ ℕ ↦ f ()) heq
      simp at this
    have h2 :
        (C (2 * ((μ : ℤ) - (k : ℤ))) * (X () : MvPolynomial Unit ℤ)).coeff (Finsupp.single () 1) =
        2 * ((μ : ℤ) - (k : ℤ)) := by
      rw [coeff_C_mul, coeff_X_same, mul_one]
    have h3 : ((X () : MvPolynomial Unit ℤ) ^ 2).coeff (Finsupp.single () 1) = 0 := by
      rw [coeff_X_pow]
      have hne : Finsupp.single () 2 ≠ Finsupp.single () 1 := by
        intro heq
        have := congrArg (fun f : Unit →₀ ℕ ↦ f ()) heq
        simp at this
      simp [hne]
    have hadd :
        (C (1 + ((μ : ℤ) - (k : ℤ)) ^ 2) +
            C (2 * ((μ : ℤ) - (k : ℤ))) * X () +
            (X () : MvPolynomial Unit ℤ) ^ 2).coeff (Finsupp.single () 1) =
          (C (1 + ((μ : ℤ) - (k : ℤ)) ^ 2) : MvPolynomial Unit ℤ).coeff (Finsupp.single () 1) +
            (C (2 * ((μ : ℤ) - (k : ℤ))) * (X () : MvPolynomial Unit ℤ)).coeff
              (Finsupp.single () 1) +
            ((X () : MvPolynomial Unit ℤ) ^ 2).coeff (Finsupp.single () 1) := by
      simp
    rw [hadd, h1, h2, h3]
    ring
  rw [hcoeff] at hshift
  omega

/-- Concrete witness that threshold `μ = 1` is not sufficient in general (`main.tex`, Section 3,
lines 350–351): `p(x) = 1 + (x - 2)^2` is positive on `ℕ` and satisfies the criterion at `μ = 2`
but not at `μ = 1`. -/
theorem threshold_one_insufficient :
    ∃ p : MvPolynomial Unit ℤ,
      IsPosOnNat p ∧ ¬ IsAbsPosFromStrict 1 p ∧ IsAbsPosFromStrict 2 p := by
  refine ⟨shiftedSquarePoly 2, ?_, ?_, isAbsPosFromStrict_shiftedSquarePoly 2⟩
  · exact (isAbsPosFromStrict_shiftedSquarePoly 2).isPosOnNat
  · intro h1
    exact not_isAbsPosFromWeak_shiftedSquarePoly_of_lt (by omega : 1 < 2) h1.toWeak

/-! ### Parametric polynomial constraint soundness (`main.tex`, Section 3, Steps 3–5) -/

/-- Soundness of the threshold-`μ` case-split quantifier elimination on parametric polynomials
for weak constraints (`main.tex`, Section 3, Steps 3–5): if a parameter valuation `θ : α → ℤ`
makes every coefficient of every branch polynomial `caseSplitPoly μ b P` non-negative, then the
instantiated polynomial is universally non-negative over `ℕ`. -/
theorem parametric_caseSplit_sound_weak {σ α : Type*} (μ : ℕ)
    (P : MvPolynomial σ (MvPolynomial α ℤ)) (θ : α → ℤ)
    (hθ : ∀ (b : σ → CaseChoice μ) (d : σ →₀ ℕ),
      0 ≤ MvPolynomial.eval θ ((caseSplitPoly μ b P).coeff d)) :
    IsNonnegOnNat (MvPolynomial.map (MvPolynomial.eval θ) P) := by
  apply IsAbsPosFromWeak.isNonnegOnNat (μ := μ)
  intro b d
  rw [← map_caseSplitPoly, coeff_map]
  exact hθ b d

/-- Soundness of the threshold-`μ` case-split quantifier elimination on parametric polynomials
for strict constraints (`main.tex`, Section 3, Steps 3–5). -/
theorem parametric_caseSplit_sound_strict {σ α : Type*} (μ : ℕ)
    (P : MvPolynomial σ (MvPolynomial α ℤ)) (θ : α → ℤ)
    (hθ0 : ∀ b : σ → CaseChoice μ,
      0 < MvPolynomial.eval θ ((caseSplitPoly μ b P).coeff 0))
    (hθ : ∀ (b : σ → CaseChoice μ) (d : σ →₀ ℕ), d ≠ 0 →
      0 ≤ MvPolynomial.eval θ ((caseSplitPoly μ b P).coeff d)) :
    IsPosOnNat (MvPolynomial.map (MvPolynomial.eval θ) P) := by
  apply IsAbsPosFromStrict.isPosOnNat (μ := μ)
  intro b
  refine ⟨?_, ?_⟩
  · rw [← map_caseSplitPoly, coeff_map]
    exact hθ0 b
  · intro d hd
    rw [← map_caseSplitPoly, coeff_map]
    exact hθ b d hd

end Papers.arxiv_2606_30127
