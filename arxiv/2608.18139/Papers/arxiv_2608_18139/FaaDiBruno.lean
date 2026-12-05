module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Kafando, Jean Kaboré, Ibrahim
   Nonkané, "Differential Operators on $G(r,n)$-Invariant Functions", arXiv:2608.18139,
   https://arxiv.org/abs/2608.18139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2608_18139.TransferPrinciple

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Iterated Partial Derivatives and Faà di Bruno Structure Formulas for $x \mapsto x^r$

This module develops the Faà di Bruno structure theory for raw partial derivatives of composed
functions $\phi(x) = \eta(x_1^r, \dots, x_n^r)$ from Sections 7.4 and 8.1 of `arXiv:2608.18139`.

## Main declarations

- `iteratedPartialDeriv`, `iteratedPartialDeriv_eq_iteratedDeriv`: iterated coordinate partial
  derivatives $\partial_{x_i}^d f(x)$ and their reduction to one-variable `iteratedDeriv`.
- `partialDeriv_comm`, `iteratedPartialDeriv_comm`, `mixedOp`: commutation of coordinate partial
  derivatives on open sets and iterated mixed partial derivatives.
- `kappa`, `kappa_eq_zero_of_lt`, `kappa_eq_zero_of_gt`, `kappa_self`, `kappa_one_left`,
  `kappa_r_eq_one`, `kappa_col_one`: recursive structure constants $\kappa_{d,j}$.
- `faa_di_bruno_pow_oneVar`, `faa_di_bruno_pow_slice`: one-variable and coordinate-slice Faà di
  Bruno structure formulas.
- `faa_di_bruno_pow_mixed`: multivariable mixed Faà di Bruno structure formula.
- `kappa_closed_formula`, `kappa_eq_factorial_mul_ordBellPoly`: closed binomial formula and
  partial ordinary Bell polynomial expression for $\kappa_{d,j}$.

## Source correspondence

- `manuscript.tex` (`arXiv:2608.18139`):
  - Section 7.4 (`\label{lem:faadibruno}`): `faa_di_bruno_pow_oneVar`, `faa_di_bruno_pow_slice`,
    `kappa`, `kappa_eq_zero_of_lt`, `kappa_self`.
  - Section 7.4 (`\label{prop:faadibruno-mixed}`): `faa_di_bruno_pow_mixed`.
  - Section 8.1 (`\label{prop:kappa-closed}`): `kappa_closed_formula`,
    `kappa_eq_factorial_mul_ordBellPoly`, `kappa_col_one`, `kappa_r_eq_one`.
-/

@[expose] public section

namespace Papers.arxiv_2608_18139

section IteratedPartialDerivatives

/-- The $d$-th iterated coordinate partial derivative $\partial_{x_i}^d f(x)$ on functions
$\mathbb{C}^n \to \mathbb{C}$. -/
noncomputable def iteratedPartialDeriv {n : ℕ} (i : Fin n) (d : ℕ) (f : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) : ℂ :=
  ((partialDeriv i)^[d]) f x

theorem iteratedPartialDeriv_def {n : ℕ} (i : Fin n) (d : ℕ) (f : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) :
    iteratedPartialDeriv i d f x = ((partialDeriv i)^[d]) f x := rfl

@[simp] theorem iteratedPartialDeriv_zero {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) : iteratedPartialDeriv i 0 f x = f x := rfl

@[simp] theorem iteratedPartialDeriv_one {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) : iteratedPartialDeriv i 1 f x = partialDeriv i f x := rfl

theorem iteratedPartialDeriv_succ {n : ℕ} (i : Fin n) (d : ℕ) (f : (Fin n → ℂ) → ℂ) :
    iteratedPartialDeriv i (d + 1) f = partialDeriv i (iteratedPartialDeriv i d f) :=
  funext fun x ↦ congrFun (Function.iterate_succ_apply' (partialDeriv i) d f) x

theorem iteratedPartialDeriv_succ' {n : ℕ} (i : Fin n) (d : ℕ) (f : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) :
    iteratedPartialDeriv i (d + 1) f x = iteratedPartialDeriv i d (partialDeriv i f) x := by
  simp only [iteratedPartialDeriv, Function.iterate_succ_apply]

/-- Unconditional reduction of iterated coordinate partial derivatives to one-variable
`iteratedDeriv` along the $i$-th coordinate slice. -/
theorem iteratedPartialDeriv_eq_iteratedDeriv {n : ℕ} (i : Fin n) (d : ℕ)
    (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    iteratedPartialDeriv i d f x =
      iteratedDeriv d (fun t ↦ f (Function.update x i t)) (x i) := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [iteratedPartialDeriv_succ, partialDeriv_def, iteratedDeriv_succ]
    refine congrArg (fun g ↦ deriv g (x i)) (funext fun t ↦ ?_)
    have hpt := ih (Function.update x i t)
    simpa only [Function.update_self, Function.update_idem] using hpt

private lemma continuousAt_update {n : ℕ} (x : Fin n → ℂ) (i : Fin n) (t : ℂ) :
    ContinuousAt (Function.update x i) t := by
  classical
  refine continuousAt_pi.mpr fun j ↦ ?_
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]; exact continuousAt_id
  · simp [hj, continuousAt_const]

/-- If `f` agrees with `g` on a neighborhood of `x`, then their $d$-th $i$-th partial derivatives
at `x` coincide. -/
theorem iteratedPartialDeriv_congr_nhds {n : ℕ} (i : Fin n) (d : ℕ) {f g : (Fin n → ℂ) → ℂ}
    {x : Fin n → ℂ} (h : f =ᶠ[nhds x] g) :
    iteratedPartialDeriv i d f x = iteratedPartialDeriv i d g x := by
  rw [iteratedPartialDeriv_eq_iteratedDeriv, iteratedPartialDeriv_eq_iteratedDeriv]
  refine Filter.EventuallyEq.iteratedDeriv_eq d ?_
  have hup : Function.update x i (x i) = x := Function.update_eq_self i x
  exact (continuousAt_update x i (x i)).tendsto.eventually (by rwa [hup])

/-- Coordinate partial derivatives preserve complex differentiability on open sets. -/
theorem differentiableOn_partialDeriv {n : ℕ} (i : Fin n) {f : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (partialDeriv i f) U := fun y hy ↦ by
  have hfd := ((hf.analyticOnNhd_of_finiteDimensional hU).fderiv y hy).differentiableAt
  have hev : partialDeriv i f =ᶠ[nhds y] fun z ↦ fderiv ℂ f z (Pi.single i 1) :=
    Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦
      partialDeriv_eq_fderiv i (hf.differentiableAt (hU.mem_nhds hz))
  exact ((hfd.clm_apply (differentiableAt_const (Pi.single i (1 : ℂ)))).congr_of_eventuallyEq
    hev).differentiableWithinAt

/-- Iterated coordinate partial derivatives preserve complex differentiability on open sets. -/
theorem differentiableOn_iteratedPartialDeriv {n : ℕ} (i : Fin n) (d : ℕ)
    {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (iteratedPartialDeriv i d f) U := by
  induction d with
  | zero => exact hf
  | succ d ih => rw [iteratedPartialDeriv_succ]; exact differentiableOn_partialDeriv i hU ih

private lemma partialDeriv_partialDeriv_eq_fderiv_twice {n : ℕ} (i j : Fin n)
    {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {x : Fin n → ℂ} (hx : x ∈ U) :
    partialDeriv j (partialDeriv i f) x =
      fderiv ℂ (fderiv ℂ f) x (Pi.single j 1) (Pi.single i 1) := by
  rw [partialDeriv_eq_fderiv j
    ((differentiableOn_partialDeriv i hU hf).differentiableAt (hU.mem_nhds hx))]
  have hev : partialDeriv i f =ᶠ[nhds x] fun z ↦ fderiv ℂ f z (Pi.single i 1) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦
      partialDeriv_eq_fderiv i (hf.differentiableAt (hU.mem_nhds hz))
  have hfd := ((hf.analyticOnNhd_of_finiteDimensional hU).fderiv x hx).differentiableAt
  rw [(((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).hasFDerivAt.comp x
    hfd.hasFDerivAt).congr_of_eventuallyEq hev).fderiv]; rfl

/-- Mixed coordinate partial derivatives commute for holomorphic functions on open sets. -/
theorem partialDeriv_comm {n : ℕ} (i j : Fin n) {f : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {x : Fin n → ℂ} (hx : x ∈ U) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  rw [partialDeriv_partialDeriv_eq_fderiv_twice j i hU hf hx,
    partialDeriv_partialDeriv_eq_fderiv_twice i j hU hf hx]
  have hf_ev : ∀ᶠ y in nhds x, HasFDerivAt f (fderiv ℂ f y) y :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦
      (hf.differentiableAt (hU.mem_nhds hy)).hasFDerivAt
  have hfd := ((hf.analyticOnNhd_of_finiteDimensional hU).fderiv x hx).differentiableAt
  exact second_derivative_symmetric_of_eventually hf_ev hfd.hasFDerivAt
    (Pi.single i 1) (Pi.single j 1)

private lemma partialDeriv_iteratedPartialDeriv_comm {n : ℕ} (i j : Fin n) (e : ℕ)
    {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {x : Fin n → ℂ} (hx : x ∈ U) :
    partialDeriv i (iteratedPartialDeriv j e f) x =
      iteratedPartialDeriv j e (partialDeriv i f) x := by
  induction e generalizing x with
  | zero => rfl
  | succ e ih =>
    rw [iteratedPartialDeriv_succ, iteratedPartialDeriv_succ]
    have heq : partialDeriv i (iteratedPartialDeriv j e f) =ᶠ[nhds x]
        iteratedPartialDeriv j e (partialDeriv i f) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun _ hy ↦ ih hy
    rw [partialDeriv_comm i j hU (differentiableOn_iteratedPartialDeriv j e hU hf) hx]
    exact partialDeriv_congr_nhds j heq

/-- Iterated coordinate partial derivatives commute for holomorphic functions on open sets. -/
theorem iteratedPartialDeriv_comm {n : ℕ} (i j : Fin n) (d e : ℕ) {f : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {x : Fin n → ℂ} (hx : x ∈ U) :
    iteratedPartialDeriv i d (iteratedPartialDeriv j e f) x =
      iteratedPartialDeriv j e (iteratedPartialDeriv i d f) x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [iteratedPartialDeriv_succ]
    have heq : iteratedPartialDeriv i d (iteratedPartialDeriv j e f) =ᶠ[nhds x]
        iteratedPartialDeriv j e (iteratedPartialDeriv i d f) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun _ hy ↦ ih hy
    rw [partialDeriv_congr_nhds i heq,
      partialDeriv_iteratedPartialDeriv_comm i j e hU
        (differentiableOn_iteratedPartialDeriv i d hU hf) hx,
      ← iteratedPartialDeriv_succ]

end IteratedPartialDerivatives

section KappaConstants

/-- Structure constants $\kappa_{d,j}$ for the $r$-th power Faà di Bruno formula
(`kappa r d j`). -/
def kappa (r : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | d + 1, j + 1 =>
    if d + 1 ≤ (j + 1) * r then
      ((j + 1) * r - d) * kappa r d (j + 1) + r * kappa r d j
    else 0

@[simp] theorem kappa_zero_zero (r : ℕ) : kappa r 0 0 = 1 := rfl
@[simp] theorem kappa_zero_succ (r j : ℕ) : kappa r 0 (j + 1) = 0 := rfl
@[simp] theorem kappa_succ_zero (r d : ℕ) : kappa r (d + 1) 0 = 0 := rfl

theorem kappa_succ_succ (r d j : ℕ) :
    kappa r (d + 1) (j + 1) =
      if d + 1 ≤ (j + 1) * r then
        ((j + 1) * r - d) * kappa r d (j + 1) + r * kappa r d j
      else 0 := rfl

theorem kappa_def (r d j : ℕ) :
    kappa r d j = match d, j with
      | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
      | d' + 1, j' + 1 => if d' + 1 ≤ (j' + 1) * r then
          ((j' + 1) * r - d') * kappa r d' (j' + 1) + r * kappa r d' j' else 0 := by
  cases d <;> cases j <;> rfl

theorem kappa_succ_succ_of_le {r d j : ℕ} (h : d + 1 ≤ (j + 1) * r) :
    kappa r (d + 1) (j + 1) = ((j + 1) * r - d) * kappa r d (j + 1) + r * kappa r d j := by
  simp [kappa_succ_succ, h]

/-- Vanishing below the threshold $j r < d$: $\kappa_{d,j} = 0$ whenever $j r < d$. -/
theorem kappa_eq_zero_of_lt {r d j : ℕ} (h : j * r < d) : kappa r d j = 0 := by
  cases d with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ d => cases j with
    | zero => exact kappa_succ_zero r d
    | succ j => simp [kappa_succ_succ, show ¬ d + 1 ≤ (j + 1) * r by omega]

/-- Vanishing above the diagonal $d < j$: $\kappa_{d,j} = 0$ whenever $d < j$. -/
theorem kappa_eq_zero_of_gt {r d j : ℕ} (h : d < j) : kappa r d j = 0 := by
  induction d generalizing j with
  | zero => cases j with | zero => omega | succ j => exact kappa_zero_succ r j
  | succ d ih => cases j with
    | zero => omega
    | succ j =>
      rw [kappa_succ_succ]
      split_ifs
      · rw [ih (by omega), ih (by omega), mul_zero, mul_zero, add_zero]
      · rfl

/-- Diagonal evaluation $\kappa_{d,d} = r^d$. -/
theorem kappa_self (r d : ℕ) : kappa r d d = r ^ d := by
  induction d with
  | zero => simp
  | succ d ih => cases r with
    | zero => simp [kappa_succ_succ]
    | succ r =>
      have hle : d + 1 ≤ (d + 1) * (r + 1) := Nat.le_mul_of_pos_right (d + 1) (Nat.succ_pos r)
      rw [kappa_succ_succ_of_le hle, kappa_eq_zero_of_gt (Nat.lt_succ_self d), mul_zero, zero_add,
        ih, pow_succ']

/-- First-order diagonal value $\kappa_{1,1} = r$. -/
theorem kappa_one_left (r : ℕ) : kappa r 1 1 = r := by simpa using kappa_self r 1

/-- When $r = 1$, $\kappa_{d,j} = \delta_{d,j}$. -/
theorem kappa_r_eq_one (d j : ℕ) : kappa 1 d j = if d = j then 1 else 0 := by
  induction d generalizing j with
  | zero => cases j <;> simp
  | succ d ih => cases j with
    | zero => simp
    | succ j =>
      rw [kappa_succ_succ, mul_one]
      by_cases hle : d + 1 ≤ j + 1
      · simp only [hle, ↓reduceIte, ih j, ih (j + 1)]
        by_cases hd : d = j <;> simp [hd, show d ≠ j + 1 by omega]
      · have hne : d + 1 ≠ j + 1 := by omega
        simp only [hle, hne, ↓reduceIte]

/-- First-column formula $\kappa_{d,1} = d! \binom{r}{d}$ for $d \ge 1$. -/
theorem kappa_col_one {r d : ℕ} (hd : 1 ≤ d) : kappa r d 1 = d.factorial * r.choose d := by
  induction d, hd using Nat.le_induction with
  | base => simp [kappa_one_left]
  | succ d hd ih =>
    rw [kappa_succ_succ]
    split_ifs with hle
    · have hk0 : kappa r d 0 = 0 := by rw [← Nat.sub_add_cancel hd]; exact kappa_succ_zero r (d - 1)
      rw [Nat.zero_add, one_mul, hk0, mul_zero, add_zero, ih, Nat.factorial_succ]
      have hch := Nat.choose_succ_right_eq r d
      calc (r - d) * (d.factorial * r.choose d)
          = d.factorial * (r.choose d * (r - d)) := by ring
        _ = d.factorial * (r.choose (d + 1) * (d + 1)) := by rw [hch]
        _ = (d + 1) * d.factorial * r.choose (d + 1) := by ring
    · have hlt : r < d + 1 := by simp only [Nat.zero_add, one_mul] at hle; omega
      rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]

end KappaConstants

section FaaDiBrunoOneVarAndSlice

private lemma differentiableOn_iteratedDeriv_of_isOpen {η : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hη : DifferentiableOn ℂ η V) (m : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv m η) V :=
  ((hη.contDiffOn (n := (⊤ : WithTop ℕ∞)) hV).differentiableOn_iteratedDerivWithin
    (WithTop.coe_lt_top (m : ℕ∞)) hV.uniqueDiffOn).congr fun _ hy ↦
      (iteratedDerivWithin_of_isOpen hV hy).symm

/-- One-variable Faà di Bruno structure formula: for $r \ge 1$, $d \ge 1$, and $\eta$ holomorphic
on an open set $V$ containing $x_0^r$,
$\partial_x^d [\eta(x^r)]_{x=x_0} = \sum_{j=1}^d \kappa_{d,j} x_0^{jr - d} \eta^{(j)}(x_0^r)$,
where terms with $jr < d$ vanish. -/
theorem faa_di_bruno_pow_oneVar {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) {η : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hη : DifferentiableOn ℂ η V) {x₀ : ℂ} (hx₀ : x₀ ^ r ∈ V) :
    iteratedDeriv d (fun x ↦ η (x ^ r)) x₀ =
      ∑ j ∈ Finset.Icc 1 d,
        if d ≤ j * r then (kappa r d j : ℂ) * x₀ ^ (j * r - d) * iteratedDeriv j η (x₀ ^ r)
        else 0 := by
  induction d, hd using Nat.le_induction generalizing x₀ with
  | base =>
    rw [iteratedDeriv_one, Finset.Icc_self, Finset.sum_singleton]
    simp only [one_mul, show 1 ≤ r by omega, ↓reduceIte, kappa_one_left, iteratedDeriv_one]
    have hcomp : HasDerivAt (fun x ↦ η (x ^ r)) (deriv η (x₀ ^ r) * ((r : ℂ) * x₀ ^ (r - 1)))
        x₀ := (hη.differentiableAt (hV.mem_nhds hx₀)).hasDerivAt.comp x₀ (hasDerivAt_pow r x₀)
    rw [hcomp.deriv]; ring
  | succ d hd ih =>
    let rhs : ℕ → ℂ → ℂ := fun k x ↦ ∑ j ∈ Finset.Icc 1 k,
      if k ≤ j * r then (kappa r k j : ℂ) * x ^ (j * r - k) * iteratedDeriv j η (x ^ r) else 0
    have hev : iteratedDeriv d (fun x ↦ η (x ^ r)) =ᶠ[nhds x₀] rhs d :=
      Filter.eventually_of_mem ((hV.preimage (continuous_pow r)).mem_nhds hx₀) fun _ hx ↦ ih hx
    rw [iteratedDeriv_succ, hev.deriv_eq]
    let A : ℕ → ℂ := fun j ↦ if d + 1 ≤ j * r then
      ((j * r - d : ℕ) : ℂ) * (kappa r d j : ℂ) *
        x₀ ^ (j * r - (d + 1)) * iteratedDeriv j η (x₀ ^ r) else 0
    let B : ℕ → ℂ := fun j ↦ if d ≤ j * r then
      (r : ℂ) * (kappa r d j : ℂ) *
        x₀ ^ ((j + 1) * r - (d + 1)) * iteratedDeriv (j + 1) η (x₀ ^ r) else 0
    have hterm_deriv : ∀ j ∈ Finset.Icc 1 d, HasDerivAt
        (fun x ↦ if d ≤ j * r then
          (kappa r d j : ℂ) * x ^ (j * r - d) * iteratedDeriv j η (x ^ r) else 0)
        (A j + B j) x₀ := by
      intro j _
      by_cases hle : d ≤ j * r
      · simp only [hle, ↓reduceIte]
        have hcomp_eta : HasDerivAt (fun x ↦ iteratedDeriv j η (x ^ r))
            (iteratedDeriv (j + 1) η (x₀ ^ r) * ((r : ℂ) * x₀ ^ (r - 1))) x₀ := by
          have h := ((differentiableOn_iteratedDeriv_of_isOpen hV hη j).differentiableAt
            (hV.mem_nhds hx₀)).hasDerivAt.comp x₀ (hasDerivAt_pow r x₀)
          rwa [← iteratedDeriv_succ] at h
        have hB : (kappa r d j : ℂ) * (x₀ ^ (j * r - d) *
            (iteratedDeriv (j + 1) η (x₀ ^ r) * ((r : ℂ) * x₀ ^ (r - 1)))) = B j := by
          simp only [B, hle, ↓reduceIte]
          rw [show (r : ℂ) * (kappa r d j : ℂ) * x₀ ^ ((j + 1) * r - (d + 1)) *
              iteratedDeriv (j + 1) η (x₀ ^ r) = (kappa r d j : ℂ) *
              (x₀ ^ ((j + 1) * r - (d + 1)) * (iteratedDeriv (j + 1) η (x₀ ^ r) * r)) by ring,
            ← show j * r - d + (r - 1) = (j + 1) * r - (d + 1) by rw [Nat.add_mul, one_mul]; omega,
            pow_add]
          ring
        have hA : (kappa r d j : ℂ) * (((j * r - d : ℕ) : ℂ) * x₀ ^ (j * r - d - 1) *
            iteratedDeriv j η (x₀ ^ r)) = A j := by
          by_cases hle1 : d + 1 ≤ j * r
          · simp only [A, hle1, ↓reduceIte, show j * r - d - 1 = j * r - (d + 1) by omega]; ring
          · simp only [A, hle1, ↓reduceIte, show j * r - d = 0 by omega, Nat.cast_zero,
              zero_mul, mul_zero]
        have hprod := ((hasDerivAt_pow (j * r - d) x₀).mul hcomp_eta).const_mul (kappa r d j : ℂ)
        simpa only [Pi.mul_apply, mul_assoc] using hprod.congr_deriv (by rw [mul_add, hA, hB])
      · simp only [hle, ↓reduceIte, A, B, show ¬ d + 1 ≤ j * r by omega, add_zero]
        exact hasDerivAt_const x₀ 0
    rw [(HasDerivAt.fun_sum hterm_deriv).deriv, Finset.sum_add_distrib]
    have hA_ext : ∑ j ∈ Finset.Icc 1 d, A j = ∑ j ∈ Finset.Icc 1 (d + 1), A j := by
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hAd1 : A (d + 1) = 0 := by
        dsimp only [A]; split_ifs <;> simp [kappa_eq_zero_of_gt (Nat.lt_succ_self d)]
      rw [hAd1, add_zero]
    have hB_ext : ∑ j ∈ Finset.Icc 1 d, B j = ∑ j ∈ Finset.Icc 1 (d + 1), B (j - 1) := by
      have hIcc : Finset.Icc 1 (d + 1) = insert 1 (Finset.Icc 2 (d + 1)) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hB0 : B 0 = 0 := by dsimp only [B]; rw [zero_mul]; simp [show ¬ d ≤ 0 by omega]
      rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, hB0, zero_add]
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_Icc] at hj; omega,
          by simp only [Finset.mem_Icc] at hj; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_Icc] at hj; omega,
          by simp only [Finset.mem_Icc] at hj; omega⟩,
          by simp only [Finset.mem_Icc] at hj; omega⟩)
        (fun _ _ ↦ by simp)
    rw [hA_ext, hB_ext, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hj).1
    rw [Nat.add_sub_cancel]
    by_cases hle1 : d + 1 ≤ (j' + 1) * r
    · simp only [hle1, ↓reduceIte, A]
      have hB_val : B j' = (r : ℂ) * (kappa r d j' : ℂ) *
          x₀ ^ ((j' + 1) * r - (d + 1)) * iteratedDeriv (j' + 1) η (x₀ ^ r) := by
        by_cases hlej : d ≤ j' * r
        · simp only [B, hlej, ↓reduceIte]
        · have hk0 : kappa r d j' = 0 := kappa_eq_zero_of_lt (lt_of_not_ge hlej)
          simp only [B, hlej, ↓reduceIte, hk0, Nat.cast_zero, mul_zero, zero_mul]
      rw [hB_val, kappa_succ_succ_of_le hle1]; push_cast; ring
    · have hle0 : ¬ d ≤ j' * r := fun h ↦ hle1 (by nlinarith [hr])
      simp only [hle1, hle0, ↓reduceIte, A, B, add_zero]

/-- Coordinate-slice Faà di Bruno structure formula: for $r \ge 1$, $d \ge 1$, and
$\eta : \mathbb{C}^n \to \mathbb{C}$ holomorphic on an open set $V$ containing $(x_0)^r$,
$\partial_{x_i}^d [\eta(x^r)]_{x=x_0} = \sum_{j=1}^d \kappa_{d,j} (x_{0,i})^{jr - d}
(\partial_{y_i}^j \eta)((x_0)^r)$, where terms with $jr < d$ vanish. -/
theorem faa_di_bruno_pow_slice {r n d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (i : Fin n)
    {η : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)} (hV : IsOpen V)
    (hη : DifferentiableOn ℂ η V) {x₀ : Fin n → ℂ} (hx₀ : powVec r x₀ ∈ V) :
    iteratedPartialDeriv i d (fun x ↦ η (powVec r x)) x₀ =
      ∑ j ∈ Finset.Icc 1 d,
        if d ≤ j * r then
          (kappa r d j : ℂ) * (x₀ i) ^ (j * r - d) * iteratedPartialDeriv i j η (powVec r x₀)
        else 0 := by
  classical
  let g : ℂ → ℂ := fun u ↦ η (Function.update (powVec r x₀) i u)
  let W : Set ℂ := Function.update (powVec r x₀) i ⁻¹' V
  have hW_open : IsOpen W :=
    hV.preimage (continuous_iff_continuousAt.mpr fun t ↦ continuousAt_update (powVec r x₀) i t)
  have hdiff_up : Differentiable ℂ (Function.update (powVec r x₀) i) := fun _ ↦
    differentiableAt_pi.mpr fun k ↦ by
      by_cases hk : k = i
      · subst hk; simpa only [Function.update_self] using differentiableAt_fun_id
      · simp only [Function.update_of_ne hk]; exact differentiableAt_const _
  have hg_diff : DifferentiableOn ℂ g W := hη.comp hdiff_up.differentiableOn fun _ ht ↦ ht
  have hx₀W : (x₀ i) ^ r ∈ W := by
    change Function.update (powVec r x₀) i ((x₀ i) ^ r) ∈ V
    rwa [show Function.update (powVec r x₀) i ((x₀ i) ^ r) = powVec r x₀ by
      ext k; by_cases hk : k = i <;> simp [hk, powVec_apply]]
  have hline : (fun t ↦ η (powVec r (Function.update x₀ i t))) = fun t ↦ g (t ^ r) := by
    ext t; dsimp only [g]; congr 1; ext k; by_cases hk : k = i <;> simp [hk, powVec_apply]
  rw [iteratedPartialDeriv_eq_iteratedDeriv, hline,
    faa_di_bruno_pow_oneVar hr hd hW_open hg_diff hx₀W]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · congr 1; rw [iteratedPartialDeriv_eq_iteratedDeriv, powVec_apply]
  · rfl

end FaaDiBrunoOneVarAndSlice

section FaaDiBrunoMixed

/-- Composition of iterated coordinate partial derivatives
$\partial_{x_{i_{p-1}}}^{d_{p-1}} \circ \cdots \circ \partial_{x_{i_0}}^{d_0} f(x)$. -/
noncomputable def mixedOp {n : ℕ} :
    ∀ {p : ℕ}, (Fin p → Fin n) → (Fin p → ℕ) → ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ
  | 0, _, _, f, x => f x
  | p + 1, idx, d, f, x =>
      iteratedPartialDeriv (idx (Fin.last p)) (d (Fin.last p))
        (mixedOp (idx ∘ Fin.castSucc) (d ∘ Fin.castSucc) f) x

@[simp] theorem mixedOp_zero {n : ℕ} (idx : Fin 0 → Fin n) (d : Fin 0 → ℕ)
    (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) : mixedOp idx d f x = f x := rfl

theorem mixedOp_succ_last {n p : ℕ} (idx : Fin (p + 1) → Fin n) (d : Fin (p + 1) → ℕ)
    (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    mixedOp idx d f x = iteratedPartialDeriv (idx (Fin.last p)) (d (Fin.last p))
      (mixedOp (idx ∘ Fin.castSucc) (d ∘ Fin.castSucc) f) x := rfl

@[simp] theorem mixedOp_one {n : ℕ} (idx : Fin 1 → Fin n) (d : Fin 1 → ℕ)
    (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    mixedOp idx d f x = iteratedPartialDeriv (idx 0) (d 0) f x := rfl

/-- `mixedOp` preserves complex differentiability on open sets. -/
theorem differentiableOn_mixedOp {n p : ℕ} (idx : Fin p → Fin n) (d : Fin p → ℕ)
    {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (mixedOp idx d f) U := by
  induction p with
  | zero => exact hf
  | succ p ih =>
    exact differentiableOn_iteratedPartialDeriv _ _ hU
      (ih (idx ∘ Fin.castSucc) (d ∘ Fin.castSucc))

/-- For holomorphic functions on an open set, `mixedOp` can also peel off index `0` on the
outside. -/
theorem mixedOp_succ_zero {n p : ℕ} (idx : Fin (p + 1) → Fin n) (d : Fin (p + 1) → ℕ)
    {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {x : Fin n → ℂ} (hx : x ∈ U) :
    mixedOp idx d f x =
      iteratedPartialDeriv (idx 0) (d 0) (mixedOp (idx ∘ Fin.succ) (d ∘ Fin.succ) f) x := by
  induction p generalizing f x with
  | zero => rfl
  | succ p ih =>
    rw [mixedOp_succ_last]
    have heq : mixedOp (idx ∘ Fin.castSucc) (d ∘ Fin.castSucc) f =ᶠ[nhds x]
        fun y ↦ iteratedPartialDeriv (idx 0) (d 0)
          (mixedOp ((idx ∘ Fin.castSucc) ∘ Fin.succ) ((d ∘ Fin.castSucc) ∘ Fin.succ) f) y :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun _ hy ↦ ih _ _ hf hy
    rw [iteratedPartialDeriv_congr_nhds _ _ heq]
    have hcomp_eq : (idx ∘ Fin.castSucc) ∘ Fin.succ = (idx ∘ Fin.succ) ∘ Fin.castSucc :=
      funext fun k ↦ by simp [Fin.castSucc_succ]
    have hd_eq : (d ∘ Fin.castSucc) ∘ Fin.succ = (d ∘ Fin.succ) ∘ Fin.castSucc :=
      funext fun k ↦ by simp [Fin.castSucc_succ]
    have hinner := differentiableOn_mixedOp ((idx ∘ Fin.castSucc) ∘ Fin.succ)
      ((d ∘ Fin.castSucc) ∘ Fin.succ) hU hf
    rw [iteratedPartialDeriv_comm _ _ _ _ hU hinner hx, hcomp_eq, hd_eq]; rfl

/-- Multivariable Faà di Bruno structure formula: for $r \ge 1$, $p \ge 1$, distinct coordinate
indices `idx : Fin p → Fin n`, orders `d l ≥ 1`, and $\eta$ holomorphic on an open set $V$
containing $(x_0)^r$,
$\left(\prod_l \partial_{x_{i_l}}^{d_l}\right) \eta(x^r)\big|_{x_0} =
\sum_{j \in \prod_l [1, d_l]} \left(\prod_l \kappa_{d_l, j_l} x_{0, i_l}^{j_l r - d_l}\right)
\left(\prod_l \partial_{y_{i_l}}^{j_l}\right) \eta((x_0)^r)$. -/
theorem faa_di_bruno_pow_mixed {r n p : ℕ} (hr : 1 ≤ r) (hp : 1 ≤ p)
    {idx : Fin p → Fin n} (hidx : Function.Injective idx)
    {d : Fin p → ℕ} (hd : ∀ l, 1 ≤ d l) {η : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hV : IsOpen V) (hη : DifferentiableOn ℂ η V)
    {x₀ : Fin n → ℂ} (hx₀ : powVec r x₀ ∈ V) :
    mixedOp idx d (fun x ↦ η (powVec r x)) x₀ =
      ∑ j ∈ Fintype.piFinset (fun l : Fin p ↦ Finset.Icc 1 (d l)),
        (∏ l : Fin p, if d l ≤ j l * r then
          (kappa r (d l) (j l) : ℂ) * (x₀ (idx l)) ^ (j l * r - d l) else 0) *
          mixedOp idx j η (powVec r x₀) := by
  classical
  induction p, hp using Nat.le_induction generalizing x₀ with
  | base =>
    rw [mixedOp_one, faa_di_bruno_pow_slice hr (hd 0) (idx 0) hV hη hx₀]
    refine Finset.sum_bij (fun k _ _ ↦ k) ?_ (fun _ _ _ _ heq ↦ congrFun heq 0) ?_ ?_
    · intro k hk; exact Fintype.mem_piFinset.mpr fun l ↦ by simpa [Fin.eq_zero l] using hk
    · intro j hj
      exact ⟨j 0, Fintype.mem_piFinset.mp hj 0, funext fun l ↦ by simp [Fin.eq_zero l]⟩
    · intro k _; simp
  | succ p hp ih =>
    let S' := Fintype.piFinset (fun l : Fin p ↦ Finset.Icc 1 (d l.castSucc))
    let coeff' : (Fin p → ℕ) → (Fin n → ℂ) → ℂ := fun j' x ↦ ∏ l : Fin p,
      if d l.castSucc ≤ j' l * r then
        (kappa r (d l.castSucc) (j' l) : ℂ) * (x (idx l.castSucc)) ^ (j' l * r - d l.castSucc)
      else 0
    have hev : mixedOp (idx ∘ Fin.castSucc) (d ∘ Fin.castSucc) (fun x ↦ η (powVec r x)) =ᶠ[nhds x₀]
        fun x ↦ ∑ j' ∈ S', coeff' j' x * mixedOp (idx ∘ Fin.castSucc) j' η (powVec r x) :=
      Filter.eventually_of_mem ((hV.preimage (continuous_powVec n r)).mem_nhds hx₀) fun _ hx ↦
        ih (hidx.comp (Fin.castSucc_injective p)) (fun l ↦ hd l.castSucc) hx
    rw [mixedOp_succ_last, iteratedPartialDeriv_congr_nhds _ _ hev,
      iteratedPartialDeriv_eq_iteratedDeriv]
    have hsum_eq : (fun t ↦ ∑ j' ∈ S',
          coeff' j' (Function.update x₀ (idx (Fin.last p)) t) *
            mixedOp (idx ∘ Fin.castSucc) j' η
              (powVec r (Function.update x₀ (idx (Fin.last p)) t))) =
        fun t ↦ ∑ j' ∈ S', coeff' j' x₀ * mixedOp (idx ∘ Fin.castSucc) j' η
          (powVec r (Function.update x₀ (idx (Fin.last p)) t)) := by
      ext t; refine Finset.sum_congr rfl fun j' _ ↦ ?_; congr 1
      exact Finset.prod_congr rfl fun l _ ↦ by simp [hidx.ne (Fin.castSucc_ne_last l)]
    rw [hsum_eq]
    have hcont_at : ∀ j' ∈ S', ContDiffAt ℂ (d (Fin.last p))
        (fun t ↦ coeff' j' x₀ * mixedOp (idx ∘ Fin.castSucc) j' η
          (powVec r (Function.update x₀ (idx (Fin.last p)) t)))
        (x₀ (idx (Fin.last p))) := by
      intro j' _
      let φt : ℂ → (Fin n → ℂ) := fun t ↦ powVec r (Function.update x₀ (idx (Fin.last p)) t)
      have hWt_open : IsOpen (φt ⁻¹' V) := hV.preimage ((continuous_powVec n r).comp
        (continuous_iff_continuousAt.mpr fun t ↦ continuousAt_update x₀ (idx (Fin.last p)) t))
      have hφt_diff : Differentiable ℂ φt := fun _ ↦ differentiableAt_pi.mpr fun k ↦ by
        by_cases hk : k = idx (Fin.last p)
        · subst hk; simpa only [φt, powVec_apply, Function.update_self] using
            (hasDerivAt_pow r _).differentiableAt
        · simp only [φt, powVec_apply, Function.update_of_ne hk]; exact differentiableAt_const _
      have hg_diff : DifferentiableOn ℂ
          (fun t ↦ coeff' j' x₀ * mixedOp (idx ∘ Fin.castSucc) j' η (φt t)) (φt ⁻¹' V) :=
        ((differentiableOn_mixedOp (idx ∘ Fin.castSucc) j' hV hη).comp
          hφt_diff.differentiableOn fun _ ht ↦ ht).const_mul _
      have hx₀_Wt : x₀ (idx (Fin.last p)) ∈ φt ⁻¹' V := by
        change φt (x₀ (idx (Fin.last p))) ∈ V; simpa [φt, Function.update_eq_self] using hx₀
      exact (hg_diff.contDiffOn hWt_open).contDiffAt (hWt_open.mem_nhds hx₀_Wt)
    rw [iteratedDeriv_fun_sum hcont_at]
    have hstep : ∑ j' ∈ S', iteratedDeriv (d (Fin.last p)) (fun t ↦
          coeff' j' x₀ * mixedOp (idx ∘ Fin.castSucc) j' η
            (powVec r (Function.update x₀ (idx (Fin.last p)) t))) (x₀ (idx (Fin.last p))) =
        ∑ j' ∈ S', ∑ k ∈ Finset.Icc 1 (d (Fin.last p)),
          (coeff' j' x₀ * if d (Fin.last p) ≤ k * r then (kappa r (d (Fin.last p)) k : ℂ) *
            (x₀ (idx (Fin.last p))) ^ (k * r - d (Fin.last p)) else 0) *
          mixedOp idx (Fin.snoc j' k) η (powVec r x₀) := by
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      have hm_diff := differentiableOn_mixedOp (idx ∘ Fin.castSucc) j' hV hη
      have hslice := faa_di_bruno_pow_slice hr (hd (Fin.last p)) (idx (Fin.last p)) hV hm_diff hx₀
      rw [iteratedPartialDeriv_eq_iteratedDeriv] at hslice
      rw [iteratedDeriv_const_mul_field, hslice, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsnoc : iteratedPartialDeriv (idx (Fin.last p)) k
            (mixedOp (idx ∘ Fin.castSucc) j' η) (powVec r x₀) =
          mixedOp idx (Fin.snoc j' k) η (powVec r x₀) := by
        rw [mixedOp_succ_last, Fin.snoc_comp_castSucc, Fin.snoc_last]
      rw [hsnoc]; split_ifs <;> ring
    rw [hstep, ← Finset.sum_product']
    refine Finset.sum_bij (fun ⟨j', k⟩ _ ↦ Fin.snoc j' k) ?_ ?_ ?_ ?_
    · intro ⟨j', k⟩ hmem
      rw [Finset.mem_product] at hmem
      refine Fintype.mem_piFinset.mpr fun l ↦ Fin.lastCases
        (by simpa only [Fin.snoc_last] using hmem.2)
        (fun m ↦ by simpa only [Fin.snoc_castSucc] using Fintype.mem_piFinset.mp hmem.1 m) l
    · intro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ heq
      obtain ⟨hj, hk⟩ := Fin.snoc_inj.mp heq; subst hj; subst hk; rfl
    · intro j hj
      refine ⟨(j ∘ Fin.castSucc, j (Fin.last p)), Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun m ↦ Fintype.mem_piFinset.mp hj m.castSucc,
          Fintype.mem_piFinset.mp hj (Fin.last p)⟩, ?_⟩
      ext l; refine Fin.lastCases (by simp) (fun m ↦ by simp) l
    · intro ⟨j', k⟩ _
      dsimp only [coeff']; rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]

end FaaDiBrunoMixed

section KappaClosedFormula

private lemma kappa_mul_factorial_eq_coeff {r : ℕ} (hr : 1 ≤ r) (d j : ℕ) :
    (kappa r d j : ℚ) * (j.factorial : ℚ) =
      (d.factorial : ℚ) * (((Polynomial.X + 1 : Polynomial ℚ) ^ r - 1) ^ j).coeff d := by
  have hC : ((kappa r d j : ℂ) * (j.factorial : ℂ)) = (d.factorial : ℂ) *
      ((((Polynomial.X + 1 : Polynomial ℚ) ^ r - 1) ^ j).coeff d : ℚ) := by
    let P : Polynomial ℚ := ((Polynomial.X + 1 : Polynomial ℚ) ^ r - 1) ^ j
    let PC : Polynomial ℂ := P.map (algebraMap ℚ ℂ)
    have hPC_eq : PC = ((Polynomial.X + 1 : Polynomial ℂ) ^ r - 1) ^ j := by simp [PC, P]
    have hPC_coeff : PC.coeff d = ((P.coeff d : ℚ) : ℂ) := by simp [PC]
    rw [← hPC_coeff]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
      cases j with
      | zero => simp [PC, P]
      | succ j => rw [Polynomial.coeff_zero_eq_eval_zero, hPC_eq]; simp
    · cases j with
      | zero =>
        have hLHS : kappa r d 0 = 0 := by rw [← Nat.sub_add_cancel hd]; exact kappa_succ_zero r _
        have hPC0 : PC = 1 := by simp [PC, P]
        simp [hLHS, hPC0, Polynomial.coeff_one, Nat.ne_of_gt hd]
      | succ j₀ =>
        set j := j₀ + 1
        let η : ℂ → ℂ := fun t ↦ (t - 1) ^ j
        have hη_diff : DifferentiableOn ℂ η Set.univ := fun _ _ ↦
          ((differentiableAt_fun_id.sub (differentiableAt_const 1)).pow j).differentiableWithinAt
        have hfdb := faa_di_bruno_pow_oneVar hr hd isOpen_univ hη_diff (Set.mem_univ ((1 : ℂ) ^ r))
        simp only [one_pow, mul_one] at hfdb
        have hderiv_η : ∀ k : ℕ,
            iteratedDeriv k η 1 = if k = j then (j.factorial : ℂ) else 0 := fun k ↦ by
          have h := congrFun (iteratedDeriv_comp_sub_const k (fun t : ℂ ↦ t ^ j) 1) 1
          simp only [sub_self] at h
          rw [show η = fun t : ℂ ↦ (t - 1) ^ j from rfl, h, iteratedDeriv_fun_pow_zero]
          split_ifs <;> simp
        have hRHS_fdb : ∑ k ∈ Finset.Icc 1 d,
            (if d ≤ k * r then (kappa r d k : ℂ) * iteratedDeriv k η 1 else 0) =
            (kappa r d j : ℂ) * (j.factorial : ℂ) := by
          by_cases hjd : j ≤ d
          · rw [Finset.sum_eq_single j]
            · simp only [hderiv_η j, ↓reduceIte]
              split_ifs with hle
              · rfl
              · rw [kappa_eq_zero_of_lt (by omega)]; simp
            · intro k _ hkj; simp [hderiv_η k, hkj]
            · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos j₀, hjd⟩) hnot
          · rw [kappa_eq_zero_of_gt (Nat.lt_of_not_ge hjd), Nat.cast_zero, zero_mul]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hkj : k ≠ j := by rw [Finset.mem_Icc] at hk; omega
            simp [hderiv_η k, hkj]
        have hLHS_fdb : iteratedDeriv d (fun x : ℂ ↦ η (x ^ r)) 1 =
            (d.factorial : ℂ) * PC.coeff d := by
          have hfun : (fun z : ℂ ↦ PC.eval z) = fun z : ℂ ↦ ((z + 1) ^ r - 1) ^ j := by
            ext z; rw [hPC_eq]; simp
          have h := congrFun (iteratedDeriv_comp_add_const d (fun t : ℂ ↦ (t ^ r - 1) ^ j) 1) 0
          simp only [zero_add] at h
          change iteratedDeriv d (fun x : ℂ ↦ (x ^ r - 1) ^ j) 1 = _
          rw [← h, ← hfun, Polynomial.iteratedDeriv_eval_zero]
        rw [← hRHS_fdb, ← hfdb, hLHS_fdb]
  exact_mod_cast hC

/-- Closed formula for $\kappa_{d,j}$: for $r \ge 1$ and $d, j \in \mathbb{N}$,
$\kappa_{d,j} = \frac{d!}{j!} \sum_{l=0}^j (-1)^{j-l} \binom{j}{l} \binom{lr}{d}$. -/
theorem kappa_closed_formula {r : ℕ} (hr : 1 ≤ r) (d j : ℕ) :
    (kappa r d j : ℚ) =
      ((d.factorial : ℚ) / (j.factorial : ℚ)) *
        ∑ l ∈ Finset.range (j + 1),
          (-1 : ℚ) ^ (j - l) * (j.choose l : ℚ) * ((l * r).choose d : ℚ) := by
  have hpoly : ((Polynomial.X + 1 : Polynomial ℚ) ^ r - 1) ^ j =
      ∑ l ∈ Finset.range (j + 1),
        (-1 : Polynomial ℚ) ^ (j - l) * (j.choose l : Polynomial ℚ) *
          (Polynomial.X + 1 : Polynomial ℚ) ^ (l * r) := by
    rw [sub_pow]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlj : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hpar : (-1 : Polynomial ℚ) ^ (l + j) = (-1 : Polynomial ℚ) ^ (j - l) := by
      rw [show l + j = (j - l) + 2 * l by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [one_pow, mul_one, ← pow_mul, mul_comm r l, hpar]; ring
  have hcoeff : (((Polynomial.X + 1 : Polynomial ℚ) ^ r - 1) ^ j).coeff d =
      ∑ l ∈ Finset.range (j + 1),
        (-1 : ℚ) ^ (j - l) * (j.choose l : ℚ) * ((l * r).choose d : ℚ) := by
    rw [hpoly, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcast : (-1 : Polynomial ℚ) ^ (j - l) * (j.choose l : Polynomial ℚ) =
        Polynomial.C ((-1 : ℚ) ^ (j - l) * (j.choose l : ℚ)) := by
      simp [map_pow, map_neg, map_one, map_natCast]
    rw [Polynomial.lcoeff_apply, hcast, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_one_pow]
  have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hbase := kappa_mul_factorial_eq_coeff hr d j
  rw [hcoeff] at hbase
  rw [div_mul_eq_mul_div, eq_div_iff hj0, hbase]

/-- Bridge between $\kappa_{d,j}$ and the partial ordinary Bell polynomials `ordBellPoly`:
$\kappa_{d,j} = \frac{d!}{j!} \widehat{B}_{d, j}(\binom{r}{1}, \binom{r}{2}, \dots)$. -/
theorem kappa_eq_factorial_mul_ordBellPoly {r : ℕ} (hr : 1 ≤ r) (d j : ℕ) :
    (kappa r d j : ℚ) =
      ((d.factorial : ℚ) / (j.factorial : ℚ)) *
        ordBellPoly d j (fun m ↦ (r.choose m : ℚ)) := by
  have hpoly : (Polynomial.X + 1 : Polynomial ℚ) ^ r - 1 =
      ∑ m ∈ Finset.Icc 1 (max d r),
        Polynomial.C (r.choose m : ℚ) * Polynomial.X ^ m := by
    ext m
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_add_one_pow]
    conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    cases m with
    | zero => simp
    | succ m =>
      rw [Polynomial.coeff_one]; simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
      by_cases hm : m + 1 ≤ max d r
      · rw [Finset.sum_eq_single (m + 1)]
        · simp
        · intro k _ hkm; simp [Ne.symm hkm]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hm⟩) hnot
      · have hrm : r < m + 1 := lt_of_le_of_lt (le_max_right d r) (lt_of_not_ge hm)
        rw [Nat.choose_eq_zero_of_lt hrm, Nat.cast_zero, Finset.sum_eq_zero]
        intro k hk; rw [Finset.mem_Icc] at hk; simp [show m + 1 ≠ k by omega]
  have hcoeff : (((Polynomial.X + 1 : Polynomial ℚ) ^ r - 1) ^ j).coeff d =
      ordBellPoly d j (fun m ↦ (r.choose m : ℚ)) := by
    rw [hpoly]
    exact Polynomial.coeff_pow_sum_Icc_of_le (fun m ↦ (r.choose m : ℚ)) (le_max_left d r) j
  have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hbase := kappa_mul_factorial_eq_coeff hr d j
  rw [hcoeff] at hbase
  rw [div_mul_eq_mul_div, eq_div_iff hj0, hbase]

/-- Natural-number form of the partial ordinary Bell polynomial bridge:
$\kappa_{d,j} \, j! = d! \, \widehat{B}_{d, j}(\binom{r}{1}, \binom{r}{2}, \dots)$. -/
theorem kappa_mul_factorial_eq_factorial_mul_ordBellPoly {r : ℕ} (hr : 1 ≤ r) (d j : ℕ) :
    kappa r d j * j.factorial = d.factorial * ordBellPoly d j (fun m ↦ r.choose m) := by
  have hq := kappa_eq_factorial_mul_ordBellPoly hr d j
  have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hq' : (kappa r d j : ℚ) * (j.factorial : ℚ) =
      (d.factorial : ℚ) * ordBellPoly d j (fun m ↦ (r.choose m : ℚ)) := by
    rw [hq, mul_right_comm, div_mul_cancel₀ _ hj0]
  have hmap : ((ordBellPoly d j (fun m ↦ r.choose m) : ℕ) : ℚ) =
      ordBellPoly d j (fun m ↦ (r.choose m : ℚ)) :=
    map_ordBellPoly (Nat.castRingHom ℚ) d j (fun m ↦ r.choose m)
  rw [← hmap] at hq'
  exact_mod_cast hq'

end KappaClosedFormula

end Papers.arxiv_2608_18139

end
