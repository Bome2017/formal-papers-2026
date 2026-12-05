module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2603_28853.Defs

import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Radial Monomial Asymptotics Around Base Points

This module formalizes Appendix A (`\label{qtermasym}`, `\label{cohstateasymexp}`,
`\label{phitermasym}`) of Poland and Rogelberg, `arXiv:2603.28853v1`, together with statement
discrepancy counterexamples for the radial monomial and coherent-state prefactor expansions, under
standard Lean axioms.

## Main declarations

- `qTermVar`, `fAsymPoly`, `gAsymPoly`, `fAsymCoeff`, `fExpWeight`, `fAsymCoeffComplex`,
  `gAsymCoeff`, `gExpWeight`: rescaled coordinate $\mathbf{t}(t) = t / \sinh(s_0 / 2)$, polynomial
  and symmetric exponential representations of the asymptotic coefficient families $f_{m, n}(s_0)$
  and $g_{m, n}(s_0)$, and entire complex extension of $f_{m, n}$.
- `fAsymCoeff_one_two`, `fAsymCoeff_one_three`, `fAsymCoeff_one_four`, `fAsymCoeff_two_four`,
  `gAsymCoeff_one_two`, `gAsymCoeff_one_three`: explicit low-order coefficient formulas.
- `qTermPartialSum`, `qTerm_asymptotic`, `qTerm_asymptotic_paper_form_of_ne_zero`,
  `phiTermPartialSum`, `phiTerm_asymptotic`, `phiTerm_asymptotic_paper_form_of_ne_zero`: all-order
  asymptotic expansions around $t = 0$ for the crossed-channel radial monomial and coherent-state
  prefactor.
- `qTerm_paper_remainder_zero_at_N4_counterexample`, `phiTerm_paper_exponent_range_counterexample`:
  explicit counterexamples documenting statement discrepancies in Appendix A.

## Source correspondence

- `\label{qtermasym}`: `qTermVar`, `fAsymCoeff`, `fExpWeight`, `fExpWeight_symm`,
  `fAsymCoeff_eq_exp_sum`, `fAsymCoeffComplex`, `differentiable_fAsymCoeffComplex`,
  `qTermPartialSum`, `qTerm_asymptotic`, `qTerm_asymptotic_paper_form_of_ne_zero`.
- `\label{cohstateasymexp}`, `\label{phitermasym}`: `gAsymCoeff`, `gExpWeight`, `gExpWeight_symm`,
  `gAsymCoeff_eq_exp_sum`, `phiTermPartialSum`, `phiTerm_asymptotic`,
  `phiTerm_asymptotic_paper_form_of_ne_zero`.
-/

public section

namespace Papers.arxiv_2603_28853

open Asymptotics Filter Function Set Topology
open scoped ContDiff Topology

/-! ### 1. Polynomial and symmetric exponential coefficient algebra -/

/-- Rescaled expansion coordinate $\mathbf{t}(t) = t / \sinh(s_0 / 2) = t\,\mathrm{csch}(s_0 / 2)$
around $t = 0$. -/
noncomputable def qTermVar (s₀ t : ℝ) : ℝ := t / Real.sinh (s₀ / 2)
theorem qTermVar_def (s₀ t : ℝ) : qTermVar s₀ t = t / Real.sinh (s₀ / 2) := by rfl
@[simp, grind =] theorem qTermVar_zero (s₀ : ℝ) : qTermVar s₀ 0 = 0 := by simp [qTermVar_def]

private def HasDegParity (d : ℕ) (P : Polynomial ℝ) : Prop :=
  ∀ k, P.coeff k ≠ 0 → k ≤ d ∧ k % 2 = d % 2

private lemma hasDegParity_zero (d : ℕ) : HasDegParity d 0 := fun _ hk ↦ by simp at hk
private lemma hasDegParity_one : HasDegParity 0 1 := fun k hk ↦ by
  rw [Polynomial.coeff_one] at hk; split_ifs at hk with h; · subst h; simp
  · exact absurd rfl hk
private lemma hasDegParity_X : HasDegParity 1 Polynomial.X := fun k hk ↦ by
  rw [Polynomial.coeff_X] at hk; split_ifs at hk with h; · subst h; simp
  · exact absurd rfl hk
private lemma hasDegParity_X_sq_sub_one : HasDegParity 2 (Polynomial.X ^ 2 - 1) := fun k hk ↦ by
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one] at hk
  by_cases hk2 : k = 2; · subst hk2; simp
  · by_cases hk0 : k = 0; · subst hk0; simp
    · simp [hk2, hk0] at hk
private lemma HasDegParity.C_mul {d : ℕ} {P : Polynomial ℝ} (hP : HasDegParity d P) (c : ℝ) :
    HasDegParity d (Polynomial.C c * P) := fun k hk ↦
  hP k (right_ne_zero_of_mul (Polynomial.coeff_C_mul P ▸ hk))
private lemma HasDegParity.neg {d : ℕ} {P : Polynomial ℝ} (hP : HasDegParity d P) :
    HasDegParity d (-P) := fun k hk ↦ hP k (neg_ne_zero.mp (Polynomial.coeff_neg P k ▸ hk))
private lemma HasDegParity.add {d : ℕ} {P Q : Polynomial ℝ} (hP : HasDegParity d P)
    (hQ : HasDegParity d Q) : HasDegParity d (P + Q) := fun k hk ↦ by
  rw [Polynomial.coeff_add] at hk
  by_cases hp : P.coeff k = 0; · rw [hp, zero_add] at hk; exact hQ k hk
  · exact hP k hp
private lemma HasDegParity.sum {ι : Type*} {s : Finset ι} {d : ℕ} {f : ι → Polynomial ℝ}
    (hf : ∀ i ∈ s, HasDegParity d (f i)) : HasDegParity d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDegParity_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma HasDegParity.mul {d₁ d₂ : ℕ} {P Q : Polynomial ℝ} (hP : HasDegParity d₁ P)
    (hQ : HasDegParity d₂ Q) : HasDegParity (d₁ + d₂) (P * Q) := fun k hk ↦ by
  rw [Polynomial.coeff_mul] at hk
  obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  rw [Finset.mem_antidiagonal] at hij
  have hi := hP i (left_ne_zero_of_mul hne); have hj := hQ j (right_ne_zero_of_mul hne); omega
private lemma HasDegParity.pow {d : ℕ} {P : Polynomial ℝ} (hP : HasDegParity d P) :
    ∀ r : ℕ, HasDegParity (d * r) (P ^ r)
  | 0 => by simpa using hasDegParity_one
  | r + 1 => by rw [pow_succ, Nat.mul_succ]; exact (hP.pow r).mul hP

private noncomputable def denomPoly (n : ℕ) : Polynomial ℝ :=
  Polynomial.C ((2 ^ n * n.factorial : ℝ)⁻¹) *
    (if Even n then 1 else Polynomial.X) * (Polynomial.X ^ 2 - 1) ^ (n / 2)
private lemma denomPoly_zero : denomPoly 0 = 1 := by simp [denomPoly]
private lemma hasDegParity_denomPoly (n : ℕ) : HasDegParity n (denomPoly n) := by
  unfold denomPoly; by_cases hn : Even n
  · simp only [hn, ↓reduceIte, mul_one]
    have hpow := hasDegParity_X_sq_sub_one.pow (n / 2)
    rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp hn)] at hpow; exact hpow.C_mul _
  · simp only [hn, ↓reduceIte]
    have hpow := hasDegParity_X.mul (hasDegParity_X_sq_sub_one.pow (n / 2))
    have hodd : n % 2 = 1 := Nat.not_even_iff.mp hn
    rw [show 1 + 2 * (n / 2) = n by omega] at hpow; rw [mul_assoc]; exact hpow.C_mul _

private noncomputable def invDenomPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 =>
    -(Finset.range (n + 1)).attach.sum fun x ↦
      have : x.1 < n + 1 := Finset.mem_range.mp x.2
      invDenomPoly x.1 * denomPoly (n + 1 - x.1)
private lemma invDenomPoly_zero : invDenomPoly 0 = 1 := by simp [invDenomPoly]
private lemma invDenomPoly_succ (n : ℕ) :
    invDenomPoly (n + 1) =
      -∑ k ∈ Finset.range (n + 1), invDenomPoly k * denomPoly (n + 1 - k) := by
  conv_lhs => rw [invDenomPoly]
  exact congrArg Neg.neg
    (Finset.sum_attach (Finset.range (n + 1)) fun k ↦ invDenomPoly k * denomPoly (n + 1 - k))
private lemma sum_invDenomPoly_mul_denomPoly (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), invDenomPoly k * denomPoly (m - k)) =
      if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [invDenomPoly_zero, denomPoly_zero]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_range_succ, Nat.sub_self, denomPoly_zero, mul_one, invDenomPoly_succ,
      add_neg_cancel]
private lemma hasDegParity_invDenomPoly (n : ℕ) : HasDegParity n (invDenomPoly n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa [invDenomPoly_zero] using hasDegParity_one
    | succ m =>
      rw [invDenomPoly_succ]; refine (HasDegParity.sum fun k hk ↦ ?_).neg
      have hk' : k < m + 1 := Finset.mem_range.mp hk
      have hmul := (ih k hk').mul (hasDegParity_denomPoly (m + 1 - k))
      rwa [show k + (m + 1 - k) = m + 1 by omega] at hmul

private noncomputable def l1Poly (n : ℕ) : Polynomial ℝ :=
  if n < 2 then 0 else Polynomial.C ((n : ℝ)⁻¹) * invDenomPoly (n - 1)
private noncomputable def numL2Poly (n : ℕ) : Polynomial ℝ :=
  if Odd n then Polynomial.C ((2 ^ n * n.factorial : ℝ)⁻¹) * (Polynomial.X ^ 2 - 1) ^ (n / 2)
  else 0
private noncomputable def l2DerivPoly (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.Icc 1 n, numL2Poly k * invDenomPoly (n - k)
private noncomputable def l2Poly (n : ℕ) : Polynomial ℝ :=
  if n < 2 then 0 else Polynomial.C ((n : ℝ)⁻¹) * l2DerivPoly (n - 1)

private lemma hasDegParity_l1Poly {n : ℕ} (hn : 2 ≤ n) : HasDegParity (n - 1) (l1Poly n) := by
  rw [l1Poly, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hn)]
  exact (hasDegParity_invDenomPoly (n - 1)).C_mul _
private lemma hasDegParity_l2Poly {n : ℕ} (hn : 2 ≤ n) : HasDegParity (n - 2) (l2Poly n) := by
  rw [l2Poly, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hn)]
  refine (HasDegParity.sum fun k hk ↦ ?_).C_mul _; rw [Finset.mem_Icc] at hk
  have hnum : HasDegParity (k - 1) (numL2Poly k) := by
    unfold numL2Poly; split_ifs with hodd
    · have hpow := hasDegParity_X_sq_sub_one.pow (k / 2)
      have hm : k % 2 = 1 := Nat.odd_iff.mp hodd
      rw [show 2 * (k / 2) = k - 1 by omega] at hpow; exact hpow.C_mul _
    · exact hasDegParity_zero _
  have hmul := hnum.mul (hasDegParity_invDenomPoly (n - 1 - k))
  rwa [show k - 1 + (n - 1 - k) = n - 2 by omega] at hmul

private noncomputable def powPoly (p : ℕ → Polynomial ℝ) : ℕ → ℕ → Polynomial ℝ
  | 0, n => if n = 0 then 1 else 0
  | m + 1, n => ∑ k ∈ Finset.range (n + 1), powPoly p m k * p (n - k)
private lemma powPoly_eq_zero_of_lt {p : ℕ → Polynomial ℝ} (hp0 : p 0 = 0) (hp1 : p 1 = 0) :
    ∀ m n : ℕ, n < 2 * m → powPoly p m n = 0
  | 0, _, h => by omega
  | m + 1, n, h => by
    simp only [powPoly]; refine Finset.sum_eq_zero fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    by_cases hk2 : k < 2 * m; · rw [powPoly_eq_zero_of_lt hp0 hp1 m k hk2, zero_mul]
    · rcases (by omega : n - k = 0 ∨ n - k = 1) with h0 | h0 <;> simp [h0, hp0, hp1]
private lemma hasDegParity_powPoly {r : ℕ} (hr : r ≤ 2) {p : ℕ → Polynomial ℝ}
    (hp0 : p 0 = 0) (hp1 : p 1 = 0) (hp : ∀ k ≥ 2, HasDegParity (k - r) (p k)) :
    ∀ m n : ℕ, 2 * m ≤ n → HasDegParity (n - r * m) (powPoly p m n)
  | 0, n, _ => by
    simp only [powPoly, Nat.mul_zero, Nat.sub_zero]
    split_ifs with hn; · subst hn; exact hasDegParity_one
    · exact hasDegParity_zero n
  | m + 1, n, hmn => by
    simp only [powPoly]; refine HasDegParity.sum fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    by_cases hk2 : k < 2 * m
    · rw [powPoly_eq_zero_of_lt hp0 hp1 m k hk2, zero_mul]; exact hasDegParity_zero _
    · by_cases hnk : n - k < 2
      · rcases (by omega : n - k = 0 ∨ n - k = 1) with h0 | h0 <;>
          simp [h0, hp0, hp1, hasDegParity_zero]
      · have hmul := (hasDegParity_powPoly hr hp0 hp1 hp m k (by omega)).mul
          (hp (n - k) (by omega))
        have hsub : k - r * m + (n - k - r) = n - r * (m + 1) := by
          have : r * m ≤ k := by nlinarith
          have : r ≤ n - k := by omega
          have : r * (m + 1) = r * m + r := Nat.mul_succ r m
          omega
        rwa [hsub] at hmul

/-- Polynomial $P_{m, n}(X) \in \mathbb{R}[X]$ such that
$f_{m, n}(s_0) = P_{m, n}(\cosh(s_0 / 2))$. -/
noncomputable def fAsymPoly (m n : ℕ) : Polynomial ℝ :=
  Polynomial.C ((m.factorial : ℝ)⁻¹) * powPoly l1Poly m n

/-- Polynomial $Q_{m, n}(X) \in \mathbb{R}[X]$ such that
$g_{m, n}(s_0) = Q_{m, n}(\cosh(s_0 / 2))$. -/
noncomputable def gAsymPoly (m n : ℕ) : Polynomial ℝ :=
  Polynomial.C ((m.factorial : ℝ)⁻¹) * powPoly l2Poly m n

private noncomputable def expSymmCoeff (d : ℕ) (P : Polynomial ℝ) (j : ℕ) : ℝ :=
  ∑ r ∈ (Finset.range (d + 1)).filter (fun r ↦ r % 2 = d % 2),
    P.coeff r * if (d - r) / 2 ≤ j ∧ j ≤ d - (d - r) / 2 then
      (2 ^ r : ℝ)⁻¹ * (Nat.choose r (j - (d - r) / 2) : ℝ) else 0

private lemma expSymmCoeff_symm {d j : ℕ} (P : Polynomial ℝ) (hj : j ≤ d) :
    expSymmCoeff d P (d - j) = expSymmCoeff d P j := by
  unfold expSymmCoeff; refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hr
  set ℓ := (d - r) / 2
  have hd_eq : r + 2 * ℓ = d := by omega
  have hcond : (ℓ ≤ d - j ∧ d - j ≤ d - ℓ) ↔ (ℓ ≤ j ∧ j ≤ d - ℓ) := by omega
  by_cases hc : ℓ ≤ j ∧ j ≤ d - ℓ
  · have hc' := hcond.mpr hc
    change P.coeff r * (if ℓ ≤ d - j ∧ d - j ≤ d - ℓ then _ else 0) =
      P.coeff r * (if ℓ ≤ j ∧ j ≤ d - ℓ then _ else 0)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hc' h, ite_eq_left_iff.mpr fun h ↦ absurd hc h,
      show d - j - ℓ = r - (j - ℓ) by omega, Nat.choose_symm (by omega : j - ℓ ≤ r)]
  · have hc' := mt hcond.mp hc
    change P.coeff r * (if ℓ ≤ d - j ∧ d - j ≤ d - ℓ then _ else 0) =
      P.coeff r * (if ℓ ≤ j ∧ j ≤ d - ℓ then _ else 0)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc', ite_eq_right_iff.mpr fun h ↦ absurd h hc]

private lemma cosh_pow_eq_exp_sum {d r : ℕ} (hr_le : r ≤ d) (hr_par : r % 2 = d % 2) (s₀ : ℝ) :
    Real.cosh (s₀ / 2) ^ r =
      ∑ j ∈ Finset.range (d + 1),
        (if (d - r) / 2 ≤ j ∧ j ≤ d - (d - r) / 2 then
          (2 ^ r : ℝ)⁻¹ * (Nat.choose r (j - (d - r) / 2) : ℝ)
        else 0) * Real.exp ((-(d : ℝ) / 2 + j) * s₀) := by
  set ℓ := (d - r) / 2
  have hd_eq : r + 2 * ℓ = d := by omega
  rw [Real.cosh_eq, div_pow, div_eq_mul_inv, mul_comm _ ((2 ^ r : ℝ)⁻¹), add_pow, Finset.mul_sum]
  have hbij : ∑ i ∈ Finset.range (r + 1),
      (2 ^ r : ℝ)⁻¹ * (Real.exp (s₀ / 2) ^ i * Real.exp (-(s₀ / 2)) ^ (r - i) * r.choose i) =
      ∑ j ∈ Finset.Icc ℓ (d - ℓ),
        (2 ^ r : ℝ)⁻¹ * (Nat.choose r (j - ℓ) : ℝ) * Real.exp ((-(d : ℝ) / 2 + j) * s₀) := by
    refine Finset.sum_bij (fun i _ ↦ ℓ + i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at hj; exact ⟨j - ℓ, Finset.mem_range.mpr (by omega), by omega⟩
    · rw [Finset.mem_range] at hi
      rw [show ℓ + i - ℓ = i by omega, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      have hexp : (i : ℝ) * (s₀ / 2) + ((r - i : ℕ) : ℝ) * -(s₀ / 2) =
          (-(d : ℝ) / 2 + ((ℓ + i : ℕ) : ℝ)) * s₀ := by
        rw [Nat.cast_sub (by omega : i ≤ r),
          (by exact_mod_cast hd_eq.symm : (d : ℝ) = (r : ℝ) + 2 * (ℓ : ℝ))]; push_cast; ring
      rw [hexp]; ring
  rw [hbij]
  have hsub_set : Finset.Icc ℓ (d - ℓ) ⊆ Finset.range (d + 1) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
  symm
  refine (Finset.sum_subset hsub_set fun j _ hj ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun j hj ↦ ?_)
  · rw [Finset.mem_Icc] at hj; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, zero_mul]
  · rw [Finset.mem_Icc] at hj; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]

private lemma eval_cosh_eq_exp_sum {d : ℕ} {P : Polynomial ℝ} (hP : HasDegParity d P) (s₀ : ℝ) :
    P.eval (Real.cosh (s₀ / 2)) =
      ∑ j ∈ Finset.range (d + 1),
        expSymmCoeff d P j * Real.exp ((-(d : ℝ) / 2 + j) * s₀) := by
  have hdeg : P.natDegree < d + 1 := by
    by_cases h0 : P = 0; · subst h0; simp
    · exact Nat.lt_succ_of_le (hP P.natDegree (Polynomial.leadingCoeff_ne_zero.mpr h0)).1
  rw [Polynomial.eval_eq_sum_range' hdeg]
  have hfilter : ∑ r ∈ Finset.range (d + 1), P.coeff r * Real.cosh (s₀ / 2) ^ r =
      ∑ r ∈ (Finset.range (d + 1)).filter (fun r ↦ r % 2 = d % 2),
        P.coeff r * Real.cosh (s₀ / 2) ^ r := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_).symm
    rw [Finset.mem_filter] at hnot
    by_cases hc : P.coeff r = 0; · rw [hc, zero_mul]
    · exact absurd ⟨hr, (hP r hc).2⟩ hnot
  have hstep : ∑ r ∈ (Finset.range (d + 1)).filter (fun r ↦ r % 2 = d % 2),
      P.coeff r * Real.cosh (s₀ / 2) ^ r =
      ∑ r ∈ (Finset.range (d + 1)).filter (fun r ↦ r % 2 = d % 2),
        ∑ j ∈ Finset.range (d + 1),
          (P.coeff r * if (d - r) / 2 ≤ j ∧ j ≤ d - (d - r) / 2 then
            (2 ^ r : ℝ)⁻¹ * (Nat.choose r (j - (d - r) / 2) : ℝ) else 0) *
            Real.exp ((-(d : ℝ) / 2 + j) * s₀) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_filter, Finset.mem_range] at hr
    rw [cosh_pow_eq_exp_sum (by omega) hr.2 s₀, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfilter, hstep, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]; rfl

/-- Coefficient function $f_{m, n}(s_0)$ in the asymptotic expansion of
$((1 - \sqrt{\rho}) / (1 + \sqrt{\rho}))^{2h}$ around $t = 0$. -/
noncomputable def fAsymCoeff (m n : ℕ) (s₀ : ℝ) : ℝ :=
  (fAsymPoly m n).eval (Real.cosh (s₀ / 2))
theorem fAsymCoeff_def (m n : ℕ) (s₀ : ℝ) :
    fAsymCoeff m n s₀ = (fAsymPoly m n).eval (Real.cosh (s₀ / 2)) := by rfl

/-- Symmetric real weight $a_k^{(m, n)}$ at $k = (m - n)/2 + j$ in the exponential representation
of $f_{m, n}(s_0)$. -/
noncomputable def fExpWeight (m n j : ℕ) : ℝ := expSymmCoeff (n - m) (fAsymPoly m n) j

/-- Symmetry $a_{-k}^{(m, n)} = a_k^{(m, n)}$ (`j ↔ n - m - j`) of the exponential weights of
$f_{m, n}(s_0)$. -/
theorem fExpWeight_symm {m n j : ℕ} (hj : j ≤ n - m) :
    fExpWeight m n (n - m - j) = fExpWeight m n j := expSymmCoeff_symm (fAsymPoly m n) hj

/-- Exponential sum representation
$f_{m, n}(s_0) = \sum_{k = (m - n)/2}^{(n - m)/2} a_k^{(m, n)} e^{k s_0}$ for $2m \le n$. -/
theorem fAsymCoeff_eq_exp_sum {m n : ℕ} (hm : 2 * m ≤ n) (s₀ : ℝ) :
    fAsymCoeff m n s₀ =
      ∑ j ∈ Finset.range (n - m + 1),
        fExpWeight m n j * Real.exp ((((m : ℝ) - n) / 2 + j) * s₀) := by
  have hdp := hasDegParity_powPoly (r := 1) (by omega) (by simp [l1Poly]) (by simp [l1Poly])
    (fun _ hk ↦ hasDegParity_l1Poly hk) m n hm
  rw [one_mul] at hdp; rw [fAsymCoeff_def, fAsymPoly, eval_cosh_eq_exp_sum (hdp.C_mul _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fExpWeight, fAsymPoly, Nat.cast_sub (by omega : m ≤ n)]; congr 2; ring

/-- Complex holomorphic extension of $f_{m, n}(s_0)$ to all $s_0 \in \mathbb{C}$, showing that
$f_{m, n}$ is an entire function of $s_0$. -/
noncomputable def fAsymCoeffComplex (m n : ℕ) (z : ℂ) : ℂ :=
  Polynomial.eval₂ (algebraMap ℝ ℂ) (Complex.cosh (z / 2)) (fAsymPoly m n)
theorem fAsymCoeffComplex_def (m n : ℕ) (z : ℂ) :
    fAsymCoeffComplex m n z =
      Polynomial.eval₂ (algebraMap ℝ ℂ) (Complex.cosh (z / 2)) (fAsymPoly m n) := by rfl
@[simp] theorem fAsymCoeffComplex_ofReal (m n : ℕ) (s₀ : ℝ) :
    fAsymCoeffComplex m n (s₀ : ℂ) = (fAsymCoeff m n s₀ : ℂ) := by
  rw [fAsymCoeffComplex_def, fAsymCoeff_def, Polynomial.eval₂_eq_sum_range,
    Polynomial.eval_eq_sum_range, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcosh : Complex.cosh ((s₀ : ℂ) / 2) = ((Real.cosh (s₀ / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_cosh]
  rw [hcosh]; simp

/-- For every $m, n \in \mathbb{N}$, $f_{m, n}$ extends to an entire function on $\mathbb{C}$. -/
theorem differentiable_fAsymCoeffComplex (m n : ℕ) :
    Differentiable ℂ (fAsymCoeffComplex m n) := by
  have heq : fAsymCoeffComplex m n = fun z : ℂ ↦
      ∑ r ∈ Finset.range ((fAsymPoly m n).natDegree + 1),
        ((fAsymPoly m n).coeff r : ℂ) * Complex.cosh (z / 2) ^ r := by
    ext z; rw [fAsymCoeffComplex_def, Polynomial.eval₂_eq_sum_range]; simp
  rw [heq]; intro z
  exact DifferentiableAt.fun_sum fun r _ ↦ DifferentiableAt.const_mul
    (((Complex.differentiable_cosh.comp (differentiable_id.div_const 2)) z).pow r) _

/-- Coefficient function $g_{m, n}(s_0)$ in the asymptotic expansion of
$(4\rho / (1 - \rho)^2)^\Delta$ around $t = 0$. -/
noncomputable def gAsymCoeff (m n : ℕ) (s₀ : ℝ) : ℝ :=
  (gAsymPoly m n).eval (Real.cosh (s₀ / 2))
theorem gAsymCoeff_def (m n : ℕ) (s₀ : ℝ) :
    gAsymCoeff m n s₀ = (gAsymPoly m n).eval (Real.cosh (s₀ / 2)) := by rfl

/-- Symmetric real weight $b_k^{(m, n)}$ at $k = (2m - n)/2 + j$ in the sharp exponential
representation of $g_{m, n}(s_0)$. -/
noncomputable def gExpWeight (m n j : ℕ) : ℝ := expSymmCoeff (n - 2 * m) (gAsymPoly m n) j

/-- Symmetry $b_{-k}^{(m, n)} = b_k^{(m, n)}$ (`j ↔ n - 2m - j`) of the exponential weights of
$g_{m, n}(s_0)$. -/
theorem gExpWeight_symm {m n j : ℕ} (hj : j ≤ n - 2 * m) :
    gExpWeight m n (n - 2 * m - j) = gExpWeight m n j := expSymmCoeff_symm (gAsymPoly m n) hj

/-- Sharp exponential sum representation
$g_{m, n}(s_0) = \sum_{k = (2m - n)/2}^{(n - 2m)/2} b_k^{(m, n)} e^{k s_0}$ for $2m \le n$. -/
theorem gAsymCoeff_eq_exp_sum {m n : ℕ} (hm : 2 * m ≤ n) (s₀ : ℝ) :
    gAsymCoeff m n s₀ =
      ∑ j ∈ Finset.range (n - 2 * m + 1),
        gExpWeight m n j * Real.exp ((((2 * m : ℝ) - n) / 2 + j) * s₀) := by
  have hdp := hasDegParity_powPoly (r := 2) (by omega) (by simp [l2Poly]) (by simp [l2Poly])
    (fun _ hk ↦ hasDegParity_l2Poly hk) m n hm
  rw [gAsymCoeff_def, gAsymPoly, eval_cosh_eq_exp_sum (hdp.C_mul _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gExpWeight, gAsymPoly, Nat.cast_sub hm, Nat.cast_mul, Nat.cast_ofNat]; congr 2; ring

/-! ### 2. Explicit low-order asymptotic coefficients -/

private lemma denomPoly_one : denomPoly 1 = Polynomial.C (2⁻¹ : ℝ) * Polynomial.X := by
  simp [denomPoly]
private lemma denomPoly_two : denomPoly 2 = Polynomial.C (8⁻¹ : ℝ) * (Polynomial.X ^ 2 - 1) := by
  norm_num [denomPoly, Nat.factorial]
private lemma denomPoly_three :
    denomPoly 3 = Polynomial.C (48⁻¹ : ℝ) * Polynomial.X * (Polynomial.X ^ 2 - 1) := by
  simp only [denomPoly, (by decide : ¬Even 3), ↓reduceIte, show 3 / 2 = 1 by decide, pow_one]
  norm_num [Nat.factorial]
private lemma denomPoly_four :
    denomPoly 4 = Polynomial.C (384⁻¹ : ℝ) * (Polynomial.X ^ 2 - 1) ^ 2 := by
  simp only [denomPoly, (by decide : Even 4), ↓reduceIte, mul_one, show 4 / 2 = 2 by decide]
  norm_num [Nat.factorial]
private lemma invDenomPoly_one : invDenomPoly 1 = -Polynomial.C (2⁻¹ : ℝ) * Polynomial.X := by
  rw [invDenomPoly_succ 0, Finset.sum_range_one, invDenomPoly_zero, one_mul, Nat.sub_zero,
    denomPoly_one, neg_mul]
private lemma invDenomPoly_two :
    invDenomPoly 2 = Polynomial.C (8⁻¹ : ℝ) * (Polynomial.X ^ 2 + 1) := by
  rw [invDenomPoly_succ 1, Finset.sum_range_succ, Finset.sum_range_one, invDenomPoly_zero,
    invDenomPoly_one, denomPoly_two, denomPoly_one]
  apply Polynomial.funext; intro x; simp; ring
private lemma invDenomPoly_three :
    invDenomPoly 3 = -Polynomial.C (48⁻¹ : ℝ) * Polynomial.X * (Polynomial.X ^ 2 + 5) := by
  rw [invDenomPoly_succ 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    invDenomPoly_zero, invDenomPoly_one, invDenomPoly_two, denomPoly_three, denomPoly_two,
    denomPoly_one]
  apply Polynomial.funext; intro x; simp; ring
private lemma invDenomPoly_four :
    invDenomPoly 4 =
      Polynomial.C (384⁻¹ : ℝ) * (Polynomial.X ^ 4 + Polynomial.C 18 * Polynomial.X ^ 2 + 5) := by
  rw [invDenomPoly_succ 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, invDenomPoly_zero, invDenomPoly_one, invDenomPoly_two, invDenomPoly_three,
    denomPoly_four, denomPoly_three, denomPoly_two, denomPoly_one]
  apply Polynomial.funext; intro x; simp; ring

/-- Explicit leading coefficient $f_{1, 2}(s_0) = -\cosh(s_0 / 2) / 4$. -/
theorem fAsymCoeff_one_two (s₀ : ℝ) : fAsymCoeff 1 2 s₀ = -Real.cosh (s₀ / 2) / 4 := by
  rw [fAsymCoeff_def, fAsymPoly, show powPoly l1Poly 1 2 = l1Poly 2 by
    simp [powPoly, Finset.sum_range_succ, l1Poly],
    show l1Poly 2 = Polynomial.C (2⁻¹ : ℝ) * invDenomPoly 1 by simp [l1Poly], invDenomPoly_one]
  simp; ring

/-- Explicit cubic coefficient $f_{1, 3}(s_0) = (\cosh^2(s_0 / 2) + 1) / 24$. -/
theorem fAsymCoeff_one_three (s₀ : ℝ) :
    fAsymCoeff 1 3 s₀ = (Real.cosh (s₀ / 2) ^ 2 + 1) / 24 := by
  rw [fAsymCoeff_def, fAsymPoly, show powPoly l1Poly 1 3 = l1Poly 3 by
    simp [powPoly, Finset.sum_range_succ, l1Poly],
    show l1Poly 3 = Polynomial.C (3⁻¹ : ℝ) * invDenomPoly 2 by simp [l1Poly], invDenomPoly_two]
  simp; ring

/-- Explicit quartic linear-$h$ coefficient
$f_{1, 4}(s_0) = -\cosh(s_0 / 2)(\cosh^2(s_0 / 2) + 5) / 192$. -/
theorem fAsymCoeff_one_four (s₀ : ℝ) :
    fAsymCoeff 1 4 s₀ = -Real.cosh (s₀ / 2) * (Real.cosh (s₀ / 2) ^ 2 + 5) / 192 := by
  rw [fAsymCoeff_def, fAsymPoly, show powPoly l1Poly 1 4 = l1Poly 4 by
    simp [powPoly, Finset.sum_range_succ, l1Poly],
    show l1Poly 4 = Polynomial.C (4⁻¹ : ℝ) * invDenomPoly 3 by simp [l1Poly], invDenomPoly_three]
  simp; ring

/-- Explicit quartic quadratic-$h$ coefficient $f_{2, 4}(s_0) = \cosh^2(s_0 / 2) / 32$. -/
theorem fAsymCoeff_two_four (s₀ : ℝ) : fAsymCoeff 2 4 s₀ = Real.cosh (s₀ / 2) ^ 2 / 32 := by
  rw [fAsymCoeff_def, fAsymPoly, show powPoly l1Poly 2 4 = l1Poly 2 * l1Poly 2 by
    simp [powPoly, Finset.sum_range_succ, l1Poly],
    show l1Poly 2 = Polynomial.C (2⁻¹ : ℝ) * invDenomPoly 1 by simp [l1Poly], invDenomPoly_one]
  norm_num [Nat.factorial]; ring

private lemma fAsymCoeff_one_five (s₀ : ℝ) :
    fAsymCoeff 1 5 s₀ =
      (Real.cosh (s₀ / 2) ^ 4 + 18 * Real.cosh (s₀ / 2) ^ 2 + 5) / 1920 := by
  rw [fAsymCoeff_def, fAsymPoly, show powPoly l1Poly 1 5 = l1Poly 5 by
    simp [powPoly, Finset.sum_range_succ, l1Poly],
    show l1Poly 5 = Polynomial.C (5⁻¹ : ℝ) * invDenomPoly 4 by simp [l1Poly], invDenomPoly_four]
  simp; ring
private lemma fAsymCoeff_two_five (s₀ : ℝ) :
    fAsymCoeff 2 5 s₀ = -Real.cosh (s₀ / 2) * (Real.cosh (s₀ / 2) ^ 2 + 1) / 96 := by
  rw [fAsymCoeff_def, fAsymPoly,
    show powPoly l1Poly 2 5 = l1Poly 2 * l1Poly 3 + l1Poly 3 * l1Poly 2 by
      simp [powPoly, Finset.sum_range_succ, l1Poly],
    show l1Poly 2 = Polynomial.C (2⁻¹ : ℝ) * invDenomPoly 1 by simp [l1Poly],
    show l1Poly 3 = Polynomial.C (3⁻¹ : ℝ) * invDenomPoly 2 by simp [l1Poly],
    invDenomPoly_one, invDenomPoly_two]
  norm_num [Nat.factorial]; ring

/-- Explicit leading coefficient $g_{1, 2}(s_0) = 1 / 4$. -/
theorem gAsymCoeff_one_two (s₀ : ℝ) : gAsymCoeff 1 2 s₀ = 1 / 4 := by
  rw [gAsymCoeff_def, gAsymPoly, show powPoly l2Poly 1 2 = l2Poly 2 by
    simp [powPoly, Finset.sum_range_succ, l2Poly],
    show l2Poly 2 = Polynomial.C (2⁻¹ : ℝ) * l2DerivPoly 1 by simp [l2Poly],
    show l2DerivPoly 1 = Polynomial.C (2⁻¹ : ℝ) by simp [l2DerivPoly, numL2Poly, invDenomPoly_zero]]
  simp; ring

/-- Explicit cubic coefficient $g_{1, 3}(s_0) = -\cosh(s_0 / 2) / 12$. -/
theorem gAsymCoeff_one_three (s₀ : ℝ) : gAsymCoeff 1 3 s₀ = -Real.cosh (s₀ / 2) / 12 := by
  have hd : l2DerivPoly 2 = -Polynomial.C (4⁻¹ : ℝ) * Polynomial.X := by
    rw [l2DerivPoly, (by decide : Finset.Icc 1 2 = {1, 2}), Finset.sum_insert (by decide),
      Finset.sum_singleton, show numL2Poly 1 = Polynomial.C (2⁻¹ : ℝ) by simp [numL2Poly],
      show numL2Poly 2 = 0 by simp [numL2Poly, (by decide : ¬Odd 2)],
      invDenomPoly_one, zero_mul, add_zero]
    apply Polynomial.funext; intro x; simp; ring
  rw [gAsymCoeff_def, gAsymPoly, show powPoly l2Poly 1 3 = l2Poly 3 by
    simp [powPoly, Finset.sum_range_succ, l2Poly],
    show l2Poly 3 = Polynomial.C (3⁻¹ : ℝ) * l2DerivPoly 2 by simp [l2Poly], hd]
  simp; ring

/-! ### 3. Analytic power-series bridge and all-order asymptotic expansions -/

private lemma dslope_iter_decomp (g : ℝ → ℝ) :
    ∀ (M : ℕ) (u : ℝ), g u = (∑ m ∈ Finset.range M,
        PowerSeries.coeff m (TauCeti.taylorSeries g 0) * u ^ m) +
      u ^ M * ((Function.swap dslope 0)^[M] g) u
  | 0, u => by simp
  | M + 1, u => by
    rw [Finset.sum_range_succ, Function.iterate_succ_apply', dslope_iter_decomp g M u]
    set gm := (Function.swap dslope 0)^[M] g
    have hstep : gm u = gm 0 + u * dslope gm 0 u := by
      have h := sub_smul_dslope gm 0 u; simp only [sub_zero, smul_eq_mul] at h; linarith
    change _ + u ^ M * gm u = _ + _ + u ^ (M + 1) * dslope gm 0 u
    rw [hstep, TauCeti.coeff_taylorSeries]; change _ = _ + gm 0 * u ^ M + _; ring

private lemma analyticAt_iterate_dslope {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) :
    ∀ M : ℕ, AnalyticAt ℝ ((Function.swap dslope 0)^[M] g) 0
  | 0 => hg
  | M + 1 => by rw [Function.iterate_succ_apply']; exact (analyticAt_iterate_dslope hg M).dslope 0

private lemma isBigO_sub_taylor_range {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (N : ℕ) :
    (fun u : ℝ ↦ g u - ∑ n ∈ Finset.range N,
      PowerSeries.coeff n (TauCeti.taylorSeries g 0) * u ^ n) =O[𝓝 0] (fun u : ℝ ↦ u ^ N) := by
  set rem := (Function.swap dslope 0)^[N] g
  have hmem := (analyticAt_iterate_dslope hg N).continuousAt.tendsto
    (Metric.ball_mem_nhds (rem 0) zero_lt_one)
  refine IsBigO.of_bound (‖rem 0‖ + 1) ?_
  filter_upwards [hmem] with u hu
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hu
  have heq : g u - ∑ n ∈ Finset.range N,
      PowerSeries.coeff n (TauCeti.taylorSeries g 0) * u ^ n = u ^ N * rem u := by
    linarith [dslope_iter_decomp g N u]
  rw [heq, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [norm_sub_norm_le (rem u) (rem 0)]) (norm_nonneg _)

private lemma iteratedDeriv_exp_const_mul (a : ℝ) :
    ∀ (n : ℕ) (x : ℝ), iteratedDeriv n (fun τ : ℝ ↦ Real.exp (a * τ)) x = a ^ n * Real.exp (a * x)
  | 0, x => by simp
  | n + 1, x => by
    rw [iteratedDeriv_succ, congrArg (fun f ↦ deriv f x) (funext (iteratedDeriv_exp_const_mul a n))]
    exact (((Real.hasDerivAt_exp (a * x)).comp x ((hasDerivAt_id' x).const_mul a)).const_mul
      (a ^ n)).deriv.trans (by ring)

private lemma coeff_taylorSeries_exp_zero (m : ℕ) :
    PowerSeries.coeff m (TauCeti.taylorSeries Real.exp 0) = (m.factorial : ℝ)⁻¹ := by
  rw [(analyticAt_rexp (x := 0)).hasFPowerSeriesAt.coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars]
  have hid := iteratedDeriv_exp_const_mul 1 m 0
  simp only [one_mul, one_pow, mul_zero, Real.exp_zero] at hid
  change iteratedDeriv m (fun τ : ℝ ↦ Real.exp τ) 0 / (m.factorial : ℝ) = _
  rw [hid, one_div]

private lemma taylorSeries_deriv_zero_real {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (k : ℕ) :
    PowerSeries.coeff k (TauCeti.taylorSeries (deriv f) 0) =
      (k + 1 : ℝ) * PowerSeries.coeff (k + 1) (TauCeti.taylorSeries f 0) := by
  rw [hf.deriv.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    hf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [(Nat.cast_ne_zero.mpr k.factorial_ne_zero : (k.factorial : ℝ) ≠ 0),
    (by positivity : ((k : ℝ) + 1) ≠ 0)]

private lemma eval_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma analyticAt_const_mul {f : ℝ → ℝ} {x : ℝ} (c : ℝ) (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun τ ↦ c * f τ) x :=
  (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ c) x).mul hf

private lemma analyticAt_pow_fn {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (m : ℕ) :
    AnalyticAt ℝ (fun τ ↦ f τ ^ m) x := hf.pow m

private lemma analyticAt_comp_of_eq {f g : ℝ → ℝ} {x y : ℝ} (hg : AnalyticAt ℝ g y)
    (hf : AnalyticAt ℝ f x) (hy : f x = y) : AnalyticAt ℝ (fun τ ↦ g (f τ)) x := by
  subst hy; exact AnalyticAt.comp hg hf

private lemma coeff_pow_eq_eval_powPoly {q : PowerSeries ℝ} {p : ℕ → Polynomial ℝ} {C : ℝ}
    (hq : ∀ n, PowerSeries.coeff n q = (p n).eval C) :
    ∀ m n : ℕ, PowerSeries.coeff n (q ^ m) = (powPoly p m n).eval C
  | 0, n => by simp only [pow_zero, PowerSeries.coeff_one, powPoly]; split_ifs <;> simp
  | m + 1, n => by
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, powPoly,
      eval_sum_poly]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, coeff_pow_eq_eval_powPoly hq m k, hq (n - k)]

private lemma coeff_taylorSeries_exp_mul {L : ℝ → ℝ} {p : ℕ → Polynomial ℝ} {C : ℝ}
    (hL : AnalyticAt ℝ L 0) (hp0 : p 0 = 0) (hp1 : p 1 = 0)
    (hcoeff : ∀ n, PowerSeries.coeff n (TauCeti.taylorSeries L 0) = (p n).eval C) (a : ℝ) :
    (PowerSeries.coeff 0 (TauCeti.taylorSeries (fun τ ↦ Real.exp (a * L τ)) 0) = 1) ∧
      (PowerSeries.coeff 1 (TauCeti.taylorSeries (fun τ ↦ Real.exp (a * L τ)) 0) = 0) ∧
      ∀ n ≥ 2, PowerSeries.coeff n (TauCeti.taylorSeries (fun τ ↦ Real.exp (a * L τ)) 0) =
        ∑ m ∈ Finset.Icc 1 (n / 2),
          a ^ m * ((m.factorial : ℝ)⁻¹ * (powPoly p m n).eval C) := by
  have hL0 : L 0 = 0 := by
    have h0 := hcoeff 0
    rwa [hL.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, hp0, Polynomial.eval_zero]
      at h0
  have hmain : ∀ n : ℕ,
      PowerSeries.coeff n (TauCeti.taylorSeries (fun τ ↦ Real.exp (a * L τ)) 0) =
        ∑ m ∈ Finset.range (n + 1),
          a ^ m * ((m.factorial : ℝ)⁻¹ * (powPoly p m n).eval C) := by
    intro n; set rem := (Function.swap dslope 0)^[n + 1] Real.exp
    have hcomp_an : AnalyticAt ℝ (fun τ ↦ rem (a * L τ)) 0 :=
      analyticAt_comp_of_eq (analyticAt_iterate_dslope analyticAt_rexp (n + 1))
        (analyticAt_const_mul a hL) (by simp [hL0])
    have hfun_eq : (fun τ ↦ Real.exp (a * L τ)) =
        (fun τ ↦ ∑ m ∈ Finset.range (n + 1), (a ^ m * (m.factorial : ℝ)⁻¹) * L τ ^ m) +
        (fun τ ↦ a ^ (n + 1) * L τ ^ (n + 1) * rem (a * L τ)) := by
      ext τ; have hd := dslope_iter_decomp Real.exp (n + 1) (a * L τ)
      simp only [coeff_taylorSeries_exp_zero] at hd; rw [Pi.add_apply, hd]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)
    have hsum_an : ∀ s : Finset ℕ, AnalyticAt ℝ
        (fun τ ↦ ∑ m ∈ s, (a ^ m * (m.factorial : ℝ)⁻¹) * L τ ^ m) 0 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => exact (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) 0)
      | insert m s hm ih =>
        rw [show (fun τ ↦ ∑ k ∈ insert m s, (a ^ k * (k.factorial : ℝ)⁻¹) * L τ ^ k) =
          (fun τ ↦ (a ^ m * (m.factorial : ℝ)⁻¹) * L τ ^ m) +
          (fun τ ↦ ∑ k ∈ s, (a ^ k * (k.factorial : ℝ)⁻¹) * L τ ^ k) from
          funext fun _ ↦ Finset.sum_insert hm]
        exact (analyticAt_const_mul _ (analyticAt_pow_fn hL m)).add ih
    have htail_an : AnalyticAt ℝ (fun τ ↦ a ^ (n + 1) * L τ ^ (n + 1) * rem (a * L τ)) 0 :=
      (analyticAt_const_mul _ (analyticAt_pow_fn hL (n + 1))).mul hcomp_an
    rw [hfun_eq, TauCeti.taylorSeries_add (hsum_an _) htail_an, map_add]
    have htail_zero : PowerSeries.coeff n
        (TauCeti.taylorSeries (fun τ ↦ a ^ (n + 1) * L τ ^ (n + 1) * rem (a * L τ)) 0) = 0 := by
      have hts_mul : TauCeti.taylorSeries
          (fun τ ↦ a ^ (n + 1) * L τ ^ (n + 1) * rem (a * L τ)) 0 =
          TauCeti.taylorSeries (L ^ (n + 1)) 0 *
            TauCeti.taylorSeries (fun τ ↦ a ^ (n + 1) * rem (a * L τ)) 0 := by
        have heq : (fun τ ↦ a ^ (n + 1) * L τ ^ (n + 1) * rem (a * L τ)) =
            (L ^ (n + 1)) * (fun τ ↦ a ^ (n + 1) * rem (a * L τ)) := by ext τ; simp; ring
        rw [heq, TauCeti.taylorSeries_mul (hL.pow (n + 1))
          (analyticAt_const_mul (a ^ (n + 1)) hcomp_an)]
      have hdvd1 : (PowerSeries.X : PowerSeries ℝ) ∣ TauCeti.taylorSeries L 0 := by
        simpa using (PowerSeries.X_pow_dvd_iff (n := 1)).mpr fun m hm ↦ by
          rw [show m = 0 by omega, hcoeff 0, hp0, Polynomial.eval_zero]
      have hdvd : (PowerSeries.X : PowerSeries ℝ) ^ (n + 1) ∣
          TauCeti.taylorSeries (fun τ ↦ a ^ (n + 1) * L τ ^ (n + 1) * rem (a * L τ)) 0 := by
        rw [hts_mul, TauCeti.taylorSeries_pow hL (n + 1)]
        exact (pow_dvd_pow_of_dvd hdvd1 (n + 1)).trans (dvd_mul_right _ _)
      exact (PowerSeries.X_pow_dvd_iff.mp hdvd) n (Nat.lt_succ_self n)
    rw [htail_zero, add_zero]
    have hsum_coeff : ∀ s : Finset ℕ,
        PowerSeries.coeff n (TauCeti.taylorSeries
          (fun τ ↦ ∑ m ∈ s, (a ^ m * (m.factorial : ℝ)⁻¹) * L τ ^ m) 0) =
          ∑ m ∈ s, a ^ m * ((m.factorial : ℝ)⁻¹ * (powPoly p m n).eval C) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert m s hm ih =>
        have h1 : (fun τ ↦ ∑ k ∈ insert m s, (a ^ k * (k.factorial : ℝ)⁻¹) * L τ ^ k) =
            (fun τ ↦ (a ^ m * (m.factorial : ℝ)⁻¹) * L τ ^ m) +
            (fun τ ↦ ∑ k ∈ s, (a ^ k * (k.factorial : ℝ)⁻¹) * L τ ^ k) :=
          funext fun _ ↦ Finset.sum_insert hm
        have hterm : TauCeti.taylorSeries (fun τ ↦ (a ^ m * (m.factorial : ℝ)⁻¹) * L τ ^ m) 0 =
            PowerSeries.C (a ^ m * (m.factorial : ℝ)⁻¹) * (TauCeti.taylorSeries L 0) ^ m := by
          have hc_an : AnalyticAt ℝ (fun _ : ℝ ↦ a ^ m * (m.factorial : ℝ)⁻¹) 0 := analyticAt_const
          rw [show (fun τ ↦ (a ^ m * (m.factorial : ℝ)⁻¹) * L τ ^ m) =
            (fun _ ↦ a ^ m * (m.factorial : ℝ)⁻¹) * (L ^ m) from rfl,
            TauCeti.taylorSeries_mul hc_an (hL.pow m), TauCeti.taylorSeries_const,
            TauCeti.taylorSeries_pow hL m]
        rw [h1, TauCeti.taylorSeries_add (analyticAt_const_mul _ (analyticAt_pow_fn hL m))
          (hsum_an s), map_add, hterm, PowerSeries.coeff_C_mul,
          coeff_pow_eq_eval_powPoly hcoeff m n, ih, Finset.sum_insert hm, mul_assoc]
    exact hsum_coeff (Finset.range (n + 1))
  refine ⟨by simp [hmain 0, powPoly], ?_, fun n hn ↦ ?_⟩
  · rw [hmain 1, Finset.sum_range_succ, Finset.sum_range_one]; simp [powPoly, hp1]
  · rw [hmain n]
    have hsub : Finset.Icc 1 (n / 2) ⊆ Finset.range (n + 1) := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
    refine (Finset.sum_subset hsub fun m hm hnot ↦ ?_).symm
    rw [Finset.mem_range] at hm; rw [Finset.mem_Icc] at hnot
    by_cases hm0 : m = 0; · subst hm0; simp [powPoly, show n ≠ 0 by omega]
    · rw [powPoly_eq_zero_of_lt hp0 hp1 m n (by omega), Polynomial.eval_zero, mul_zero, mul_zero]

private noncomputable def denomFn (s₀ τ : ℝ) : ℝ :=
  Real.cosh (Real.sinh (s₀ / 2) * τ / 2) +
    Real.cosh (s₀ / 2) / Real.sinh (s₀ / 2) * Real.sinh (Real.sinh (s₀ / 2) * τ / 2)
private noncomputable def sinhDivFn (s₀ τ : ℝ) : ℝ :=
  Real.sinh (Real.sinh (s₀ / 2) * τ / 2) / Real.sinh (s₀ / 2)

private lemma denomFn_eq_sinh_div {s₀ : ℝ} (hs₀ : 0 < s₀) (τ : ℝ) :
    denomFn s₀ τ = Real.sinh ((Real.sinh (s₀ / 2) * τ + s₀) / 2) / Real.sinh (s₀ / 2) := by
  have hS : Real.sinh (s₀ / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
  rw [show (Real.sinh (s₀ / 2) * τ + s₀) / 2 = Real.sinh (s₀ / 2) * τ / 2 + s₀ / 2 by ring,
    Real.sinh_add, denomFn]; field_simp [hS]; ring

private lemma analyticAt_denomFn (s₀ : ℝ) : AnalyticAt ℝ (denomFn s₀) 0 := by
  have hlin : AnalyticAt ℝ (fun τ : ℝ ↦ Real.sinh (s₀ / 2) * τ / 2) 0 :=
    (analyticAt_const_mul (Real.sinh (s₀ / 2)) analyticAt_id).div
      (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ (2 : ℝ)) 0) (by norm_num)
  exact (analyticAt_comp_of_eq (Real.analyticAt_cosh (x := 0)) hlin (by simp)).add
    (analyticAt_const_mul _ (analyticAt_comp_of_eq (Real.analyticAt_sinh (x := 0)) hlin (by simp)))

private lemma analyticAt_sinhDivFn (s₀ : ℝ) : AnalyticAt ℝ (sinhDivFn s₀) 0 := by
  have hlin : AnalyticAt ℝ (fun τ : ℝ ↦ Real.sinh (s₀ / 2) * τ / 2) 0 :=
    (analyticAt_const_mul (Real.sinh (s₀ / 2)) analyticAt_id).div
      (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ (2 : ℝ)) 0) (by norm_num)
  have heq : sinhDivFn s₀ = fun τ ↦
      Real.sinh (Real.sinh (s₀ / 2) * τ / 2) * (Real.sinh (s₀ / 2))⁻¹ :=
    funext fun _ ↦ div_eq_mul_inv _ _
  rw [heq]
  exact (analyticAt_comp_of_eq (Real.analyticAt_sinh (x := 0)) hlin (by simp)).mul
    (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ (Real.sinh (s₀ / 2))⁻¹) 0)

private lemma iteratedDeriv_linComb_exp (a b c : ℝ) :
    ∀ (n : ℕ) (x : ℝ),
      iteratedDeriv n (fun τ : ℝ ↦ a * Real.exp (c * τ) + b * Real.exp (-c * τ)) x =
        a * c ^ n * Real.exp (c * x) + b * (-c) ^ n * Real.exp (-c * x)
  | 0, x => by simp
  | n + 1, x => by
    rw [iteratedDeriv_succ,
      congrArg (fun f ↦ deriv f x) (funext (iteratedDeriv_linComb_exp a b c n))]
    have hd1 := (((Real.hasDerivAt_exp (c * x)).comp x
      ((hasDerivAt_id' x).const_mul c)).const_mul (a * c ^ n))
    have hd2 := (((Real.hasDerivAt_exp (-c * x)).comp x
      ((hasDerivAt_id' x).const_mul (-c))).const_mul (b * (-c) ^ n))
    exact (hd1.add hd2).deriv.trans (by ring)

private lemma iteratedDeriv_linComb_exp_zero (a b c : ℝ) (n : ℕ) :
    iteratedDeriv n (fun τ : ℝ ↦ a * Real.exp (c * τ) + b * Real.exp (-c * τ)) 0 =
      a * c ^ n + b * (-c) ^ n := by
  rw [iteratedDeriv_linComb_exp]; simp

private lemma coeff_taylorSeries_denomFn {s₀ : ℝ} (hs₀ : 0 < s₀) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries (denomFn s₀) 0) =
      (denomPoly n).eval (Real.cosh (s₀ / 2)) := by
  set S := Real.sinh (s₀ / 2); set C := Real.cosh (s₀ / 2)
  have hS : S ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
  have hCS : S ^ 2 = C ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq (s₀ / 2)]
  have hexp_eq : denomFn s₀ = fun τ ↦ ((1 + C / S) / 2) * Real.exp ((S / 2) * τ) +
      ((1 - C / S) / 2) * Real.exp (-(S / 2) * τ) := by
    ext τ; unfold denomFn; change Real.cosh (S * τ / 2) + C / S * Real.sinh (S * τ / 2) = _
    rw [Real.cosh_eq, Real.sinh_eq, show S * τ / 2 = (S / 2) * τ by ring,
      show -(S / 2) * τ = -((S / 2) * τ) by ring]; field_simp [hS]; ring
  rw [(analyticAt_denomFn s₀).hasFPowerSeriesAt.coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars, hexp_eq, iteratedDeriv_linComb_exp_zero, denomPoly]
  by_cases hn : Even n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, mul_one]; obtain ⟨r, rfl⟩ := hn
    have hneg : (-(S / 2)) ^ (r + r) = (S / 2) ^ (r + r) := by
      rw [← two_mul, pow_mul, neg_sq, ← pow_mul]
    have hpowS : (S / 2) ^ (r + r) = (C ^ 2 - 1) ^ r / 2 ^ (r + r) := by
      rw [← two_mul, div_pow, pow_mul S 2 r, hCS]
    simp only [show (r + r) / 2 = r by omega, hneg, hpowS, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    field_simp [hS]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hn
    have hneg : (-(S / 2)) ^ (2 * r + 1) = -(S / 2) ^ (2 * r + 1) :=
      Odd.neg_pow ⟨r, rfl⟩ (S / 2)
    have hpowS : (S / 2) ^ (2 * r + 1) = S * (C ^ 2 - 1) ^ r / 2 ^ (2 * r + 1) := by
      rw [div_pow, pow_succ, pow_mul S 2 r, hCS, mul_comm _ S]
    simp only [show (2 * r + 1) / 2 = r by omega, hneg, hpowS, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one]; field_simp [hS]; ring

private lemma coeff_taylorSeries_sinhDivFn {s₀ : ℝ} (hs₀ : 0 < s₀) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries (sinhDivFn s₀) 0) =
      (numL2Poly n).eval (Real.cosh (s₀ / 2)) := by
  set S := Real.sinh (s₀ / 2); set C := Real.cosh (s₀ / 2)
  have hS : S ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
  have hCS : S ^ 2 = C ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq (s₀ / 2)]
  have hexp_eq : sinhDivFn s₀ = fun τ ↦
      (2 * S)⁻¹ * Real.exp ((S / 2) * τ) + (-(2 * S)⁻¹) * Real.exp (-(S / 2) * τ) := by
    ext τ; unfold sinhDivFn; change Real.sinh (S * τ / 2) / S = _
    rw [Real.sinh_eq, show S * τ / 2 = (S / 2) * τ by ring,
      show -(S / 2) * τ = -((S / 2) * τ) by ring]; field_simp [hS]; ring
  rw [(analyticAt_sinhDivFn s₀).hasFPowerSeriesAt.coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars, hexp_eq, iteratedDeriv_linComb_exp_zero, numL2Poly]
  by_cases hodd : Odd n
  · simp only [hodd, ↓reduceIte]; obtain ⟨r, rfl⟩ := hodd
    have hneg : (-(S / 2)) ^ (2 * r + 1) = -(S / 2) ^ (2 * r + 1) :=
      Odd.neg_pow ⟨r, rfl⟩ (S / 2)
    have hpowS : (S / 2) ^ (2 * r + 1) = S * (C ^ 2 - 1) ^ r / 2 ^ (2 * r + 1) := by
      rw [div_pow, pow_succ, pow_mul S 2 r, hCS, mul_comm _ S]
    simp only [show (2 * r + 1) / 2 = r by omega, hneg, hpowS, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one]; field_simp [hS]; ring
  · simp only [hodd, ↓reduceIte, Polynomial.eval_zero]
    obtain ⟨r, rfl⟩ := Nat.not_odd_iff_even.mp hodd
    have hneg : (-(S / 2)) ^ (r + r) = (S / 2) ^ (r + r) := by
      rw [← two_mul, pow_mul, neg_sq, ← pow_mul]
    rw [hneg]; ring

private lemma coeff_taylorSeries_invDenomFn {s₀ : ℝ} (hs₀ : 0 < s₀) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries (denomFn s₀)⁻¹ 0) =
      (invDenomPoly n).eval (Real.cosh (s₀ / 2)) := by
  set C := Real.cosh (s₀ / 2)
  have hd0 : denomFn s₀ 0 ≠ 0 := by simp [denomFn]
  have hd_an : AnalyticAt ℝ (denomFn s₀) 0 := analyticAt_denomFn s₀
  have hmul1 : TauCeti.taylorSeries (denomFn s₀)⁻¹ 0 *
      TauCeti.taylorSeries (denomFn s₀) 0 = 1 := by
    rw [← TauCeti.taylorSeries_mul (hd_an.inv hd0) hd_an, TauCeti.taylorSeries_congr
      (by filter_upwards [hd_an.continuousAt.eventually_ne hd0] with τ hτ
          exact inv_mul_cancel₀ hτ), TauCeti.taylorSeries_const, map_one]
  set q : PowerSeries ℝ := PowerSeries.mk fun k ↦ (invDenomPoly k).eval C
  have hmul2 : q * TauCeti.taylorSeries (denomFn s₀) 0 = 1 := by
    ext m; rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum : ∑ k ∈ Finset.range (m + 1),
        PowerSeries.coeff k q * PowerSeries.coeff (m - k) (TauCeti.taylorSeries (denomFn s₀) 0) =
        (∑ k ∈ Finset.range (m + 1), invDenomPoly k * denomPoly (m - k)).eval C := by
      rw [eval_sum_poly]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PowerSeries.coeff_mk, coeff_taylorSeries_denomFn hs₀, Polynomial.eval_mul]
    rw [hsum, sum_invDenomPoly_mul_denomPoly m]; split_ifs <;> simp
  have hunit : IsUnit (TauCeti.taylorSeries (denomFn s₀) 0) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_taylorSeries_denomFn hs₀, denomPoly_zero, Polynomial.eval_one]
    exact isUnit_one
  rw [hunit.mul_right_cancel (hmul1.trans hmul2.symm), PowerSeries.coeff_mk]

private noncomputable def l1Analytic (s₀ τ : ℝ) : ℝ :=
  2 * Real.log (Real.sinh ((Real.sinh (s₀ / 2) * τ + s₀) / 4) /
      Real.cosh ((Real.sinh (s₀ / 2) * τ + s₀) / 4)) -
    2 * Real.log (Real.sinh (s₀ / 4) / Real.cosh (s₀ / 4)) - τ

private lemma analyticAt_l1Analytic {s₀ : ℝ} (hs₀ : 0 < s₀) :
    AnalyticAt ℝ (l1Analytic s₀) 0 := by
  set lin : ℝ → ℝ := fun τ ↦ (Real.sinh (s₀ / 2) * τ + s₀) / 4
  have hlin : AnalyticAt ℝ lin 0 :=
    ((analyticAt_const_mul (Real.sinh (s₀ / 2)) analyticAt_id).add
      (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ s₀) 0)).div
      (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ (4 : ℝ)) 0) (by norm_num)
  set ratioFn : ℝ → ℝ := fun τ ↦ Real.sinh (lin τ) / Real.cosh (lin τ)
  have hratio : AnalyticAt ℝ ratioFn 0 :=
    (analyticAt_comp_of_eq Real.analyticAt_sinh hlin rfl).div
      (analyticAt_comp_of_eq Real.analyticAt_cosh hlin rfl) (Real.cosh_pos _).ne'
  have hpos : 0 < ratioFn 0 := by
    simp only [ratioFn, lin, mul_zero, zero_add]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have hlog : AnalyticAt ℝ (fun τ ↦ Real.log (ratioFn τ)) 0 :=
    analyticAt_comp_of_eq (analyticAt_log hpos) hratio rfl
  exact ((analyticAt_const_mul 2 hlog).sub
    (analyticAt_const : AnalyticAt ℝ
      (fun _ : ℝ ↦ 2 * Real.log (Real.sinh (s₀ / 4) / Real.cosh (s₀ / 4))) 0)).sub analyticAt_id

private lemma coeff_taylorSeries_l1Analytic {s₀ : ℝ} (hs₀ : 0 < s₀) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries (l1Analytic s₀) 0) =
      (l1Poly n).eval (Real.cosh (s₀ / 2)) := by
  have han := analyticAt_l1Analytic hs₀; set S := Real.sinh (s₀ / 2)
  have hS_pos : 0 < S := Real.sinh_pos_iff.mpr (by linarith)
  have hderiv_eq : deriv (l1Analytic s₀) =ᶠ[𝓝 0] fun τ ↦ (denomFn s₀ τ)⁻¹ - 1 := by
    have hopen : IsOpen {τ : ℝ | 0 < S * τ + s₀} :=
      isOpen_lt continuous_const ((continuous_const.mul continuous_id').add continuous_const)
    filter_upwards [hopen.mem_nhds (by simp [hs₀] : (0 : ℝ) ∈ {τ : ℝ | 0 < S * τ + s₀})] with τ hτ
    set u := (S * τ + s₀) / 4; have hu_pos : 0 < u := by dsimp [u]; linarith
    have hsh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu_pos
    have hch_pos : 0 < Real.cosh u := Real.cosh_pos u
    have hdu : HasDerivAt (fun y : ℝ ↦ (S * y + s₀) / 4) (S / 4) τ := by
      simpa using (((hasDerivAt_id' τ).const_mul S).add_const s₀).div_const 4
    have hsh_d : HasDerivAt (fun y ↦ Real.sinh ((S * y + s₀) / 4))
        (Real.cosh u * (S / 4)) τ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sinh u).comp τ hdu
    have hch_d : HasDerivAt (fun y ↦ Real.cosh ((S * y + s₀) / 4))
        (Real.sinh u * (S / 4)) τ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cosh u).comp τ hdu
    have hd_all : HasDerivAt (l1Analytic s₀)
        (2 * (((Real.cosh u * (S / 4)) * Real.cosh u -
          Real.sinh u * (Real.sinh u * (S / 4))) / Real.cosh u ^ 2 /
            (Real.sinh u / Real.cosh u)) - 1) τ :=
      ((((hsh_d.div hch_d hch_pos.ne').log (div_pos hsh_pos hch_pos).ne').const_mul 2).sub_const
        (2 * Real.log (Real.sinh (s₀ / 4) / Real.cosh (s₀ / 4)))).sub (hasDerivAt_id' τ)
    rw [hd_all.deriv, denomFn_eq_sinh_div hs₀ τ,
      show (S * τ + s₀) / 2 = 2 * u by dsimp [u]; ring, Real.sinh_two_mul]
    have hcs : Real.cosh u ^ 2 = 1 + Real.sinh u ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq u]
    have h1 := hsh_pos.ne'; have h2 := hch_pos.ne'; have h3 := hS_pos.ne'
    field_simp [h1, h2, h3]; rw [hcs]; ring
  have hinv_an : AnalyticAt ℝ (denomFn s₀)⁻¹ 0 := (analyticAt_denomFn s₀).inv (by simp [denomFn])
  have hc_an : AnalyticAt ℝ (fun _ : ℝ ↦ (-1 : ℝ)) 0 := analyticAt_const
  have hsub_eq : (fun τ ↦ (denomFn s₀ τ)⁻¹ - 1) = (denomFn s₀)⁻¹ + fun _ ↦ (-1 : ℝ) :=
    funext fun _ ↦ sub_eq_add_neg _ _
  rcases n with _ | _ | k
  · rw [han.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]; simp [l1Analytic, l1Poly]
  · have hd := taylorSeries_deriv_zero_real han 0
    rw [TauCeti.taylorSeries_congr hderiv_eq, hsub_eq,
      TauCeti.taylorSeries_add hinv_an hc_an, map_add, coeff_taylorSeries_invDenomFn hs₀ 0,
      invDenomPoly_zero, Polynomial.eval_one, TauCeti.taylorSeries_const, PowerSeries.coeff_C,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hd
    simp only [Nat.cast_zero, zero_add, one_mul] at hd; rw [← hd]; simp [l1Poly]
  · have hd := taylorSeries_deriv_zero_real han (k + 1)
    rw [TauCeti.taylorSeries_congr hderiv_eq, hsub_eq,
      TauCeti.taylorSeries_add hinv_an hc_an, map_add, coeff_taylorSeries_invDenomFn hs₀ (k + 1),
      TauCeti.taylorSeries_const, PowerSeries.coeff_C, ite_eq_right_iff.mpr (by omega),
      add_zero] at hd
    have hne2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hd' : (invDenomPoly (k + 1)).eval (Real.cosh (s₀ / 2)) =
        ((k + 2 : ℕ) : ℝ) *
          PowerSeries.coeff (k + 2) (TauCeti.taylorSeries (l1Analytic s₀) 0) := by
      rw [hd, show k + 1 + 1 = k + 2 from rfl]; push_cast; ring
    rw [l1Poly, ite_eq_right_iff.mpr (by omega), show k + 2 - 1 = k + 1 by omega,
      Polynomial.eval_mul, Polynomial.eval_C, hd', inv_mul_cancel_left₀ hne2]

private noncomputable def l2Analytic (s₀ τ : ℝ) : ℝ :=
  -2 * Real.log (denomFn s₀ τ) + Real.cosh (s₀ / 2) * τ

private lemma analyticAt_l2Analytic (s₀ : ℝ) : AnalyticAt ℝ (l2Analytic s₀) 0 := by
  have hpos : 0 < denomFn s₀ 0 := by simp [denomFn]
  have hlog : AnalyticAt ℝ (fun τ ↦ Real.log (denomFn s₀ τ)) 0 :=
    analyticAt_comp_of_eq (analyticAt_log hpos) (analyticAt_denomFn s₀) rfl
  exact (analyticAt_const_mul (-2) hlog).add
    (analyticAt_const_mul (Real.cosh (s₀ / 2)) analyticAt_id)

private lemma coeff_taylorSeries_l2Analytic {s₀ : ℝ} (hs₀ : 0 < s₀) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries (l2Analytic s₀) 0) =
      (l2Poly n).eval (Real.cosh (s₀ / 2)) := by
  have han := analyticAt_l2Analytic s₀; set S := Real.sinh (s₀ / 2); set C := Real.cosh (s₀ / 2)
  have hS_pos : 0 < S := Real.sinh_pos_iff.mpr (by linarith)
  have hCS : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (s₀ / 2)
  have hderiv_eq : deriv (l2Analytic s₀) =ᶠ[𝓝 0] sinhDivFn s₀ * (denomFn s₀)⁻¹ := by
    filter_upwards [(analyticAt_denomFn s₀).continuousAt.eventually
      (lt_mem_nhds (by simp [denomFn] : (0 : ℝ) < denomFn s₀ 0))] with τ hτ
    set u := S * τ / 2
    have hdu : HasDerivAt (fun y : ℝ ↦ S * y / 2) (S / 2) τ := by
      simpa using ((hasDerivAt_id' τ).const_mul S).div_const 2
    have hd_den : HasDerivAt (denomFn s₀)
        (Real.sinh u * (S / 2) + C / S * (Real.cosh u * (S / 2))) τ :=
      ((Real.hasDerivAt_cosh u).comp τ hdu).add
        (((Real.hasDerivAt_sinh u).comp τ hdu).const_mul (C / S))
    have hd_l2 : HasDerivAt (l2Analytic s₀)
        (-2 * ((Real.sinh u * (S / 2) + C / S * (Real.cosh u * (S / 2))) / denomFn s₀ τ) +
          C * 1) τ := ((hd_den.log hτ.ne').const_mul (-2)).add ((hasDerivAt_id' τ).const_mul C)
    rw [hd_l2.deriv]; change _ = sinhDivFn s₀ τ * (denomFn s₀ τ)⁻¹
    have hnum : C * denomFn s₀ τ - 2 * (Real.sinh u * (S / 2) + C / S * (Real.cosh u * (S / 2))) =
        sinhDivFn s₀ τ := by
      change C * (Real.cosh u + C / S * Real.sinh u) -
        2 * (Real.sinh u * (S / 2) + C / S * (Real.cosh u * (S / 2))) = Real.sinh u / S
      have hS_ne := hS_pos.ne'; field_simp [hS_ne]; linear_combination Real.sinh u * hCS
    have hden_ne := hτ.ne'; rw [← div_eq_mul_inv, ← hnum]; field_simp [hden_ne]; ring
  have hinv_an : AnalyticAt ℝ (denomFn s₀)⁻¹ 0 := (analyticAt_denomFn s₀).inv (by simp [denomFn])
  rcases n with _ | _ | k
  · rw [han.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    simp [l2Analytic, denomFn, l2Poly]
  · have hd := taylorSeries_deriv_zero_real han 0
    rw [TauCeti.taylorSeries_congr hderiv_eq,
      TauCeti.taylorSeries_mul (analyticAt_sinhDivFn s₀) hinv_an, PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_taylorSeries_sinhDivFn hs₀ 0,
      show numL2Poly 0 = 0 by simp [numL2Poly], Polynomial.eval_zero, zero_mul] at hd
    simp only [Nat.cast_zero, zero_add, one_mul] at hd; rw [← hd]; simp [l2Poly]
  · have hd := taylorSeries_deriv_zero_real han (k + 1)
    rw [TauCeti.taylorSeries_congr hderiv_eq,
      TauCeti.taylorSeries_mul (analyticAt_sinhDivFn s₀) hinv_an, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hd
    have hd_sum : ∑ j ∈ Finset.range (k + 2),
        PowerSeries.coeff j (TauCeti.taylorSeries (sinhDivFn s₀) 0) *
          PowerSeries.coeff (k + 1 - j) (TauCeti.taylorSeries (denomFn s₀)⁻¹ 0) =
        (l2DerivPoly (k + 1)).eval C := by
      have hsub : Finset.Icc 1 (k + 1) ⊆ Finset.range (k + 2) := fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
      rw [l2DerivPoly, eval_sum_poly, ← Finset.sum_subset hsub fun j hj hnot ↦ by
        rw [Finset.mem_range] at hj; rw [Finset.mem_Icc] at hnot
        rw [show j = 0 by omega, coeff_taylorSeries_sinhDivFn hs₀ 0,
          show numL2Poly 0 = 0 by simp [numL2Poly], Polynomial.eval_zero, zero_mul]]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_taylorSeries_sinhDivFn hs₀ j, coeff_taylorSeries_invDenomFn hs₀ (k + 1 - j),
        Polynomial.eval_mul]
    rw [hd_sum] at hd; have hne2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hd' : (l2DerivPoly (k + 1)).eval C = ((k + 2 : ℕ) : ℝ) *
        PowerSeries.coeff (k + 2) (TauCeti.taylorSeries (l2Analytic s₀) 0) := by
      rw [hd, show k + 1 + 1 = k + 2 from rfl]; push_cast; ring
    rw [l2Poly, ite_eq_right_iff.mpr (by omega), show k + 2 - 1 = k + 1 by omega,
      Polynomial.eval_mul, Polynomial.eval_C, hd', inv_mul_cancel_left₀ hne2]

private lemma one_sub_sqrt_exp_neg_eq_tanh {u : ℝ} :
    (1 - Real.sqrt (Real.exp (-u))) / (1 + Real.sqrt (Real.exp (-u))) =
      Real.sinh (u / 4) / Real.cosh (u / 4) := by
  have hsqrt : Real.sqrt (Real.exp (-u)) = Real.exp (-(u / 2)) := by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
    congr 1; ring
  rw [hsqrt, Real.sinh_eq, Real.cosh_eq]
  have he1 : Real.exp (-(u / 2)) = (Real.exp (u / 4))⁻¹ ^ 2 := by
    rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  have he2 : Real.exp (-(u / 4)) = (Real.exp (u / 4))⁻¹ := Real.exp_neg (u / 4)
  have hpos := (Real.exp_pos (u / 4)).ne'
  have hden1 : 1 + Real.exp (-(u / 2)) ≠ 0 := by linarith [Real.exp_pos (-(u / 2))]
  have hden2 : (Real.exp (u / 4) + Real.exp (-(u / 4))) / 2 ≠ 0 := by
    linarith [Real.exp_pos (u / 4), Real.exp_pos (-(u / 4))]
  rw [he1, he2]; field_simp [hpos, hden1, hden2]

private lemma chiOfRho_exp_neg_eq_inv_sinh_sq {u : ℝ} (hu : 0 < u) :
    chiOfRho (Real.exp (-u)) = (Real.sinh (u / 2) ^ 2)⁻¹ := by
  rw [chiOfRho_apply, Real.sinh_eq]
  have he1 : Real.exp (-u) = (Real.exp (u / 2))⁻¹ ^ 2 := by
    rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  have he2 : Real.exp (-(u / 2)) = (Real.exp (u / 2))⁻¹ := Real.exp_neg (u / 2)
  have hpos := (Real.exp_pos (u / 2)).ne'
  have h1mr : 1 - Real.exp (-u) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)).ne'
  have hsh : (Real.exp (u / 2) - Real.exp (-(u / 2))) / 2 ≠ 0 := by
    linarith [Real.exp_lt_exp.mpr (by linarith : -(u / 2) < u / 2)]
  rw [he1, he2]; field_simp [hpos, h1mr, hsh]; ring

/-- Truncated polynomial partial sum
$1 + \sum_{n=2}^{N-1} \mathbf{t}^n \sum_{m=1}^{\lfloor n / 2 \rfloor} h^m f_{m, n}(s_0)$ in the
crossed-channel radial monomial asymptotic expansion (`\label{qtermasym}`). -/
noncomputable def qTermPartialSum (N : ℕ) (h s₀ t : ℝ) : ℝ :=
  1 + ∑ n ∈ Finset.Ico 2 N,
    qTermVar s₀ t ^ n * ∑ m ∈ Finset.Icc 1 (n / 2), h ^ m * fAsymCoeff m n s₀

theorem qTermPartialSum_def (N : ℕ) (h s₀ t : ℝ) :
    qTermPartialSum N h s₀ t =
      1 + ∑ n ∈ Finset.Ico 2 N,
        qTermVar s₀ t ^ n * ∑ m ∈ Finset.Icc 1 (n / 2), h ^ m * fAsymCoeff m n s₀ := by rfl

/-- Truncated polynomial partial sum
$1 + \sum_{n=2}^{N-1} \mathbf{t}^n \sum_{m=1}^{\lfloor n / 2 \rfloor} \Delta^m g_{m, n}(s_0)$ in
the coherent-state prefactor asymptotic expansion (`\label{cohstateasymexp}`,
`\label{phitermasym}`). -/
noncomputable def phiTermPartialSum (N : ℕ) (Δ s₀ t : ℝ) : ℝ :=
  1 + ∑ n ∈ Finset.Ico 2 N,
    qTermVar s₀ t ^ n * ∑ m ∈ Finset.Icc 1 (n / 2), Δ ^ m * gAsymCoeff m n s₀

theorem phiTermPartialSum_def (N : ℕ) (Δ s₀ t : ℝ) :
    phiTermPartialSum N Δ s₀ t =
      1 + ∑ n ∈ Finset.Ico 2 N,
        qTermVar s₀ t ^ n * ∑ m ∈ Finset.Icc 1 (n / 2), Δ ^ m * gAsymCoeff m n s₀ := by rfl

private lemma exp_mul_sub_partialSum_isBigO {L : ℝ → ℝ} {p : ℕ → Polynomial ℝ} {C : ℝ}
    (hL : AnalyticAt ℝ L 0) (hp0 : p 0 = 0) (hp1 : p 1 = 0)
    (hcoeff : ∀ n, PowerSeries.coeff n (TauCeti.taylorSeries L 0) = (p n).eval C)
    (a : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    (fun τ : ℝ ↦ Real.exp (a * L τ) -
      (1 + ∑ n ∈ Finset.Ico 2 N, τ ^ n * ∑ m ∈ Finset.Icc 1 (n / 2),
        a ^ m * ((m.factorial : ℝ)⁻¹ * (powPoly p m n).eval C)))
      =O[𝓝 0] (fun τ : ℝ ↦ τ ^ N) := by
  have han : AnalyticAt ℝ (fun τ ↦ Real.exp (a * L τ)) 0 :=
    analyticAt_comp_of_eq (analyticAt_rexp (x := a * L 0)) (analyticAt_const_mul a hL) rfl
  obtain ⟨hc0, hc1, hcn⟩ := coeff_taylorSeries_exp_mul hL hp0 hp1 hcoeff a
  have hsum_eq : ∀ τ : ℝ, ∑ n ∈ Finset.range N,
      PowerSeries.coeff n (TauCeti.taylorSeries (fun y ↦ Real.exp (a * L y)) 0) * τ ^ n =
      1 + ∑ n ∈ Finset.Ico 2 N, τ ^ n * ∑ m ∈ Finset.Icc 1 (n / 2),
        a ^ m * ((m.factorial : ℝ)⁻¹ * (powPoly p m n).eval C) := fun τ ↦ by
    have hsplit : Finset.range N = insert 0 (insert 1 (Finset.Ico 2 N)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hc0, pow_zero, mul_one,
      hc1, zero_mul, zero_add]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun n hn ↦ by
      rw [hcn n (Finset.mem_Ico.mp hn).1, mul_comm])
  simpa only [hsum_eq] using isBigO_sub_taylor_range han N

private lemma continuousAt_isBigO_one {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    f =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound (‖f 0‖ + 1) ?_
  filter_upwards [hf.tendsto (Metric.ball_mem_nhds (f 0) zero_lt_one)] with t ht
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at ht; rw [norm_one, mul_one]
  linarith [norm_sub_norm_le (f t) (f 0)]

/-- Crossed-channel radial monomial asymptotic expansion around $t = 0$ (`\label{qtermasym}`): for
all $s_0 > 0$, $h \in \mathbb{R}$ (in particular $h > 0$), and $N \ge 2$, setting
$\rho(t) = e^{-t - s_0}$, $\rho_0 = e^{-s_0}$, and $\mathbf{t}(t) = t / \sinh(s_0 / 2)$,
$((1 - \sqrt{\rho(t)}) / (1 + \sqrt{\rho(t)}))^{2h} =
((1 - \sqrt{\rho_0}) / (1 + \sqrt{\rho_0}))^{2h} e^{h \mathbf{t}}
(1 + \sum_{n=2}^{N-1} \mathbf{t}^n \sum_{m=1}^{\lfloor n/2 \rfloor} h^m f_{m, n}(s_0)) +
O(\mathbf{t}^N)$. -/
theorem qTerm_asymptotic {s₀ : ℝ} (hs₀ : 0 < s₀) (h : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    (fun t : ℝ ↦
      ((1 - Real.sqrt (Real.exp (-t - s₀))) / (1 + Real.sqrt (Real.exp (-t - s₀)))) ^ (2 * h) -
        ((1 - Real.sqrt (Real.exp (-s₀))) / (1 + Real.sqrt (Real.exp (-s₀)))) ^ (2 * h) *
          Real.exp (h * qTermVar s₀ t) * qTermPartialSum N h s₀ t)
      =O[𝓝 0] (fun t : ℝ ↦ qTermVar s₀ t ^ N) := by
  set S := Real.sinh (s₀ / 2); have hS_pos : 0 < S := Real.sinh_pos_iff.mpr (by linarith)
  have hq_tend : Tendsto (qTermVar s₀) (𝓝 0) (𝓝 0) :=
    (continuous_id.div_const S).tendsto' 0 0 (zero_div S)
  have hcore := (exp_mul_sub_partialSum_isBigO (analyticAt_l1Analytic hs₀) (by simp [l1Poly])
    (by simp [l1Poly]) (coeff_taylorSeries_l1Analytic hs₀) h hN).comp_tendsto hq_tend
  set c₀ := ((1 - Real.sqrt (Real.exp (-s₀))) / (1 + Real.sqrt (Real.exp (-s₀)))) ^ (2 * h)
  have hexp_O : (fun t : ℝ ↦ c₀ * Real.exp (h * qTermVar s₀ t)) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    continuousAt_isBigO_one (by unfold qTermVar; fun_prop)
  refine (hexp_O.mul hcore).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ one_mul _)
  have hopen : IsOpen {t : ℝ | 0 < t + s₀} :=
    isOpen_lt continuous_const (continuous_id'.add continuous_const)
  filter_upwards [hopen.mem_nhds (by simp [hs₀] : (0 : ℝ) ∈ {t : ℝ | 0 < t + s₀})] with t ht
  have hSt : S * qTermVar s₀ t = t := mul_div_cancel₀ t hS_pos.ne'
  have hp_t : 0 < Real.sinh ((S * qTermVar s₀ t + s₀) / 4) /
      Real.cosh ((S * qTermVar s₀ t + s₀) / 4) := by
    rw [hSt]; exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have hp_0 : 0 < Real.sinh (s₀ / 4) / Real.cosh (s₀ / 4) :=
    div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have hrpow_eq : ((1 - Real.sqrt (Real.exp (-t - s₀))) /
      (1 + Real.sqrt (Real.exp (-t - s₀)))) ^ (2 * h) =
      c₀ * Real.exp (h * qTermVar s₀ t) * Real.exp (h * l1Analytic s₀ (qTermVar s₀ t)) := by
    dsimp [c₀, l1Analytic]
    rw [show -t - s₀ = -(S * qTermVar s₀ t + s₀) by rw [hSt]; ring,
      one_sub_sqrt_exp_neg_eq_tanh, one_sub_sqrt_exp_neg_eq_tanh, Real.rpow_def_of_pos hp_t,
      Real.rpow_def_of_pos hp_0, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hps : (1 + ∑ n ∈ Finset.Ico 2 N, qTermVar s₀ t ^ n * ∑ m ∈ Finset.Icc 1 (n / 2),
      h ^ m * ((m.factorial : ℝ)⁻¹ * (powPoly l1Poly m n).eval (Real.cosh (s₀ / 2)))) =
      qTermPartialSum N h s₀ t := by
    rw [qTermPartialSum_def]; congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [fAsymCoeff_def, fAsymPoly, Polynomial.eval_mul, Polynomial.eval_C]
  change (c₀ * Real.exp (h * qTermVar s₀ t)) *
      (Real.exp (h * l1Analytic s₀ (qTermVar s₀ t)) - _) = _
  rw [hps, hrpow_eq]; ring

/-- Coherent-state prefactor asymptotic expansion around $t = 0$ (`\label{cohstateasymexp}`,
`\label{phitermasym}`): for all $\Delta \in \mathbb{R}$ (in particular $\Delta > 0$), $s_0 > 0$,
and $N \ge 2$, setting $\rho(t) = e^{-t - s_0}$, $\rho_0 = e^{-s_0}$, and
$\mathbf{t}(t) = t / \sinh(s_0 / 2)$,
$(4\rho(t) / (1 - \rho(t))^2)^\Delta =
(4\rho_0 / (1 - \rho_0)^2)^\Delta e^{-t \Delta \coth(s_0 / 2)}
(1 + \sum_{n=2}^{N-1} \mathbf{t}^n \sum_{m=1}^{\lfloor n/2 \rfloor} \Delta^m g_{m, n}(s_0)) +
O(\mathbf{t}^N)$. -/
theorem phiTerm_asymptotic (Δ : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) {N : ℕ} (hN : 2 ≤ N) :
    (fun t : ℝ ↦
      chiOfRho (Real.exp (-t - s₀)) ^ Δ -
        chiOfRho (Real.exp (-s₀)) ^ Δ *
          Real.exp (-t * Δ * (Real.cosh (s₀ / 2) / Real.sinh (s₀ / 2))) *
            phiTermPartialSum N Δ s₀ t)
      =O[𝓝 0] (fun t : ℝ ↦ qTermVar s₀ t ^ N) := by
  set S := Real.sinh (s₀ / 2); set C := Real.cosh (s₀ / 2)
  have hS_pos : 0 < S := Real.sinh_pos_iff.mpr (by linarith)
  have hq_tend : Tendsto (qTermVar s₀) (𝓝 0) (𝓝 0) :=
    (continuous_id.div_const S).tendsto' 0 0 (zero_div S)
  have hcore := (exp_mul_sub_partialSum_isBigO (analyticAt_l2Analytic s₀) (by simp [l2Poly])
    (by simp [l2Poly]) (coeff_taylorSeries_l2Analytic hs₀) Δ hN).comp_tendsto hq_tend
  set c₀ := chiOfRho (Real.exp (-s₀)) ^ Δ
  have hexp_O : (fun t : ℝ ↦ c₀ * Real.exp (-t * Δ * (C / S))) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    continuousAt_isBigO_one (by fun_prop)
  refine (hexp_O.mul hcore).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ one_mul _)
  have hopen : IsOpen {t : ℝ | 0 < t + s₀} :=
    isOpen_lt continuous_const (continuous_id'.add continuous_const)
  filter_upwards [hopen.mem_nhds (by simp [hs₀] : (0 : ℝ) ∈ {t : ℝ | 0 < t + s₀})] with t ht
  have hSt : S * qTermVar s₀ t = t := mul_div_cancel₀ t hS_pos.ne'
  have hsh_t_pos : 0 < Real.sinh ((S * qTermVar s₀ t + s₀) / 2) := by
    rw [hSt]; exact Real.sinh_pos_iff.mpr (by linarith)
  have hrpow_eq : chiOfRho (Real.exp (-t - s₀)) ^ Δ =
      c₀ * Real.exp (-t * Δ * (C / S)) * Real.exp (Δ * l2Analytic s₀ (qTermVar s₀ t)) := by
    dsimp [c₀, l2Analytic]
    rw [show -t - s₀ = -(S * qTermVar s₀ t + s₀) by rw [hSt]; ring,
      chiOfRho_exp_neg_eq_inv_sinh_sq (by rw [hSt]; exact ht), chiOfRho_exp_neg_eq_inv_sinh_sq hs₀,
      Real.rpow_def_of_pos (inv_pos.mpr (sq_pos_of_pos hsh_t_pos)),
      Real.rpow_def_of_pos (inv_pos.mpr (sq_pos_of_pos hS_pos)), ← Real.exp_add, ← Real.exp_add,
      Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow, denomFn_eq_sinh_div hs₀,
      Real.log_div hsh_t_pos.ne' hS_pos.ne']
    congr 1; have hS_ne := hS_pos.ne'; rw [show qTermVar s₀ t = t / S from rfl]
    push_cast; field_simp [hS_ne]; ring
  have hps : (1 + ∑ n ∈ Finset.Ico 2 N, qTermVar s₀ t ^ n * ∑ m ∈ Finset.Icc 1 (n / 2),
      Δ ^ m * ((m.factorial : ℝ)⁻¹ * (powPoly l2Poly m n).eval C)) =
      phiTermPartialSum N Δ s₀ t := by
    rw [phiTermPartialSum_def]; congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [gAsymCoeff_def, gAsymPoly, Polynomial.eval_mul, Polynomial.eval_C]
  change (c₀ * Real.exp (-t * Δ * (C / S))) *
      (Real.exp (Δ * l2Analytic s₀ (qTermVar s₀ t)) - _) = _
  rw [hps, hrpow_eq]; ring

/-! ### 4. Statement discrepancy counterexamples -/

private lemma isBigO_qTermVar_pow_succ_imp_zero {k : ℕ} {s₀ c : ℝ} {φ : ℝ → ℝ} (hs₀ : 0 < s₀)
    (hφ_cont : ContinuousAt φ 0) (hφ0 : 0 < φ 0)
    (hO : (fun t : ℝ ↦ φ t * (qTermVar s₀ t ^ k * c)) =O[𝓝 0]
      (fun t : ℝ ↦ qTermVar s₀ t ^ (k + 1))) :
    c = 0 := by
  by_contra hc; set S := Real.sinh (s₀ / 2)
  have hS_pos : 0 < S := Real.sinh_pos_iff.mpr (by linarith)
  have htau := hO.comp_tendsto ((continuous_id.const_mul S).tendsto' 0 0 (mul_zero S))
  rw [isBigO_iff] at htau; obtain ⟨M, hM⟩ := htau
  have hq : ∀ τ : ℝ, qTermVar s₀ (S * τ) = τ := fun τ ↦ by
    rw [qTermVar_def]; exact mul_div_cancel_left₀ τ hS_pos.ne'
  have hφ_tau : ContinuousAt (fun τ : ℝ ↦ φ (S * τ)) 0 := by
    have h0 : S * (0 : ℝ) = 0 := mul_zero S
    exact (h0 ▸ hφ_cont).comp (continuous_const.mul continuous_id').continuousAt
  have hhalf : ∀ᶠ τ in 𝓝 (0 : ℝ), φ 0 / 2 ≤ φ (S * τ) :=
    (hφ_tau.eventually (lt_mem_nhds (by simp [hφ0] : φ 0 / 2 < φ (S * 0)))).mono fun _ h ↦ h.le
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hM.and hhalf)
  set τ₀ := min (δ / 2) ((φ 0 / 2 * |c|) / (2 * (|M| + 1)))
  have hτ₀_pos : 0 < τ₀ := lt_min (by linarith)
    (div_pos (mul_pos (half_pos hφ0) (abs_pos.mpr hc)) (by positivity))
  have hτ₀_mem : τ₀ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hτ₀_pos.le]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨hbound, hlow⟩ := hball τ₀ hτ₀_mem; dsimp only [Function.comp_def, id_eq] at hbound
  rw [hq τ₀, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_pos hτ₀_pos, abs_of_pos (lt_of_lt_of_le (half_pos hφ0) hlow), pow_succ] at hbound
  have h1 : φ 0 / 2 * (τ₀ ^ k * |c|) ≤ (|M| + 1) * (τ₀ ^ k * τ₀) :=
    ((mul_le_mul_of_nonneg_right hlow (by positivity)).trans hbound).trans
      (mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) (by positivity))
  have h2 : φ 0 / 2 * |c| ≤ (|M| + 1) * τ₀ := by nlinarith [pow_pos hτ₀_pos k]
  have h3 : (|M| + 1) * τ₀ ≤ (φ 0 / 2 * |c|) / 2 := by
    have hden : (2 * (|M| + 1) : ℝ) ≠ 0 := by positivity
    calc (|M| + 1) * τ₀
        ≤ (|M| + 1) * ((φ 0 / 2 * |c|) / (2 * (|M| + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (φ 0 / 2 * |c|) / 2 := by field_simp [hden]
  have hpos_num : 0 < φ 0 / 2 * |c| := mul_pos (half_pos hφ0) (abs_pos.mpr hc); linarith

private lemma isBigO_mul_const_right {f : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) :
    f =O[𝓝 0] (fun t ↦ f t * c) := by
  refine IsBigO.of_bound (‖c‖⁻¹) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, mul_comm (‖f t‖), ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

/-- Whenever $\sum_{m=1}^{\lfloor N/2 \rfloor} h^m f_{m, N}(s_0) \ne 0$, the literal remainder
expression $O(\mathbf{t}^N \sum_{m=1}^{\lfloor N/2 \rfloor} h^m f_{m, N}(s_0))$ in Lemma A.1 is
equivalent to $O(\mathbf{t}^N)$. -/
theorem qTerm_asymptotic_paper_form_of_ne_zero {s₀ : ℝ} (hs₀ : 0 < s₀) (h : ℝ)
    {N : ℕ} (hN : 2 ≤ N)
    (hc : ∑ m ∈ Finset.Icc 1 (N / 2), h ^ m * fAsymCoeff m N s₀ ≠ 0) :
    (fun t : ℝ ↦
      ((1 - Real.sqrt (Real.exp (-t - s₀))) / (1 + Real.sqrt (Real.exp (-t - s₀)))) ^ (2 * h) -
        ((1 - Real.sqrt (Real.exp (-s₀))) / (1 + Real.sqrt (Real.exp (-s₀)))) ^ (2 * h) *
          Real.exp (h * qTermVar s₀ t) * qTermPartialSum N h s₀ t)
      =O[𝓝 0] (fun t : ℝ ↦
        qTermVar s₀ t ^ N * ∑ m ∈ Finset.Icc 1 (N / 2), h ^ m * fAsymCoeff m N s₀) :=
  (qTerm_asymptotic hs₀ h hN).trans (isBigO_mul_const_right hc)

/-- Whenever $\sum_{m=1}^{\lfloor N/2 \rfloor} \Delta^m g_{m, N}(s_0) \ne 0$, the literal
remainder expression $O(\mathbf{t}^N \sum_{m=1}^{\lfloor N/2 \rfloor} \Delta^m g_{m, N}(s_0))$ in
Lemma A.2 is equivalent to $O(\mathbf{t}^N)$. -/
theorem phiTerm_asymptotic_paper_form_of_ne_zero (Δ : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀)
    {N : ℕ} (hN : 2 ≤ N)
    (hc : ∑ m ∈ Finset.Icc 1 (N / 2), Δ ^ m * gAsymCoeff m N s₀ ≠ 0) :
    (fun t : ℝ ↦
      chiOfRho (Real.exp (-t - s₀)) ^ Δ -
        chiOfRho (Real.exp (-s₀)) ^ Δ *
          Real.exp (-t * Δ * (Real.cosh (s₀ / 2) / Real.sinh (s₀ / 2))) *
            phiTermPartialSum N Δ s₀ t)
      =O[𝓝 0] (fun t : ℝ ↦
        qTermVar s₀ t ^ N * ∑ m ∈ Finset.Icc 1 (N / 2), Δ ^ m * gAsymCoeff m N s₀) :=
  (phiTerm_asymptotic Δ hs₀ hN).trans (isBigO_mul_const_right hc)

/-- Counterexample to the literal
$O(\mathbf{t}^N \sum_{m=1}^{\lfloor N/2 \rfloor} h^m f_{m, N}(s_0))$ remainder factor in Lemma A.1
at $N = 4$: for every $s_0 > 0$ (in particular $s_0 = 1$), setting
$h = (\cosh^2(s_0 / 2) + 5) / (6 \cosh(s_0 / 2)) > 0$ makes the $N = 4$ coefficient sum vanish
identically while the remainder is nonzero on every punctured neighborhood of $t = 0$. -/
theorem qTerm_paper_remainder_zero_at_N4_counterexample {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ h > 0,
      (∑ m ∈ Finset.Icc 1 (4 / 2), h ^ m * fAsymCoeff m 4 s₀ = 0) ∧
        ¬ ((fun t : ℝ ↦
          ((1 - Real.sqrt (Real.exp (-t - s₀))) / (1 + Real.sqrt (Real.exp (-t - s₀)))) ^ (2 * h) -
            ((1 - Real.sqrt (Real.exp (-s₀))) / (1 + Real.sqrt (Real.exp (-s₀)))) ^ (2 * h) *
              Real.exp (h * qTermVar s₀ t) * qTermPartialSum 4 h s₀ t)
          =O[𝓝 0] (fun t : ℝ ↦
            qTermVar s₀ t ^ 4 * ∑ m ∈ Finset.Icc 1 (4 / 2), h ^ m * fAsymCoeff m 4 s₀)) := by
  set C := Real.cosh (s₀ / 2); have hC_pos : 0 < C := Real.cosh_pos (s₀ / 2)
  set h := (C ^ 2 + 5) / (6 * C); have hh_pos : 0 < h := div_pos (by positivity) (by positivity)
  have hsum4 : ∑ m ∈ Finset.Icc 1 (4 / 2), h ^ m * fAsymCoeff m 4 s₀ = 0 := by
    rw [(by decide : Finset.Icc 1 (4 / 2) = {1, 2}), Finset.sum_insert (by decide),
      Finset.sum_singleton, pow_one, fAsymCoeff_one_four, fAsymCoeff_two_four]
    change h * (-C * (C ^ 2 + 5) / 192) + h ^ 2 * (C ^ 2 / 32) = 0
    dsimp [h]; field_simp [hC_pos.ne']; ring
  refine ⟨h, hh_pos, hsum4, fun hbigO ↦ ?_⟩
  rw [hsum4] at hbigO; simp only [mul_zero] at hbigO
  have hO6 : (fun t : ℝ ↦
      ((1 - Real.sqrt (Real.exp (-t - s₀))) / (1 + Real.sqrt (Real.exp (-t - s₀)))) ^ (2 * h) -
        ((1 - Real.sqrt (Real.exp (-s₀))) / (1 + Real.sqrt (Real.exp (-s₀)))) ^ (2 * h) *
          Real.exp (h * qTermVar s₀ t) * qTermPartialSum 4 h s₀ t)
      =O[𝓝 0] (fun t : ℝ ↦ qTermVar s₀ t ^ 6) := hbigO.trans (isBigO_zero _ _)
  have hdiff := hO6.sub (qTerm_asymptotic hs₀ h (N := 6) (by omega))
  set c₅ := ∑ m ∈ Finset.Icc 1 (5 / 2), h ^ m * fAsymCoeff m 5 s₀
  have hps6 : ∀ t, qTermPartialSum 6 h s₀ t =
      qTermPartialSum 4 h s₀ t + qTermVar s₀ t ^ 5 * c₅ := fun t ↦ by
    rw [qTermPartialSum_def, qTermPartialSum_def,
      show Finset.Ico 2 6 = insert 5 (insert 4 (Finset.Ico 2 4)) by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), hsum4, mul_zero, zero_add]
    dsimp [c₅]; ring
  set φ : ℝ → ℝ := fun t ↦
    ((1 - Real.sqrt (Real.exp (-s₀))) / (1 + Real.sqrt (Real.exp (-s₀)))) ^ (2 * h) *
      Real.exp (h * qTermVar s₀ t)
  have hφ0 : 0 < φ 0 := by
    dsimp [φ]; rw [qTermVar_zero, mul_zero, Real.exp_zero, mul_one, one_sub_sqrt_exp_neg_eq_tanh]
    exact Real.rpow_pos_of_pos (div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)) _
  have hc₅_zero : c₅ = 0 := isBigO_qTermVar_pow_succ_imp_zero (k := 5) hs₀
    (by unfold φ qTermVar; fun_prop) hφ0
    (hdiff.congr' (by filter_upwards with t; dsimp [φ]; rw [hps6 t]; ring) EventuallyEq.rfl)
  dsimp [c₅] at hc₅_zero
  rw [(by decide : Finset.Icc 1 (5 / 2) = {1, 2}), Finset.sum_insert (by decide),
    Finset.sum_singleton, pow_one, fAsymCoeff_one_five, fAsymCoeff_two_five] at hc₅_zero
  change h * ((C ^ 4 + 18 * C ^ 2 + 5) / 1920) + h ^ 2 * (-C * (C ^ 2 + 1) / 96) = 0 at hc₅_zero
  have hneg : h * ((C ^ 4 + 18 * C ^ 2 + 5) / 1920) + h ^ 2 * (-C * (C ^ 2 + 1) / 96) =
      -h * (7 * C ^ 4 + 6 * C ^ 2 + 35) / 5760 := by
    dsimp [h]; field_simp [hC_pos.ne']; ring
  rw [hneg] at hc₅_zero
  have hpos_rhs : 0 < h * (7 * C ^ 4 + 6 * C ^ 2 + 35) / 5760 := by positivity
  linarith

/-- Discrepancy witness for the exponent range $((m - n + 2)/2, (n - m - 2)/2)$ printed in
Lemma A.2 (`main.tex:1780`):
1. At $(m, n) = (1, 2)$, the printed upper bound $(2 - 1 - 2)/2 = -1/2$ is strictly below the
   printed lower bound $(1 - 2 + 2)/2 = 1/2$, while any scalar $\tilde{g}_{1, 2}$ satisfying the
   $N = 3$ asymptotic expansion of Lemma A.2 must equal $1 / 4 \ne 0$.
2. At $(m, n) = (1, 3)$, the printed bounds collapse to $[0, 0]$ (allowing only $s_0$-independent
   constants $b_0 e^{0 \cdot s_0} = b_0$), while any scalar $\tilde{g}_{1, 3}$ satisfying the
   $N = 4$ asymptotic expansion of Lemma A.2 equals $-\cosh(s_0 / 2) / 12$, which takes distinct
   values at $s_0 = 1$ and $s_0 = 2$. -/
theorem phiTerm_paper_exponent_range_counterexample :
    (((2 : ℝ) - 1 - 2) / 2 < ((1 : ℝ) - 2 + 2) / 2 ∧
      ∀ (s₀ Δ : ℝ), 0 < s₀ → 0 < Δ → ∀ g₁₂ : ℝ,
        (fun t : ℝ ↦
          chiOfRho (Real.exp (-t - s₀)) ^ Δ -
            chiOfRho (Real.exp (-s₀)) ^ Δ *
              Real.exp (-t * Δ * (Real.cosh (s₀ / 2) / Real.sinh (s₀ / 2))) *
                (1 + qTermVar s₀ t ^ 2 * (Δ * g₁₂)))
          =O[𝓝 0] (fun t : ℝ ↦ qTermVar s₀ t ^ 3) → g₁₂ = 1 / 4) ∧
    ((((1 : ℝ) - 3 + 2) / 2 = 0 ∧ ((3 : ℝ) - 1 - 2) / 2 = 0) ∧
      ∀ (s₀ Δ : ℝ), 0 < s₀ → 0 < Δ → ∀ g₁₃ : ℝ,
        (fun t : ℝ ↦
          chiOfRho (Real.exp (-t - s₀)) ^ Δ -
            chiOfRho (Real.exp (-s₀)) ^ Δ *
              Real.exp (-t * Δ * (Real.cosh (s₀ / 2) / Real.sinh (s₀ / 2))) *
                (1 + qTermVar s₀ t ^ 2 * (Δ * gAsymCoeff 1 2 s₀) +
                  qTermVar s₀ t ^ 3 * (Δ * g₁₃)))
          =O[𝓝 0] (fun t : ℝ ↦ qTermVar s₀ t ^ 4) →
        g₁₃ = -Real.cosh (s₀ / 2) / 12) ∧
    gAsymCoeff 1 3 1 ≠ gAsymCoeff 1 3 2 := by
  refine ⟨⟨by norm_num, fun s₀ Δ hs₀ hΔ g₁₂ hO ↦ ?_⟩,
    ⟨⟨by norm_num, by norm_num⟩, fun s₀ Δ hs₀ hΔ g₁₃ hO ↦ ?_⟩, ?_⟩
  · have hdiff := (phiTerm_asymptotic Δ hs₀ (N := 3) (by omega)).sub hO
    have hp3 : ∀ t, phiTermPartialSum 3 Δ s₀ t =
        1 + qTermVar s₀ t ^ 2 * (Δ * (1 / 4)) := fun t ↦ by
      rw [phiTermPartialSum_def, (by decide : Finset.Ico 2 3 = {2}), Finset.sum_singleton,
        (by decide : Finset.Icc 1 (2 / 2) = {1}), Finset.sum_singleton, pow_one, gAsymCoeff_one_two]
    set φ : ℝ → ℝ := fun t ↦ chiOfRho (Real.exp (-s₀)) ^ Δ *
      Real.exp (-t * Δ * (Real.cosh (s₀ / 2) / Real.sinh (s₀ / 2)))
    have hφ0 : 0 < φ 0 := by
      dsimp [φ]; simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
      exact Real.rpow_pos_of_pos
        (chiOfRho_pos ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩) Δ
    have hc := isBigO_qTermVar_pow_succ_imp_zero (k := 2) hs₀ (by unfold φ; fun_prop) hφ0
      (c := Δ * (g₁₂ - 1 / 4))
      (hdiff.congr' (by filter_upwards with t; dsimp [φ]; rw [hp3 t]; ring) EventuallyEq.rfl)
    rcases mul_eq_zero.mp hc with h0 | h0 <;> linarith
  · have hdiff := (phiTerm_asymptotic Δ hs₀ (N := 4) (by omega)).sub hO
    have hp4 : ∀ t, phiTermPartialSum 4 Δ s₀ t =
        1 + qTermVar s₀ t ^ 2 * (Δ * gAsymCoeff 1 2 s₀) +
          qTermVar s₀ t ^ 3 * (Δ * (-Real.cosh (s₀ / 2) / 12)) := fun t ↦ by
      rw [phiTermPartialSum_def, (by decide : Finset.Ico 2 4 = {2, 3}),
        Finset.sum_insert (by decide), Finset.sum_singleton,
        (by decide : Finset.Icc 1 (2 / 2) = {1})]
      simp only [Finset.sum_singleton, pow_one, gAsymCoeff_one_three]; ring
    set φ : ℝ → ℝ := fun t ↦ chiOfRho (Real.exp (-s₀)) ^ Δ *
      Real.exp (-t * Δ * (Real.cosh (s₀ / 2) / Real.sinh (s₀ / 2)))
    have hφ0 : 0 < φ 0 := by
      dsimp [φ]; simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
      exact Real.rpow_pos_of_pos
        (chiOfRho_pos ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩) Δ
    have hc := isBigO_qTermVar_pow_succ_imp_zero (k := 3) hs₀ (by unfold φ; fun_prop) hφ0
      (c := Δ * (g₁₃ - (-Real.cosh (s₀ / 2) / 12)))
      (hdiff.congr' (by filter_upwards with t; dsimp [φ]; rw [hp4 t]; ring) EventuallyEq.rfl)
    rcases mul_eq_zero.mp hc with h0 | h0 <;> linarith
  · rw [gAsymCoeff_one_three, gAsymCoeff_one_three]; intro heq
    exact (Real.cosh_lt_cosh.mpr (by norm_num : |(1 / 2 : ℝ)| < |2 / 2|)).ne (by linarith)

end Papers.arxiv_2603_28853
