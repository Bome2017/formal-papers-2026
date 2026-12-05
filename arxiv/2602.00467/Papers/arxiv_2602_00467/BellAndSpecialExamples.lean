module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Taekyun Kim, "Logarithms and
   Stirling numbers associated with delta series", arXiv:2602.00467,
   https://arxiv.org/abs/2602.00467. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00467.DeltaSeries
public import Papers.arxiv_2602_00467.InversionAndBell
public import Papers.arxiv_2602_00467.ClassicalAndCentralExamples
public import Papers.arxiv_2602_00467.ClassicalAndLahExamples
public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import PaperLib.Combinatorics.Enumerative.ExponentialBell

import TauCeti.Algebra.Module.Rat
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Bell, Degenerate Bell, Mittag-Leffler, and Order-(-1) Laguerre Examples
Formalization of Section 3, Examples `(i)` through `(o)` of Dae San Kim and Taekyun Kim,
*Logarithms and Stirling numbers associated with delta series* (`arXiv:2602.00467`), over an
arbitrary commutative $\mathbb{Q}$-algebra $R$ under standard Lean axioms:
- General delta-series composition laws for compositional inverses, divided-power coefficients,
  associated Stirling numbers, and associated logarithms;
- Example `(i)`: Lah-Bell polynomials $LB_n(x)$;
- Example `(j)`: degenerate Lah-Bell polynomials $LB_{n, \lambda}(x)$ and degenerate Lah numbers
  $L_\lambda(n, k)$ uniformly for all $\lambda \in R$;
- Example `(k)`: Bell polynomials $\mathrm{Bel}_n(x)$;
- Example `(l)`: partially degenerate Bell polynomials $\mathrm{Bel}_{n, \lambda}(x)$;
- Example `(m)`: fully degenerate Bell polynomials $\phi_{n, \lambda}(x)$;
- Example `(n)`: Mittag-Leffler polynomials $M_n(x)$;
- Example `(o)`: Laguerre polynomials of order $-1$, $L_n^{(-1)}(x)$.
-/

@[expose] public section

namespace Papers.arxiv_2602_00467

open Finset
open PowerSeries (constantCoeff exp log subst HasSubst)

/-! ### Private algebraic and factorial helpers -/

section Helpers

private lemma rat_inv_mul_fac {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * algebraMap ℚ R (n.factorial : ℚ) = 1 := by
  rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
private lemma rat_fac_div_split {R : Type*} [CommRing R] [Algebra ℚ R] (n l k : ℕ) :
    algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) =
      algebraMap ℚ R ((n.factorial : ℚ) / (l.factorial : ℚ)) *
        algebraMap ℚ R ((l.factorial : ℚ) / (k.factorial : ℚ)) := by
  rw [← map_mul]; congr 1
  have hl : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  field_simp
private lemma delta_coeff_exp_sub_one_pow {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        PowerSeries.coeff n ((exp R - 1) ^ k) =
      (Nat.stirlingSecond n k : R) := by
  rw [PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, PowerSeries.coeff_smul,
    smul_eq_mul, PowerSeries.coeff_stirlingSecondPow, ← mul_assoc, ← map_natCast (algebraMap ℚ R),
    ← map_mul, div_eq_mul_inv,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), ← map_mul,
    div_eq_mul_inv, mul_left_comm,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_one, map_natCast]
private lemma delta_coeff_log_pow {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        PowerSeries.coeff n ((log R) ^ k) =
      (Nat.signedStirlingFirst n k : R) := by
  rw [PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, PowerSeries.coeff_smul,
    smul_eq_mul, PowerSeries.coeff_stirlingFirstPow, ← mul_assoc, ← map_natCast (algebraMap ℚ R),
    ← map_mul, div_eq_mul_inv,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), ← map_mul,
    div_eq_mul_inv, mul_left_comm,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_one, map_intCast]
private lemma coeff_pow_lt {R : Type*} [CommRing R] {h : PowerSeries R}
    (hh : constantCoeff h = 0) {n k : ℕ} (hnk : n < k) : PowerSeries.coeff n (h ^ k) = 0 :=
  PowerSeries.coeff_of_lt_order n
    ((Nat.cast_lt.mpr hnk).trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hh))
private lemma constantCoeff_map_ps {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (g : PowerSeries R) : constantCoeff (PowerSeries.map φ g) = φ (constantCoeff g) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
private lemma map_subst_ps {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a : PowerSeries R} (ha : HasSubst a) (f : PowerSeries R) :
    PowerSeries.map φ (f.subst a) = (f.map φ).subst (a.map φ) := PowerSeries.map_subst ha f
private lemma constantCoeff_rescale_eq {R : Type*} [CommRing R] (c : R) (f : PowerSeries R) :
    constantCoeff (PowerSeries.rescale c f) = constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, pow_zero, one_mul]
private lemma C_mul_C_ps {R : Type*} [CommRing R] (a b : R) :
    (PowerSeries.C a : PowerSeries R) * PowerSeries.C b = PowerSeries.C (a * b) := by
  ext n; cases n <;> simp
private lemma subst_subst_ps {R : Type*} [CommRing R] (f a b : PowerSeries R)
    (ha : HasSubst a) (hb : HasSubst b) :
    PowerSeries.subst b (PowerSeries.subst a f) = PowerSeries.subst (PowerSeries.subst b a) f :=
  PowerSeries.subst_comp_subst_apply ha hb f
private lemma subst_sub_ps {R : Type*} [CommRing R] (f g a : PowerSeries R) (ha : HasSubst a) :
    PowerSeries.subst a (f - g) = PowerSeries.subst a f - PowerSeries.subst a g :=
  PowerSeries.subst_sub ha f g
private lemma subst_mul_ps {R : Type*} [CommRing R] (f g a : PowerSeries R) (ha : HasSubst a) :
    PowerSeries.subst a (f * g) = PowerSeries.subst a f * PowerSeries.subst a g :=
  PowerSeries.subst_mul ha f g
private lemma subst_add_ps {R : Type*} [CommRing R] (f g a : PowerSeries R) (ha : HasSubst a) :
    PowerSeries.subst a (f + g) = PowerSeries.subst a f + PowerSeries.subst a g :=
  PowerSeries.subst_add ha f g
private lemma subst_neg_ps {R : Type*} [CommRing R] (f a : PowerSeries R) (ha : HasSubst a) :
    PowerSeries.subst a (-f) = -(PowerSeries.subst a f) := by
  rw [← zero_sub, subst_sub_ps 0 f a ha, PowerSeries.subst_zero, zero_sub]
private lemma subst_C_ps {R : Type*} [CommRing R] (c : R) (a : PowerSeries R) :
    PowerSeries.subst a (PowerSeries.C c) = PowerSeries.C c :=
  PowerSeries.subst_C c
private lemma subst_one_ps {R : Type*} [CommRing R] (a : PowerSeries R) :
    PowerSeries.subst a (1 : PowerSeries R) = 1 :=
  PowerSeries.subst_one a
private lemma subst_X_ps {R : Type*} [CommRing R] {a : PowerSeries R} (ha : HasSubst a) :
    PowerSeries.subst a (PowerSeries.X : PowerSeries R) = a :=
  PowerSeries.subst_X ha
private lemma subst_log_exp_sub_one_ps (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.subst (exp R - 1) (log R) = PowerSeries.X :=
  PowerSeries.subst_log_exp_sub_one R
private lemma subst_exp_sub_one_log_ps (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.subst (log R) (exp R - 1) = PowerSeries.X := by
  have hx : PowerSeries.subst (PowerSeries.X : PowerSeries R) (log R) = log R := by
    have h := DFunLike.congr_fun (PowerSeries.rescale_one (R := R)) (log R)
    rwa [PowerSeries.rescale_eq_subst, RingHom.id_apply, one_smul] at h
  have hlogOf : PowerSeries.logOf (1 + PowerSeries.X : PowerSeries R) = log R := by
    rw [PowerSeries.logOf_eq, add_sub_cancel_left, hx]
  have h := PowerSeries.subst_exp_logOf
    (by simp : constantCoeff (1 + PowerSeries.X : PowerSeries R) = 1)
  rw [hlogOf] at h
  rw [subst_sub_ps (exp R) 1 (log R) HasSubst.log, subst_one_ps, h, add_sub_cancel_left]

end Helpers

/-! ### General delta-series composition and generating-function helpers -/

section Composition

variable {R : Type*} [CommRing R]

section QAlgebra

variable [Algebra ℚ R]

/-- Divided-power composition formula:
$\frac{n!}{k!} [t^n] (g \circ f)^k =
\sum_{l = 0}^{n} \Bigl(\frac{n!}{l!} [t^n] f^l\Bigr) \Bigl(\frac{l!}{k!} [t^l] g^k\Bigr)$
whenever $f(0) = 0$. -/
theorem delta_coeff_subst_pow (g f : PowerSeries R) (hf : constantCoeff f = 0) (n k : ℕ) :
    algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        PowerSeries.coeff n ((g.subst f) ^ k) =
      ∑ l ∈ Finset.range (n + 1),
        (algebraMap ℚ R ((n.factorial : ℚ) / (l.factorial : ℚ)) * PowerSeries.coeff n (f ^ l)) *
          (algebraMap ℚ R ((l.factorial : ℚ) / (k.factorial : ℚ)) *
            PowerSeries.coeff l (g ^ k)) := by
  have hfs : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  rw [← PowerSeries.subst_pow hfs, PowerSeries.coeff_subst_eq_sum_range (g ^ k) hf n,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_eq_mul, rat_fac_div_split n l k]; ring
/-- Interval-sum form of the divided-power composition formula when $g(0) = 0$ and $f(0) = 0$:
$\frac{n!}{k!} [t^n] (g \circ f)^k =
\sum_{l = k}^{n} \Bigl(\frac{n!}{l!} [t^n] f^l\Bigr) \Bigl(\frac{l!}{k!} [t^l] g^k\Bigr)$. -/
theorem delta_coeff_subst_pow_Icc (g f : PowerSeries R) (hg : constantCoeff g = 0)
    (hf : constantCoeff f = 0) (n k : ℕ) :
    algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        PowerSeries.coeff n ((g.subst f) ^ k) =
      ∑ l ∈ Finset.Icc k n,
        (algebraMap ℚ R ((n.factorial : ℚ) / (l.factorial : ℚ)) * PowerSeries.coeff n (f ^ l)) *
          (algebraMap ℚ R ((l.factorial : ℚ) / (k.factorial : ℚ)) *
            PowerSeries.coeff l (g ^ k)) := by
  rw [delta_coeff_subst_pow g f hf n k]
  symm
  refine Finset.sum_subset (fun l hl ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Finset.mem_Icc.mp hl).2)) fun l hl hnot ↦ ?_
  rw [Finset.mem_range] at hl; rw [Finset.mem_Icc, not_and_or] at hnot
  rw [coeff_pow_lt hg (by omega), mul_zero, mul_zero]
/-- Monomial-coefficient characterization of `associatedPoly`: if
$\frac{n!}{k!} [t^n] (\bar{f}(t))^k = c_k$ for all $k \le n$, then
$p_n(x) = \sum_{k = 0}^{n} c_k x^k$. -/
theorem associatedPoly_eq_sum_X_pow (f : PowerSeries R) (hf : IsDeltaSeries f) (n : ℕ)
    (c : ℕ → R)
    (hc : ∀ k ≤ n,
      algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        PowerSeries.coeff n ((deltaInv f hf) ^ k) = c k) :
    associatedPoly f hf n = ∑ k ∈ Finset.range (n + 1), c k • Polynomial.X ^ k := by
  have h0 : constantCoeff
      (PowerSeries.C (Polynomial.X : Polynomial R) * (deltaInv f hf).map Polynomial.C) = 0 := by
    rw [map_mul, constantCoeff_map_ps, constantCoeff_deltaInv, map_zero, mul_zero]
  rw [associatedPoly_def, PowerSeries.coeff_subst_eq_sum_range (exp (Polynomial R)) h0 n,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow :
      (PowerSeries.C (Polynomial.X : Polynomial R) * (deltaInv f hf).map Polynomial.C) ^ k =
        PowerSeries.C (Polynomial.X ^ k) * ((deltaInv f hf) ^ k).map Polynomial.C := by
    rw [mul_pow, ← map_pow PowerSeries.C, ← map_pow]
  have h1 : algebraMap ℚ (Polynomial R) ((k.factorial : ℚ)⁻¹) =
      Polynomial.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) := rfl
  rw [PowerSeries.coeff_exp, hpow, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, one_div, h1]
  simp only [Polynomial.smul_eq_C_mul, smul_eq_mul]
  rw [mul_comm (Polynomial.X ^ k), ← mul_assoc, ← mul_assoc, ← map_mul Polynomial.C,
    ← map_mul Polynomial.C, ← map_mul (algebraMap ℚ R), ← div_eq_mul_inv, hc k hkn]
/-- Generating-function characterization of `associatedPoly`: if
$\exp(X \bar{f}(t)) = \sum_{n = 0}^{\infty} \frac{P_n(X)}{n!} t^n$, then
`associatedPoly f hf n = P n`. -/
theorem associatedPoly_eq_of_exp_subst_eq (f : PowerSeries R) (hf : IsDeltaSeries f)
    (P : ℕ → Polynomial R)
    (hegf : (exp (Polynomial R)).subst
        (PowerSeries.C (Polynomial.X : Polynomial R) * (deltaInv f hf).map Polynomial.C) =
      PowerSeries.mk fun n ↦ algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • P n) (n : ℕ) :
    associatedPoly f hf n = P n := by
  have hcoeff := congrArg (PowerSeries.coeff n) hegf
  rw [PowerSeries.coeff_mk] at hcoeff
  rw [associatedPoly_def, hcoeff, smul_smul, mul_comm, rat_inv_mul_fac, one_smul]

end QAlgebra

end Composition

/-! ### Rational and degenerate exponential/logarithm building blocks -/

section BuildingBlocks

variable {R : Type*} [CommRing R]

/-- The formal power series $\frac{t}{1 - t} = \sum_{n = 1}^{\infty} t^n$. -/
noncomputable def lahPosSeries : PowerSeries R :=
  PowerSeries.X * (PowerSeries.invOneSubPow R 1).val
/-- The formal power series $\frac{t}{1 + t} = \sum_{n = 1}^{\infty} (-1)^{n - 1} t^n$. -/
noncomputable def lahNegSeries : PowerSeries R :=
  -(PowerSeries.rescale (-1 : R) lahPosSeries)
/-- Coefficients of `lahPosSeries`. -/
@[simp, grind =]
theorem coeff_lahPosSeries (n : ℕ) :
    PowerSeries.coeff n (lahPosSeries : PowerSeries R) = if n = 0 then 0 else 1 := by
  cases n with
  | zero => simp [lahPosSeries]
  | succ n => simp [lahPosSeries, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
/-- Constant coefficient of `lahPosSeries` is zero. -/
@[simp]
theorem constantCoeff_lahPosSeries : constantCoeff (lahPosSeries : PowerSeries R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_lahPosSeries]; simp
/-- Linear coefficient of `lahPosSeries` is `1`. -/
theorem coeff_one_lahPosSeries : PowerSeries.coeff 1 (lahPosSeries : PowerSeries R) = 1 := by simp
/-- `lahPosSeries` is a delta series over any commutative ring. -/
theorem isDeltaSeries_lahPosSeries : IsDeltaSeries (lahPosSeries : PowerSeries R) :=
  ⟨constantCoeff_lahPosSeries, by simp [isUnit_one]⟩
/-- Algebraic identity $(1 - t) \frac{t}{1 - t} = t$. -/
theorem one_sub_X_mul_lahPosSeries :
    (1 - PowerSeries.X) * (lahPosSeries : PowerSeries R) = PowerSeries.X := by
  rw [lahPosSeries, ← mul_assoc, mul_comm (1 - PowerSeries.X),
    ← pow_one (1 - PowerSeries.X : PowerSeries R),
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow R 1, mul_assoc PowerSeries.X,
    (PowerSeries.invOneSubPow R 1).inv_val, mul_one]
/-- Coefficients of `lahNegSeries`. -/
@[simp, grind =]
theorem coeff_lahNegSeries (n : ℕ) :
    PowerSeries.coeff n (lahNegSeries : PowerSeries R) =
      if n = 0 then 0 else (-1 : R) ^ (n - 1) := by
  cases n with
  | zero => simp [lahNegSeries, constantCoeff_rescale_eq]
  | succ n =>
    simp only [lahNegSeries, map_neg, PowerSeries.coeff_rescale, coeff_lahPosSeries,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_one, Nat.add_sub_cancel,
      pow_succ]
    ring
/-- Constant coefficient of `lahNegSeries` is zero. -/
@[simp]
theorem constantCoeff_lahNegSeries : constantCoeff (lahNegSeries : PowerSeries R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_lahNegSeries]; simp
/-- Linear coefficient of `lahNegSeries` is `1`. -/
theorem coeff_one_lahNegSeries : PowerSeries.coeff 1 (lahNegSeries : PowerSeries R) = 1 := by simp
/-- `lahNegSeries` is a delta series over any commutative ring. -/
theorem isDeltaSeries_lahNegSeries : IsDeltaSeries (lahNegSeries : PowerSeries R) :=
  ⟨constantCoeff_lahNegSeries, by simp [isUnit_one]⟩
/-- Algebraic identity $(1 + t) \frac{t}{1 + t} = t$. -/
theorem one_add_X_mul_lahNegSeries :
    (1 + PowerSeries.X) * (lahNegSeries : PowerSeries R) = PowerSeries.X := by
  ext n
  rcases n with _ | (_ | n)
  · simp [add_mul]
  · simp [add_mul]
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, coeff_lahNegSeries,
      coeff_lahNegSeries, PowerSeries.coeff_X]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      pow_succ]
    split_ifs <;> [omega; ring]
/-- Substitution identity $(1 + g(t)) (\mathrm{lahNegSeries} \circ g) = g(t)$ for any $g$ with
$g(0) = 0$. -/
theorem one_add_mul_lahNegSeries_subst {g : PowerSeries R} (hg : constantCoeff g = 0) :
    (1 + g) * ((lahNegSeries : PowerSeries R).subst g) = g := by
  have hgs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  have h := congrArg (fun p : PowerSeries R ↦ p.subst g) (one_add_X_mul_lahNegSeries (R := R))
  rw [subst_mul_ps _ _ g hgs, subst_add_ps _ _ g hgs, subst_one_ps, subst_X_ps hgs] at h
  exact h
/-- Substitution identity $(1 - g(t)) (\mathrm{lahPosSeries} \circ g) = g(t)$ for any $g$ with
$g(0) = 0$. -/
theorem one_sub_mul_lahPosSeries_subst {g : PowerSeries R} (hg : constantCoeff g = 0) :
    (1 - g) * ((lahPosSeries : PowerSeries R).subst g) = g := by
  have hgs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  have h := congrArg (fun p : PowerSeries R ↦ p.subst g) (one_sub_X_mul_lahPosSeries (R := R))
  rw [subst_mul_ps _ _ g hgs, subst_sub_ps _ _ g hgs, subst_one_ps, subst_X_ps hgs] at h
  exact h
/-- Compositional inverse of $\frac{t}{1 + t}$ is $\frac{t}{1 - t}$. -/
@[simp]
theorem deltaInv_lahNegSeries :
    deltaInv (lahNegSeries : PowerSeries R) isDeltaSeries_lahNegSeries = lahPosSeries := by
  rw [deltaInv_eq_iff isDeltaSeries_lahNegSeries isDeltaSeries_lahPosSeries.hasSubst]
  have h1 := one_add_mul_lahNegSeries_subst (g := lahPosSeries)
    (constantCoeff_lahPosSeries (R := R))
  have hu : IsUnit (1 + (lahPosSeries : PowerSeries R)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [isUnit_one])
  apply hu.mul_left_cancel
  rw [h1]
  have h2 := one_sub_X_mul_lahPosSeries (R := R)
  linear_combination h2
/-- Compositional inverse of $\frac{t}{1 - t}$ is $\frac{t}{1 + t}$. -/
@[simp]
theorem deltaInv_lahPosSeries :
    deltaInv (lahPosSeries : PowerSeries R) isDeltaSeries_lahPosSeries = lahNegSeries := by
  rw [deltaInv_eq_iff isDeltaSeries_lahPosSeries isDeltaSeries_lahNegSeries.hasSubst,
    ← deltaInv_lahNegSeries, subst_deltaInv_left]
/-- Coefficient formula $[t^n] \bigl(\frac{t}{1 - t}\bigr)^k = \binom{n - 1}{k - 1}$ for
$1 \le k \le n$. -/
theorem coeff_lahPosSeries_pow (n k : ℕ) :
    PowerSeries.coeff n ((lahPosSeries : PowerSeries R) ^ k) =
      if k = 0 then (if n = 0 then 1 else 0)
      else if k ≤ n then ((n - 1).choose (k - 1) : R) else 0 := by
  have hunit : ((PowerSeries.invOneSubPow R 1 : (PowerSeries R)ˣ) ^ k).val =
      (PowerSeries.invOneSubPow R k).val := by
    congr 1; apply inv_inj.mp; rw [← inv_pow]; apply Units.ext
    rw [Units.val_pow_eq_pow_val, ← Units.inv_eq_val_inv, ← Units.inv_eq_val_inv,
      PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
      PowerSeries.invOneSubPow_inv_eq_one_sub_pow]; simp
  have hpow : (lahPosSeries : PowerSeries R) ^ k =
      PowerSeries.X ^ k * (PowerSeries.invOneSubPow R k).val := by
    rw [lahPosSeries, mul_pow, ← Units.val_pow_eq_pow_val, hunit]
  rw [hpow, PowerSeries.coeff_X_pow_mul']
  cases k with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk, Nat.add_sub_cancel]
    split_ifs with hkn
    · congr 2; omega
    · rfl
/-- Coefficient formula $[t^n] \bigl(\frac{t}{1 + t}\bigr)^k =
(-1)^{n - k} [t^n] \bigl(\frac{t}{1 - t}\bigr)^k$ for $k \le n$. -/
theorem coeff_lahNegSeries_pow {n k : ℕ} (hkn : k ≤ n) :
    PowerSeries.coeff n ((lahNegSeries : PowerSeries R) ^ k) =
      (-1 : R) ^ (n - k) * PowerSeries.coeff n ((lahPosSeries : PowerSeries R) ^ k) := by
  have hpow : (lahNegSeries : PowerSeries R) ^ k =
      PowerSeries.C ((-1 : R) ^ k) * PowerSeries.rescale (-1 : R) (lahPosSeries ^ k) := by
    rw [lahNegSeries, neg_pow, ← map_pow (PowerSeries.rescale (-1 : R))]; simp
  rw [hpow, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, ← mul_assoc, ← pow_add]
  have hsign : (-1 : R) ^ (k + n) = (-1 : R) ^ (n - k) := by
    have h1 : (-1 : R) ^ (k + n) = (-1 : R) ^ (n - k) * ((-1 : R) ^ k * (-1 : R) ^ k) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [h1, ← mul_pow]; simp
  rw [hsign]

section QAlgebraBuildingBlocks

variable [Algebra ℚ R]

/-- Divided-power generating formula for unsigned Lah numbers:
$\frac{n!}{k!} [t^n] \bigl(\frac{t}{1 - t}\bigr)^k = L(n, k)$. -/
theorem delta_coeff_lahPosSeries_pow (n k : ℕ) :
    algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        PowerSeries.coeff n ((lahPosSeries : PowerSeries R) ^ k) =
      (Nat.lahNumber n k : R) := by
  rw [coeff_lahPosSeries_pow]
  cases k with
  | zero => cases n <;> simp
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    split_ifs with hkn
    · have hn1 : 1 ≤ n := by omega
      have hlah : (((k + 1).factorial * Nat.lahNumber n (k + 1) : ℕ) : ℚ) =
          ((n.factorial * (n - 1).choose k : ℕ) : ℚ) := by
        exact_mod_cast Nat.factorial_mul_lahNumber hn1 (Nat.succ_pos k)
      push_cast at hlah
      have hkf : (((k + 1).factorial : ℚ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      have hq : (n.factorial : ℚ) / ((k + 1).factorial : ℚ) * ((n - 1).choose k : ℚ) =
          (Nat.lahNumber n (k + 1) : ℚ) := by
        calc
          (n.factorial : ℚ) / ((k + 1).factorial : ℚ) * ((n - 1).choose k : ℚ)
            = ((n.factorial : ℚ) * ((n - 1).choose k : ℚ)) / ((k + 1).factorial : ℚ) := by ring
          _ = (((k + 1).factorial : ℚ) * (Nat.lahNumber n (k + 1) : ℚ)) /
                ((k + 1).factorial : ℚ) := by rw [← hlah]
          _ = (Nat.lahNumber n (k + 1) : ℚ) := by field_simp
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, hq, map_natCast]
    · rw [mul_zero, Nat.lahNumber_eq_zero_of_lt (by omega), Nat.cast_zero]
/-- Divided-power generating formula for signed Lah numbers:
$\frac{n!}{k!} [t^n] \bigl(\frac{t}{1 + t}\bigr)^k = (-1)^{n - k} L(n, k)$ for $k \le n$. -/
theorem delta_coeff_lahNegSeries_pow {n k : ℕ} (hkn : k ≤ n) :
    algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        PowerSeries.coeff n ((lahNegSeries : PowerSeries R) ^ k) =
      (-1 : R) ^ (n - k) * (Nat.lahNumber n k : R) := by
  rw [coeff_lahNegSeries_pow hkn, mul_left_comm, delta_coeff_lahPosSeries_pow]
/-- Substitution law $e_\lambda^x(g(t)) = \exp(x \cdot \mathrm{degLog}(\lambda)(g(t)))$ for any
power series $g(t)$ with $g(0) = 0$. -/
theorem degExp_subst_eq_exp_subst (lam x : R) {g : PowerSeries R} (hg : constantCoeff g = 0) :
    (PowerSeries.degExp lam x).subst g =
      (exp R).subst (PowerSeries.C x * (PowerSeries.degLog lam).subst g) := by
  have hgs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  have hxs : HasSubst (PowerSeries.C x * PowerSeries.degLog lam) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have h1 := subst_exp_C_mul_degLog lam x
  rw [← h1, subst_subst_ps (exp R) (PowerSeries.C x * PowerSeries.degLog lam) g hxs hgs,
    subst_mul_ps (PowerSeries.C x) (PowerSeries.degLog lam) g hgs, subst_C_ps]
/-- Shifted degenerate exponential delta series $e_\lambda(t) - 1$. -/
noncomputable abbrev degExpSubOne (lam : R) : PowerSeries R := PowerSeries.degExp lam 1 - 1
private lemma constantCoeff_degExpSubOne (lam : R) : constantCoeff (degExpSubOne lam) = 0 := by
  simp [degExpSubOne]
private lemma coeff_one_degExpSubOne (lam : R) : PowerSeries.coeff 1 (degExpSubOne lam) = 1 := by
  simp [degExpSubOne, PowerSeries.coeff_one]
/-- `degExpSubOne lam` is a delta series for every $\lambda \in R$. -/
theorem isDeltaSeries_degExpSubOne (lam : R) : IsDeltaSeries (degExpSubOne lam) :=
  isDeltaSeries_degExp_sub_one lam
/-- Factorization $e_\lambda(t) - 1 = (e^t - 1) \circ \mathrm{degLog}(\lambda)$. -/
theorem degExpSubOne_eq_exp_sub_one_subst_degLog (lam : R) :
    degExpSubOne lam = (exp R - 1).subst (PowerSeries.degLog lam) := by
  rw [degExpSubOne, ← subst_exp_degLog lam,
    subst_sub_ps (exp R) 1 (PowerSeries.degLog lam) (isDeltaSeries_degLog lam).hasSubst,
    subst_one_ps]
/-- Degenerate logarithm $\log_\lambda(1 + t)$ defined as the compositional inverse of
$e_\lambda(t) - 1$, valid for all $\lambda \in R$. -/
noncomputable abbrev degLogOneAdd (lam : R) : PowerSeries R := paperDegLog lam
private lemma constantCoeff_degLogOneAdd (lam : R) : constantCoeff (degLogOneAdd lam) = 0 :=
  constantCoeff_deltaInv _ _
private lemma coeff_one_degLogOneAdd (lam : R) : PowerSeries.coeff 1 (degLogOneAdd lam) = 1 := by
  rw [degLogOneAdd, paperDegLog_def, coeff_one_deltaInv]; simp
/-- `degLogOneAdd lam` is a delta series for every $\lambda \in R$. -/
theorem isDeltaSeries_degLogOneAdd (lam : R) : IsDeltaSeries (degLogOneAdd lam) :=
  isDeltaSeries_deltaInv _ _
private lemma deltaInv_degLogOneAdd (lam : R) :
    deltaInv (degLogOneAdd lam) (isDeltaSeries_degLogOneAdd lam) = degExpSubOne lam :=
  deltaInv_deltaInv _ _
/-- Identity $\log_\lambda(1 + t) = \mathrm{scaledExpSubOne}(\lambda)(\log(1 + t))$, i.e.
$\frac{(1 + t)^\lambda - 1}{\lambda}$. -/
theorem degLogOneAdd_eq_scaledExpSubOne_subst_log (lam : R) :
    degLogOneAdd lam = (scaledExpSubOne lam).subst (log R) := by
  have hlog : IsDeltaSeries (log R) := ⟨PowerSeries.constantCoeff_log, by simp⟩
  have hinv_log : deltaInv (log R) hlog = exp R - 1 := by
    rw [deltaInv_eq_iff hlog HasSubst.exp_sub_one, subst_log_exp_sub_one_ps]
  have hinv_exp : deltaInv (exp R - 1) (hinv_log ▸ isDeltaSeries_deltaInv _ hlog) = log R := by
    rw [deltaInv_eq_iff _ hlog.hasSubst, ← hinv_log, subst_deltaInv_left]
  have h1 : deltaInv ((exp R - 1).subst (PowerSeries.degLog lam))
      ((hinv_log ▸ isDeltaSeries_deltaInv _ hlog).subst (isDeltaSeries_degLog lam)) =
      (scaledExpSubOne lam).subst (log R) := by
    rw [deltaInv_subst (hinv_log ▸ isDeltaSeries_deltaInv _ hlog) (isDeltaSeries_degLog lam),
      deltaInv_degLog, hinv_exp]
  have heq : degExpSubOne lam = (exp R - 1).subst (PowerSeries.degLog lam) :=
    degExpSubOne_eq_exp_sub_one_subst_degLog lam
  rw [degLogOneAdd, paperDegLog_def]
  calc
    deltaInv (degExpSubOne lam) (isDeltaSeries_degExpSubOne lam)
      = deltaInv ((exp R - 1).subst (PowerSeries.degLog lam))
          ((hinv_log ▸ isDeltaSeries_deltaInv _ hlog).subst (isDeltaSeries_degLog lam)) := by
          congr 1
    _ = (scaledExpSubOne lam).subst (log R) := h1
/-- Relation $L_\lambda(n, k) = S_{2, -\lambda}(n, k)$. -/
theorem degLahNumber_eq_degStirlingSecond_neg (lam : R) (n k : ℕ) :
    degLahNumber lam n k = degStirlingSecond (-lam) n k := rfl
private lemma associatedPoly_degExp_subst_eq (f : PowerSeries R) (hf : IsDeltaSeries f)
    (lam : R) (g : PowerSeries R) (hg0 : constantCoeff g = 0) (c : ℕ → ℕ → R)
    (hinv : (deltaInv f hf).map (Polynomial.C : R →+* Polynomial R) =
      (PowerSeries.degLog (Polynomial.C lam)).subst (g.map (Polynomial.C : R →+* Polynomial R)))
    (hcoeff : ∀ m k, algebraMap ℚ R ((m.factorial : ℚ) / (k.factorial : ℚ)) *
      PowerSeries.coeff m (g ^ k) = c m k) (n : ℕ) :
    associatedPoly f hf n =
      ∑ k ∈ Finset.range (n + 1), c n k • degenerateDescPochhammer R lam k := by
  refine associatedPoly_eq_of_exp_subst_eq f hf
    (fun m ↦ ∑ k ∈ Finset.range (m + 1), c m k • degenerateDescPochhammer R lam k) ?_ n
  have h0g : constantCoeff (g.map (Polynomial.C : R →+* Polynomial R)) = 0 := by
    rw [constantCoeff_map_ps, hg0, map_zero]
  rw [hinv, ← degExp_subst_eq_exp_subst (Polynomial.C lam) (Polynomial.X : Polynomial R) h0g]
  ext m
  rw [PowerSeries.coeff_subst_eq_sum_range _ h0g m, PowerSeries.coeff_mk, Finset.smul_sum]
  simp only [Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpoch : degenerateDescFactorial (Polynomial.C lam) (Polynomial.X : Polynomial R) k =
      degenerateDescPochhammer R lam k := by
    rw [degenerateDescFactorial_def, degenerateDescPochhammer_def]; simp
  have hq : ((m.factorial : ℚ)⁻¹) * ((m.factorial : ℚ) * (k.factorial : ℚ)⁻¹) =
      (k.factorial : ℚ)⁻¹ := by
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
  rw [PowerSeries.coeff_degExp, ← map_pow (PowerSeries.map (Polynomial.C : R →+* Polynomial R)),
    PowerSeries.coeff_map, hpoch, Polynomial.coeff_mul_C, AddMonoidAlgebra.coeff_smul_apply,
    Algebra.smul_def, ← hcoeff m k, div_eq_mul_inv, ← mul_assoc, ← mul_assoc, ← map_mul, hq]
  ring

end QAlgebraBuildingBlocks

end BuildingBlocks

/-! ### Example `(i)`: Lah-Bell polynomials $LB_n(x)$ -/

section ExampleI

variable {R : Type*} [CommRing R]

/-- The $n$-th Lah-Bell polynomial $LB_n(x) = \sum_{k = 0}^{n} L(n, k) x^k \in R[x]$. -/
noncomputable def lahBellPoly (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1), (Nat.lahNumber n k : R) • Polynomial.X ^ k
/-- Delta series $f(t) = \frac{t}{1 + t}$ associated with the Lah-Bell polynomials. -/
noncomputable def lahNegDeltaSeries : PowerSeries R := lahNegSeries
/-- `lahNegDeltaSeries` is a delta series. -/
theorem isDeltaSeries_lahNegDeltaSeries : IsDeltaSeries (lahNegDeltaSeries : PowerSeries R) :=
  isDeltaSeries_lahNegSeries
/-- Compositional inverse of `lahNegDeltaSeries` is $\bar{f}(t) = \frac{t}{1 - t}$. -/
@[simp]
theorem deltaInv_lahNegDeltaSeries :
    deltaInv (lahNegDeltaSeries : PowerSeries R) isDeltaSeries_lahNegDeltaSeries = lahPosSeries :=
  deltaInv_lahNegSeries

section QAlgebraExampleI

variable [Algebra ℚ R]

/-- Associated polynomial sequence $LB_n(x) \sim (1, \frac{t}{1 + t})$. -/
theorem associatedPoly_lahNegDeltaSeries (n : ℕ) :
    associatedPoly (lahNegDeltaSeries : PowerSeries R) isDeltaSeries_lahNegDeltaSeries n =
      lahBellPoly n := by
  rw [lahBellPoly]
  refine associatedPoly_eq_sum_X_pow lahNegDeltaSeries isDeltaSeries_lahNegDeltaSeries n _
    fun k _ ↦ ?_
  rw [deltaInv_lahNegDeltaSeries, delta_coeff_lahPosSeries_pow]
/-- Exponential generating function identity $\exp(x \frac{t}{1 - t}) =
\sum_{n = 0}^{\infty} LB_n(x) \frac{t^n}{n!}$. -/
theorem coeff_exp_C_mul_lahPosSeries (x : R) (n : ℕ) :
    PowerSeries.coeff n ((exp R).subst (PowerSeries.C x * lahPosSeries)) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (lahBellPoly n).eval x := by
  rw [← associatedPoly_lahNegDeltaSeries n, ← deltaInv_lahNegDeltaSeries (R := R),
    coeff_exp_C_mul_deltaInv]
/-- **Example `(i)`**: $S_2(n, k; \{LB_n\}) = \sum_{l = k}^{n} L(n, l) S_2(l, k)$. -/
theorem deltaStirlingSecond_lahNegDeltaSeries (n k : ℕ) :
    deltaStirlingSecond (lahNegDeltaSeries : PowerSeries R)
        isDeltaSeries_lahNegDeltaSeries n k =
      ∑ l ∈ Finset.Icc k n, (Nat.lahNumber n l : R) * (Nat.stirlingSecond l k : R) := by
  have hexp :
      (exp R).subst (deltaInv (lahNegDeltaSeries : PowerSeries R)
        isDeltaSeries_lahNegDeltaSeries) - 1 = (exp R - 1).subst lahPosSeries := by
    rw [deltaInv_lahNegDeltaSeries,
      subst_sub_ps (exp R) 1 lahPosSeries isDeltaSeries_lahPosSeries.hasSubst,
      subst_one_ps]
  rw [deltaStirlingSecond_def, hexp,
    delta_coeff_subst_pow_Icc (exp R - 1) lahPosSeries (by simp) constantCoeff_lahPosSeries n k]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [delta_coeff_lahPosSeries_pow, delta_coeff_exp_sub_one_pow]
/-- **Example `(i)`**: $S_1(n, k; \{LB_n\}) = \sum_{l = k}^{n} (-1)^{l - k} S_1(n, l) L(l, k)$. -/
theorem deltaStirlingFirst_lahNegDeltaSeries (n k : ℕ) :
    deltaStirlingFirst (lahNegDeltaSeries : PowerSeries R)
        isDeltaSeries_lahNegDeltaSeries n k =
      ∑ l ∈ Finset.Icc k n,
        (-1 : R) ^ (l - k) * (Nat.signedStirlingFirst n l : R) * (Nat.lahNumber l k : R) := by
  rw [deltaStirlingFirst_def, deltaLog_def, lahNegDeltaSeries,
    delta_coeff_subst_pow_Icc lahNegSeries (log R) constantCoeff_lahNegSeries
      PowerSeries.constantCoeff_log n k]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [delta_coeff_lahNegSeries_pow (Finset.mem_Icc.mp hl).1, delta_coeff_log_pow]; ring
/-- **Example `(i)`**: $\log_{\{LB_n\}}(1 + t) = \frac{\log(1 + t)}{1 + \log(1 + t)}$. -/
theorem deltaLog_lahNegDeltaSeries :
    deltaLog (lahNegDeltaSeries : PowerSeries R) isDeltaSeries_lahNegDeltaSeries =
      (lahNegSeries : PowerSeries R).subst (log R) := rfl
/-- **Example `(i)`**: Algebraic relation
$(1 + \log(1 + t)) \log_{\{LB_n\}}(1 + t) = \log(1 + t)$. -/
theorem one_add_log_mul_deltaLog_lahNegDeltaSeries :
    (1 + log R) * deltaLog (lahNegDeltaSeries : PowerSeries R) isDeltaSeries_lahNegDeltaSeries =
      log R :=
  one_add_mul_lahNegSeries_subst (g := log R) PowerSeries.constantCoeff_log
/-- **Example `(i)`**: Exponential generating series expansion
$\log_{\{LB_n\}}(1 + t) =
\sum_{n = 1}^{\infty} \sum_{l = 1}^{n} (-1)^{l - 1} S_1(n, l) L(l, 1) \frac{t^n}{n!}$. -/
theorem deltaLog_lahNegDeltaSeries_eq_expGenSeries :
    deltaLog (lahNegDeltaSeries : PowerSeries R) isDeltaSeries_lahNegDeltaSeries =
      PowerSeries.expGenSeries fun n ↦
        ∑ l ∈ Finset.Icc 1 n,
          (-1 : R) ^ (l - 1) * (Nat.signedStirlingFirst n l : R) * (Nat.lahNumber l 1 : R) := by
  rw [← expGenSeries_deltaStirlingFirst_one]
  ext n; cases n with | zero => simp | succ n => simp [deltaStirlingFirst_lahNegDeltaSeries]

end QAlgebraExampleI
end ExampleI

/-! ### Example `(j)`: Degenerate Lah-Bell polynomials $LB_{n, \lambda}(x)$ -/

section ExampleJ

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $n$-th degenerate Lah-Bell polynomial
$LB_{n, \lambda}(x) = \sum_{k = 0}^{n} L(n, k) (x)_{k, \lambda} \in R[x]$. -/
noncomputable def degLahBellPoly (lam : R) (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1), (Nat.lahNumber n k : R) • degenerateDescPochhammer R lam k
/-- Delta series $f(t) = \frac{e^{\lambda t} - 1}{\lambda + e^{\lambda t} - 1} =
\frac{\mathrm{scaledExpSubOne}(\lambda)}{1 + \mathrm{scaledExpSubOne}(\lambda)}$ associated with
the degenerate Lah-Bell polynomials, valid for all $\lambda \in R$. -/
noncomputable def degLahDeltaSeries (lam : R) : PowerSeries R :=
  (lahNegSeries : PowerSeries R).subst (scaledExpSubOne lam)
/-- `degLahDeltaSeries lam` is a delta series for every $\lambda \in R$. -/
theorem isDeltaSeries_degLahDeltaSeries (lam : R) : IsDeltaSeries (degLahDeltaSeries lam) :=
  isDeltaSeries_lahNegSeries.subst (isDeltaSeries_scaledExpSubOne lam)
/-- Compositional inverse of `degLahDeltaSeries lam` is
$\bar{f}(t) = \mathrm{degLog}(\lambda)\bigl(\frac{t}{1 - t}\bigr) =
\frac{1}{\lambda} \log\bigl(1 + \lambda \frac{t}{1 - t}\bigr)$. -/
@[simp]
theorem deltaInv_degLahDeltaSeries (lam : R) :
    deltaInv (degLahDeltaSeries lam) (isDeltaSeries_degLahDeltaSeries lam) =
      (PowerSeries.degLog lam).subst lahPosSeries := by
  dsimp only [degLahDeltaSeries]
  rw [deltaInv_subst isDeltaSeries_lahNegSeries (isDeltaSeries_scaledExpSubOne lam),
    deltaInv_lahNegSeries, deltaInv_scaledExpSubOne]
/-- Associated polynomial sequence
$LB_{n, \lambda}(x) \sim (1, \frac{e^{\lambda t} - 1}{\lambda + e^{\lambda t} - 1})$. -/
theorem associatedPoly_degLahDeltaSeries (lam : R) (n : ℕ) :
    associatedPoly (degLahDeltaSeries lam) (isDeltaSeries_degLahDeltaSeries lam) n =
      degLahBellPoly lam n := by
  refine associatedPoly_degExp_subst_eq _ _ lam lahPosSeries constantCoeff_lahPosSeries
    (fun m k ↦ (Nat.lahNumber m k : R)) ?_ (fun m k ↦ delta_coeff_lahPosSeries_pow m k) n
  rw [deltaInv_degLahDeltaSeries, map_subst_ps _ isDeltaSeries_lahPosSeries.hasSubst,
    PowerSeries.map_degLog]
/-- Exponential generating function identity $e_\lambda^x(\frac{t}{1 - t}) =
\sum_{n = 0}^{\infty} LB_{n, \lambda}(x) \frac{t^n}{n!}$. -/
theorem coeff_degExp_subst_lahPosSeries (lam x : R) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.degExp lam x).subst lahPosSeries) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (degLahBellPoly lam n).eval x := by
  rw [degExp_subst_eq_exp_subst lam x constantCoeff_lahPosSeries,
    ← deltaInv_degLahDeltaSeries lam, coeff_exp_C_mul_deltaInv,
    associatedPoly_degLahDeltaSeries]
/-- **Example `(j)`**: $S_2(n, k; \{LB_{n, \lambda}\}) =
\sum_{l = k}^{n} L(n, l) L_{-\lambda}(l, k)$. -/
theorem deltaStirlingSecond_degLahDeltaSeries (lam : R) (n k : ℕ) :
    deltaStirlingSecond (degLahDeltaSeries lam) (isDeltaSeries_degLahDeltaSeries lam) n k =
      ∑ l ∈ Finset.Icc k n, (Nat.lahNumber n l : R) * degLahNumber (-lam) l k := by
  have hexp :
      (exp R).subst (deltaInv (degLahDeltaSeries lam) (isDeltaSeries_degLahDeltaSeries lam)) - 1 =
        (degExpSubOne lam).subst lahPosSeries := by
    have hsub : (PowerSeries.degExp lam 1 - 1 : PowerSeries R).subst lahPosSeries =
        (PowerSeries.degExp lam 1).subst lahPosSeries - (1 : PowerSeries R) := by
      rw [subst_sub_ps (PowerSeries.degExp lam 1) 1 lahPosSeries
          isDeltaSeries_lahPosSeries.hasSubst,
        subst_one_ps]
    rw [deltaInv_degLahDeltaSeries, ← one_mul ((PowerSeries.degLog lam).subst lahPosSeries),
      ← map_one (PowerSeries.C (R := R)),
      ← degExp_subst_eq_exp_subst lam 1 constantCoeff_lahPosSeries, degExpSubOne, map_one, ← hsub]
  rw [deltaStirlingSecond_def, hexp,
    delta_coeff_subst_pow_Icc (degExpSubOne lam) lahPosSeries (constantCoeff_degExpSubOne lam)
      constantCoeff_lahPosSeries n k]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [delta_coeff_lahPosSeries_pow, degLahNumber_eq_degStirlingSecond_neg, neg_neg]; rfl
/-- **Example `(j)`**: $\log_{\{LB_{n, \lambda}\}}(1 + t) =
\frac{\log_\lambda(1 + t)}{1 + \log_\lambda(1 + t)}$. -/
theorem deltaLog_degLahDeltaSeries (lam : R) :
    deltaLog (degLahDeltaSeries lam) (isDeltaSeries_degLahDeltaSeries lam) =
      (lahNegSeries : PowerSeries R).subst (degLogOneAdd lam) := by
  rw [deltaLog_def]
  dsimp only [degLahDeltaSeries]
  rw [subst_subst_ps lahNegSeries (scaledExpSubOne lam) (log R)
      (isDeltaSeries_scaledExpSubOne lam).hasSubst HasSubst.log,
    degLogOneAdd_eq_scaledExpSubOne_subst_log]
/-- **Example `(j)`**: $S_1(n, k; \{LB_{n, \lambda}\}) =
\sum_{l = k}^{n} (-1)^{l - k} S_{1, \lambda}(n, l) L(l, k)$. -/
theorem deltaStirlingFirst_degLahDeltaSeries (lam : R) (n k : ℕ) :
    deltaStirlingFirst (degLahDeltaSeries lam) (isDeltaSeries_degLahDeltaSeries lam) n k =
      ∑ l ∈ Finset.Icc k n,
        (-1 : R) ^ (l - k) * degStirlingFirst lam n l * (Nat.lahNumber l k : R) := by
  rw [deltaStirlingFirst_def, deltaLog_degLahDeltaSeries,
    delta_coeff_subst_pow_Icc lahNegSeries (degLogOneAdd lam) constantCoeff_lahNegSeries
      (constantCoeff_degLogOneAdd lam) n k]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [delta_coeff_lahNegSeries_pow (Finset.mem_Icc.mp hl).1, degStirlingFirst_def]; ring
/-- **Example `(j)`**: Algebraic relation
$(1 + \log_\lambda(1 + t)) \log_{\{LB_{n, \lambda}\}}(1 + t) = \log_\lambda(1 + t)$. -/
theorem one_add_degLogOneAdd_mul_deltaLog_degLahDeltaSeries (lam : R) :
    (1 + degLogOneAdd lam) *
      deltaLog (degLahDeltaSeries lam) (isDeltaSeries_degLahDeltaSeries lam) =
      degLogOneAdd lam := by
  rw [deltaLog_degLahDeltaSeries]
  exact one_add_mul_lahNegSeries_subst (g := degLogOneAdd lam) (constantCoeff_degLogOneAdd lam)
/-- **Example `(j)`**: Exponential generating series expansion
$\log_{\{LB_{n, \lambda}\}}(1 + t) =
\sum_{n = 1}^{\infty} \sum_{l = 1}^{n} (-1)^{l - 1} S_{1, \lambda}(n, l) L(l, 1) \frac{t^n}{n!}$. -/
theorem deltaLog_degLahDeltaSeries_eq_expGenSeries (lam : R) :
    deltaLog (degLahDeltaSeries lam) (isDeltaSeries_degLahDeltaSeries lam) =
      PowerSeries.expGenSeries fun n ↦
        ∑ l ∈ Finset.Icc 1 n,
          (-1 : R) ^ (l - 1) * degStirlingFirst lam n l * (Nat.lahNumber l 1 : R) := by
  rw [← expGenSeries_deltaStirlingFirst_one]
  ext n; cases n with | zero => simp | succ n => simp [deltaStirlingFirst_degLahDeltaSeries]

end ExampleJ

/-! ### Example `(k)`: Bell polynomials $\mathrm{Bel}_n(x)$ -/

section ExampleK

variable {R : Type*} [CommRing R]

/-- The $n$-th Bell polynomial $\mathrm{Bel}_n(x) = \sum_{k = 0}^{n} S_2(n, k) x^k \in R[x]$. -/
noncomputable def bellPoly (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R) • Polynomial.X ^ k
/-- Connection with `Combinatorics.touchardBellPoly`: $\mathrm{Bel}_n(X) = T_n(X)$ in $R[X]$. -/
theorem bellPoly_eq_touchardBellPoly (n : ℕ) :
    (bellPoly n : Polynomial R) =
      Combinatorics.touchardBellPoly n (Polynomial.X : Polynomial R) := by
  simp [bellPoly, Combinatorics.touchardBellPoly_def, Polynomial.smul_eq_C_mul]

section QAlgebraExampleK

variable [Algebra ℚ R]

/-- `PowerSeries.log R` is a delta series over any commutative $\mathbb{Q}$-algebra. -/
theorem isDeltaSeries_log : IsDeltaSeries (log R) := ⟨PowerSeries.constantCoeff_log, by simp⟩
/-- Compositional inverse of $\log(1 + t)$ is $e^t - 1$. -/
@[simp]
theorem deltaInv_log : deltaInv (log R) isDeltaSeries_log = exp R - 1 := by
  rw [deltaInv_eq_iff isDeltaSeries_log HasSubst.exp_sub_one, subst_log_exp_sub_one_ps]
/-- Associated polynomial sequence $\mathrm{Bel}_n(x) \sim (1, \log(1 + t))$. -/
theorem associatedPoly_log (n : ℕ) : associatedPoly (log R) isDeltaSeries_log n = bellPoly n := by
  rw [bellPoly]
  refine associatedPoly_eq_sum_X_pow (log R) isDeltaSeries_log n _ fun k _ ↦ ?_
  rw [deltaInv_log, delta_coeff_exp_sub_one_pow]
/-- Exponential generating function identity $\exp(x (e^t - 1)) =
\sum_{n = 0}^{\infty} \mathrm{Bel}_n(x) \frac{t^n}{n!}$. -/
theorem coeff_exp_C_mul_exp_sub_one (x : R) (n : ℕ) :
    PowerSeries.coeff n ((exp R).subst (PowerSeries.C x * (exp R - 1))) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (bellPoly n).eval x := by
  rw [← associatedPoly_log n, ← deltaInv_log (R := R), coeff_exp_C_mul_deltaInv]
/-- **Example `(k)`**: $S_2(n, k; \{\mathrm{Bel}_n\}) = \sum_{l = k}^{n} S_2(n, l) S_2(l, k)$. -/
theorem deltaStirlingSecond_log (n k : ℕ) :
    deltaStirlingSecond (log R) isDeltaSeries_log n k =
      ∑ l ∈ Finset.Icc k n, (Nat.stirlingSecond n l : R) * (Nat.stirlingSecond l k : R) := by
  have hexp : (exp R).subst (deltaInv (log R) isDeltaSeries_log) - 1 =
      (exp R - 1).subst (exp R - 1) := by
    rw [deltaInv_log, subst_sub_ps (exp R) 1 (exp R - 1) HasSubst.exp_sub_one, subst_one_ps]
  rw [deltaStirlingSecond_def, hexp,
    delta_coeff_subst_pow_Icc (exp R - 1) (exp R - 1) (by simp) (by simp) n k]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [delta_coeff_exp_sub_one_pow, delta_coeff_exp_sub_one_pow]
/-- **Example `(k)`**: $S_1(n, k; \{\mathrm{Bel}_n\}) = \sum_{l = k}^{n} S_1(n, l) S_1(l, k)$. -/
theorem deltaStirlingFirst_log (n k : ℕ) :
    deltaStirlingFirst (log R) isDeltaSeries_log n k =
      ∑ l ∈ Finset.Icc k n,
        (Nat.signedStirlingFirst n l : R) * (Nat.signedStirlingFirst l k : R) := by
  rw [deltaStirlingFirst_def, deltaLog_def,
    delta_coeff_subst_pow_Icc (log R) (log R) PowerSeries.constantCoeff_log
      PowerSeries.constantCoeff_log n k]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [delta_coeff_log_pow, delta_coeff_log_pow]
/-- **Example `(k)`**: $\log_{\{\mathrm{Bel}_n\}}(1 + t) = \log(1 + \log(1 + t))$. -/
theorem deltaLog_log : deltaLog (log R) isDeltaSeries_log = (log R).subst (log R) := rfl
/-- **Example `(k)`**: Exponential generating series expansion $\log_{\{\mathrm{Bel}_n\}}(1 + t) =
\sum_{n = 1}^{\infty} \sum_{l = 1}^{n} S_1(n, l) S_1(l, 1) \frac{t^n}{n!}$. -/
theorem deltaLog_log_eq_expGenSeries :
    deltaLog (log R) isDeltaSeries_log =
      PowerSeries.expGenSeries fun n ↦
        ∑ l ∈ Finset.Icc 1 n,
          (Nat.signedStirlingFirst n l : R) * (Nat.signedStirlingFirst l 1 : R) := by
  rw [← expGenSeries_deltaStirlingFirst_one]
  ext n; cases n with | zero => simp | succ n => simp [deltaStirlingFirst_log]

end QAlgebraExampleK
end ExampleK

/-! ### Example `(l)`: Partially degenerate Bell polynomials $\mathrm{Bel}_{n, \lambda}(x)$ -/

section ExampleL

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $n$-th partially degenerate Bell polynomial
$\mathrm{Bel}_{n, \lambda}(x) = \sum_{k = 0}^{n} S_{2, \lambda}(n, k) x^k \in R[x]$. -/
noncomputable def partDegBellPoly (lam : R) (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k • Polynomial.X ^ k
/-- Associated polynomial sequence $\mathrm{Bel}_{n, \lambda}(x) \sim (1, \log_\lambda(1 + t))$. -/
theorem associatedPoly_degLogOneAdd (lam : R) (n : ℕ) :
    associatedPoly (degLogOneAdd lam) (isDeltaSeries_degLogOneAdd lam) n =
      partDegBellPoly lam n := by
  rw [partDegBellPoly]
  refine associatedPoly_eq_sum_X_pow (degLogOneAdd lam) (isDeltaSeries_degLogOneAdd lam) n _
    fun k _ ↦ ?_
  rw [deltaInv_degLogOneAdd, degStirlingSecond_def]
/-- Exponential generating function identity $e^{x(e_\lambda(t) - 1)} =
\sum_{n = 0}^{\infty} \mathrm{Bel}_{n, \lambda}(x) \frac{t^n}{n!}$. -/
theorem coeff_exp_C_mul_degExpSubOne (lam x : R) (n : ℕ) :
    PowerSeries.coeff n ((exp R).subst (PowerSeries.C x * degExpSubOne lam)) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (partDegBellPoly lam n).eval x := by
  rw [← associatedPoly_degLogOneAdd lam n, ← deltaInv_degLogOneAdd lam, coeff_exp_C_mul_deltaInv]
/-- **Example `(l)`**: $S_2(n, k; \{\mathrm{Bel}_{n, \lambda}\}) =
\sum_{l = k}^{n} S_{2, \lambda}(n, l) S_2(l, k)$. -/
theorem deltaStirlingSecond_degLogOneAdd (lam : R) (n k : ℕ) :
    deltaStirlingSecond (degLogOneAdd lam) (isDeltaSeries_degLogOneAdd lam) n k =
      ∑ l ∈ Finset.Icc k n, degStirlingSecond lam n l * (Nat.stirlingSecond l k : R) := by
  have hexp :
      (exp R).subst (deltaInv (degLogOneAdd lam) (isDeltaSeries_degLogOneAdd lam)) - 1 =
        (exp R - 1).subst (degExpSubOne lam) := by
    rw [deltaInv_degLogOneAdd,
      subst_sub_ps (exp R) 1 (degExpSubOne lam) (isDeltaSeries_degExpSubOne lam).hasSubst,
      subst_one_ps]
  rw [deltaStirlingSecond_def, hexp,
    delta_coeff_subst_pow_Icc (exp R - 1) (degExpSubOne lam) (by simp)
      (constantCoeff_degExpSubOne lam) n k]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [degStirlingSecond_def, delta_coeff_exp_sub_one_pow]
/-- **Example `(l)`**: $S_1(n, k; \{\mathrm{Bel}_{n, \lambda}\}) =
\sum_{l = k}^{n} S_1(n, l) S_{1, \lambda}(l, k)$. -/
theorem deltaStirlingFirst_degLogOneAdd (lam : R) (n k : ℕ) :
    deltaStirlingFirst (degLogOneAdd lam) (isDeltaSeries_degLogOneAdd lam) n k =
      ∑ l ∈ Finset.Icc k n, (Nat.signedStirlingFirst n l : R) * degStirlingFirst lam l k := by
  rw [deltaStirlingFirst_def, deltaLog_def,
    delta_coeff_subst_pow_Icc (degLogOneAdd lam) (log R) (constantCoeff_degLogOneAdd lam)
      PowerSeries.constantCoeff_log n k]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [degStirlingFirst_def, delta_coeff_log_pow]
/-- **Example `(l)`**: $\log_{\{\mathrm{Bel}_{n, \lambda}\}}(1 + t) =
\log_\lambda(1 + \log(1 + t))$. -/
theorem deltaLog_degLogOneAdd (lam : R) :
    deltaLog (degLogOneAdd lam) (isDeltaSeries_degLogOneAdd lam) =
      (degLogOneAdd lam).subst (log R) := rfl
/-- **Example `(l)`**: Exponential generating series expansion
$\log_{\{\mathrm{Bel}_{n, \lambda}\}}(1 + t) =
\sum_{n = 1}^{\infty} \sum_{l = 1}^{n} S_1(n, l) S_{1, \lambda}(l, 1) \frac{t^n}{n!}$. -/
theorem deltaLog_degLogOneAdd_eq_expGenSeries (lam : R) :
    deltaLog (degLogOneAdd lam) (isDeltaSeries_degLogOneAdd lam) =
      PowerSeries.expGenSeries fun n ↦
        ∑ l ∈ Finset.Icc 1 n, (Nat.signedStirlingFirst n l : R) * degStirlingFirst lam l 1 := by
  rw [← expGenSeries_deltaStirlingFirst_one]
  ext n; cases n with | zero => simp | succ n => simp [deltaStirlingFirst_degLogOneAdd]

end ExampleL

/-! ### Example `(m)`: Fully degenerate Bell polynomials $\phi_{n, \lambda}(x)$ -/

section ExampleM

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $n$-th fully degenerate Bell polynomial
$\phi_{n, \lambda}(x) = \sum_{k = 0}^{n} S_{2, \lambda}(n, k) (x)_{k, \lambda} \in R[x]$. -/
noncomputable def fullDegBellPoly (lam : R) (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k • degenerateDescPochhammer R lam k
/-- Delta series $f(t) = \log_\lambda\bigl(1 + \frac{e^{\lambda t} - 1}{\lambda}\bigr) =
\mathrm{degLogOneAdd}(\lambda) \circ \mathrm{scaledExpSubOne}(\lambda)$ associated with the
fully degenerate Bell polynomials, valid uniformly for all $\lambda \in R$. -/
noncomputable def fullDegBellDeltaSeries (lam : R) : PowerSeries R :=
  (degLogOneAdd lam).subst (scaledExpSubOne lam)
/-- `fullDegBellDeltaSeries lam` is a delta series for every $\lambda \in R$. -/
theorem isDeltaSeries_fullDegBellDeltaSeries (lam : R) :
    IsDeltaSeries (fullDegBellDeltaSeries lam) :=
  (isDeltaSeries_degLogOneAdd lam).subst (isDeltaSeries_scaledExpSubOne lam)
/-- Compositional inverse of `fullDegBellDeltaSeries lam` is
$\bar{f}(t) = \mathrm{degLog}(\lambda)(e_\lambda(t) - 1) =
\frac{1}{\lambda} \log(1 + \lambda(e_\lambda(t) - 1))$. -/
@[simp]
theorem deltaInv_fullDegBellDeltaSeries (lam : R) :
    deltaInv (fullDegBellDeltaSeries lam) (isDeltaSeries_fullDegBellDeltaSeries lam) =
      (PowerSeries.degLog lam).subst (degExpSubOne lam) :=
  (deltaInv_subst (isDeltaSeries_degLogOneAdd lam) (isDeltaSeries_scaledExpSubOne lam)).trans
    (by rw [deltaInv_scaledExpSubOne, deltaInv_degLogOneAdd])
/-- Associated polynomial sequence
$\phi_{n, \lambda}(x) \sim (1, \log_\lambda(1 + \frac{1}{\lambda}(e^{\lambda t} - 1)))$. -/
theorem associatedPoly_fullDegBellDeltaSeries (lam : R) (n : ℕ) :
    associatedPoly (fullDegBellDeltaSeries lam) (isDeltaSeries_fullDegBellDeltaSeries lam) n =
      fullDegBellPoly lam n := by
  refine associatedPoly_degExp_subst_eq _ _ lam (degExpSubOne lam) (constantCoeff_degExpSubOne lam)
    (degStirlingSecond lam) ?_ (fun _ _ ↦ rfl) n
  rw [deltaInv_fullDegBellDeltaSeries,
    map_subst_ps _ (isDeltaSeries_degExpSubOne lam).hasSubst, PowerSeries.map_degLog]
/-- Exponential generating function identity $e_\lambda^x(e_\lambda(t) - 1) =
\sum_{n = 0}^{\infty} \phi_{n, \lambda}(x) \frac{t^n}{n!}$. -/
theorem coeff_degExp_subst_degExpSubOne (lam x : R) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.degExp lam x).subst (degExpSubOne lam)) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (fullDegBellPoly lam n).eval x := by
  rw [degExp_subst_eq_exp_subst lam x (constantCoeff_degExpSubOne lam),
    ← deltaInv_fullDegBellDeltaSeries lam, coeff_exp_C_mul_deltaInv,
    associatedPoly_fullDegBellDeltaSeries]
/-- **Example `(m)`**: $S_2(n, k; \{\phi_{n, \lambda}\}) =
\sum_{m = k}^{n} S_{2, \lambda}(n, m) L_{-\lambda}(m, k)$. -/
theorem deltaStirlingSecond_fullDegBellDeltaSeries (lam : R) (n k : ℕ) :
    deltaStirlingSecond (fullDegBellDeltaSeries lam)
        (isDeltaSeries_fullDegBellDeltaSeries lam) n k =
      ∑ m ∈ Finset.Icc k n, degStirlingSecond lam n m * degLahNumber (-lam) m k := by
  have hexp :
      (exp R).subst (deltaInv (fullDegBellDeltaSeries lam)
        (isDeltaSeries_fullDegBellDeltaSeries lam)) - 1 =
        (degExpSubOne lam).subst (degExpSubOne lam) := by
    have hdeg := subst_exp_degLog lam
    change PowerSeries.subst (PowerSeries.degLog lam) (exp R) = PowerSeries.degExp lam 1 at hdeg
    rw [deltaInv_fullDegBellDeltaSeries,
      ← subst_subst_ps (exp R) (PowerSeries.degLog lam) (degExpSubOne lam)
        (isDeltaSeries_degLog lam).hasSubst (isDeltaSeries_degExpSubOne lam).hasSubst,
      ← subst_one_ps (degExpSubOne lam),
      ← subst_sub_ps (PowerSeries.subst (PowerSeries.degLog lam) (exp R)) 1
        (degExpSubOne lam) (isDeltaSeries_degExpSubOne lam).hasSubst,
      hdeg]
  rw [deltaStirlingSecond_def, hexp,
    delta_coeff_subst_pow_Icc (degExpSubOne lam) (degExpSubOne lam)
      (constantCoeff_degExpSubOne lam) (constantCoeff_degExpSubOne lam) n k]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [degLahNumber_eq_degStirlingSecond_neg, neg_neg]; rfl
/-- **Example `(m)`**: $\log_{\{\phi_{n, \lambda}\}}(1 + t) =
\log_\lambda(1 + \log_\lambda(1 + t))$. -/
theorem deltaLog_fullDegBellDeltaSeries (lam : R) :
    deltaLog (fullDegBellDeltaSeries lam) (isDeltaSeries_fullDegBellDeltaSeries lam) =
      (degLogOneAdd lam).subst (degLogOneAdd lam) := by
  rw [deltaLog_def]
  dsimp only [fullDegBellDeltaSeries]
  rw [subst_subst_ps (degLogOneAdd lam) (scaledExpSubOne lam) (log R)
      (isDeltaSeries_scaledExpSubOne lam).hasSubst HasSubst.log,
    degLogOneAdd_eq_scaledExpSubOne_subst_log]
/-- **Example `(m)`**: $S_1(n, k; \{\phi_{n, \lambda}\}) =
\sum_{l = k}^{n} S_{1, \lambda}(n, l) S_{1, \lambda}(l, k)$. -/
theorem deltaStirlingFirst_fullDegBellDeltaSeries (lam : R) (n k : ℕ) :
    deltaStirlingFirst (fullDegBellDeltaSeries lam) (isDeltaSeries_fullDegBellDeltaSeries lam) n k =
      ∑ l ∈ Finset.Icc k n, degStirlingFirst lam n l * degStirlingFirst lam l k := by
  rw [deltaStirlingFirst_def, deltaLog_fullDegBellDeltaSeries,
    delta_coeff_subst_pow_Icc (degLogOneAdd lam) (degLogOneAdd lam)
      (constantCoeff_degLogOneAdd lam) (constantCoeff_degLogOneAdd lam) n k]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [degStirlingFirst_def, degStirlingFirst_def]
/-- **Example `(m)`**: Exponential generating series expansion
$\log_{\{\phi_{n, \lambda}\}}(1 + t) =
\sum_{n = 1}^{\infty} \sum_{l = 1}^{n} S_{1, \lambda}(n, l) S_{1, \lambda}(l, 1) \frac{t^n}{n!}$. -/
theorem deltaLog_fullDegBellDeltaSeries_eq_expGenSeries (lam : R) :
    deltaLog (fullDegBellDeltaSeries lam) (isDeltaSeries_fullDegBellDeltaSeries lam) =
      PowerSeries.expGenSeries fun n ↦
        ∑ l ∈ Finset.Icc 1 n, degStirlingFirst lam n l * degStirlingFirst lam l 1 := by
  rw [← expGenSeries_deltaStirlingFirst_one]
  ext n; cases n with | zero => simp | succ n => simp [deltaStirlingFirst_fullDegBellDeltaSeries]

end ExampleM

/-! ### Example `(n)`: Mittag-Leffler polynomials $M_n(x)$ -/

section ExampleN

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Auxiliary scaled exponential series $\frac{1}{2}(e^t - 1)$. -/
noncomputable def halfExpSubOne : PowerSeries R :=
  PowerSeries.C (algebraMap ℚ R (1 / 2)) * (exp R - 1)
/-- Constant coefficient of `halfExpSubOne` is zero. -/
@[simp]
theorem constantCoeff_halfExpSubOne : constantCoeff (halfExpSubOne : PowerSeries R) = 0 := by
  simp [halfExpSubOne]
/-- `halfExpSubOne` is a delta series over any commutative $\mathbb{Q}$-algebra. -/
theorem isDeltaSeries_halfExpSubOne : IsDeltaSeries (halfExpSubOne : PowerSeries R) := by
  refine ⟨constantCoeff_halfExpSubOne, ?_⟩
  simp only [halfExpSubOne, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_exp,
    Nat.factorial_one, Nat.cast_one, div_one, map_one, PowerSeries.coeff_one, one_ne_zero,
    ↓reduceIte, sub_zero, mul_one]
  exact (IsUnit.mk0 (1 / 2 : ℚ) (by norm_num)).map (algebraMap ℚ R)
/-- Compositional inverse of $\frac{1}{2}(e^t - 1)$ is $\log(1 + 2t)$. -/
@[simp]
theorem deltaInv_halfExpSubOne :
    deltaInv (halfExpSubOne : PowerSeries R) isDeltaSeries_halfExpSubOne =
      PowerSeries.rescale (algebraMap ℚ R 2) (log R) := by
  have hrs : HasSubst (PowerSeries.rescale (algebraMap ℚ R 2) (log R)) :=
    HasSubst.of_constantCoeff_zero' (by
      rw [constantCoeff_rescale_eq, PowerSeries.constantCoeff_log])
  have h2x : HasSubst ((algebraMap ℚ R 2) • (PowerSeries.X : PowerSeries R)) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hexp_log : (exp R - 1).subst (log R) = PowerSeries.X := subst_exp_sub_one_log_ps R
  rw [deltaInv_eq_iff isDeltaSeries_halfExpSubOne hrs]
  have hsub : (exp R - 1).subst (PowerSeries.rescale (algebraMap ℚ R 2) (log R)) =
      PowerSeries.C (algebraMap ℚ R 2) * PowerSeries.X := by
    rw [PowerSeries.rescale_eq_subst, ← subst_subst_ps (exp R - 1) (log R) _ HasSubst.log h2x,
      hexp_log, subst_X_ps h2x, PowerSeries.smul_eq_C_mul]
  rw [halfExpSubOne, subst_mul_ps _ _ _ hrs, subst_C_ps]
  change PowerSeries.C (algebraMap ℚ R (1 / 2)) *
      ((exp R - 1).subst (PowerSeries.rescale (algebraMap ℚ R 2) (log R))) = PowerSeries.X
  rw [hsub, ← mul_assoc, C_mul_C_ps, ← map_mul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one,
    map_one, one_mul]
/-- Delta series $f(t) = \frac{e^t - 1}{e^t + 1} =
\mathrm{lahNegSeries}\bigl(\frac{1}{2}(e^t - 1)\bigr)$ associated with the Mittag-Leffler
polynomials. -/
noncomputable def mittagLefflerDeltaSeries : PowerSeries R :=
  (lahNegSeries : PowerSeries R).subst (halfExpSubOne (R := R))
/-- `mittagLefflerDeltaSeries` is a delta series over any commutative $\mathbb{Q}$-algebra. -/
theorem isDeltaSeries_mittagLefflerDeltaSeries :
    IsDeltaSeries (mittagLefflerDeltaSeries : PowerSeries R) :=
  isDeltaSeries_lahNegSeries.subst (isDeltaSeries_halfExpSubOne (R := R))
/-- Rational identity $(e^t + 1) f(t) = e^t - 1$ for `mittagLefflerDeltaSeries`. -/
theorem exp_add_one_mul_mittagLefflerDeltaSeries :
    (exp R + 1) * (mittagLefflerDeltaSeries : PowerSeries R) = exp R - 1 := by
  have h1 := one_add_mul_lahNegSeries_subst (g := halfExpSubOne (R := R))
    (constantCoeff_halfExpSubOne (R := R))
  have h2 := congrArg (PowerSeries.C (algebraMap ℚ R 2) * ·) h1
  have hc2 : PowerSeries.C (algebraMap ℚ R 2) = (1 + 1 : PowerSeries R) := by
    rw [map_ofNat, map_ofNat]; norm_num
  have htwo : PowerSeries.C (algebraMap ℚ R 2) * (1 + (halfExpSubOne : PowerSeries R)) =
      exp R + 1 := by
    rw [halfExpSubOne, mul_add, mul_one, ← mul_assoc, C_mul_C_ps, ← map_mul,
      show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one, map_one, one_mul, hc2]; ring
  have htwo_rhs : PowerSeries.C (algebraMap ℚ R 2) * (halfExpSubOne : PowerSeries R) =
      exp R - 1 := by
    rw [halfExpSubOne, ← mul_assoc, C_mul_C_ps, ← map_mul,
      show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one, map_one, one_mul]
  rw [← mul_assoc, htwo, htwo_rhs] at h2
  exact h2
/-- Compositional inverse of `mittagLefflerDeltaSeries` is
$\bar{f}(t) = \log\bigl(1 + \frac{2t}{1 - t}\bigr) = \log\bigl(\frac{1 + t}{1 - t}\bigr)$. -/
@[simp]
theorem deltaInv_mittagLefflerDeltaSeries :
    deltaInv (mittagLefflerDeltaSeries : PowerSeries R) isDeltaSeries_mittagLefflerDeltaSeries =
      (PowerSeries.rescale (algebraMap ℚ R 2) (log R)).subst lahPosSeries :=
  (deltaInv_subst isDeltaSeries_lahNegSeries (isDeltaSeries_halfExpSubOne (R := R))).trans
    (by rw [deltaInv_lahNegSeries, deltaInv_halfExpSubOne])
/-- The $n$-th Mittag-Leffler polynomial $M_n(x) \sim (1, \frac{e^t - 1}{e^t + 1})$. -/
noncomputable def mittagLefflerPoly (n : ℕ) : Polynomial R :=
  associatedPoly (mittagLefflerDeltaSeries : PowerSeries R) isDeltaSeries_mittagLefflerDeltaSeries n
/-- Associated polynomial relation $M_n(x) \sim (1, \frac{e^t - 1}{e^t + 1})$. -/
theorem associatedPoly_mittagLefflerDeltaSeries (n : ℕ) :
    associatedPoly (mittagLefflerDeltaSeries : PowerSeries R)
      isDeltaSeries_mittagLefflerDeltaSeries n = mittagLefflerPoly n := rfl
/-- **Example `(n)`**: $S_2(n, k; \{M_n\}) = 2^k L(n, k)$. -/
theorem deltaStirlingSecond_mittagLefflerDeltaSeries (n k : ℕ) :
    deltaStirlingSecond (mittagLefflerDeltaSeries : PowerSeries R)
        isDeltaSeries_mittagLefflerDeltaSeries n k = (2 : R) ^ k * (Nat.lahNumber n k : R) := by
  have hexp :
      (exp R).subst (deltaInv (mittagLefflerDeltaSeries : PowerSeries R)
        isDeltaSeries_mittagLefflerDeltaSeries) - 1 =
        PowerSeries.C (algebraMap ℚ R 2) * lahPosSeries := by
    have hrs : HasSubst (PowerSeries.rescale (algebraMap ℚ R 2) (log R)) :=
      HasSubst.of_constantCoeff_zero' (by
        rw [constantCoeff_rescale_eq, PowerSeries.constantCoeff_log])
    have h2x : HasSubst ((algebraMap ℚ R 2) • (PowerSeries.X : PowerSeries R)) :=
      HasSubst.of_constantCoeff_zero' (by simp)
    have hl := isDeltaSeries_lahPosSeries (R := R).hasSubst
    have hexp_log : (exp R - 1).subst (log R) = PowerSeries.X := subst_exp_sub_one_log_ps R
    have h1 : (exp R - 1).subst (PowerSeries.rescale (algebraMap ℚ R 2) (log R)) =
        PowerSeries.C (algebraMap ℚ R 2) * PowerSeries.X := by
      rw [PowerSeries.rescale_eq_subst, ← subst_subst_ps (exp R - 1) (log R) _ HasSubst.log h2x,
        hexp_log, subst_X_ps h2x, PowerSeries.smul_eq_C_mul]
    have h1' : PowerSeries.subst (PowerSeries.rescale (algebraMap ℚ R 2) (log R)) (exp R) =
        PowerSeries.C (algebraMap ℚ R 2) * PowerSeries.X + 1 := by
      have hs := subst_sub_ps (exp R) 1 (PowerSeries.rescale (algebraMap ℚ R 2) (log R)) hrs
      rw [subst_one_ps] at hs
      exact eq_add_of_sub_eq (hs.symm.trans h1)
    rw [deltaInv_mittagLefflerDeltaSeries,
      ← subst_subst_ps (exp R) (PowerSeries.rescale (algebraMap ℚ R 2) (log R)) lahPosSeries hrs hl,
      h1', subst_add_ps _ _ lahPosSeries hl, subst_mul_ps _ _ lahPosSeries hl, subst_C_ps,
      subst_X_ps hl, subst_one_ps, add_sub_cancel_right]
  have hc2 : algebraMap ℚ R 2 = (2 : R) := map_ofNat (algebraMap ℚ R) 2
  have hpow : (PowerSeries.C (algebraMap ℚ R 2) * lahPosSeries) ^ k =
      ((2 : R) ^ k) • lahPosSeries ^ k := by
    rw [mul_pow, hc2, ← map_pow PowerSeries.C (2 : R) k, ← PowerSeries.smul_eq_C_mul]
  rw [deltaStirlingSecond_def, hexp, hpow, PowerSeries.coeff_smul, smul_eq_mul,
    mul_left_comm, delta_coeff_lahPosSeries_pow (R := R) n k]
/-- Falling Pochhammer expansion $M_n(x) = \sum_{k = 0}^{n} 2^k L(n, k) (x)_k$. -/
theorem mittagLefflerPoly_eq_sum_descPochhammer (n : ℕ) :
    (mittagLefflerPoly n : Polynomial R) =
      ∑ k ∈ Finset.range (n + 1), ((2 : R) ^ k * (Nat.lahNumber n k : R)) • descPochhammer R k := by
  rw [mittagLefflerPoly, associatedPoly_eq_sum_deltaStirlingSecond]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [deltaStirlingSecond_mittagLefflerDeltaSeries]
/-- **Example `(n)`**: $\log_{\{M_n\}}(1 + t) = \frac{t}{2 + t} =
\mathrm{rescale}(\frac{1}{2})(\mathrm{lahNegSeries})$. -/
theorem deltaLog_mittagLefflerDeltaSeries :
    deltaLog (mittagLefflerDeltaSeries : PowerSeries R) isDeltaSeries_mittagLefflerDeltaSeries =
      PowerSeries.rescale (algebraMap ℚ R (1 / 2)) lahNegSeries := by
  have hexp_log : (exp R - 1).subst (log R) = PowerSeries.X := subst_exp_sub_one_log_ps R
  rw [deltaLog_def]
  dsimp only [mittagLefflerDeltaSeries]
  rw [subst_subst_ps lahNegSeries (halfExpSubOne (R := R)) (log R)
      (isDeltaSeries_halfExpSubOne (R := R)).hasSubst HasSubst.log,
    halfExpSubOne, subst_mul_ps _ _ (log R) HasSubst.log, subst_C_ps,
    hexp_log, PowerSeries.rescale_eq_subst, PowerSeries.smul_eq_C_mul]
/-- **Example `(n)`**: Algebraic relation $(2 + t) \log_{\{M_n\}}(1 + t) = t$. -/
theorem two_add_X_mul_deltaLog_mittagLefflerDeltaSeries :
    (PowerSeries.C (2 : R) + PowerSeries.X) *
      deltaLog (mittagLefflerDeltaSeries : PowerSeries R)
        isDeltaSeries_mittagLefflerDeltaSeries = PowerSeries.X := by
  have h1 := one_add_mul_lahNegSeries_subst (g := halfExpSubOne (R := R))
    (constantCoeff_halfExpSubOne (R := R))
  have hexp_log : (exp R - 1).subst (log R) = PowerSeries.X := subst_exp_sub_one_log_ps R
  have hsub : (halfExpSubOne : PowerSeries R).subst (log R) =
      PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X := by
    rw [halfExpSubOne, subst_mul_ps _ _ (log R) HasSubst.log, subst_C_ps, hexp_log]
  have h2 := congrArg
    (fun p : PowerSeries R ↦ PowerSeries.C (2 : R) * PowerSeries.subst (log R) p) h1
  rw [subst_mul_ps _ _ (log R) HasSubst.log, subst_add_ps _ _ (log R) HasSubst.log,
    subst_one_ps, hsub,
    subst_subst_ps lahNegSeries (halfExpSubOne (R := R)) (log R)
      (isDeltaSeries_halfExpSubOne (R := R)).hasSubst HasSubst.log] at h2
  have htwo : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
    have hc : (2 : R) = algebraMap ℚ R 2 := (map_ofNat (algebraMap ℚ R) 2).symm
    rw [hc, ← map_mul, show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one]
  have h2_lhs : PowerSeries.C (2 : R) *
      ((1 + PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X) *
        PowerSeries.subst (PowerSeries.subst (log R) (halfExpSubOne (R := R)))
          (lahNegSeries : PowerSeries R)) =
      (PowerSeries.C (2 : R) + PowerSeries.X) *
        deltaLog (mittagLefflerDeltaSeries : PowerSeries R)
          isDeltaSeries_mittagLefflerDeltaSeries := by
    rw [deltaLog_def]
    dsimp only [mittagLefflerDeltaSeries]
    rw [subst_subst_ps lahNegSeries (halfExpSubOne (R := R)) (log R)
        (isDeltaSeries_halfExpSubOne (R := R)).hasSubst HasSubst.log,
      ← mul_assoc, mul_add, mul_one, ← mul_assoc (PowerSeries.C (2 : R)),
      C_mul_C_ps, htwo, map_one, one_mul]
  have h2_rhs : PowerSeries.C (2 : R) *
      (PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X) = PowerSeries.X := by
    rw [← mul_assoc, C_mul_C_ps, htwo, map_one, one_mul]
  rw [h2_lhs, h2_rhs] at h2
  exact h2
/-- **Example `(n)`**: $S_1(n, k; \{M_n\}) = (-1)^{n - k} L(n, k) \frac{1}{2^n}$. -/
theorem deltaStirlingFirst_mittagLefflerDeltaSeries (n k : ℕ) :
    deltaStirlingFirst (mittagLefflerDeltaSeries : PowerSeries R)
        isDeltaSeries_mittagLefflerDeltaSeries n k =
      (-1 : R) ^ (n - k) * (Nat.lahNumber n k : R) * algebraMap ℚ R (((2 : ℚ) ^ n)⁻¹) := by
  by_cases hkn : k ≤ n
  · rw [deltaStirlingFirst_def, deltaLog_mittagLefflerDeltaSeries,
      ← map_pow (PowerSeries.rescale (algebraMap ℚ R (1 / 2))), PowerSeries.coeff_rescale,
      mul_left_comm, delta_coeff_lahNegSeries_pow hkn]
    have hpow : (algebraMap ℚ R (1 / 2)) ^ n = algebraMap ℚ R (((2 : ℚ) ^ n)⁻¹) := by
      rw [← map_pow]; congr 1; rw [one_div, inv_pow]
    rw [hpow]; ring
  · rw [deltaStirlingFirst_eq_zero_of_lt _ _ (by omega),
      Nat.lahNumber_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]
/-- **Example `(n)`**: Exponential generating series expansion $\log_{\{M_n\}}(1 + t) =
\sum_{n = 1}^{\infty} (-1)^{n - 1} L(n, 1) \frac{1}{2^n} \frac{t^n}{n!}$. -/
theorem deltaLog_mittagLefflerDeltaSeries_eq_expGenSeries :
    deltaLog (mittagLefflerDeltaSeries : PowerSeries R) isDeltaSeries_mittagLefflerDeltaSeries =
      PowerSeries.expGenSeries fun n ↦
        (-1 : R) ^ (n - 1) * (Nat.lahNumber n 1 : R) * algebraMap ℚ R (((2 : ℚ) ^ n)⁻¹) := by
  rw [← expGenSeries_deltaStirlingFirst_one]
  ext n; cases n with | zero => simp | succ n => simp [deltaStirlingFirst_mittagLefflerDeltaSeries]

end ExampleN

/-! ### Example `(o)`: Laguerre polynomials of order $-1$, $L_n^{(-1)}(x)$ -/

section ExampleO

variable {R : Type*} [CommRing R]

/-- Delta series $f(t) = \frac{t}{t - 1} = -\frac{t}{1 - t}$ associated with the Laguerre
polynomials of order $-1$. -/
noncomputable def laguerreNegOneDeltaSeries : PowerSeries R := -lahPosSeries
/-- `laguerreNegOneDeltaSeries` is a delta series. -/
theorem isDeltaSeries_laguerreNegOneDeltaSeries :
    IsDeltaSeries (laguerreNegOneDeltaSeries : PowerSeries R) :=
  ⟨by simp [laguerreNegOneDeltaSeries], by simp [laguerreNegOneDeltaSeries, isUnit_one.neg]⟩
/-- Algebraic identity $(t - 1) \frac{t}{t - 1} = t$. -/
theorem X_sub_one_mul_laguerreNegOneDeltaSeries :
    (PowerSeries.X - 1) * (laguerreNegOneDeltaSeries : PowerSeries R) = PowerSeries.X := by
  rw [laguerreNegOneDeltaSeries]
  have h := one_sub_X_mul_lahPosSeries (R := R)
  linear_combination h
/-- Compositional inverse of $\frac{t}{t - 1}$ is itself: $\bar{f}(t) = \frac{t}{t - 1}$. -/
@[simp]
theorem deltaInv_laguerreNegOneDeltaSeries :
    deltaInv (laguerreNegOneDeltaSeries : PowerSeries R)
      isDeltaSeries_laguerreNegOneDeltaSeries = laguerreNegOneDeltaSeries := by
  have hfs := isDeltaSeries_laguerreNegOneDeltaSeries (R := R).hasSubst
  rw [deltaInv_eq_iff isDeltaSeries_laguerreNegOneDeltaSeries hfs]
  have h1 := congrArg (fun p : PowerSeries R ↦ p.subst (laguerreNegOneDeltaSeries : PowerSeries R))
    (X_sub_one_mul_laguerreNegOneDeltaSeries (R := R))
  rw [subst_mul_ps _ _ _ hfs, subst_sub_ps _ _ _ hfs, subst_X_ps hfs, subst_one_ps] at h1
  have hu : IsUnit ((laguerreNegOneDeltaSeries : PowerSeries R) - 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,
      show (laguerreNegOneDeltaSeries : PowerSeries R) = -lahPosSeries from rfl,
      map_sub, map_neg, constantCoeff_lahPosSeries, neg_zero, map_one, zero_sub]
    exact isUnit_one.neg
  apply hu.mul_left_cancel
  rw [h1]
  have h2 := X_sub_one_mul_laguerreNegOneDeltaSeries (R := R)
  linear_combination -h2
/-- The $n$-th Laguerre polynomial of order $-1$,
$L_n^{(-1)}(x) = \sum_{k = 0}^{n} (-1)^k L(n, k) x^k \in R[x]$. -/
noncomputable def laguerreNegOnePoly (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1), ((-1 : R) ^ k * (Nat.lahNumber n k : R)) • Polynomial.X ^ k

section QAlgebraExampleO

variable [Algebra ℚ R]

/-- Associated polynomial sequence $L_n^{(-1)}(x) \sim (1, \frac{t}{t - 1})$. -/
theorem associatedPoly_laguerreNegOneDeltaSeries (n : ℕ) :
    associatedPoly (laguerreNegOneDeltaSeries : PowerSeries R)
      isDeltaSeries_laguerreNegOneDeltaSeries n = laguerreNegOnePoly n := by
  rw [laguerreNegOnePoly]
  refine associatedPoly_eq_sum_X_pow laguerreNegOneDeltaSeries
    isDeltaSeries_laguerreNegOneDeltaSeries n _ fun k _ ↦ ?_
  rw [deltaInv_laguerreNegOneDeltaSeries, laguerreNegOneDeltaSeries, neg_pow,
    show ((-1 : PowerSeries R) ^ k) = PowerSeries.C ((-1 : R) ^ k) by simp,
    PowerSeries.coeff_C_mul, mul_left_comm, delta_coeff_lahPosSeries_pow (R := R) n k]
/-- **Example `(o)`**: $S_2(n, k; \{L_n^{(-1)}\}) =
\sum_{l = k}^{n} (-1)^l L(n, l) S_2(l, k)$. -/
theorem deltaStirlingSecond_laguerreNegOneDeltaSeries (n k : ℕ) :
    deltaStirlingSecond (laguerreNegOneDeltaSeries : PowerSeries R)
        isDeltaSeries_laguerreNegOneDeltaSeries n k =
      ∑ l ∈ Finset.Icc k n,
        (-1 : R) ^ l * (Nat.lahNumber n l : R) * (Nat.stirlingSecond l k : R) := by
  have hneg0 : constantCoeff (-lahPosSeries : PowerSeries R) = 0 := by simp
  have hexp :
      (exp R).subst (deltaInv (laguerreNegOneDeltaSeries : PowerSeries R)
        isDeltaSeries_laguerreNegOneDeltaSeries) - 1 = (exp R - 1).subst (-lahPosSeries) := by
    rw [deltaInv_laguerreNegOneDeltaSeries, laguerreNegOneDeltaSeries,
      subst_sub_ps (exp R) 1 (-lahPosSeries) (HasSubst.of_constantCoeff_zero' hneg0),
      subst_one_ps]
  rw [deltaStirlingSecond_def, hexp,
    delta_coeff_subst_pow_Icc (exp R - 1) (-lahPosSeries) (by simp) hneg0 n k]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [neg_pow, show ((-1 : PowerSeries R) ^ l) = PowerSeries.C ((-1 : R) ^ l) by simp,
    PowerSeries.coeff_C_mul,
    mul_left_comm (algebraMap ℚ R ((n.factorial : ℚ) / (l.factorial : ℚ))),
    delta_coeff_lahPosSeries_pow (R := R) n l, delta_coeff_exp_sub_one_pow]
/-- **Example `(o)`**: $S_1(n, k; \{L_n^{(-1)}\}) =
(-1)^k \sum_{l = k}^{n} S_1(n, l) L(l, k)$. -/
theorem deltaStirlingFirst_laguerreNegOneDeltaSeries (n k : ℕ) :
    deltaStirlingFirst (laguerreNegOneDeltaSeries : PowerSeries R)
        isDeltaSeries_laguerreNegOneDeltaSeries n k =
      (-1 : R) ^ k * ∑ l ∈ Finset.Icc k n,
        (Nat.signedStirlingFirst n l : R) * (Nat.lahNumber l k : R) := by
  have hneg0 : constantCoeff (-lahPosSeries : PowerSeries R) = 0 := by simp
  rw [deltaStirlingFirst_def, deltaLog_def, laguerreNegOneDeltaSeries,
    delta_coeff_subst_pow_Icc (-lahPosSeries) (log R) hneg0
      PowerSeries.constantCoeff_log n k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [neg_pow, show ((-1 : PowerSeries R) ^ k) = PowerSeries.C ((-1 : R) ^ k) by simp,
    PowerSeries.coeff_C_mul,
    mul_left_comm (algebraMap ℚ R ((l.factorial : ℚ) / (k.factorial : ℚ))),
    delta_coeff_lahPosSeries_pow (R := R) l k, delta_coeff_log_pow]
  ring
/-- **Example `(o)`**: $\log_{\{L_n^{(-1)}\}}(1 + t) = -\frac{\log(1 + t)}{1 - \log(1 + t)}$. -/
theorem deltaLog_laguerreNegOneDeltaSeries :
    deltaLog (laguerreNegOneDeltaSeries : PowerSeries R) isDeltaSeries_laguerreNegOneDeltaSeries =
      -((lahPosSeries : PowerSeries R).subst (log R)) := by
  rw [deltaLog_def, laguerreNegOneDeltaSeries, subst_neg_ps lahPosSeries (log R) HasSubst.log]
/-- **Example `(o)`**: Algebraic relation
$(1 - \log(1 + t)) \log_{\{L_n^{(-1)}\}}(1 + t) = -\log(1 + t)$. -/
theorem one_sub_log_mul_deltaLog_laguerreNegOneDeltaSeries :
    (1 - log R) *
      deltaLog (laguerreNegOneDeltaSeries : PowerSeries R)
        isDeltaSeries_laguerreNegOneDeltaSeries = -log R := by
  rw [deltaLog_laguerreNegOneDeltaSeries]
  have h := one_sub_mul_lahPosSeries_subst (g := log R) PowerSeries.constantCoeff_log
  linear_combination -h
/-- **Example `(o)`**: Exponential generating series expansion $\log_{\{L_n^{(-1)}\}}(1 + t) =
-\sum_{n = 1}^{\infty} \sum_{l = 1}^{n} S_1(n, l) L(l, 1) \frac{t^n}{n!}$. -/
theorem deltaLog_laguerreNegOneDeltaSeries_eq_expGenSeries :
    deltaLog (laguerreNegOneDeltaSeries : PowerSeries R) isDeltaSeries_laguerreNegOneDeltaSeries =
      -(PowerSeries.expGenSeries fun n ↦
        ∑ l ∈ Finset.Icc 1 n, (Nat.signedStirlingFirst n l : R) * (Nat.lahNumber l 1 : R)) := by
  rw [← expGenSeries_deltaStirlingFirst_one]
  ext n; cases n with | zero => simp | succ n => simp [deltaStirlingFirst_laguerreNegOneDeltaSeries]

end QAlgebraExampleO
end ExampleO
end Papers.arxiv_2602_00467

