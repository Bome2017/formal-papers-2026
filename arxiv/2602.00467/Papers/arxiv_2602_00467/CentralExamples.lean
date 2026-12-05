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
public import Papers.arxiv_2602_00467.ClassicalAndCentralExamples
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import TauCeti.RingTheory.PowerSeries.SqrtOneAddFour

import TauCeti.Algebra.Module.Rat
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Central Factorial and Degenerate Central Bell Polynomial Examples

Formalizes Section 3, Examples `(f)`, `(g)`, and `(h)` of Dae San Kim and Taekyun Kim,
*"Logarithms and Stirling numbers associated with delta series"* (`arXiv:2602.00467`,
`LogStirlingNUmDelta.tex`, lines 504–554), covering central factorials $x^{[n]}$, central
factorial numbers $T_1(n, k)$ and $T_2(n, k)$, central Bell polynomials
$\mathrm{Bel}_n^{(c)}(x)$, degenerate central factorial numbers $T_{1,\lambda}(n, k)$ and
$T_{2,\lambda}(n, k)$, and degenerate central Bell polynomials
$\mathrm{Bel}_{n,\lambda}^{(c)}(x)$.
-/

@[expose] public section

namespace Papers.arxiv_2602_00467

open Finset
open PowerSeries (constantCoeff exp log subst HasSubst)

section Helpers

private lemma rat_inv_mul_fac {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * algebraMap ℚ R (n.factorial : ℚ) = 1 := by
  rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

private lemma rat_div_mul_div_fac {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) *
      algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) = 1 := by
  rw [← map_mul, div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]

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

private lemma subst_rescale_exp {R : Type*} [CommRing R] [Algebra ℚ R] (c : R)
    {g : PowerSeries R} (hg0 : constantCoeff g = 0) :
    (PowerSeries.rescale c (exp R)).subst g = (exp R).subst (PowerSeries.C c * g) := by
  have hsub : HasSubst (PowerSeries.C c * g) :=
    HasSubst.of_constantCoeff_zero' (by simp [hg0])
  ext n
  rw [PowerSeries.coeff_subst_eq_sum_range _ hg0 n,
    PowerSeries.coeff_subst_eq_sum_range _ (by simp [hg0]) n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_rescale, mul_pow, ← map_pow PowerSeries.C c k, PowerSeries.coeff_C_mul,
    smul_eq_mul, smul_eq_mul]
  ring

private lemma factorial_div_coeff_subst_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    {A B : PowerSeries R} (hA0 : constantCoeff A = 0) (hB0 : constantCoeff B = 0)
    (a b : ℕ → ℕ → R)
    (ha : ∀ l k, PowerSeries.coeff l (A ^ k) =
      algebraMap ℚ R ((k.factorial : ℚ) / (l.factorial : ℚ)) * a l k)
    (hb : ∀ n l, PowerSeries.coeff n (B ^ l) =
      algebraMap ℚ R ((l.factorial : ℚ) / (n.factorial : ℚ)) * b n l)
    (n k : ℕ) :
    algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        PowerSeries.coeff n ((A.subst B) ^ k) =
      ∑ l ∈ Finset.Icc k n, b n l * a l k := by
  have hBs : HasSubst B := HasSubst.of_constantCoeff_zero' hB0
  rw [← PowerSeries.subst_pow hBs, PowerSeries.coeff_subst_eq_sum_range _ hB0 n, Finset.mul_sum]
  have hterm : ∀ l ∈ Finset.range (n + 1),
      algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        (PowerSeries.coeff l (A ^ k) • PowerSeries.coeff n (B ^ l)) =
      if k ≤ l then b n l * a l k else 0 := fun l _ ↦ by
    by_cases hkl : k ≤ l
    · rw [ite_eq_left hkl, smul_eq_mul, ha, hb]
      have hfac : algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
          (algebraMap ℚ R ((k.factorial : ℚ) / (l.factorial : ℚ)) *
            algebraMap ℚ R ((l.factorial : ℚ) / (n.factorial : ℚ))) = 1 := by
        have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hl : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
        have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        rw [← map_mul, ← map_mul]
        have hq : (n.factorial : ℚ) / (k.factorial : ℚ) *
            ((k.factorial : ℚ) / (l.factorial : ℚ) *
              ((l.factorial : ℚ) / (n.factorial : ℚ))) = 1 := by field_simp
        rw [hq, map_one]
      calc algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
              (algebraMap ℚ R ((k.factorial : ℚ) / (l.factorial : ℚ)) * a l k *
                (algebraMap ℚ R ((l.factorial : ℚ) / (n.factorial : ℚ)) * b n l))
          = (algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
              (algebraMap ℚ R ((k.factorial : ℚ) / (l.factorial : ℚ)) *
                algebraMap ℚ R ((l.factorial : ℚ) / (n.factorial : ℚ)))) *
              (b n l * a l k) := by ring
        _ = b n l * a l k := by rw [hfac, one_mul]
    · rw [ite_eq_right hkl, coeff_pow_lt hA0 (Nat.lt_of_not_le hkl), zero_smul, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1; ext l; simp; omega

private lemma X_pow_eq_sum_stirlingSecond_descPochhammer {R : Type*} [CommRing R] [Algebra ℚ R]
    (l : ℕ) :
    (Polynomial.X : Polynomial R) ^ l =
      ∑ k ∈ Finset.range (l + 1), (Nat.stirlingSecond l k : R) • descPochhammer R k := by
  have hassoc : associatedPoly (PowerSeries.X : PowerSeries R) isDeltaSeries_X l =
      (Polynomial.X : Polynomial R) ^ l := by
    ext m
    rw [associatedPoly_def, deltaInv_X, PowerSeries.map_X,
      ← subst_rescale_exp Polynomial.X (by simp),
      PowerSeries.X_subst (PowerSeries.rescale Polynomial.X (exp (Polynomial R))),
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul,
      Polynomial.coeff_X_pow]
    have hq_c (q : ℚ) : algebraMap ℚ (Polynomial R) q = Polynomial.C (algebraMap ℚ R q) := rfl
    split_ifs with hm
    · subst hm
      rw [hq_c, mul_comm (Polynomial.X ^ m),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, one_div, mul_comm,
        rat_inv_mul_fac]
    · rw [hq_c, mul_comm (Polynomial.X ^ l),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right fun h ↦ absurd h hm,
        mul_zero, mul_zero]
  have hstirl (k : ℕ) : deltaStirlingSecond (PowerSeries.X : PowerSeries R) isDeltaSeries_X l k =
      (Nat.stirlingSecond l k : R) := by
    rw [deltaStirlingSecond_def, deltaInv_X, PowerSeries.X_subst (exp R),
      PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, PowerSeries.coeff_smul,
      PowerSeries.coeff_stirlingSecondPow, smul_eq_mul, ← map_natCast (algebraMap ℚ R),
      ← mul_assoc, ← map_mul, ← map_mul]
    have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hl : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hq : (l.factorial : ℚ) / (k.factorial : ℚ) * (k.factorial : ℚ) *
        ((Nat.stirlingSecond l k : ℚ) / (l.factorial : ℚ)) = (Nat.stirlingSecond l k : ℚ) := by
      field_simp
    rw [hq, map_natCast]
  simpa [hassoc, hstirl] using
    associatedPoly_eq_sum_deltaStirlingSecond (PowerSeries.X : PowerSeries R) isDeltaSeries_X l

private lemma sum_Icc_sum_range_swap {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.Icc k n, f l k =
      ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (l + 1), f l k := by
  let S := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  have h1 : ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.Icc k n, f l k =
      ∑ p ∈ S.filter (fun p ↦ p.1 ≤ p.2), f p.2 p.1 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter]; congr 1; ext l; simp; omega
  have h2 : ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (l + 1), f l k =
      ∑ p ∈ S.filter (fun p ↦ p.1 ≤ p.2), f p.2 p.1 := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [← Finset.sum_filter]; congr 1; ext k; simp; omega
  exact h1.trans h2.symm

private lemma coeff_exp_sub_one_pow_stirling {R : Type*} [CommRing R] [Algebra ℚ R] (l j : ℕ) :
    PowerSeries.coeff l ((exp R - 1) ^ j) =
      algebraMap ℚ R ((j.factorial : ℚ) / (l.factorial : ℚ)) * (Nat.stirlingSecond l j : R) := by
  rw [PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, PowerSeries.coeff_smul,
    PowerSeries.coeff_stirlingSecondPow, smul_eq_mul,
    (map_natCast (algebraMap ℚ R) j.factorial).symm,
    (map_natCast (algebraMap ℚ R) (l.stirlingSecond j)).symm, ← map_mul, ← map_mul]
  congr 1
  have hj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hl : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  field_simp

private lemma coeff_log_pow_stirling {R : Type*} [CommRing R] [Algebra ℚ R] (m l : ℕ) :
    PowerSeries.coeff m ((log R) ^ l) =
      algebraMap ℚ R ((l.factorial : ℚ) / (m.factorial : ℚ)) *
        (Nat.signedStirlingFirst m l : R) := by
  rw [PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, PowerSeries.coeff_smul,
    PowerSeries.coeff_stirlingFirstPow, smul_eq_mul,
    (map_natCast (algebraMap ℚ R) l.factorial).symm,
    (map_intCast (algebraMap ℚ R) (m.signedStirlingFirst l)).symm, ← map_mul, ← map_mul]
  congr 1
  have hl : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

private lemma deltaInv_congr {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hf : IsDeltaSeries f) (hg : IsDeltaSeries g) (h : f = g) :
    deltaInv f hf = deltaInv g hg := by subst h; rfl

private lemma deltaStirlingSecond_of_coeff_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    {f g : PowerSeries R} (hf : IsDeltaSeries f) (hinv : deltaInv f hf = g)
    (b : ℕ → ℕ → R)
    (hb : ∀ n l, PowerSeries.coeff n (g ^ l) =
      algebraMap ℚ R ((l.factorial : ℚ) / (n.factorial : ℚ)) * b n l)
    (n k : ℕ) :
    deltaStirlingSecond f hf n k =
      ∑ l ∈ Finset.Icc k n, b n l * (Nat.stirlingSecond l k : R) := by
  rw [deltaStirlingSecond_def, hinv,
    show (exp R).subst g - 1 = (exp R - 1).subst g by
      rw [PowerSeries.subst_sub
          (HasSubst.of_constantCoeff_zero' (hinv ▸ constantCoeff_deltaInv f hf)),
        PowerSeries.subst_one]]
  exact factorial_div_coeff_subst_pow (by simp) (hinv ▸ constantCoeff_deltaInv f hf)
    (fun l j ↦ (Nat.stirlingSecond l j : R)) b coeff_exp_sub_one_pow_stirling hb n k

private lemma deltaStirlingFirst_of_coeff_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    {f : PowerSeries R} (hf : IsDeltaSeries f) (a : ℕ → ℕ → R)
    (ha : ∀ l k, PowerSeries.coeff l (f ^ k) =
      algebraMap ℚ R ((k.factorial : ℚ) / (l.factorial : ℚ)) * a l k)
    (n k : ℕ) :
    deltaStirlingFirst f hf n k =
      ∑ l ∈ Finset.Icc k n, (Nat.signedStirlingFirst n l : R) * a l k := by
  rw [deltaStirlingFirst_def, deltaLog_def]
  exact factorial_div_coeff_subst_pow hf.1 PowerSeries.constantCoeff_log
    a (fun m l ↦ (Nat.signedStirlingFirst m l : R)) ha coeff_log_pow_stirling n k

private lemma associatedPoly_of_stirlingSecond {R : Type*} [CommRing R] [Algebra ℚ R]
    {f : PowerSeries R} (hf : IsDeltaSeries f) (b : ℕ → ℕ → R)
    (hS : ∀ n k, deltaStirlingSecond f hf n k =
      ∑ l ∈ Finset.Icc k n, b n l * (Nat.stirlingSecond l k : R))
    (n : ℕ) :
    associatedPoly f hf n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (b n k) * Polynomial.X ^ k := by
  rw [associatedPoly_eq_sum_deltaStirlingSecond]
  simp_rw [hS, Finset.sum_smul]
  rw [sum_Icc_sum_range_swap]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [mul_smul]
  rw [← Finset.smul_sum, ← X_pow_eq_sum_stirlingSecond_descPochhammer l, Polynomial.smul_eq_C_mul]

end Helpers

/-! ### Central Sinh, Arcsinh, and Central Factorial Numbers -/

section CentralSinhAndArcsinh

/-- The central hyperbolic sine delta series $e^{t/2} - e^{-t/2}$ over a commutative
$\mathbb{Q}$-algebra $R$. -/
noncomputable def centralSinhSeries (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  PowerSeries.rescale (algebraMap ℚ R (1 / 2)) (exp R) -
    PowerSeries.rescale (algebraMap ℚ R (-1 / 2)) (exp R)

/-- Definitional unfolding of `centralSinhSeries`. -/
theorem centralSinhSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    centralSinhSeries R =
      PowerSeries.rescale (algebraMap ℚ R (1 / 2)) (exp R) -
        PowerSeries.rescale (algebraMap ℚ R (-1 / 2)) (exp R) := rfl

/-- Constant term of `centralSinhSeries R` is zero. -/
@[simp] theorem constantCoeff_centralSinhSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    constantCoeff (centralSinhSeries R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, centralSinhSeries_def, map_sub,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, pow_zero, pow_zero, sub_self]

/-- Linear coefficient of `centralSinhSeries R` is $1$. -/
@[simp] theorem coeff_one_centralSinhSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.coeff 1 (centralSinhSeries R) = 1 := by
  rw [centralSinhSeries_def, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    pow_one, pow_one, PowerSeries.coeff_exp, Nat.factorial_one, Nat.cast_one, div_one, map_one,
    mul_one, mul_one, ← map_sub]
  norm_num

/-- `centralSinhSeries R` is a delta series over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem isDeltaSeries_centralSinhSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    IsDeltaSeries (centralSinhSeries R) :=
  ⟨constantCoeff_centralSinhSeries R, by rw [coeff_one_centralSinhSeries]; exact isUnit_one⟩

/-- Ring homomorphisms preserve `centralSinhSeries`. -/
@[simp] theorem map_centralSinhSeries {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (φ : R →+* S) :
    PowerSeries.map φ (centralSinhSeries R) = centralSinhSeries S := by
  ext n
  simp [PowerSeries.coeff_map, centralSinhSeries_def, PowerSeries.coeff_rescale,
    RingHom.map_rat_algebraMap]

/-- Generating-function coefficient formula for $(e^{t/2} - e^{-t/2})^k$. -/
theorem coeff_centralSinhSeries_pow (R : Type*) [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    PowerSeries.coeff n ((centralSinhSeries R) ^ k) =
      algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) *
        algebraMap ℚ R (centralFactorialSecond n k) := by
  rw [centralSinhSeries_def, PowerSeries.exp_half_sub_exp_neg_half_pow R k,
    PowerSeries.coeff_smul, PowerSeries.coeff_centralFactorialSecondSeries, smul_eq_mul,
    ← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul, ← map_mul]
  congr 1; ring

/-- The compositional inverse $\bar{f}(t) = 2 \log\bigl(\frac{t + \sqrt{t^2 + 4}}{2}\bigr)$ of
$f(t) = e^{t/2} - e^{-t/2}$. -/
noncomputable def centralArcsinhSeries (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  deltaInv (centralSinhSeries R) (isDeltaSeries_centralSinhSeries R)

/-- Definitional unfolding of `centralArcsinhSeries`. -/
theorem centralArcsinhSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    centralArcsinhSeries R =
      deltaInv (centralSinhSeries R) (isDeltaSeries_centralSinhSeries R) := rfl

/-- Constant term of `centralArcsinhSeries R` is zero. -/
@[simp] theorem constantCoeff_centralArcsinhSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    constantCoeff (centralArcsinhSeries R) = 0 := constantCoeff_deltaInv _ _

/-- `centralArcsinhSeries R` is a delta series over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem isDeltaSeries_centralArcsinhSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    IsDeltaSeries (centralArcsinhSeries R) := isDeltaSeries_deltaInv _ _

/-- The formal power series $\frac{\sqrt{t^2 + 4}}{2} = \sqrt{1 + t^2 / 4}$ constructed from
`TauCeti.sqrtOneAddFour`. -/
noncomputable def centralHalfSqrtFourAddSq (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries R :=
  (TauCeti.sqrtOneAddFour.map (algebraMap ℤ R)).subst
    (PowerSeries.C (algebraMap ℚ R (1 / 16)) * PowerSeries.X ^ 2)

/-- Definitional unfolding of `centralHalfSqrtFourAddSq`. -/
theorem centralHalfSqrtFourAddSq_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    centralHalfSqrtFourAddSq R =
      (TauCeti.sqrtOneAddFour.map (algebraMap ℤ R)).subst
        (PowerSeries.C (algebraMap ℚ R (1 / 16)) * PowerSeries.X ^ 2) := rfl

/-- Constant term of $\frac{\sqrt{t^2 + 4}}{2}$ is $1$. -/
@[simp] theorem constantCoeff_centralHalfSqrtFourAddSq (R : Type*) [CommRing R] [Algebra ℚ R] :
    constantCoeff (centralHalfSqrtFourAddSq R) = 1 := by
  rw [centralHalfSqrtFourAddSq_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_subst_eq_sum_range _ (by simp), Finset.range_one, Finset.sum_singleton,
    pow_zero, PowerSeries.coeff_one, ite_eq_left rfl, smul_eq_mul, mul_one,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    TauCeti.constantCoeff_sqrtOneAddFour, map_one]

/-- Fundamental quadratic identity $W^2 = 1 + \frac{1}{4} t^2$ for
$W = \frac{\sqrt{t^2 + 4}}{2}$. -/
theorem centralHalfSqrtFourAddSq_sq (R : Type*) [CommRing R] [Algebra ℚ R] :
    (centralHalfSqrtFourAddSq R) ^ 2 =
      1 + PowerSeries.C (algebraMap ℚ R (1 / 4)) * PowerSeries.X ^ 2 := by
  set q : PowerSeries R := PowerSeries.C (algebraMap ℚ R (1 / 16)) * PowerSeries.X ^ 2
  have hq : HasSubst q := HasSubst.of_constantCoeff_zero' (by simp [q])
  have h1 : (TauCeti.sqrtOneAddFour.map (algebraMap ℤ R)) ^ 2 =
      1 + PowerSeries.C (4 : R) * PowerSeries.X := by
    rw [← map_pow, TauCeti.sqrtOneAddFour_sq, map_add, map_one, map_mul, PowerSeries.map_X]
    congr 2; exact map_ofNat (PowerSeries.map (algebraMap ℤ R)) 4
  rw [centralHalfSqrtFourAddSq_def, ← PowerSeries.subst_pow hq, h1, PowerSeries.subst_add hq,
    PowerSeries.subst_one, PowerSeries.subst_mul hq, PowerSeries.subst_C, PowerSeries.subst_X hq]
  have h4 : PowerSeries.C (4 : R) * q =
      PowerSeries.C (algebraMap ℚ R (1 / 4)) * PowerSeries.X ^ 2 := by
    dsimp [q]; rw [← mul_assoc, ← map_mul PowerSeries.C]
    congr 2; rw [← map_ofNat (algebraMap ℚ R) 4, ← map_mul]; congr 1; norm_num
  change 1 + PowerSeries.C (4 : R) * q = _
  rw [h4]

private lemma exp_half_centralArcsinhSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    (exp R).subst (PowerSeries.C (algebraMap ℚ R (1 / 2)) * centralArcsinhSeries R) =
      centralHalfSqrtFourAddSq R + PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X ∧
    (exp R).subst (PowerSeries.C (algebraMap ℚ R (-1 / 2)) * centralArcsinhSeries R) =
      centralHalfSqrtFourAddSq R - PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X := by
  set W := centralHalfSqrtFourAddSq R
  set H := PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X
  set u := H + (W - 1)
  have hu0 : constantCoeff u = 0 := by simp [u, H, W]
  have hus : HasSubst u := HasSubst.of_constantCoeff_zero' hu0
  have h1u : 1 + u = W + H := by dsimp [u]; ring
  have hprod : (W + H) * (W - H) = 1 := by
    have hH2 : H ^ 2 = PowerSeries.C (algebraMap ℚ R (1 / 4)) * PowerSeries.X ^ 2 := by
      dsimp [H]; rw [mul_pow, ← map_pow, ← map_pow]; congr 2; norm_num
    calc (W + H) * (W - H) = W ^ 2 - H ^ 2 := by ring
      _ = 1 := by rw [centralHalfSqrtFourAddSq_sq R, hH2]; ring
  set g : PowerSeries R := PowerSeries.C (algebraMap ℚ R 2) * (log R).subst u
  have hg0 : constantCoeff g = 0 := by
    dsimp [g]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_subst_eq_sum_range _ hu0, Finset.range_one, Finset.sum_singleton,
      pow_zero, PowerSeries.coeff_one, ite_eq_left rfl,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_log, zero_smul,
      mul_zero]
  have hgs : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  have hhalf : PowerSeries.C (algebraMap ℚ R (1 / 2)) * g = (log R).subst u := by
    dsimp [g]; rw [← mul_assoc, ← map_mul, ← map_mul]; norm_num
  have hneghalf : PowerSeries.C (algebraMap ℚ R (-1 / 2)) * g = -(log R).subst u := by
    dsimp [g]; rw [← mul_assoc, ← map_mul, ← map_mul]; norm_num
  have hexp_pos : (exp R).subst (PowerSeries.C (algebraMap ℚ R (1 / 2)) * g) = W + H := by
    rw [hhalf, ← PowerSeries.subst_comp_subst_apply HasSubst.log hus, PowerSeries.subst_exp_log R,
      PowerSeries.subst_add hus, PowerSeries.subst_one, PowerSeries.subst_X hus, h1u]
  have hexp_neg : (exp R).subst (PowerSeries.C (algebraMap ℚ R (-1 / 2)) * g) = W - H := by
    have hmul1 : (exp R).subst (PowerSeries.C (algebraMap ℚ R (1 / 2)) * g) *
        (exp R).subst (PowerSeries.C (algebraMap ℚ R (-1 / 2)) * g) = 1 := by
      have hz : algebraMap ℚ R (1 / 2) + algebraMap ℚ R (-1 / 2) = 0 := by
        rw [← map_add]; norm_num
      rw [← subst_rescale_exp _ hg0, ← subst_rescale_exp _ hg0, ← PowerSeries.subst_mul hgs,
        PowerSeries.exp_mul_exp_eq_exp_add, hz, PowerSeries.rescale_zero, RingHom.comp_apply,
        PowerSeries.constantCoeff_exp, map_one, PowerSeries.subst_one]
    rw [hexp_pos] at hmul1
    have hmul2 : (W - H) * ((W + H) *
        (exp R).subst (PowerSeries.C (algebraMap ℚ R (-1 / 2)) * g)) =
        (exp R).subst (PowerSeries.C (algebraMap ℚ R (-1 / 2)) * g) := by
      rw [← mul_assoc, mul_comm (W - H), hprod, one_mul]
    rw [← hmul2, hmul1, mul_one]
  have hca : centralArcsinhSeries R = g := by
    rw [centralArcsinhSeries_def, deltaInv_eq_iff _ hgs, centralSinhSeries_def,
      PowerSeries.subst_sub hgs, subst_rescale_exp _ hg0, subst_rescale_exp _ hg0,
      hexp_pos, hexp_neg]
    have h2 : PowerSeries.C (algebraMap ℚ R 2) = 2 := by
      rw [map_ofNat]; exact map_ofNat PowerSeries.C 2
    calc W + H - (W - H)
        = PowerSeries.C (algebraMap ℚ R 2) * PowerSeries.C (algebraMap ℚ R (1 / 2)) *
            PowerSeries.X := by dsimp [H]; rw [h2]; ring
      _ = PowerSeries.X := by rw [← map_mul, ← map_mul]; norm_num
  rw [hca]; exact ⟨hexp_pos, hexp_neg⟩

/-- Closed-form logarithmic identity (line 510):
$\bar{f}(t) = 2\log\bigl(\frac{t + \sqrt{t^2 + 4}}{2}\bigr)$. -/
theorem centralArcsinhSeries_eq_two_mul_log (R : Type*) [CommRing R] [Algebra ℚ R] :
    centralArcsinhSeries R =
      PowerSeries.C (algebraMap ℚ R 2) *
        (log R).subst (PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X +
          (centralHalfSqrtFourAddSq R - 1)) := by
  have hexp := (exp_half_centralArcsinhSeries R).1
  have h0s : HasSubst (PowerSeries.C (algebraMap ℚ R (1 / 2)) * centralArcsinhSeries R) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hexp1 : (exp R - 1).subst (PowerSeries.C (algebraMap ℚ R (1 / 2)) *
      centralArcsinhSeries R) =
      PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X +
        (centralHalfSqrtFourAddSq R - 1) := by
    rw [PowerSeries.subst_sub h0s, PowerSeries.subst_one, hexp]; ring
  have hlog := congrArg ((log R).subst ·) hexp1
  rw [← PowerSeries.subst_comp_subst_apply HasSubst.exp_sub_one h0s,
    PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X h0s] at hlog
  calc centralArcsinhSeries R
      = PowerSeries.C (algebraMap ℚ R 2) *
          (PowerSeries.C (algebraMap ℚ R (1 / 2)) * centralArcsinhSeries R) := by
        rw [← mul_assoc, ← map_mul, ← map_mul]; norm_num
    _ = PowerSeries.C (algebraMap ℚ R 2) *
          (log R).subst (PowerSeries.C (algebraMap ℚ R (1 / 2)) * PowerSeries.X +
            (centralHalfSqrtFourAddSq R - 1)) := by rw [hlog]

/-- Ring homomorphisms preserve `centralArcsinhSeries`. -/
@[simp] theorem map_centralArcsinhSeries {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (φ : R →+* S) :
    PowerSeries.map φ (centralArcsinhSeries R) = centralArcsinhSeries S := by
  rw [centralArcsinhSeries_def, map_deltaInv]
  exact deltaInv_congr _ _ (map_centralSinhSeries φ)

/-- Central factorial polynomials $x^{[0]} = 1$ and
$x^{[n]} = x\bigl(x + \frac{1}{2}n - 1\bigr)_{n-1}$ ($n \ge 1$, line 506). -/
noncomputable def centralFactorialPoly (R : Type*) [CommRing R] [Algebra ℚ R] : ℕ → Polynomial R
  | 0 => 1
  | n + 1 => Polynomial.X *
      (descPochhammer R n).comp
        (Polynomial.X + Polynomial.C (algebraMap ℚ R ((n + 1 : ℚ) / 2 - 1)))

/-- Zero-th central factorial polynomial $x^{[0]} = 1$. -/
@[simp] theorem centralFactorialPoly_zero (R : Type*) [CommRing R] [Algebra ℚ R] :
    centralFactorialPoly R 0 = 1 := rfl

/-- Positive-index central factorial polynomial
$x^{[n+1]} = x\bigl(x + \frac{n+1}{2} - 1\bigr)_n$. -/
theorem centralFactorialPoly_succ (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    centralFactorialPoly R (n + 1) =
      Polynomial.X * (descPochhammer R n).comp
        (Polynomial.X + Polynomial.C (algebraMap ℚ R ((n + 1 : ℚ) / 2 - 1))) := rfl

/-- First central factorial polynomial $x^{[1]} = x$. -/
@[simp] theorem centralFactorialPoly_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    centralFactorialPoly R 1 = Polynomial.X := by
  rw [centralFactorialPoly_succ, descPochhammer_zero, Polynomial.one_comp, mul_one]

private lemma centralFactorialPoly_succ_succ (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    centralFactorialPoly R (n + 2) =
      (Polynomial.X + Polynomial.C (algebraMap ℚ R ((n : ℚ) / 2))) *
        (Polynomial.X - Polynomial.C (algebraMap ℚ R ((n : ℚ) / 2))) *
        centralFactorialPoly R n := by
  cases n with
  | zero => simp [centralFactorialPoly_succ, centralFactorialPoly_zero]
  | succ m =>
    rw [show m + 1 + 2 = (m + 2) + 1 from rfl,
      centralFactorialPoly_succ (R := R) (m + 2), centralFactorialPoly_succ (R := R) m]
    have hq1 : (((m + 2 : ℕ) + 1 : ℚ) / 2 - 1) = ((m + 1 : ℚ) / 2) := by push_cast; ring
    have hstep1 : (descPochhammer R (m + 2)).comp
        (Polynomial.X + Polynomial.C (algebraMap ℚ R ((m + 1 : ℚ) / 2))) =
        (Polynomial.X + Polynomial.C (algebraMap ℚ R ((m + 1 : ℚ) / 2))) *
          (descPochhammer R (m + 1)).comp
            (Polynomial.X + Polynomial.C (algebraMap ℚ R ((m + 1 : ℚ) / 2 - 1))) := by
      have hL := congrArg (·.comp
        (Polynomial.X + Polynomial.C (algebraMap ℚ R ((m + 1 : ℚ) / 2))))
        (descPochhammer_succ_left R (m + 1))
      rwa [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.comp_assoc, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.one_comp, add_sub_assoc, ← map_one Polynomial.C, ← map_sub,
        ← map_one (algebraMap ℚ R), ← map_sub] at hL
    have hstep2 : (descPochhammer R (m + 1)).comp
        (Polynomial.X + Polynomial.C (algebraMap ℚ R ((m + 1 : ℚ) / 2 - 1))) =
        (descPochhammer R m).comp
          (Polynomial.X + Polynomial.C (algebraMap ℚ R ((m + 1 : ℚ) / 2 - 1))) *
          (Polynomial.X - Polynomial.C (algebraMap ℚ R ((m + 1 : ℚ) / 2))) := by
      have hR := congrArg (·.comp
        (Polynomial.X + Polynomial.C (algebraMap ℚ R ((m + 1 : ℚ) / 2 - 1))))
        (descPochhammer_succ_right R m)
      rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.natCast_comp, add_sub_assoc, ← map_natCast Polynomial.C m, ← map_sub,
        ← map_natCast (algebraMap ℚ R) m, ← map_sub] at hR
      rw [hR]
      congr 2
      rw [show (algebraMap ℚ R) ((m + 1 : ℚ) / 2 - 1 - m) =
          -(algebraMap ℚ R) ((m + 1 : ℚ) / 2) from by rw [← map_neg]; congr 1; ring,
        map_neg, ← sub_eq_add_neg]
    rw [hq1, hstep1, hstep2]; push_cast; ring

private lemma map_centralFactorialPoly {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (φ : R →+* S) (n : ℕ) :
    (centralFactorialPoly R n).map φ = centralFactorialPoly S n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [centralFactorialPoly_succ, centralFactorialPoly_succ, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C, RingHom.map_rat_algebraMap]
    congr 2; induction n with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, Polynomial.map_mul, ih, descPochhammer_succ_right,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_natCast]

/-- Central factorial numbers of the first kind $T_1(n, k) \in \mathbb{Q}$ (line 514). -/
noncomputable def centralFactorialFirst (n k : ℕ) : ℚ :=
  ((n.factorial : ℚ) / (k.factorial : ℚ)) * PowerSeries.coeff n ((centralArcsinhSeries ℚ) ^ k)

/-- Definitional unfolding of `centralFactorialFirst`. -/
theorem centralFactorialFirst_def (n k : ℕ) :
    centralFactorialFirst n k =
      ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        PowerSeries.coeff n ((centralArcsinhSeries ℚ) ^ k) := rfl

/-- Generating-function coefficient formula for $(\bar{f}(t))^k$ (line 514). -/
theorem coeff_centralArcsinhSeries_pow (R : Type*) [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    PowerSeries.coeff n ((centralArcsinhSeries R) ^ k) =
      algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) *
        algebraMap ℚ R (centralFactorialFirst n k) := by
  have hmap : centralArcsinhSeries R = (centralArcsinhSeries ℚ).map (algebraMap ℚ R) :=
    (map_centralArcsinhSeries (algebraMap ℚ R)).symm
  rw [hmap, ← map_pow, PowerSeries.coeff_map, centralFactorialFirst_def, ← map_mul]
  congr 1
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Central factorial numbers of the first kind vanish for $n < k$. -/
theorem centralFactorialFirst_eq_zero_of_lt {n k : ℕ} (hnk : n < k) :
    centralFactorialFirst n k = 0 := by
  rw [centralFactorialFirst_def, coeff_pow_lt (constantCoeff_centralArcsinhSeries ℚ) hnk,
    mul_zero]

/-- Base value $T_1(0, 0) = 1$. -/
@[simp] theorem centralFactorialFirst_zero_zero : centralFactorialFirst 0 0 = 1 := by
  simp [centralFactorialFirst_def]

/-- Boundary vanishing $T_1(n + 1, 0) = 0$. -/
@[simp] theorem centralFactorialFirst_succ_zero (n : ℕ) :
    centralFactorialFirst (n + 1) 0 = 0 := by
  simp [centralFactorialFirst_def]

/-- Orthogonal inverse relation $\sum_{m=k}^n T_2(n, m) T_1(m, k) = \delta_{n, k}$. -/
theorem sum_centralFactorialSecond_mul_centralFactorialFirst (n k : ℕ) :
    ∑ m ∈ Finset.Icc k n, centralFactorialSecond n m * centralFactorialFirst m k =
      if n = k then 1 else 0 := by
  have hcomp : (centralArcsinhSeries ℚ).subst (centralSinhSeries ℚ) = PowerSeries.X :=
    subst_deltaInv_left (centralSinhSeries ℚ) (isDeltaSeries_centralSinhSeries ℚ)
  have hpow := congrArg (PowerSeries.coeff n) (congrArg (· ^ k) hcomp)
  rw [PowerSeries.coeff_X_pow] at hpow
  have hcalc := factorial_div_coeff_subst_pow (constantCoeff_centralArcsinhSeries ℚ)
    (constantCoeff_centralSinhSeries ℚ) centralFactorialFirst centralFactorialSecond
    (fun l j ↦ by simpa using coeff_centralArcsinhSeries_pow ℚ l j)
    (fun m l ↦ by simpa using coeff_centralSinhSeries_pow ℚ m l) n k
  rw [hpow] at hcalc; rw [← hcalc]
  split_ifs with hnk
  · subst hnk
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, mul_one]
  · ring

/-- Orthogonal inverse relation $\sum_{m=k}^n T_1(n, m) T_2(m, k) = \delta_{n, k}$. -/
theorem sum_centralFactorialFirst_mul_centralFactorialSecond (n k : ℕ) :
    ∑ m ∈ Finset.Icc k n, centralFactorialFirst n m * centralFactorialSecond m k =
      if n = k then 1 else 0 := by
  have hcomp : (centralSinhSeries ℚ).subst (centralArcsinhSeries ℚ) = PowerSeries.X :=
    subst_deltaInv_right (centralSinhSeries ℚ) (isDeltaSeries_centralSinhSeries ℚ)
  have hpow := congrArg (PowerSeries.coeff n) (congrArg (· ^ k) hcomp)
  rw [PowerSeries.coeff_X_pow] at hpow
  have hcalc := factorial_div_coeff_subst_pow (constantCoeff_centralSinhSeries ℚ)
    (constantCoeff_centralArcsinhSeries ℚ) centralFactorialSecond centralFactorialFirst
    (fun l j ↦ by simpa using coeff_centralSinhSeries_pow ℚ l j)
    (fun m l ↦ by simpa using coeff_centralArcsinhSeries_pow ℚ m l) n k
  rw [hpow] at hcalc; rw [← hcalc]
  split_ifs with hnk
  · subst hnk
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, mul_one]
  · ring

end CentralSinhAndArcsinh

/-! ### Example `(f)`: Central Factorials and $f(t) = e^{t/2} - e^{-t/2}$ -/

section ExampleF

private lemma eval_associatedPoly_centralSinhSeries_rat (x : ℚ) (n : ℕ) :
    (associatedPoly (centralSinhSeries ℚ) (isDeltaSeries_centralSinhSeries ℚ) n).eval x =
      (centralFactorialPoly ℚ n).eval x := by
  let u : PowerSeries ℚ := centralArcsinhSeries ℚ
  have hu0 : constantCoeff u = 0 := constantCoeff_centralArcsinhSeries ℚ
  have hus : HasSubst u := HasSubst.of_constantCoeff_zero' hu0
  let W : PowerSeries ℚ := centralHalfSqrtFourAddSq ℚ
  have hWsq : W ^ 2 = 1 + PowerSeries.C (1 / 4 : ℚ) * PowerSeries.X ^ 2 :=
    centralHalfSqrtFourAddSq_sq ℚ
  have hWu : W * PowerSeries.derivative u = 1 := by
    have hsinh : (centralSinhSeries ℚ).subst u = PowerSeries.X :=
      subst_deltaInv_right (centralSinhSeries ℚ) (isDeltaSeries_centralSinhSeries ℚ)
    have hder := congrArg PowerSeries.derivative hsinh
    rw [PowerSeries.derivative_X, PowerSeries.derivative_subst hus] at hder
    have hder_sinh : PowerSeries.derivative (centralSinhSeries ℚ) =
        PowerSeries.C (1 / 2 : ℚ) *
          (PowerSeries.rescale (1 / 2 : ℚ) (exp ℚ) +
            PowerSeries.rescale (-1 / 2 : ℚ) (exp ℚ)) := by
      ext m
      cases m with
      | zero =>
        rw [PowerSeries.coeff_derivative, centralSinhSeries_def, map_sub,
          PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
          map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
          PowerSeries.coeff_exp]
        norm_num
      | succ m =>
        rw [PowerSeries.coeff_derivative, centralSinhSeries_def, map_sub,
          PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
          map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
          PowerSeries.coeff_exp]
        simp only [eq_ratCast, Rat.cast_eq_id, id_eq, Nat.cast_add, Nat.cast_one]
        have hne : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [Nat.factorial_succ (m + 1)]; push_cast; field_simp; ring
    rw [hder_sinh, PowerSeries.subst_mul hus, PowerSeries.subst_C, PowerSeries.subst_add hus,
      subst_rescale_exp _ hu0, subst_rescale_exp _ hu0] at hder
    have hexp := exp_half_centralArcsinhSeries ℚ
    simp only [eq_ratCast, Rat.cast_eq_id, id_eq] at hexp
    change (exp ℚ).subst (PowerSeries.C (1 / 2 : ℚ) * u) =
      W + PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ∧
      (exp ℚ).subst (PowerSeries.C (-1 / 2 : ℚ) * u) =
      W - PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X at hexp
    rw [hexp.1, hexp.2] at hder
    have h2 : PowerSeries.C (1 / 2 : ℚ) *
        (W + PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X +
          (W - PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X)) = W := by
      have hW2 : (W + PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X +
          (W - PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X)) = PowerSeries.C 2 * W := by
        rw [map_ofNat]; ring
      rw [hW2, ← mul_assoc, ← map_mul PowerSeries.C]; norm_num
    change PowerSeries.C (1 / 2 : ℚ) *
        (W + PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X +
          (W - PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X)) *
      PowerSeries.derivative u = 1 at hder
    rwa [h2] at hder
  have h2W : 2 * W * PowerSeries.derivative W = PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X := by
    have hd := congrArg PowerSeries.derivative hWsq
    rw [PowerSeries.derivative_pow, map_add, PowerSeries.derivative_one, zero_add,
      Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
      PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one] at hd
    calc 2 * W * PowerSeries.derivative W
        = ((2 : ℕ) : PowerSeries ℚ) * W ^ (2 - 1) * PowerSeries.derivative W := by norm_num
      _ = PowerSeries.C (1 / 4 : ℚ) * (((2 : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 - 1)) := hd
      _ = PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X := by
          rw [show ((2 : ℕ) : PowerSeries ℚ) = PowerSeries.C 2 from
              (map_ofNat PowerSeries.C 2).symm,
            pow_one, ← mul_assoc, ← map_mul]; norm_num
  have hu_ode : W ^ 2 * PowerSeries.derivative (PowerSeries.derivative u) +
      PowerSeries.C (1 / 4 : ℚ) * PowerSeries.X * PowerSeries.derivative u = 0 := by
    have hd := congrArg PowerSeries.derivative hWu
    rw [Derivation.leibniz, PowerSeries.derivative_one, smul_eq_mul, smul_eq_mul] at hd
    have hmul := congrArg (W * ·) hd
    simp only [mul_add, mul_zero] at hmul
    have hW' : W * PowerSeries.derivative W = PowerSeries.C (1 / 4 : ℚ) * PowerSeries.X := by
      have hhalf := congrArg (PowerSeries.C (1 / 2 : ℚ) * ·) h2W
      have h21 : PowerSeries.C (1 / 2 : ℚ) * 2 = 1 := by
        rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
          ← map_mul]; norm_num
      rw [← mul_assoc, ← mul_assoc, h21, one_mul, ← mul_assoc, ← map_mul] at hhalf
      norm_num at hhalf; exact hhalf
    calc W ^ 2 * PowerSeries.derivative (PowerSeries.derivative u) +
          PowerSeries.C (1 / 4 : ℚ) * PowerSeries.X * PowerSeries.derivative u
        = W * (W * PowerSeries.derivative (PowerSeries.derivative u)) +
            (W * PowerSeries.derivative W) * PowerSeries.derivative u := by rw [hW']; ring
      _ = 0 := by linear_combination hmul
  let G : PowerSeries ℚ := (exp ℚ).subst (PowerSeries.C x * u)
  have hXu_sub : HasSubst (PowerSeries.C x * u) := HasSubst.of_constantCoeff_zero' (by simp [hu0])
  have hdG1 : PowerSeries.derivative G = PowerSeries.C x * PowerSeries.derivative u * G := by
    dsimp [G]
    rw [PowerSeries.derivative_subst hXu_sub, PowerSeries.derivative_exp, Derivation.leibniz,
      PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
    ring
  have hdG2 : PowerSeries.derivative (PowerSeries.derivative G) =
      PowerSeries.C x * PowerSeries.derivative (PowerSeries.derivative u) * G +
        PowerSeries.C (x ^ 2) * (PowerSeries.derivative u) ^ 2 * G := by
    rw [hdG1, Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_C, smul_zero,
      add_zero, smul_eq_mul, smul_eq_mul, hdG1, map_pow]
    ring
  have hG_ode : W ^ 2 * PowerSeries.derivative (PowerSeries.derivative G) +
      PowerSeries.C (1 / 4 : ℚ) * PowerSeries.X * PowerSeries.derivative G =
      PowerSeries.C (x ^ 2) * G := by
    rw [hdG2, hdG1]
    have hWu2 : W ^ 2 * (PowerSeries.derivative u) ^ 2 = 1 := by rw [← mul_pow, hWu, one_pow]
    calc W ^ 2 * (PowerSeries.C x * PowerSeries.derivative (PowerSeries.derivative u) * G +
            PowerSeries.C (x ^ 2) * (PowerSeries.derivative u) ^ 2 * G) +
          PowerSeries.C (1 / 4 : ℚ) * PowerSeries.X *
            (PowerSeries.C x * PowerSeries.derivative u * G)
        = PowerSeries.C x * (W ^ 2 * PowerSeries.derivative (PowerSeries.derivative u) +
            PowerSeries.C (1 / 4 : ℚ) * PowerSeries.X * PowerSeries.derivative u) * G +
          PowerSeries.C (x ^ 2) * (W ^ 2 * (PowerSeries.derivative u) ^ 2) * G := by ring
      _ = PowerSeries.C (x ^ 2) * G := by
          rw [hu_ode, mul_zero, zero_mul, zero_add, hWu2, mul_one]
  have hrec (m : ℕ) :
      (associatedPoly (centralSinhSeries ℚ)
        (isDeltaSeries_centralSinhSeries ℚ) (m + 2)).eval x =
        (x + (m : ℚ) / 2) * (x - (m : ℚ) / 2) *
          (associatedPoly (centralSinhSeries ℚ)
            (isDeltaSeries_centralSinhSeries ℚ) m).eval x := by
    have hcoeffG (k : ℕ) : PowerSeries.coeff k G =
        (k.factorial : ℚ)⁻¹ *
          (associatedPoly (centralSinhSeries ℚ)
            (isDeltaSeries_centralSinhSeries ℚ) k).eval x := by
      dsimp [G, u]; rw [centralArcsinhSeries_def, coeff_exp_C_mul_deltaInv]; simp
    have hc := congrArg (PowerSeries.coeff m) hG_ode
    rw [hWsq, add_mul, one_mul, map_add, map_add, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul] at hc
    have hquad : PowerSeries.coeff m (PowerSeries.C (1 / 4 : ℚ) * PowerSeries.X ^ 2 *
          PowerSeries.derivative (PowerSeries.derivative G) +
        PowerSeries.C (1 / 4 : ℚ) * PowerSeries.X * PowerSeries.derivative G) =
        ((m : ℚ) / 2) ^ 2 * PowerSeries.coeff m G := by
      rcases m with _ | (_ | k)
      · rw [map_add, mul_assoc, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul]
        simp [PowerSeries.coeff_X_pow_mul']
      · rw [map_add, mul_assoc, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
          PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
        norm_num
      · rw [map_add, mul_assoc, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
          PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), show k + 1 + 1 - 2 = k by omega,
          PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
        push_cast; ring
    rw [add_assoc, ← map_add, hquad, hcoeffG (m + 2), hcoeffG m] at hc
    have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m] at hc
    push_cast at hc
    field_simp [hm] at hc
    linarith [show (x + (m : ℚ) / 2) * (x - (m : ℚ) / 2) = x ^ 2 - ((m : ℚ) / 2) ^ 2 by ring]
  have htwo : ∀ k,
      (associatedPoly (centralSinhSeries ℚ) (isDeltaSeries_centralSinhSeries ℚ) k).eval x =
        (centralFactorialPoly ℚ k).eval x ∧
      (associatedPoly (centralSinhSeries ℚ) (isDeltaSeries_centralSinhSeries ℚ) (k + 1)).eval x =
        (centralFactorialPoly ℚ (k + 1)).eval x := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, ?_⟩
      rw [associatedPoly_one, centralFactorialPoly_one, ← centralArcsinhSeries_def ℚ]
      have hc1 : PowerSeries.coeff 1 (centralArcsinhSeries ℚ) = 1 := by
        have h := coeff_centralArcsinhSeries_pow ℚ 1 1
        have h11 : centralFactorialFirst 1 1 = 1 := by
          have ho := sum_centralFactorialSecond_mul_centralFactorialFirst 1 1
          simp only [Finset.Icc_self, Finset.sum_singleton, centralFactorialSecond_self,
            one_mul, ↓reduceIte] at ho
          exact ho
        simpa [h11] using h
      simp [hc1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 from rfl, hrec k, ih.1, centralFactorialPoly_succ_succ]; simp
  exact (htwo n).1

private lemma associatedPoly_congr {R : Type*} [CommRing R] [Algebra ℚ R]
    {f g : PowerSeries R} (hf : IsDeltaSeries f) (hg : IsDeltaSeries g) (h : f = g) (n : ℕ) :
    associatedPoly f hf n = associatedPoly g hg n := by subst h; rfl

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Associated polynomial sequence for $f(t) = e^{t/2} - e^{-t/2}$ is $p_n(x) = x^{[n]}$
(line 508). -/
theorem associatedPoly_centralSinhSeries (n : ℕ) :
    associatedPoly (centralSinhSeries R) (isDeltaSeries_centralSinhSeries R) n =
      centralFactorialPoly R n := by
  have hrat : associatedPoly (centralSinhSeries ℚ) (isDeltaSeries_centralSinhSeries ℚ) n =
      centralFactorialPoly ℚ n :=
    Polynomial.funext fun x ↦ eval_associatedPoly_centralSinhSeries_rat x n
  have hmap := congrArg (Polynomial.map (algebraMap ℚ R)) hrat
  rw [map_associatedPoly, map_centralFactorialPoly] at hmap
  exact (associatedPoly_congr _ _ (map_centralSinhSeries (algebraMap ℚ R)) n).symm.trans hmap

/-- Associated Stirling numbers of the second kind for $f(t) = e^{t/2} - e^{-t/2}$ (line 519):
$S_2(n, k; \mathbf{P}) = \sum_{l=k}^n T_1(n, l) S_2(l, k)$. -/
theorem deltaStirlingSecond_centralSinhSeries (n k : ℕ) :
    deltaStirlingSecond (centralSinhSeries R) (isDeltaSeries_centralSinhSeries R) n k =
      ∑ l ∈ Finset.Icc k n,
        algebraMap ℚ R (centralFactorialFirst n l) * (Nat.stirlingSecond l k : R) :=
  deltaStirlingSecond_of_coeff_pow (isDeltaSeries_centralSinhSeries R)
    (centralArcsinhSeries_def R).symm
    (fun m l ↦ algebraMap ℚ R (centralFactorialFirst m l))
    (coeff_centralArcsinhSeries_pow R) n k

/-- Expansion of central factorial polynomials in the monomial basis (line 514):
$x^{[n]} = \sum_{k=0}^n T_1(n, k) x^k$. -/
theorem centralFactorialPoly_eq_sum_centralFactorialFirst (n : ℕ) :
    centralFactorialPoly R n =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (centralFactorialFirst n k) • (Polynomial.X : Polynomial R) ^ k := by
  rw [← associatedPoly_centralSinhSeries n,
    associatedPoly_of_stirlingSecond (isDeltaSeries_centralSinhSeries R)
      (fun m l ↦ algebraMap ℚ R (centralFactorialFirst m l))
      deltaStirlingSecond_centralSinhSeries n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul]

/-- Expansion of monomials in the central factorial basis (line 515):
$x^n = \sum_{k=0}^n T_2(n, k) x^{[k]}$. -/
theorem X_pow_eq_sum_centralFactorialSecond (n : ℕ) :
    (Polynomial.X : Polynomial R) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (centralFactorialSecond n k) • centralFactorialPoly R k := by
  symm
  simp_rw [centralFactorialPoly_eq_sum_centralFactorialFirst, Finset.smul_sum]
  calc ∑ k ∈ Finset.range (n + 1),
          ∑ l ∈ Finset.range (k + 1),
            algebraMap ℚ R (centralFactorialSecond n k) •
              (algebraMap ℚ R (centralFactorialFirst k l) • (Polynomial.X : Polynomial R) ^ l)
      = ∑ l ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.Icc l n,
            algebraMap ℚ R (centralFactorialSecond n k * centralFactorialFirst k l) •
              (Polynomial.X : Polynomial R) ^ l := by
        simpa [smul_smul, ← map_mul] using
          (sum_Icc_sum_range_swap n fun k l ↦
            algebraMap ℚ R (centralFactorialSecond n k * centralFactorialFirst k l) •
              (Polynomial.X : Polynomial R) ^ l).symm
    _ = ∑ l ∈ Finset.range (n + 1),
          (if n = l then (1 : R) else 0) • (Polynomial.X : Polynomial R) ^ l := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_smul, ← map_sum, sum_centralFactorialSecond_mul_centralFactorialFirst]
        split_ifs <;> simp
    _ = (Polynomial.X : Polynomial R) ^ n := by simp [Finset.sum_ite_eq]

/-- Associated Stirling numbers of the first kind for $f(t) = e^{t/2} - e^{-t/2}$ (line 519):
$S_1(n, k; \mathbf{P}) = \sum_{l=k}^n S_1(n, l) T_2(l, k)$. -/
theorem deltaStirlingFirst_centralSinhSeries (n k : ℕ) :
    deltaStirlingFirst (centralSinhSeries R) (isDeltaSeries_centralSinhSeries R) n k =
      ∑ l ∈ Finset.Icc k n,
        (Nat.signedStirlingFirst n l : R) * algebraMap ℚ R (centralFactorialSecond l k) :=
  deltaStirlingFirst_of_coeff_pow (isDeltaSeries_centralSinhSeries R)
    (fun l j ↦ algebraMap ℚ R (centralFactorialSecond l j))
    (coeff_centralSinhSeries_pow R) n k

/-- Associated logarithm for $f(t) = e^{t/2} - e^{-t/2}$ (line 520):
$\log_{\mathbf{P}}(1 + t) = \exp(\tfrac{1}{2}\log(1 + t)) - \exp(-\tfrac{1}{2}\log(1 + t))$. -/
theorem deltaLog_centralSinhSeries :
    deltaLog (centralSinhSeries R) (isDeltaSeries_centralSinhSeries R) =
      (exp R).subst (PowerSeries.C (algebraMap ℚ R (1 / 2)) * log R) -
        (exp R).subst (PowerSeries.C (algebraMap ℚ R (-1 / 2)) * log R) := by
  rw [deltaLog_def, centralSinhSeries_def, PowerSeries.subst_sub HasSubst.log,
    subst_rescale_exp _ PowerSeries.constantCoeff_log,
    subst_rescale_exp _ PowerSeries.constantCoeff_log]

/-- Binomial-series form of $\log_{\mathbf{P}}(1 + t) = (1 + t)^{1/2} - (1 + t)^{-1/2}$
(line 520). -/
theorem deltaLog_centralSinhSeries_binomialSeries [BinomialRing R] :
    deltaLog (centralSinhSeries R) (isDeltaSeries_centralSinhSeries R) =
      PowerSeries.binomialSeries R (algebraMap ℚ R (1 / 2)) -
        PowerSeries.binomialSeries R (algebraMap ℚ R (-1 / 2)) := by
  rw [deltaLog_centralSinhSeries, PowerSeries.subst_exp_C_mul_log,
    PowerSeries.subst_exp_C_mul_log]

/-- Coefficient formula for $\log_{\mathbf{P}}(1 + t)$ in Example `(f)` for $n \ge 1$
(line 520). -/
theorem coeff_deltaLog_centralSinhSeries {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (deltaLog (centralSinhSeries R) (isDeltaSeries_centralSinhSeries R)) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
        ∑ l ∈ Finset.Icc 1 n,
          (Nat.signedStirlingFirst n l : R) * algebraMap ℚ R (centralFactorialSecond l 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [coeff_deltaLog_succ, deltaStirlingFirst_centralSinhSeries]

end ExampleF

/-! ### Example `(g)`: Central Bell Polynomials and
$f(t) = 2\log\bigl(\frac{t + \sqrt{t^2 + 4}}{2}\bigr)$ -/

section ExampleG

/-- Central Bell polynomials $\mathrm{Bel}_n^{(c)}(x) = \sum_{k=0}^n T_2(n, k) x^k$
(line 528). -/
noncomputable def centralBellPoly (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (algebraMap ℚ R (centralFactorialSecond n k)) * Polynomial.X ^ k

/-- Definitional unfolding of `centralBellPoly`. -/
theorem centralBellPoly_def (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    centralBellPoly R n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (algebraMap ℚ R (centralFactorialSecond n k)) * Polynomial.X ^ k := rfl

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Associated Stirling numbers of the second kind for
$f(t) = 2\log\bigl(\frac{t + \sqrt{t^2 + 4}}{2}\bigr)$ (line 532):
$S_2(n, k; \mathbf{P}) = \sum_{l=k}^n T_2(n, l) S_2(l, k)$. -/
theorem deltaStirlingSecond_centralArcsinhSeries (n k : ℕ) :
    deltaStirlingSecond (centralArcsinhSeries R) (isDeltaSeries_centralArcsinhSeries R) n k =
      ∑ l ∈ Finset.Icc k n,
        algebraMap ℚ R (centralFactorialSecond n l) * (Nat.stirlingSecond l k : R) :=
  deltaStirlingSecond_of_coeff_pow (isDeltaSeries_centralArcsinhSeries R)
    (deltaInv_deltaInv _ _)
    (fun m l ↦ algebraMap ℚ R (centralFactorialSecond m l))
    (coeff_centralSinhSeries_pow R) n k

/-- Associated polynomial sequence for $f(t) = 2\log\bigl(\frac{t + \sqrt{t^2 + 4}}{2}\bigr)$ is
$\mathrm{Bel}_n^{(c)}(x)$ (line 528). -/
theorem associatedPoly_centralArcsinhSeries (n : ℕ) :
    associatedPoly (centralArcsinhSeries R) (isDeltaSeries_centralArcsinhSeries R) n =
      centralBellPoly R n :=
  associatedPoly_of_stirlingSecond (isDeltaSeries_centralArcsinhSeries R)
    (fun m l ↦ algebraMap ℚ R (centralFactorialSecond m l))
    deltaStirlingSecond_centralArcsinhSeries n

/-- Associated Stirling numbers of the first kind for
$f(t) = 2\log\bigl(\frac{t + \sqrt{t^2 + 4}}{2}\bigr)$ (line 533):
$S_1(n, k; \mathbf{P}) = \sum_{l=k}^n S_1(n, l) T_1(l, k)$. -/
theorem deltaStirlingFirst_centralArcsinhSeries (n k : ℕ) :
    deltaStirlingFirst (centralArcsinhSeries R) (isDeltaSeries_centralArcsinhSeries R) n k =
      ∑ l ∈ Finset.Icc k n,
        (Nat.signedStirlingFirst n l : R) * algebraMap ℚ R (centralFactorialFirst l k) :=
  deltaStirlingFirst_of_coeff_pow (isDeltaSeries_centralArcsinhSeries R)
    (fun l j ↦ algebraMap ℚ R (centralFactorialFirst l j))
    (coeff_centralArcsinhSeries_pow R) n k

/-- Associated logarithm for $f(t) = 2\log\bigl(\frac{t + \sqrt{t^2 + 4}}{2}\bigr)$
(line 534). -/
theorem deltaLog_centralArcsinhSeries :
    deltaLog (centralArcsinhSeries R) (isDeltaSeries_centralArcsinhSeries R) =
      (centralArcsinhSeries R).subst (log R) := rfl

/-- Coefficient formula for $\log_{\mathbf{P}}(1 + t)$ in Example `(g)` for $n \ge 1$
(line 534). -/
theorem coeff_deltaLog_centralArcsinhSeries {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (deltaLog (centralArcsinhSeries R)
        (isDeltaSeries_centralArcsinhSeries R)) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
        ∑ l ∈ Finset.Icc 1 n,
          (Nat.signedStirlingFirst n l : R) * algebraMap ℚ R (centralFactorialFirst l 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [coeff_deltaLog_succ, deltaStirlingFirst_centralArcsinhSeries]

end ExampleG

/-! ### Example `(h)`: Degenerate Central Factorials and Degenerate Central Bell Polynomials -/

section ExampleH

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The degenerate central exponential difference $e_\lambda^{1/2}(t) - e_\lambda^{-1/2}(t)$
(line 539). -/
noncomputable def degCentralExpSubOne (lam : R) : PowerSeries R :=
  PowerSeries.degExp lam (algebraMap ℚ R (1 / 2)) -
    PowerSeries.degExp lam (algebraMap ℚ R (-1 / 2))

/-- Definitional unfolding of `degCentralExpSubOne`. -/
theorem degCentralExpSubOne_def (lam : R) :
    degCentralExpSubOne lam =
      PowerSeries.degExp lam (algebraMap ℚ R (1 / 2)) -
        PowerSeries.degExp lam (algebraMap ℚ R (-1 / 2)) := rfl

/-- Constant term of `degCentralExpSubOne lam` is zero. -/
@[simp] theorem constantCoeff_degCentralExpSubOne (lam : R) :
    constantCoeff (degCentralExpSubOne lam) = 0 := by
  simp [degCentralExpSubOne_def]

/-- Linear coefficient of `degCentralExpSubOne lam` is $1$. -/
@[simp] theorem coeff_one_degCentralExpSubOne (lam : R) :
    PowerSeries.coeff 1 (degCentralExpSubOne lam) = 1 := by
  simp only [degCentralExpSubOne_def, map_sub, PowerSeries.coeff_degExp, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul, degenerateDescFactorial_one]
  rw [← map_sub]; norm_num

/-- `degCentralExpSubOne lam` is a delta series for every $\lambda \in R$. -/
theorem isDeltaSeries_degCentralExpSubOne (lam : R) :
    IsDeltaSeries (degCentralExpSubOne lam) :=
  ⟨constantCoeff_degCentralExpSubOne lam,
    by rw [coeff_one_degCentralExpSubOne]; exact isUnit_one⟩

/-- Factoring $e_\lambda^{1/2}(t) - e_\lambda^{-1/2}(t) =
(e^{u/2} - e^{-u/2})\big|_{u = L_\lambda(t)}$. -/
theorem degCentralExpSubOne_eq_subst_degLog (lam : R) :
    degCentralExpSubOne lam = (centralSinhSeries R).subst (PowerSeries.degLog lam) := by
  have hsub : HasSubst (PowerSeries.degLog lam) := (isDeltaSeries_degLog lam).hasSubst
  rw [degCentralExpSubOne_def, centralSinhSeries_def, PowerSeries.subst_sub hsub,
    subst_rescale_exp _ (PowerSeries.constantCoeff_degLog lam),
    subst_rescale_exp _ (PowerSeries.constantCoeff_degLog lam),
    subst_exp_C_mul_degLog, subst_exp_C_mul_degLog]

/-- The degenerate central logarithm series
$\log_\lambda\bigl(\bigl(\frac{t + \sqrt{t^2 + 4}}{2}\bigr)^2\bigr)$ (line 538), defined
uniformly for all $\lambda \in R$ via `scaledExpSubOne`. -/
noncomputable def degCentralLog (lam : R) : PowerSeries R :=
  (scaledExpSubOne lam).subst (centralArcsinhSeries R)

/-- Definitional unfolding of `degCentralLog`. -/
theorem degCentralLog_def (lam : R) :
    degCentralLog lam = (scaledExpSubOne lam).subst (centralArcsinhSeries R) := rfl

/-- Constant term of `degCentralLog lam` is zero. -/
@[simp] theorem constantCoeff_degCentralLog (lam : R) :
    constantCoeff (degCentralLog lam) = 0 := by
  rw [degCentralLog_def, PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (by simpa [PowerSeries.constantCoeff_eq] using constantCoeff_centralArcsinhSeries R),
    (isDeltaSeries_scaledExpSubOne lam).1, map_zero]

/-- Linear coefficient of `degCentralLog lam` is $1$. -/
@[simp] theorem coeff_one_degCentralLog (lam : R) :
    PowerSeries.coeff 1 (degCentralLog lam) = 1 := by
  have hc1 : PowerSeries.coeff 1 (centralArcsinhSeries R) = 1 := by
    have h := coeff_centralArcsinhSeries_pow R 1 1
    have h11 : centralFactorialFirst 1 1 = 1 := by
      have ho := sum_centralFactorialSecond_mul_centralFactorialFirst 1 1
      simp only [Finset.Icc_self, Finset.sum_singleton, centralFactorialSecond_self,
        one_mul, ↓reduceIte] at ho
      exact ho
    simpa [h11] using h
  rw [degCentralLog_def, PowerSeries.coeff_one_subst (constantCoeff_centralArcsinhSeries R),
    Algebra.algebraMap_self, RingHom.id_apply, hc1, mul_one]
  simp [scaledExpSubOne_def]

/-- `degCentralLog lam` is a delta series for every $\lambda \in R$. -/
theorem isDeltaSeries_degCentralLog (lam : R) : IsDeltaSeries (degCentralLog lam) :=
  ⟨constantCoeff_degCentralLog lam, by rw [coeff_one_degCentralLog]; exact isUnit_one⟩

/-- Classical specialization at $\lambda = 0$: `degCentralLog 0 = centralArcsinhSeries R`. -/
@[simp] theorem degCentralLog_zero : degCentralLog (0 : R) = centralArcsinhSeries R := by
  have hs0 : scaledExpSubOne (0 : R) = PowerSeries.X := by
    ext n; rcases n with _ | (_ | n) <;> simp [scaledExpSubOne_def, PowerSeries.coeff_X]
  rw [degCentralLog_def, hs0,
    PowerSeries.subst_X (isDeltaSeries_centralArcsinhSeries R).hasSubst]

/-- Compositional inverse of `degCentralLog lam` is `degCentralExpSubOne lam` (lines 538–548). -/
@[simp] theorem deltaInv_degCentralLog (lam : R) :
    deltaInv (degCentralLog lam) (isDeltaSeries_degCentralLog lam) = degCentralExpSubOne lam := by
  have hsubE : HasSubst (degCentralExpSubOne lam) :=
    (isDeltaSeries_degCentralExpSubOne lam).hasSubst
  have hsubA : HasSubst (centralArcsinhSeries R) :=
    (isDeltaSeries_centralArcsinhSeries R).hasSubst
  have hsubL : HasSubst (PowerSeries.degLog lam) := (isDeltaSeries_degLog lam).hasSubst
  rw [deltaInv_eq_iff _ hsubE, degCentralLog_def,
    PowerSeries.subst_comp_subst_apply hsubA hsubE, degCentralExpSubOne_eq_subst_degLog,
    ← PowerSeries.subst_comp_subst_apply (isDeltaSeries_centralSinhSeries R).hasSubst hsubL,
    centralArcsinhSeries_def, subst_deltaInv_left, PowerSeries.subst_X hsubL,
    ← deltaInv_scaledExpSubOne lam, subst_deltaInv_right]

/-- Degenerate central factorial numbers of the first kind $T_{1,\lambda}(n, k) \in R$
(line 538). -/
noncomputable def degCentralFactorialFirst (lam : R) (n k : ℕ) : R :=
  algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
    PowerSeries.coeff n ((degCentralLog lam) ^ k)

/-- Definitional unfolding of `degCentralFactorialFirst`. -/
theorem degCentralFactorialFirst_def (lam : R) (n k : ℕ) :
    degCentralFactorialFirst lam n k =
      algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        PowerSeries.coeff n ((degCentralLog lam) ^ k) := rfl

/-- Generating-function coefficient formula for $(\log_\lambda(\dots)^2)^k$ (line 538). -/
theorem coeff_degCentralLog_pow (lam : R) (n k : ℕ) :
    PowerSeries.coeff n ((degCentralLog lam) ^ k) =
      algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) *
        degCentralFactorialFirst lam n k := by
  rw [degCentralFactorialFirst_def, ← mul_assoc, rat_div_mul_div_fac, one_mul]

/-- Degenerate central factorial numbers of the first kind vanish for $n < k$. -/
theorem degCentralFactorialFirst_eq_zero_of_lt (lam : R) {n k : ℕ} (hnk : n < k) :
    degCentralFactorialFirst lam n k = 0 := by
  rw [degCentralFactorialFirst_def, coeff_pow_lt (constantCoeff_degCentralLog lam) hnk, mul_zero]

/-- Classical specialization $T_{1,0}(n, k) = T_1(n, k)$. -/
@[simp] theorem degCentralFactorialFirst_zero_left (n k : ℕ) :
    degCentralFactorialFirst (0 : R) n k = algebraMap ℚ R (centralFactorialFirst n k) := by
  rw [degCentralFactorialFirst_def, degCentralLog_zero, coeff_centralArcsinhSeries_pow,
    ← mul_assoc, rat_div_mul_div_fac, one_mul]

/-- Degenerate central factorial numbers of the second kind $T_{2,\lambda}(n, k) \in R$
(line 539). -/
noncomputable def degCentralFactorialSecond (lam : R) (n k : ℕ) : R :=
  algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
    PowerSeries.coeff n ((degCentralExpSubOne lam) ^ k)

/-- Definitional unfolding of `degCentralFactorialSecond`. -/
theorem degCentralFactorialSecond_def (lam : R) (n k : ℕ) :
    degCentralFactorialSecond lam n k =
      algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        PowerSeries.coeff n ((degCentralExpSubOne lam) ^ k) := rfl

/-- Generating-function coefficient formula for $(e_\lambda^{1/2}(t) - e_\lambda^{-1/2}(t))^k$
(line 539). -/
theorem coeff_degCentralExpSubOne_pow (lam : R) (n k : ℕ) :
    PowerSeries.coeff n ((degCentralExpSubOne lam) ^ k) =
      algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) *
        degCentralFactorialSecond lam n k := by
  rw [degCentralFactorialSecond_def, ← mul_assoc, rat_div_mul_div_fac, one_mul]

/-- Degenerate central factorial numbers of the second kind vanish for $n < k$. -/
theorem degCentralFactorialSecond_eq_zero_of_lt (lam : R) {n k : ℕ} (hnk : n < k) :
    degCentralFactorialSecond lam n k = 0 := by
  rw [degCentralFactorialSecond_def, coeff_pow_lt (constantCoeff_degCentralExpSubOne lam) hnk,
    mul_zero]

/-- Orthogonal inverse relation
$\sum_{m=k}^n T_{2,\lambda}(n, m) T_{1,\lambda}(m, k) = \delta_{n, k}$. -/
theorem sum_degCentralFactorialSecond_mul_degCentralFactorialFirst (lam : R) (n k : ℕ) :
    ∑ m ∈ Finset.Icc k n,
        degCentralFactorialSecond lam n m * degCentralFactorialFirst lam m k =
      if n = k then 1 else 0 := by
  have hcomp : (degCentralLog lam).subst (degCentralExpSubOne lam) = PowerSeries.X := by
    rw [← deltaInv_degCentralLog lam, subst_deltaInv_right]
  have hpow := congrArg (PowerSeries.coeff n) (congrArg (· ^ k) hcomp)
  rw [PowerSeries.coeff_X_pow] at hpow
  have hcalc := factorial_div_coeff_subst_pow (constantCoeff_degCentralLog lam)
    (constantCoeff_degCentralExpSubOne lam) (degCentralFactorialFirst lam)
    (degCentralFactorialSecond lam) (coeff_degCentralLog_pow lam)
    (coeff_degCentralExpSubOne_pow lam) n k
  rw [hpow] at hcalc; rw [← hcalc]
  split_ifs with hnk
  · subst hnk; rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, mul_one]
  · rw [mul_zero]

/-- Orthogonal inverse relation
$\sum_{m=k}^n T_{1,\lambda}(n, m) T_{2,\lambda}(m, k) = \delta_{n, k}$. -/
theorem sum_degCentralFactorialFirst_mul_degCentralFactorialSecond (lam : R) (n k : ℕ) :
    ∑ m ∈ Finset.Icc k n,
        degCentralFactorialFirst lam n m * degCentralFactorialSecond lam m k =
      if n = k then 1 else 0 := by
  have hcomp : (degCentralExpSubOne lam).subst (degCentralLog lam) = PowerSeries.X := by
    rw [← deltaInv_degCentralLog lam, subst_deltaInv_left]
  have hpow := congrArg (PowerSeries.coeff n) (congrArg (· ^ k) hcomp)
  rw [PowerSeries.coeff_X_pow] at hpow
  have hcalc := factorial_div_coeff_subst_pow (constantCoeff_degCentralExpSubOne lam)
    (constantCoeff_degCentralLog lam) (degCentralFactorialSecond lam)
    (degCentralFactorialFirst lam) (coeff_degCentralExpSubOne_pow lam)
    (coeff_degCentralLog_pow lam) n k
  rw [hpow] at hcalc; rw [← hcalc]
  split_ifs with hnk
  · subst hnk; rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, mul_one]
  · rw [mul_zero]

/-- Expansion of degenerate falling Pochhammer polynomials in the central factorial basis
(line 539): $(x)_{n,\lambda} = \sum_{k=0}^n T_{2,\lambda}(n, k) x^{[k]}$. -/
theorem degenerateDescPochhammer_eq_sum_degCentralFactorialSecond (lam : R) (n : ℕ) :
    degenerateDescPochhammer R lam n =
      ∑ k ∈ Finset.range (n + 1),
        degCentralFactorialSecond lam n k • centralFactorialPoly R k := by
  let L : PowerSeries (Polynomial R) := PowerSeries.map Polynomial.C (PowerSeries.degLog lam)
  let E : PowerSeries (Polynomial R) := PowerSeries.map Polynomial.C (degCentralExpSubOne lam)
  let A : PowerSeries (Polynomial R) := centralArcsinhSeries (Polynomial R)
  have hE0 : constantCoeff E = 0 := by
    dsimp [E]; rw [constantCoeff_map_ps, constantCoeff_degCentralExpSubOne, map_zero]
  have hEs : PowerSeries.HasSubst E := PowerSeries.HasSubst.of_constantCoeff_zero' hE0
  have hAs : PowerSeries.HasSubst A :=
    (isDeltaSeries_centralArcsinhSeries (Polynomial R)).hasSubst
  have hLs : PowerSeries.HasSubst L := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    dsimp [L]; rw [constantCoeff_map_ps, PowerSeries.constantCoeff_degLog, map_zero])
  have hL_eq : L = A.subst E := by
    have hE_eq : E = (centralSinhSeries (Polynomial R)).subst L := by
      dsimp [E, L]
      rw [degCentralExpSubOne_eq_subst_degLog lam,
        map_subst_ps Polynomial.C (isDeltaSeries_degLog lam).hasSubst, map_centralSinhSeries]
    rw [hE_eq, ← PowerSeries.subst_comp_subst_apply
      (isDeltaSeries_centralSinhSeries (Polynomial R)).hasSubst hLs]
    dsimp [A]; rw [centralArcsinhSeries_def, subst_deltaInv_left, PowerSeries.subst_X hLs]
  have hXAs : PowerSeries.HasSubst (PowerSeries.C Polynomial.X * A) :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (by rw [map_mul, constantCoeff_centralArcsinhSeries, mul_zero])
  have hG : PowerSeries.degExp (Polynomial.C lam) Polynomial.X =
      subst E (subst (PowerSeries.C Polynomial.X * A) (exp (Polynomial R))) := by
    have h1 := subst_exp_C_mul_degLog (Polynomial.C lam) (Polynomial.X : Polynomial R)
    have hL' : PowerSeries.degLog (Polynomial.C lam) = L := by
      dsimp [L]; rw [PowerSeries.map_degLog]
    have hCX : PowerSeries.C (Polynomial.X : Polynomial R) =
        PowerSeries.subst E (PowerSeries.C Polynomial.X) :=
      (PowerSeries.subst_C Polynomial.X).symm
    rw [← h1, hL', hL_eq, hCX, ← PowerSeries.subst_mul hEs,
      ← PowerSeries.subst_comp_subst_apply hXAs hEs, ← hCX]
  let _ : Module ℚ≥0 (Polynomial R) := TauCeti.moduleNNRat
  have hcoeff := congrArg (PowerSeries.coeff n) hG
  rw [PowerSeries.coeff_degExp, PowerSeries.coeff_subst_eq_sum_range _ hE0 n] at hcoeff
  have hrhs : ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (subst (PowerSeries.C Polynomial.X * A) (exp (Polynomial R))) •
          PowerSeries.coeff n (E ^ k) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) •
        ∑ k ∈ Finset.range (n + 1),
          degCentralFactorialSecond lam n k • centralFactorialPoly R k := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hck : PowerSeries.coeff k (subst (PowerSeries.C Polynomial.X * A) (exp (Polynomial R))) =
        algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • centralFactorialPoly R k := by
      rw [← associatedPoly_centralSinhSeries k, associatedPoly_def,
        ← centralArcsinhSeries_def R, map_centralArcsinhSeries, smul_smul, mul_comm,
        rat_inv_mul_fac, one_smul]
    rw [hck, ← map_pow (PowerSeries.map (Polynomial.C : R →+* Polynomial R)) _ k,
      PowerSeries.coeff_map, coeff_degCentralExpSubOne_pow, Polynomial.smul_eq_C_mul,
      Polynomial.smul_eq_C_mul, smul_eq_mul, Polynomial.smul_eq_C_mul, mul_right_comm,
      ← Polynomial.C_mul, ← mul_assoc, ← map_mul]
    have hq : ((k.factorial : ℚ)⁻¹) * ((k.factorial : ℚ) / (n.factorial : ℚ)) =
        (n.factorial : ℚ)⁻¹ := by
      have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
    rw [hq, map_mul]; ring
  rw [hrhs] at hcoeff
  have hhm := congrArg (algebraMap ℚ R (n.factorial : ℚ) • ·) hcoeff
  rw [smul_smul, mul_comm, rat_inv_mul_fac, one_smul,
    ← IsScalarTower.algebraMap_smul R ((n.factorial : ℚ)⁻¹), smul_smul, mul_comm,
    rat_inv_mul_fac, one_smul] at hhm
  rw [degenerateDescPochhammer_def]; rw [degenerateDescFactorial_def] at hhm
  refine (Finset.prod_congr rfl fun k _ ↦ ?_).trans hhm
  simp [map_mul, map_natCast]

/-- Expansion of central factorial polynomials in the degenerate falling Pochhammer basis
(line 538): $x^{[n]} = \sum_{k=0}^n T_{1,\lambda}(n, k) (x)_{k,\lambda}$. -/
theorem centralFactorialPoly_eq_sum_degCentralFactorialFirst (lam : R) (n : ℕ) :
    centralFactorialPoly R n =
      ∑ k ∈ Finset.range (n + 1),
        degCentralFactorialFirst lam n k • degenerateDescPochhammer R lam k := by
  symm
  simp_rw [degenerateDescPochhammer_eq_sum_degCentralFactorialSecond, Finset.smul_sum]
  calc ∑ k ∈ Finset.range (n + 1),
          ∑ l ∈ Finset.range (k + 1),
            degCentralFactorialFirst lam n k •
              (degCentralFactorialSecond lam k l • centralFactorialPoly R l)
      = ∑ l ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.Icc l n,
            (degCentralFactorialFirst lam n k * degCentralFactorialSecond lam k l) •
              centralFactorialPoly R l := by
        simpa [smul_smul] using
          (sum_Icc_sum_range_swap n fun k l ↦
            (degCentralFactorialFirst lam n k * degCentralFactorialSecond lam k l) •
              centralFactorialPoly R l).symm
    _ = ∑ l ∈ Finset.range (n + 1),
          (if n = l then (1 : R) else 0) • centralFactorialPoly R l := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_smul, sum_degCentralFactorialFirst_mul_degCentralFactorialSecond]
    _ = centralFactorialPoly R n := by simp [Finset.sum_ite_eq]

/-- Degenerate central Bell polynomials
$\mathrm{Bel}_{n,\lambda}^{(c)}(x) = \sum_{k=0}^n T_{2,\lambda}(n, k) x^k$ (line 548). -/
noncomputable def degCentralBellPoly (lam : R) (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (degCentralFactorialSecond lam n k) * Polynomial.X ^ k

/-- Definitional unfolding of `degCentralBellPoly`. -/
theorem degCentralBellPoly_def (lam : R) (n : ℕ) :
    degCentralBellPoly lam n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (degCentralFactorialSecond lam n k) * Polynomial.X ^ k := rfl

/-- Associated Stirling numbers of the second kind for
$f(t) = \log_\lambda\bigl(\bigl(\frac{t + \sqrt{t^2 + 4}}{2}\bigr)^2\bigr)$ (line 552):
$S_2(n, k; \mathbf{P}) = \sum_{l=k}^n T_{2,\lambda}(n, l) S_2(l, k)$. -/
theorem deltaStirlingSecond_degCentralLog (lam : R) (n k : ℕ) :
    deltaStirlingSecond (degCentralLog lam) (isDeltaSeries_degCentralLog lam) n k =
      ∑ l ∈ Finset.Icc k n,
        degCentralFactorialSecond lam n l * (Nat.stirlingSecond l k : R) :=
  deltaStirlingSecond_of_coeff_pow (isDeltaSeries_degCentralLog lam)
    (deltaInv_degCentralLog lam) (degCentralFactorialSecond lam)
    (coeff_degCentralExpSubOne_pow lam) n k

/-- Associated polynomial sequence for
$f(t) = \log_\lambda\bigl(\bigl(\frac{t + \sqrt{t^2 + 4}}{2}\bigr)^2\bigr)$ is
$\mathrm{Bel}_{n,\lambda}^{(c)}(x)$ (line 547). -/
theorem associatedPoly_degCentralLog (lam : R) (n : ℕ) :
    associatedPoly (degCentralLog lam) (isDeltaSeries_degCentralLog lam) n =
      degCentralBellPoly lam n :=
  associatedPoly_of_stirlingSecond (isDeltaSeries_degCentralLog lam)
    (degCentralFactorialSecond lam) (deltaStirlingSecond_degCentralLog lam) n

/-- Associated Stirling numbers of the first kind for
$f(t) = \log_\lambda\bigl(\bigl(\frac{t + \sqrt{t^2 + 4}}{2}\bigr)^2\bigr)$ (line 552):
$S_1(n, k; \mathbf{P}) = \sum_{l=k}^n S_1(n, l) T_{1,\lambda}(l, k)$. -/
theorem deltaStirlingFirst_degCentralLog (lam : R) (n k : ℕ) :
    deltaStirlingFirst (degCentralLog lam) (isDeltaSeries_degCentralLog lam) n k =
      ∑ l ∈ Finset.Icc k n,
        (Nat.signedStirlingFirst n l : R) * degCentralFactorialFirst lam l k :=
  deltaStirlingFirst_of_coeff_pow (isDeltaSeries_degCentralLog lam)
    (degCentralFactorialFirst lam) (coeff_degCentralLog_pow lam) n k

/-- Associated logarithm for
$f(t) = \log_\lambda\bigl(\bigl(\frac{t + \sqrt{t^2 + 4}}{2}\bigr)^2\bigr)$ (line 553). -/
theorem deltaLog_degCentralLog (lam : R) :
    deltaLog (degCentralLog lam) (isDeltaSeries_degCentralLog lam) =
      (degCentralLog lam).subst (log R) := rfl

/-- Coefficient formula for $\log_{\mathbf{P}}(1 + t)$ in Example `(h)` for $n \ge 1$
(line 553). -/
theorem coeff_deltaLog_degCentralLog (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (deltaLog (degCentralLog lam) (isDeltaSeries_degCentralLog lam)) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
        ∑ l ∈ Finset.Icc 1 n,
          (Nat.signedStirlingFirst n l : R) * degCentralFactorialFirst lam l 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [coeff_deltaLog_succ, deltaStirlingFirst_degCentralLog]

end ExampleH

end Papers.arxiv_2602_00467
