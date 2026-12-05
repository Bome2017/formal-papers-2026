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

public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.PowerSeries.Substitution

import TauCeti.Algebra.Module.Rat
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Delta Series, Associated Polynomials, Bernoulli Sequences, and Associated Stirling Numbers

Foundational objects associated with a delta series $f(t)$ over a commutative ring or
$\mathbb{Q}$-algebra: `IsDeltaSeries`, `deltaInv`, `associatedPoly`, `associatedNum`, `expShift`,
`invExpShiftZPow`, `invExpShiftPow`, `deltaBernoulliPoly`, `deltaBernoulliNum`,
`deltaBernoulliNumZ`, `deltaStirlingSecond`, `deltaBellPoly`, `deltaExpSubOne`, `deltaLog`,
`deltaStirlingFirst`, `associatedPoly_eq_sum_deltaStirlingSecond`, and
`descPochhammer_eq_sum_deltaStirlingFirst`.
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
private lemma rat_inv_mul_div_fac {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) *
      algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) := by
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← map_mul]; congr 1; field_simp
private lemma constantCoeff_map_ps {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (g : PowerSeries R) : constantCoeff (PowerSeries.map φ g) = φ (constantCoeff g) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
private lemma map_subst_ps {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a : PowerSeries R} (ha : HasSubst a) (f : PowerSeries R) :
    PowerSeries.map φ (f.subst a) = (f.map φ).subst (a.map φ) := PowerSeries.map_subst ha f
private lemma coeff_one_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R] {g : PowerSeries R}
    (hg : constantCoeff g = 0) : PowerSeries.coeff 1 ((exp R).subst g) = PowerSeries.coeff 1 g := by
  rw [PowerSeries.coeff_one_subst hg, PowerSeries.coeff_exp, Nat.factorial_one, Nat.cast_one,
    div_one, map_one, map_one, one_mul]
private lemma map_evalRingHom_map_C {R : Type*} [CommRing R] (x : R) (g : PowerSeries R) :
    (g.map (Polynomial.C : R →+* Polynomial R)).map (Polynomial.evalRingHom x) = g := by
  ext n; simp [Polynomial.coe_evalRingHom]
private lemma map_evalRingHom_exp_subst_C_X_mul {R : Type*} [CommRing R] [Algebra ℚ R] (x : R)
    {g : PowerSeries R} (hg : constantCoeff g = 0) :
    PowerSeries.map (Polynomial.evalRingHom x)
        ((exp (Polynomial R)).subst (PowerSeries.C Polynomial.X * g.map Polynomial.C)) =
      (exp R).subst (PowerSeries.C x * g) := by
  have hsub : HasSubst (PowerSeries.C (Polynomial.X : Polynomial R) * g.map Polynomial.C) :=
    HasSubst.of_constantCoeff_zero' (by rw [map_mul, constantCoeff_map_ps, hg, map_zero, mul_zero])
  rw [map_subst_ps _ hsub, PowerSeries.map_exp, map_mul, PowerSeries.map_C,
    Polynomial.coe_evalRingHom, Polynomial.eval_X, map_evalRingHom_map_C]
private lemma eval_descPochhammer_X_eq {R : Type*} [CommRing R] (k : ℕ) :
    (descPochhammer (Polynomial R) k).eval (Polynomial.X : Polynomial R) = descPochhammer R k := by
  induction k with | zero => simp | succ k ih => simp [descPochhammer_succ_right, ih]
private lemma coeff_pow_lt {R : Type*} [CommRing R] {h : PowerSeries R}
    (hh : constantCoeff h = 0) {n k : ℕ} (hnk : n < k) : PowerSeries.coeff n (h ^ k) = 0 :=
  PowerSeries.coeff_of_lt_order n
    ((Nat.cast_lt.mpr hnk).trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hh))
private lemma coeff_pow_self {R : Type*} [CommRing R] {h : PowerSeries R}
    (hh : constantCoeff h = 0) (n : ℕ) :
    PowerSeries.coeff n (h ^ n) = PowerSeries.coeff 1 h ^ n := by
  obtain ⟨q, rfl⟩ := PowerSeries.X_dvd_iff.mpr hh
  rw [mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_succ_X_mul]
private lemma poly_rat_inv_mul_div_smul {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) (c : R)
    (p : Polynomial R) :
    (algebraMap ℚ (Polynomial R) (1 / (k.factorial : ℚ)) * p) •
        Polynomial.C (algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) * c) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • (c • p) := by
  rw [show algebraMap ℚ (Polynomial R) (1 / (k.factorial : ℚ)) =
    Polynomial.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) from rfl]
  simp only [Polynomial.smul_eq_C_mul, smul_eq_mul, Polynomial.C_mul]
  rw [← rat_inv_mul_div_fac n k, Polynomial.C_mul]; ring
private lemma rat_fac_smul_inv_mul {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ)
    (p : Polynomial R) : algebraMap ℚ R (n.factorial : ℚ) •
      (algebraMap ℚ (Polynomial R) (1 / (n.factorial : ℚ)) * p) = p := by
  rw [show algebraMap ℚ (Polynomial R) (1 / (n.factorial : ℚ)) =
      Polynomial.C (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) from by rw [one_div]; rfl,
    ← Polynomial.smul_eq_C_mul, smul_smul, mul_comm, rat_inv_mul_fac, one_smul]
private lemma coeff_subst_binomialSeries_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    [BinomialRing (Polynomial R)] (A : PowerSeries (Polynomial R)) (hA0 : constantCoeff A = 0)
    (n : ℕ) : PowerSeries.coeff n
        ((PowerSeries.binomialSeries (Polynomial R) (Polynomial.X : Polynomial R)).subst A) =
      ∑ k ∈ Finset.range (n + 1),
        (algebraMap ℚ (Polynomial R) (1 / (k.factorial : ℚ)) * descPochhammer R k) •
          PowerSeries.coeff n (A ^ k) := by
  rw [PowerSeries.coeff_subst_eq_sum_range _ hA0 n]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_binomialSeries_eq_descPochhammer, eval_descPochhammer_X_eq]
end Helpers

/-! ### Delta series and compositional inverses -/

section DeltaSeries
variable {R : Type*} [CommRing R]

/-- Formal power series with vanishing constant term and unit linear coefficient. -/
def IsDeltaSeries (f : PowerSeries R) : Prop :=
  constantCoeff f = 0 ∧ IsUnit (PowerSeries.coeff 1 f)
/-- Characterization of `IsDeltaSeries` in terms of constant and linear coefficients. -/
theorem isDeltaSeries_iff {f : PowerSeries R} :
    IsDeltaSeries f ↔ constantCoeff f = 0 ∧ IsUnit (PowerSeries.coeff 1 f) := Iff.rfl

/-- Constant coefficient of a delta series is zero. -/
theorem IsDeltaSeries.constantCoeff_eq_zero {f : PowerSeries R} (hf : IsDeltaSeries f) :
    constantCoeff f = 0 := hf.1

/-- Linear coefficient of a delta series is a unit. -/
theorem IsDeltaSeries.isUnit_coeff_one {f : PowerSeries R} (hf : IsDeltaSeries f) :
    IsUnit (PowerSeries.coeff 1 f) := hf.2

/-- Any delta series can be substituted into formal power series. -/
theorem IsDeltaSeries.hasSubst {f : PowerSeries R} (hf : IsDeltaSeries f) : HasSubst f :=
  HasSubst.of_constantCoeff_zero' hf.constantCoeff_eq_zero

/-- Indeterminate $X$ is a delta series over any commutative ring. -/
theorem isDeltaSeries_X : IsDeltaSeries (PowerSeries.X : PowerSeries R) :=
  ⟨PowerSeries.constantCoeff_X, by simp [PowerSeries.coeff_X]⟩

/-- Ring homomorphisms preserve the delta series property. -/
theorem IsDeltaSeries.map {S : Type*} [CommRing S] (φ : R →+* S) {f : PowerSeries R}
    (hf : IsDeltaSeries f) : IsDeltaSeries (f.map φ) :=
  ⟨by rw [constantCoeff_map_ps, hf.1, map_zero], by simpa using hf.2.map φ⟩

section DeltaInv
variable (f : PowerSeries R) (hf : IsDeltaSeries f)

/-- Compositional inverse $\bar{f}(t)$ of a delta series $f(t)$. -/
noncomputable def deltaInv : PowerSeries R := f.substInvOfIsUnit hf.2
/-- Definitional unfolding of `deltaInv`. -/
theorem deltaInv_def : deltaInv f hf = f.substInvOfIsUnit hf.2 := rfl

/-- Constant coefficient of `deltaInv f hf` is zero. -/
@[simp, grind =] theorem constantCoeff_deltaInv : constantCoeff (deltaInv f hf) = 0 :=
  PowerSeries.constantCoeff_substInvOfIsUnit f hf.2

/-- `deltaInv f hf` can be substituted into formal power series. -/
theorem hasSubst_deltaInv : HasSubst (deltaInv f hf) := HasSubst.substInvOfIsUnit f hf.2

/-- Right compositional inverse law $f(\bar{f}(t)) = t$. -/
@[simp] theorem subst_deltaInv_right : f.subst (deltaInv f hf) = PowerSeries.X :=
  f.subst_substInvOfIsUnit_right hf.constantCoeff_eq_zero hf.2

/-- Left compositional inverse law $\bar{f}(f(t)) = t$. -/
@[simp] theorem subst_deltaInv_left : (deltaInv f hf).subst f = PowerSeries.X :=
  f.subst_substInvOfIsUnit_left hf.constantCoeff_eq_zero hf.2

/-- Linear coefficient of `deltaInv f hf` is $([X^1] f)^{-1}$. -/
@[simp] theorem coeff_one_deltaInv : PowerSeries.coeff 1 (deltaInv f hf) = ↑(hf.2.unit⁻¹) :=
  PowerSeries.coeff_one_substInvOfIsUnit f hf.2

/-- Compositional inverse of a delta series is itself a delta series. -/
theorem isDeltaSeries_deltaInv : IsDeltaSeries (deltaInv f hf) :=
  ⟨constantCoeff_deltaInv f hf, by rw [coeff_one_deltaInv]; exact Units.isUnit _⟩

/-- Compositional inversion is an involution on delta series: $\bar{\bar{f}} = f$. -/
theorem deltaInv_deltaInv : deltaInv (deltaInv f hf) (isDeltaSeries_deltaInv f hf) = f :=
  ((deltaInv f hf).eq_substInvOfIsUnit_of_subst_eq_X (constantCoeff_deltaInv f hf)
    (isDeltaSeries_deltaInv f hf).isUnit_coeff_one hf.hasSubst (subst_deltaInv_left f hf)).symm
end DeltaInv

private lemma deltaInv_congr {f g : PowerSeries R} (hf : IsDeltaSeries f)
    (hg : IsDeltaSeries g) (h : f = g) : deltaInv f hf = deltaInv g hg := by subst h; rfl

/-- Characterization of equality with `deltaInv f hf` on the left. -/
theorem eq_deltaInv_iff {f g : PowerSeries R} (hf : IsDeltaSeries f) (hg : HasSubst g) :
    g = deltaInv f hf ↔ f.subst g = PowerSeries.X :=
  ⟨fun h ↦ h ▸ subst_deltaInv_right f hf,
    fun h ↦ f.eq_substInvOfIsUnit_of_subst_eq_X hf.constantCoeff_eq_zero hf.2 hg h⟩

/-- Characterization of equality with `deltaInv f hf` on the right. -/
theorem deltaInv_eq_iff {f g : PowerSeries R} (hf : IsDeltaSeries f) (hg : HasSubst g) :
    deltaInv f hf = g ↔ f.subst g = PowerSeries.X := by rw [eq_comm, eq_deltaInv_iff hf hg]

/-- Ring homomorphisms commute with compositional inversion of delta series. -/
@[simp] theorem map_deltaInv {S : Type*} [CommRing S] (φ : R →+* S) (f : PowerSeries R)
    (hf : IsDeltaSeries f) : (deltaInv f hf).map φ = deltaInv (f.map φ) (hf.map φ) := by
  rw [deltaInv_def, deltaInv_def, PowerSeries.map_substInvOfIsUnit]

/-- Compositional inverse of $X$ is $X$. -/
@[simp] theorem deltaInv_X :
    deltaInv (PowerSeries.X : PowerSeries R) isDeltaSeries_X = PowerSeries.X := by
  rw [deltaInv_eq_iff isDeltaSeries_X HasSubst.X', PowerSeries.X_subst]
end DeltaSeries

/-! ### Associated polynomial sequence and associated numbers -/

section AssociatedPoly
variable {R : Type*} [CommRing R] [Algebra ℚ R]

section
variable (f : PowerSeries R) (hf : IsDeltaSeries f)

/-- Associated polynomial sequence $p_n(x) \sim (1, f(t))$ in $R[x]$. -/
noncomputable def associatedPoly (n : ℕ) : Polynomial R :=
  algebraMap ℚ R (n.factorial : ℚ) • PowerSeries.coeff n ((exp (Polynomial R)).subst
    (PowerSeries.C Polynomial.X * (deltaInv f hf).map Polynomial.C))
/-- Definitional unfolding of `associatedPoly`. -/
theorem associatedPoly_def (n : ℕ) : associatedPoly f hf n = algebraMap ℚ R (n.factorial : ℚ) •
    PowerSeries.coeff n ((exp (Polynomial R)).subst
      (PowerSeries.C Polynomial.X * (deltaInv f hf).map Polynomial.C)) := rfl

/-- Evaluation of `associatedPoly f hf n` at $x \in R$. -/
theorem eval_associatedPoly (n : ℕ) (x : R) : (associatedPoly f hf n).eval x =
    algebraMap ℚ R (n.factorial : ℚ) *
      PowerSeries.coeff n ((exp R).subst (PowerSeries.C x * deltaInv f hf)) := by
  rw [associatedPoly_def, Polynomial.eval_smul, smul_eq_mul, ← Polynomial.coe_evalRingHom,
    ← PowerSeries.coeff_map, map_evalRingHom_exp_subst_C_X_mul x (constantCoeff_deltaInv f hf)]

/-- Generating-function coefficient formula $[t^n] \exp(x \bar{f}(t)) = \frac{1}{n!} p_n(x)$. -/
theorem coeff_exp_C_mul_deltaInv (x : R) (n : ℕ) :
    PowerSeries.coeff n ((exp R).subst (PowerSeries.C x * deltaInv f hf)) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (associatedPoly f hf n).eval x := by
  rw [eval_associatedPoly, ← mul_assoc, rat_inv_mul_fac, one_mul]

/-- The $0$-th associated polynomial is $p_0(x) = 1$. -/
@[simp] theorem associatedPoly_zero : associatedPoly f hf 0 = 1 := by
  rw [associatedPoly_def, Nat.factorial_zero, Nat.cast_one, map_one, one_smul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_subst_exp (by simp)]

/-- The $1$-st associated polynomial is $p_1(x) = \bar{f}'(0)\, x$. -/
theorem associatedPoly_one :
    associatedPoly f hf 1 = Polynomial.C (PowerSeries.coeff 1 (deltaInv f hf)) * Polynomial.X := by
  rw [associatedPoly_def, Nat.factorial_one, Nat.cast_one, map_one, one_smul,
    coeff_one_subst_exp (by simp), PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    mul_comm Polynomial.X]
end

/-- Ring homomorphisms of commutative $\mathbb{Q}$-algebras preserve `associatedPoly`. -/
theorem map_associatedPoly {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S)
    (f : PowerSeries R) (hf : IsDeltaSeries f) (n : ℕ) :
    (associatedPoly f hf n).map φ = associatedPoly (f.map φ) (hf.map φ) n := by
  have hmap_sub : PowerSeries.map (Polynomial.mapRingHom φ) (PowerSeries.C Polynomial.X *
        (deltaInv f hf).map (Polynomial.C : R →+* Polynomial R)) =
      PowerSeries.C Polynomial.X * (deltaInv (f.map φ) (hf.map φ)).map Polynomial.C := by
    rw [map_mul, PowerSeries.map_C, Polynomial.coe_mapRingHom, Polynomial.map_X,
      map_deltaInv, map_deltaInv, map_deltaInv]; congr 1; exact deltaInv_congr _ _ (by ext k; simp)
  rw [associatedPoly_def, associatedPoly_def, Polynomial.smul_eq_C_mul, Polynomial.map_mul,
    Polynomial.map_C, RingHom.map_rat_algebraMap, ← Polynomial.coe_mapRingHom,
    ← PowerSeries.coeff_map, map_subst_ps _ (HasSubst.of_constantCoeff_zero' (by simp)),
    PowerSeries.map_exp, hmap_sub, ← Polynomial.smul_eq_C_mul]

section
variable (f : PowerSeries R) (hf : IsDeltaSeries f)

/-- Associated number sequence $p_n = p_n(1) \in R$. -/
noncomputable def associatedNum (n : ℕ) : R := (associatedPoly f hf n).eval 1
/-- Definitional unfolding of `associatedNum`. -/
theorem associatedNum_def (n : ℕ) : associatedNum f hf n = (associatedPoly f hf n).eval 1 := rfl

/-- The $0$-th associated number is $p_0 = 1$. -/
@[simp] theorem associatedNum_zero : associatedNum f hf 0 = 1 := by simp [associatedNum_def]

/-- The $1$-st associated number is $p_1 = \bar{f}'(0)$. -/
@[simp] theorem associatedNum_one : associatedNum f hf 1 = PowerSeries.coeff 1 (deltaInv f hf) := by
  simp [associatedNum_def, associatedPoly_one]

/-- Generating-function coefficient formula $[t^n] \exp(\bar{f}(t)) = \frac{1}{n!} p_n$. -/
theorem coeff_exp_deltaInv (n : ℕ) : PowerSeries.coeff n ((exp R).subst (deltaInv f hf)) =
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * associatedNum f hf n := by
  simpa [associatedNum_def] using coeff_exp_C_mul_deltaInv f hf 1 n
end
end AssociatedPoly

/-! ### Shifted exponential and associated Bernoulli polynomials of order $\alpha$ -/

section DeltaBernoulli
variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Shifted exponential power series $\mathrm{expShift}(g) = \frac{e^{g(t)} - 1}{t}$. -/
noncomputable def expShift (g : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) ((exp R).subst g)
/-- Definitional unfolding of `expShift`. -/
theorem expShift_def (g : PowerSeries R) :
    expShift g = PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) ((exp R).subst g) := rfl

/-- Coefficient $[t^n] \mathrm{expShift}(g) = [t^{n+1}] e^{g(t)}$. -/
@[simp, grind =] theorem coeff_expShift (g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (expShift g) = PowerSeries.coeff (n + 1) ((exp R).subst g) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `expShift g` equals $[t^1] g$ when $g(0) = 0$. -/
theorem constantCoeff_expShift {g : PowerSeries R} (hg : constantCoeff g = 0) :
    constantCoeff (expShift g) = PowerSeries.coeff 1 g := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expShift, zero_add,
    coeff_one_subst_exp hg]

/-- Fundamental identity $t \cdot \mathrm{expShift}(g) = e^{g(t)} - 1$ when $g(0) = 0$. -/
theorem X_mul_expShift {g : PowerSeries R} (hg : constantCoeff g = 0) :
    PowerSeries.X * expShift g = (exp R).subst g - 1 := by
  ext n; cases n <;> simp [PowerSeries.constantCoeff_subst_exp hg, PowerSeries.coeff_succ_X_mul]

/-- Shifted exponential of a delta series is a unit in $R\llbracket t \rrbracket$. -/
theorem isUnit_expShift {g : PowerSeries R} (hg : IsDeltaSeries g) : IsUnit (expShift g) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [constantCoeff_expShift hg.constantCoeff_eq_zero]; exact hg.isUnit_coeff_one)

/-- Ring homomorphisms commute with `expShift` on substitutable series. -/
@[simp] theorem map_expShift {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S)
    {g : PowerSeries R} (hg : HasSubst g) : (expShift g).map φ = expShift (g.map φ) := by
  ext n; rw [PowerSeries.coeff_map, coeff_expShift, coeff_expShift, ← PowerSeries.coeff_map,
    map_subst_ps _ hg, PowerSeries.map_exp]

section
variable (f : PowerSeries R) (hf : IsDeltaSeries f)

/-- Integer power $\bigl(\frac{t}{e^{f(t)} - 1}\bigr)^m$ for a delta series $f(t)$. -/
noncomputable def invExpShiftZPow (m : ℤ) : PowerSeries R := ↑((isUnit_expShift hf).unit ^ (-m))
/-- Definitional unfolding of `invExpShiftZPow`. -/
theorem invExpShiftZPow_def (m : ℤ) :
    invExpShiftZPow f hf m = ↑((isUnit_expShift hf).unit ^ (-m)) := rfl

/-- At $m = 0$, `invExpShiftZPow f hf 0 = 1`. -/
@[simp] theorem invExpShiftZPow_zero : invExpShiftZPow f hf 0 = 1 := by simp [invExpShiftZPow_def]

/-- Power cancellation `invExpShiftZPow f hf m * expShift f ^ m = 1` for $m \in \mathbb{N}$. -/
theorem invExpShiftZPow_natCast_mul_expShift_pow (m : ℕ) :
    invExpShiftZPow f hf (m : ℤ) * expShift f ^ m = 1 := by
  rw [invExpShiftZPow_def]; nth_rw 2 [← (isUnit_expShift hf).unit_spec]
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
    neg_add_cancel, zpow_zero, Units.val_one]

/-- Reciprocal identity `invExpShiftZPow f hf 1 * expShift f = 1`. -/
theorem invExpShiftZPow_one_mul_expShift : invExpShiftZPow f hf 1 * expShift f = 1 := by
  simpa using invExpShiftZPow_natCast_mul_expShift_pow f hf 1

/-- Negative integer exponent evaluation `invExpShiftZPow f hf (-m) = expShift f ^ m`. -/
theorem invExpShiftZPow_neg_natCast (m : ℕ) : invExpShiftZPow f hf (-(m : ℤ)) = expShift f ^ m := by
  rw [invExpShiftZPow_def, neg_neg, zpow_natCast, Units.val_pow_eq_pow_val,
    (isUnit_expShift hf).unit_spec]
end

/-- Ring homomorphisms preserve `invExpShiftZPow`. -/
theorem map_invExpShiftZPow {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S)
    (f : PowerSeries R) (hf : IsDeltaSeries f) (m : ℤ) :
    (invExpShiftZPow f hf m).map φ = invExpShiftZPow (f.map φ) (hf.map φ) m := by
  have hu : Units.map (PowerSeries.map φ).toMonoidHom (isUnit_expShift hf).unit =
      (isUnit_expShift (hf.map φ)).unit := by ext; simp [map_expShift φ hf.hasSubst]
  rw [invExpShiftZPow_def, invExpShiftZPow_def, ← hu, ← map_zpow]; rfl

/-- Complex power $\bigl(\frac{t}{e^{f(t)} - 1}\bigr)^{\alpha}$
for $f \in \mathbb{C}\llbracket t \rrbracket$. -/
noncomputable def invExpShiftPow (f : PowerSeries ℂ) (_hf : IsDeltaSeries f) (α : ℂ) :
    PowerSeries ℂ :=
  PowerSeries.C ((PowerSeries.coeff 1 f) ^ (-α)) *
    (PowerSeries.binomialSeries ℂ (-α)).subst
      (PowerSeries.C (PowerSeries.coeff 1 f)⁻¹ * expShift f - 1)

private lemma hasSubst_invCoeff_expShift_sub_one (f : PowerSeries ℂ) (hf : IsDeltaSeries f) :
    HasSubst (PowerSeries.C (PowerSeries.coeff 1 f)⁻¹ * expShift f - 1) :=
  HasSubst.of_constantCoeff_zero'
    (by simp [constantCoeff_expShift hf.constantCoeff_eq_zero, hf.isUnit_coeff_one.ne_zero])

section ComplexBernoulli
variable (f : PowerSeries ℂ) (hf : IsDeltaSeries f)

/-- Definitional unfolding of `invExpShiftPow`. -/
theorem invExpShiftPow_def (α : ℂ) : invExpShiftPow f hf α =
    PowerSeries.C ((PowerSeries.coeff 1 f) ^ (-α)) *
      (PowerSeries.binomialSeries ℂ (-α)).subst
        (PowerSeries.C (PowerSeries.coeff 1 f)⁻¹ * expShift f - 1) := rfl

/-- Constant term of `invExpShiftPow f hf α` is $(f'(0))^{-\alpha}$. -/
@[simp] theorem constantCoeff_invExpShiftPow (α : ℂ) :
    constantCoeff (invExpShiftPow f hf α) = (PowerSeries.coeff 1 f) ^ (-α) := by
  rw [invExpShiftPow_def, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by simp [← PowerSeries.constantCoeff_eq,
      constantCoeff_expShift hf.constantCoeff_eq_zero, hf.isUnit_coeff_one.ne_zero]),
    Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.binomialSeries_constantCoeff, mul_one]

/-- At $\alpha = 0$, `invExpShiftPow f hf 0 = 1`. -/
@[simp] theorem invExpShiftPow_zero : invExpShiftPow f hf 0 = 1 := by
  rw [invExpShiftPow_def, neg_zero, Complex.cpow_zero, PowerSeries.binomialSeries_zero,
    PowerSeries.subst_one, map_one, one_mul]

/-- Multiplicativity in the order parameter for `invExpShiftPow`. -/
theorem invExpShiftPow_add (α β : ℂ) :
    invExpShiftPow f hf (α + β) = invExpShiftPow f hf α * invExpShiftPow f hf β := by
  rw [invExpShiftPow_def, invExpShiftPow_def, invExpShiftPow_def, neg_add,
    Complex.cpow_add _ _ hf.isUnit_coeff_one.ne_zero, map_mul, PowerSeries.binomialSeries_add,
    PowerSeries.subst_mul (hasSubst_invCoeff_expShift_sub_one f hf)]; ring

/-- At an integer order $m \in \mathbb{Z}$, `invExpShiftPow f hf m = invExpShiftZPow f hf m`. -/
theorem invExpShiftPow_intCast (m : ℤ) : invExpShiftPow f hf (m : ℂ) = invExpShiftZPow f hf m := by
  have hsub := hasSubst_invCoeff_expShift_sub_one f hf
  have hneg1 : invExpShiftPow f hf (-1 : ℂ) = expShift f := by
    rw [invExpShiftPow_def, neg_neg, Complex.cpow_one, ← Nat.cast_one (R := ℂ),
      PowerSeries.binomialSeries_nat, pow_one, PowerSeries.subst_add hsub, PowerSeries.subst_one,
      PowerSeries.subst_X hsub, add_sub_cancel, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hf.isUnit_coeff_one.ne_zero, map_one, one_mul]
  have hnegNat (n : ℕ) : invExpShiftPow f hf (-(n : ℤ) : ℂ) = expShift f ^ n := by
    induction n with | zero => simp | succ n ih =>
      push_cast at ih ⊢; rw [neg_add, invExpShiftPow_add, ih, hneg1, pow_succ]
  rcases m with n | n
  · exact ((isUnit_expShift hf).pow n).mul_right_cancel
      ((by rw [← hnegNat n, ← invExpShiftPow_add]; simp :
        invExpShiftPow f hf ((n : ℕ) : ℂ) * expShift f ^ n = 1).trans
        (invExpShiftZPow_natCast_mul_expShift_pow f hf n).symm)
  · rw [Int.negSucc_eq, ← Nat.cast_succ, Int.cast_neg, Int.cast_natCast,
      invExpShiftZPow_neg_natCast]; simpa using hnegNat (n + 1)

/-- Reciprocal identity `invExpShiftPow f hf 1 * expShift f = 1`. -/
theorem invExpShiftPow_one_mul_expShift : invExpShiftPow f hf 1 * expShift f = 1 := by
  rw [← Int.cast_one, invExpShiftPow_intCast, invExpShiftZPow_one_mul_expShift]

/-- Power cancellation `invExpShiftPow f hf m * expShift f ^ m = 1` for $m \in \mathbb{N}$. -/
theorem invExpShiftPow_natCast_mul_expShift_pow (m : ℕ) :
    invExpShiftPow f hf (m : ℂ) * expShift f ^ m = 1 := by
  rw [← Int.cast_natCast, invExpShiftPow_intCast, invExpShiftZPow_natCast_mul_expShift_pow]

/-- Bernoulli polynomial of order $\alpha \in \mathbb{C}$ associated with $f(t)$. -/
noncomputable def deltaBernoulliPoly (α : ℂ) (n : ℕ) : Polynomial ℂ :=
  (n.factorial : ℂ) • PowerSeries.coeff n ((invExpShiftPow f hf α).map Polynomial.C *
    (exp (Polynomial ℂ)).subst (PowerSeries.C Polynomial.X * f.map Polynomial.C))
/-- Definitional unfolding of `deltaBernoulliPoly`. -/
theorem deltaBernoulliPoly_def (α : ℂ) (n : ℕ) : deltaBernoulliPoly f hf α n = (n.factorial : ℂ) •
    PowerSeries.coeff n ((invExpShiftPow f hf α).map Polynomial.C *
      (exp (Polynomial ℂ)).subst (PowerSeries.C Polynomial.X * f.map Polynomial.C)) := rfl

/-- Generating-function evaluation of `deltaBernoulliPoly f hf α n` at $x \in \mathbb{C}$. -/
theorem eval_deltaBernoulliPoly (α x : ℂ) (n : ℕ) : (deltaBernoulliPoly f hf α n).eval x =
    (n.factorial : ℂ) *
      PowerSeries.coeff n (invExpShiftPow f hf α * (exp ℂ).subst (PowerSeries.C x * f)) := by
  rw [deltaBernoulliPoly_def, Polynomial.eval_smul, smul_eq_mul, ← Polynomial.coe_evalRingHom,
    ← PowerSeries.coeff_map, map_mul, map_evalRingHom_map_C,
    map_evalRingHom_exp_subst_C_X_mul x hf.constantCoeff_eq_zero]

/-- The $0$-th associated Bernoulli polynomial is $(f'(0))^{-\alpha}$. -/
@[simp] theorem deltaBernoulliPoly_zero (α : ℂ) :
    deltaBernoulliPoly f hf α 0 = Polynomial.C ((PowerSeries.coeff 1 f) ^ (-α)) := by
  rw [deltaBernoulliPoly_def, Nat.factorial_zero, Nat.cast_one, one_smul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_map_ps,
    constantCoeff_invExpShiftPow, PowerSeries.constantCoeff_subst_exp
      (by rw [map_mul, constantCoeff_map_ps, hf.1, map_zero, mul_zero]), mul_one]

/-- Bernoulli number of order $\alpha \in \mathbb{C}$ associated with $f(t)$. -/
noncomputable def deltaBernoulliNum (α : ℂ) (n : ℕ) : ℂ := (deltaBernoulliPoly f hf α n).eval 0
/-- Definitional unfolding of `deltaBernoulliNum`. -/
theorem deltaBernoulliNum_def (α : ℂ) (n : ℕ) :
    deltaBernoulliNum f hf α n = (deltaBernoulliPoly f hf α n).eval 0 := rfl

/-- Generating-function coefficient formula for `invExpShiftPow`. -/
theorem coeff_invExpShiftPow (α : ℂ) (n : ℕ) : PowerSeries.coeff n (invExpShiftPow f hf α) =
    (n.factorial : ℂ)⁻¹ * deltaBernoulliNum f hf α n := by
  have h0 : (exp ℂ).subst (PowerSeries.C 0 * f) = 1 := by
    simp [PowerSeries.subst_zero_eq_C_constantCoeff]
  rw [deltaBernoulliNum_def, eval_deltaBernoulliPoly, h0, mul_one, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- The $0$-th associated Bernoulli number is $(f'(0))^{-\alpha}$. -/
@[simp] theorem deltaBernoulliNum_zero (α : ℂ) :
    deltaBernoulliNum f hf α 0 = (PowerSeries.coeff 1 f) ^ (-α) := by simp [deltaBernoulliNum_def]
end ComplexBernoulli

section
variable (f : PowerSeries R) (hf : IsDeltaSeries f)

/-- Integer-order Bernoulli number $B_{n, f(t)}^{(m)}$ over a commutative $\mathbb{Q}$-algebra. -/
noncomputable def deltaBernoulliNumZ (m : ℤ) (n : ℕ) : R :=
  algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n (invExpShiftZPow f hf m)
/-- Definitional unfolding of `deltaBernoulliNumZ`. -/
theorem deltaBernoulliNumZ_def (m : ℤ) (n : ℕ) : deltaBernoulliNumZ f hf m n =
    algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n (invExpShiftZPow f hf m) := rfl

/-- At an integer order $m \in \mathbb{Z}$, `deltaBernoulliNum` equals `deltaBernoulliNumZ`. -/
theorem deltaBernoulliNum_intCast (f : PowerSeries ℂ) (hf : IsDeltaSeries f) (m : ℤ) (n : ℕ) :
    deltaBernoulliNum f hf (m : ℂ) n = deltaBernoulliNumZ f hf m n := by
  rw [deltaBernoulliNum_def, eval_deltaBernoulliPoly, invExpShiftPow_intCast,
    deltaBernoulliNumZ_def]
  simp [PowerSeries.subst_zero_eq_C_constantCoeff]

/-- Generating-function coefficient formula for `invExpShiftZPow`. -/
theorem coeff_invExpShiftZPow (m : ℤ) (n : ℕ) : PowerSeries.coeff n (invExpShiftZPow f hf m) =
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * deltaBernoulliNumZ f hf m n := by
  rw [deltaBernoulliNumZ_def, ← mul_assoc, rat_inv_mul_fac, one_mul]

/-- The $0$-th integer-order associated Bernoulli number is $([X^1] f)^{-m}$. -/
@[simp] theorem deltaBernoulliNumZ_zero (m : ℤ) :
    deltaBernoulliNumZ f hf m 0 = ↑(hf.2.unit ^ (-m)) := by
  have hc : Units.map PowerSeries.constantCoeff.toMonoidHom (isUnit_expShift hf).unit =
      hf.2.unit := by ext; exact constantCoeff_expShift hf.constantCoeff_eq_zero
  rw [deltaBernoulliNumZ_def, Nat.factorial_zero, Nat.cast_one, map_one, one_mul,
    invExpShiftZPow_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hc, ← map_zpow]; rfl
end

/-- Ring homomorphisms preserve `deltaBernoulliNumZ`. -/
theorem map_deltaBernoulliNumZ {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S)
    (f : PowerSeries R) (hf : IsDeltaSeries f) (m : ℤ) (n : ℕ) :
    φ (deltaBernoulliNumZ f hf m n) = deltaBernoulliNumZ (f.map φ) (hf.map φ) m n := by
  rw [deltaBernoulliNumZ_def, deltaBernoulliNumZ_def, map_mul, RingHom.map_rat_algebraMap,
    ← PowerSeries.coeff_map, map_invExpShiftZPow]
end DeltaBernoulli

/-! ### Associated Stirling numbers, Bell polynomials, and associated logarithm -/

section StirlingAndLog
variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma constantCoeff_exp_deltaInv_sub_one (f : PowerSeries R) (hf : IsDeltaSeries f) :
    constantCoeff ((exp R).subst (deltaInv f hf) - 1) = 0 := by
  rw [map_sub, PowerSeries.constantCoeff_subst_exp (constantCoeff_deltaInv f hf), map_one,
    sub_self]

section
variable (f : PowerSeries R) (hf : IsDeltaSeries f)

/-- Stirling number of the second kind associated with a delta series $f(t)$. -/
noncomputable def deltaStirlingSecond (n k : ℕ) : R :=
  algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
    PowerSeries.coeff n (((exp R).subst (deltaInv f hf) - 1) ^ k)
/-- Definitional unfolding of `deltaStirlingSecond`. -/
theorem deltaStirlingSecond_def (n k : ℕ) : deltaStirlingSecond f hf n k =
    algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
      PowerSeries.coeff n (((exp R).subst (deltaInv f hf) - 1) ^ k) := rfl

/-- Generating-function coefficient formula for $(e^{\bar{f}(t)} - 1)^k$. -/
theorem coeff_exp_deltaInv_sub_one_pow (n k : ℕ) :
    PowerSeries.coeff n (((exp R).subst (deltaInv f hf) - 1) ^ k) =
      algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) * deltaStirlingSecond f hf n k := by
  rw [deltaStirlingSecond_def, ← mul_assoc, rat_div_mul_div_fac, one_mul]

/-- Associated Stirling numbers of the second kind vanish when $n < k$. -/
theorem deltaStirlingSecond_eq_zero_of_lt {n k : ℕ} (hnk : n < k) :
    deltaStirlingSecond f hf n k = 0 := by
  rw [deltaStirlingSecond_def, coeff_pow_lt (constantCoeff_exp_deltaInv_sub_one f hf) hnk,
    mul_zero]

/-- Base value $S_2(0, 0; f(t)) = 1$. -/
theorem deltaStirlingSecond_zero_zero : deltaStirlingSecond f hf 0 0 = 1 := by
  simp [deltaStirlingSecond_def]

/-- Boundary vanishing $S_2(n + 1, 0; f(t)) = 0$. -/
@[simp] theorem deltaStirlingSecond_succ_zero (n : ℕ) : deltaStirlingSecond f hf (n + 1) 0 = 0 := by
  simp [deltaStirlingSecond_def]

/-- Main-diagonal evaluation $S_2(n, n; f(t)) = (\bar{f}'(0))^n$. -/
@[simp] theorem deltaStirlingSecond_self (n : ℕ) :
    deltaStirlingSecond f hf n n = (PowerSeries.coeff 1 (deltaInv f hf)) ^ n := by
  rw [deltaStirlingSecond_def, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one,
    one_mul, coeff_pow_self (constantCoeff_exp_deltaInv_sub_one f hf) n, map_sub,
    coeff_one_subst_exp (constantCoeff_deltaInv f hf), PowerSeries.coeff_one,
    ite_eq_right one_ne_zero, sub_zero]
end

/-- Ring homomorphisms preserve `deltaStirlingSecond`. -/
theorem map_deltaStirlingSecond {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S)
    (f : PowerSeries R) (hf : IsDeltaSeries f) (n k : ℕ) :
    φ (deltaStirlingSecond f hf n k) = deltaStirlingSecond (f.map φ) (hf.map φ) n k := by
  rw [deltaStirlingSecond_def, deltaStirlingSecond_def, map_mul, RingHom.map_rat_algebraMap,
    ← PowerSeries.coeff_map, map_pow, map_sub, map_one,
    map_subst_ps _ (hasSubst_deltaInv f hf), PowerSeries.map_exp, map_deltaInv]

section
variable (f : PowerSeries R) (hf : IsDeltaSeries f)

/-- Bell polynomial associated with a delta series $f(t)$. -/
noncomputable def deltaBellPoly (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (deltaStirlingSecond f hf n k) * Polynomial.X ^ k
/-- Definitional unfolding of `deltaBellPoly`. -/
theorem deltaBellPoly_def (n : ℕ) : deltaBellPoly f hf n = ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (deltaStirlingSecond f hf n k) * Polynomial.X ^ k := rfl

/-- Evaluation of `deltaBellPoly f hf n` at $x \in R$. -/
theorem eval_deltaBellPoly (n : ℕ) (x : R) : (deltaBellPoly f hf n).eval x =
    ∑ k ∈ Finset.range (n + 1), deltaStirlingSecond f hf n k * x ^ k := by
  simp [deltaBellPoly_def, Polynomial.eval_finsetSum]

/-- Exponential generating function identity for `deltaBellPoly`. -/
theorem coeff_exp_C_mul_exp_deltaInv_sub_one (x : R) (n : ℕ) :
    PowerSeries.coeff n ((exp R).subst (PowerSeries.C x * ((exp R).subst (deltaInv f hf) - 1))) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (deltaBellPoly f hf n).eval x := by
  have h0 : constantCoeff (PowerSeries.C x * ((exp R).subst (deltaInv f hf) - 1)) = 0 := by
    rw [map_mul, constantCoeff_exp_deltaInv_sub_one, mul_zero]
  rw [PowerSeries.coeff_subst_eq_sum_range (exp R) h0 n, eval_deltaBellPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by
    rw [PowerSeries.coeff_exp, smul_eq_mul, mul_pow, ← map_pow PowerSeries.C x k,
      PowerSeries.coeff_C_mul, coeff_exp_deltaInv_sub_one_pow, mul_left_comm (x ^ k), ← mul_assoc,
      rat_inv_mul_div_fac]; ring

/-- Auxiliary delta series $e_{f(t)}(t) = e^{\bar{f}(t)} - 1$. -/
noncomputable def deltaExpSubOne : PowerSeries R := (exp R).subst (deltaInv f hf) - 1
/-- Definitional unfolding of `deltaExpSubOne`. -/
theorem deltaExpSubOne_def : deltaExpSubOne f hf = (exp R).subst (deltaInv f hf) - 1 := rfl
/-- Constant term of `deltaExpSubOne f hf` is zero. -/
@[simp] theorem constantCoeff_deltaExpSubOne : constantCoeff (deltaExpSubOne f hf) = 0 :=
  constantCoeff_exp_deltaInv_sub_one f hf
/-- Linear coefficient of `deltaExpSubOne f hf` equals $\bar{f}'(0)$. -/
@[simp] theorem coeff_one_deltaExpSubOne :
    PowerSeries.coeff 1 (deltaExpSubOne f hf) = PowerSeries.coeff 1 (deltaInv f hf) := by
  rw [deltaExpSubOne_def, map_sub, coeff_one_subst_exp (constantCoeff_deltaInv f hf),
    PowerSeries.coeff_one, ite_eq_right one_ne_zero, sub_zero]
/-- $e_{f(t)}(t) = e^{\bar{f}(t)} - 1$ is a delta series. -/
theorem isDeltaSeries_deltaExpSubOne : IsDeltaSeries (deltaExpSubOne f hf) :=
  ⟨constantCoeff_deltaExpSubOne f hf,
    by rw [coeff_one_deltaExpSubOne]; exact (isDeltaSeries_deltaInv f hf).isUnit_coeff_one⟩
end

/-- Logarithm associated with a delta series $f(t)$, $\log_{f(t)}(1 + t) = f(\log(1 + t))$. -/
noncomputable def deltaLog (f : PowerSeries R) (_hf : IsDeltaSeries f) : PowerSeries R :=
  f.subst (log R)

section
variable (f : PowerSeries R) (hf : IsDeltaSeries f)

/-- Definitional unfolding of `deltaLog`. -/
theorem deltaLog_def : deltaLog f hf = f.subst (log R) := rfl
/-- Constant term of `deltaLog f hf` is zero. -/
@[simp] theorem constantCoeff_deltaLog : constantCoeff (deltaLog f hf) = 0 := by
  rw [deltaLog_def, PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_eq_zero
    (by simpa [PowerSeries.constantCoeff_eq] using PowerSeries.constantCoeff_log) f
    (by simpa [PowerSeries.constantCoeff_eq] using hf.constantCoeff_eq_zero)]
/-- Linear coefficient of `deltaLog f hf` equals $f'(0)$. -/
@[simp] theorem coeff_one_deltaLog :
    PowerSeries.coeff 1 (deltaLog f hf) = PowerSeries.coeff 1 f := by
  rw [deltaLog_def, PowerSeries.coeff_one_subst PowerSeries.constantCoeff_log f,
    Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_one_log, mul_one]
/-- `deltaLog f hf` is a delta series. -/
theorem isDeltaSeries_deltaLog : IsDeltaSeries (deltaLog f hf) :=
  ⟨constantCoeff_deltaLog f hf, by rw [coeff_one_deltaLog]; exact hf.isUnit_coeff_one⟩

/-- Compositional inverse of $e^{\bar{f}(t)} - 1$ is $\log_{f(t)}(1 + t) = f(\log(1 + t))$. -/
@[simp] theorem deltaInv_deltaExpSubOne :
    deltaInv (deltaExpSubOne f hf) (isDeltaSeries_deltaExpSubOne f hf) = deltaLog f hf := by
  have hl := (isDeltaSeries_deltaLog f hf).hasSubst
  rw [deltaInv_eq_iff _ hl, deltaExpSubOne_def, PowerSeries.subst_sub hl, PowerSeries.subst_one,
    PowerSeries.subst_comp_subst_apply (hasSubst_deltaInv f hf) hl, deltaLog_def,
    ← PowerSeries.subst_comp_subst_apply hf.hasSubst HasSubst.log, subst_deltaInv_left f hf,
    PowerSeries.subst_X HasSubst.log, PowerSeries.subst_exp_log R, add_sub_cancel_left]

/-- Stirling number of the first kind associated with a delta series $f(t)$. -/
noncomputable def deltaStirlingFirst (n k : ℕ) : R :=
  algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) * PowerSeries.coeff n ((deltaLog f hf) ^ k)
/-- Definitional unfolding of `deltaStirlingFirst`. -/
theorem deltaStirlingFirst_def (n k : ℕ) : deltaStirlingFirst f hf n k =
    algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
      PowerSeries.coeff n ((deltaLog f hf) ^ k) := rfl

/-- Generating-function coefficient formula for $(\log_{f(t)}(1 + t))^k$. -/
theorem coeff_deltaLog_pow (n k : ℕ) : PowerSeries.coeff n ((deltaLog f hf) ^ k) =
    algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ)) * deltaStirlingFirst f hf n k := by
  rw [deltaStirlingFirst_def, ← mul_assoc, rat_div_mul_div_fac, one_mul]

/-- Associated Stirling numbers of the first kind vanish when $n < k$. -/
theorem deltaStirlingFirst_eq_zero_of_lt {n k : ℕ} (hnk : n < k) :
    deltaStirlingFirst f hf n k = 0 := by
  rw [deltaStirlingFirst_def, coeff_pow_lt (constantCoeff_deltaLog f hf) hnk, mul_zero]
/-- Base value $S_1(0, 0; f(t)) = 1$. -/
theorem deltaStirlingFirst_zero_zero : deltaStirlingFirst f hf 0 0 = 1 := by
  simp [deltaStirlingFirst_def]
/-- Boundary vanishing $S_1(n + 1, 0; f(t)) = 0$. -/
@[simp] theorem deltaStirlingFirst_succ_zero (n : ℕ) : deltaStirlingFirst f hf (n + 1) 0 = 0 := by
  simp [deltaStirlingFirst_def]
/-- Main-diagonal evaluation $S_1(n, n; f(t)) = (f'(0))^n$. -/
@[simp] theorem deltaStirlingFirst_self (n : ℕ) :
    deltaStirlingFirst f hf n n = (PowerSeries.coeff 1 f) ^ n := by
  rw [deltaStirlingFirst_def, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one,
    one_mul, coeff_pow_self (constantCoeff_deltaLog f hf) n, coeff_one_deltaLog]

/-- Linear coefficient expansion $[t^{n+1}] \log_{f(t)}(1 + t) = \frac{1}{(n+1)!} S_1(n+1, 1)$. -/
theorem coeff_deltaLog_succ (n : ℕ) : PowerSeries.coeff (n + 1) (deltaLog f hf) =
    algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * deltaStirlingFirst f hf (n + 1) 1 := by
  simpa [Nat.factorial_one, one_div] using coeff_deltaLog_pow f hf (n + 1) 1
end

/-- Ring homomorphisms preserve `deltaStirlingFirst`. -/
theorem map_deltaStirlingFirst {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S)
    (f : PowerSeries R) (hf : IsDeltaSeries f) (n k : ℕ) :
    φ (deltaStirlingFirst f hf n k) = deltaStirlingFirst (f.map φ) (hf.map φ) n k := by
  rw [deltaStirlingFirst_def, deltaStirlingFirst_def, map_mul, RingHom.map_rat_algebraMap,
    ← PowerSeries.coeff_map, map_pow, deltaLog_def, deltaLog_def, map_subst_ps _ HasSubst.log,
    PowerSeries.map_log]

/-! ### Polynomial basis expansions -/

section
variable (f : PowerSeries R) (hf : IsDeltaSeries f)

/-- Basis expansion $p_n(x) = \sum_{k=0}^{n} S_2(n, k; f(t)) (x)_k$ in $R[x]$. -/
theorem associatedPoly_eq_sum_deltaStirlingSecond (n : ℕ) : associatedPoly f hf n =
    ∑ k ∈ Finset.range (n + 1), deltaStirlingSecond f hf n k • descPochhammer R k := by
  let _ : Module ℚ≥0 (Polynomial R) := TauCeti.moduleNNRat
  let E : PowerSeries (Polynomial R) := PowerSeries.map Polynomial.C (deltaExpSubOne f hf)
  have hE0 : constantCoeff E = 0 := by
    dsimp [E]; rw [constantCoeff_map_ps, constantCoeff_deltaExpSubOne, map_zero]
  have hEs : HasSubst E := HasSubst.of_constantCoeff_zero' hE0
  have hlogE : (log (Polynomial R)).subst E = (deltaInv f hf).map Polynomial.C := by
    have hsub1 : HasSubst (deltaExpSubOne f hf) :=
      HasSubst.of_constantCoeff_zero' (constantCoeff_deltaExpSubOne f hf)
    rw [← PowerSeries.map_log (f := (Polynomial.C : R →+* Polynomial R)), ← map_subst_ps _ hsub1,
      show deltaExpSubOne f hf = (exp R - 1).subst (deltaInv f hf) by
        rw [deltaExpSubOne_def, PowerSeries.subst_sub (hasSubst_deltaInv f hf),
          PowerSeries.subst_one],
      ← PowerSeries.subst_comp_subst_apply HasSubst.exp_sub_one (hasSubst_deltaInv f hf),
      PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X (hasSubst_deltaInv f hf)]
  have hgen : (exp (Polynomial R)).subst
        (PowerSeries.C Polynomial.X * (deltaInv f hf).map Polynomial.C) =
      (PowerSeries.binomialSeries (Polynomial R) (Polynomial.X : Polynomial R)).subst E := by
    rw [← PowerSeries.subst_exp_C_mul_log (Polynomial.X : Polynomial R),
      PowerSeries.subst_comp_subst_apply HasSubst.log.mul_right hEs, PowerSeries.subst_mul hEs,
      PowerSeries.subst_C, hlogE]; rfl
  have hcoeff := congrArg (PowerSeries.coeff n) hgen
  rw [coeff_subst_binomialSeries_eq E hE0 n] at hcoeff
  have hrhs : ∑ k ∈ Finset.range (n + 1),
        (algebraMap ℚ (Polynomial R) (1 / (k.factorial : ℚ)) * descPochhammer R k) •
          PowerSeries.coeff n (E ^ k) = algebraMap ℚ R ((n.factorial : ℚ)⁻¹) •
        ∑ k ∈ Finset.range (n + 1), deltaStirlingSecond f hf n k • descPochhammer R k := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← map_pow (PowerSeries.map (Polynomial.C : R →+* Polynomial R)) _ k,
      PowerSeries.coeff_map, deltaExpSubOne_def, coeff_exp_deltaInv_sub_one_pow,
      poly_rat_inv_mul_div_smul]
  rw [hrhs] at hcoeff
  have hhm := congrArg (algebraMap ℚ R (n.factorial : ℚ) • ·) hcoeff
  rwa [← associatedPoly_def, smul_smul, mul_comm, rat_inv_mul_fac, one_smul] at hhm

/-- Pointwise evaluation $p_n(x) = \sum_{k=0}^{n} S_2(n, k; f(t)) (x)_k$ in $R$. -/
theorem eval_associatedPoly_eq_sum_deltaStirlingSecond (n : ℕ) (x : R) :
    (associatedPoly f hf n).eval x =
      ∑ k ∈ Finset.range (n + 1), deltaStirlingSecond f hf n k * (descPochhammer R k).eval x := by
  rw [associatedPoly_eq_sum_deltaStirlingSecond]; simp [Polynomial.eval_finsetSum, smul_eq_mul]

/-- Inverse basis expansion $(x)_n = \sum_{k=0}^{n} S_1(n, k; f(t)) p_k(x)$ in $R[x]$. -/
theorem descPochhammer_eq_sum_deltaStirlingFirst (n : ℕ) : descPochhammer R n =
    ∑ k ∈ Finset.range (n + 1), deltaStirlingFirst f hf n k • associatedPoly f hf k := by
  let _ : Module ℚ≥0 (Polynomial R) := TauCeti.moduleNNRat
  let L : PowerSeries (Polynomial R) := PowerSeries.map Polynomial.C (deltaLog f hf)
  have hL0 : constantCoeff L = 0 := by
    dsimp [L]; rw [constantCoeff_map_ps, constantCoeff_deltaLog f hf, map_zero]
  have hLs : HasSubst L := HasSubst.of_constantCoeff_zero' hL0
  let G : PowerSeries (Polynomial R) :=
    PowerSeries.C Polynomial.X * (deltaInv f hf).map Polynomial.C
  have hGs : HasSubst G := HasSubst.of_constantCoeff_zero' (by simp [G])
  have hinvL : subst L ((deltaInv f hf).map (Polynomial.C : R →+* Polynomial R)) =
      log (Polynomial R) := by
    dsimp only [L]
    rw [← map_subst_ps _ (isDeltaSeries_deltaLog f hf).hasSubst, deltaLog_def,
      ← PowerSeries.subst_comp_subst_apply hf.hasSubst HasSubst.log, subst_deltaInv_left f hf,
      PowerSeries.subst_X HasSubst.log, PowerSeries.map_log]
  have hgen : subst L ((exp (Polynomial R)).subst G) =
      PowerSeries.binomialSeries (Polynomial R) (Polynomial.X : Polynomial R) := by
    rw [PowerSeries.subst_comp_subst_apply hGs hLs, PowerSeries.subst_mul hLs,
      PowerSeries.subst_C, hinvL]; exact PowerSeries.subst_exp_C_mul_log Polynomial.X
  have hcoeff := congrArg (PowerSeries.coeff n) hgen
  rw [PowerSeries.coeff_subst_eq_sum_range _ hL0 n,
    PowerSeries.coeff_binomialSeries_eq_descPochhammer, eval_descPochhammer_X_eq] at hcoeff
  have hlhs : ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k ((exp (Polynomial R)).subst G) • PowerSeries.coeff n (L ^ k) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) •
        ∑ k ∈ Finset.range (n + 1), deltaStirlingFirst f hf n k • associatedPoly f hf k := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hck : PowerSeries.coeff k ((exp (Polynomial R)).subst G) =
        algebraMap ℚ (Polynomial R) (1 / (k.factorial : ℚ)) * associatedPoly f hf k := by
      rw [associatedPoly_def, show algebraMap ℚ (Polynomial R) (1 / (k.factorial : ℚ)) =
          Polynomial.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) from by rw [one_div]; rfl,
        ← Polynomial.smul_eq_C_mul, smul_smul, rat_inv_mul_fac, one_smul]
    rw [hck, ← map_pow (PowerSeries.map (Polynomial.C : R →+* Polynomial R)) _ k,
      PowerSeries.coeff_map, coeff_deltaLog_pow, poly_rat_inv_mul_div_smul]
  rw [hlhs] at hcoeff
  have hhm := congrArg (algebraMap ℚ R (n.factorial : ℚ) • ·) hcoeff
  rw [smul_smul, mul_comm, rat_inv_mul_fac, one_smul, rat_fac_smul_inv_mul] at hhm
  exact hhm.symm

/-- Pointwise evaluation $(x)_n = \sum_{k=0}^{n} S_1(n, k; f(t)) p_k(x)$ in $R$. -/
theorem eval_descPochhammer_eq_sum_deltaStirlingFirst (n : ℕ) (x : R) :
    (descPochhammer R n).eval x =
      ∑ k ∈ Finset.range (n + 1), deltaStirlingFirst f hf n k * (associatedPoly f hf k).eval x := by
  rw [descPochhammer_eq_sum_deltaStirlingFirst f hf n]
  simp [Polynomial.eval_finsetSum, smul_eq_mul]
end
end StirlingAndLog

end Papers.arxiv_2602_00467
