module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "A full $p^{4r}$
   supercongruence tower for a level-three symmetric-cube hypergeometric sequence",
   arXiv:2606.15462, https://arxiv.org/abs/2606.15462. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15462.Defs
public import Papers.arxiv_2606_15462.ModularParam
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Normalized

import PaperLib.AlgebraicGeometry.ModularCurve.CongruenceIndex
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Papers.arxiv_2606_15462.CuspExpansion
import Papers.arxiv_2606_15462.CuspForms
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Weight-Five Eisenstein Identification and Lagrange–Buermann Coefficient Extraction

This module identifies the logarithmic derivative `C(τ) = Θ(τ) D t(τ) / t(τ)` with
`3 E_{5, χ₀, χ₃}(τ)`, proves the Lagrange–Buermann coefficient extraction formula
`B_m = CT_q(C(q) / t(q)^m)`, deduces integrality `B_m, A_m ∈ ℤ`, and establishes the elementary
`p^{4r}` supercongruence for the coefficients of `C(q)`.

## Main results

* `Papers.«arxiv-2606.15462».formC_eq_three_mul_eisenstein5Chi0Chi3`:
  `C(τ) = 3 E_{5, χ₀, χ₃}(τ)` for all `τ ∈ ℍ`.
* `Papers.«arxiv-2606.15462».cLaurent_eq_cSeries`: formal Laurent equality `cLaurent ℚ = cSeries`.
* `Papers.«arxiv-2606.15462».lagrange_buermann_coeff`: `CT_q(C(q) / t(q)^m) = B_m`.
* `Papers.«arxiv-2606.15462».altHypergeomCubeCoeff_isInt`,
  `Papers.«arxiv-2606.15462».hypergeomCubeCoeff_isInt`: integrality `B_m, A_m ∈ ℤ`.
* `Papers.«arxiv-2606.15462».eisensteinCoeff_congr_tower`: divisibility
  `p^{4r} ∣ c_{m p^r} - c_{m p^{r-1}}` for primes `p ≥ 5` and `m, r ≥ 1`.

## Source correspondence

* Section 2 (`prop:C-eis`) and Section 3 (`prop:LB`, `cor:integrality`, `rem:eis-tower`)
  (`a395287_full_p4r_tower_arxiv_v1_3.tex`, `arXiv:2606.15462`).
-/

public section

open Complex UpperHalfPlane HahnSeries PowerSeries Filter
open scoped Manifold MatrixGroups ModularForm LaurentSeries Topology ArithmeticFunction

namespace Papers.arxiv_2606_15462

/-! ### 1. Normalized Eisenstein Series `E_{5, χ₀, χ₃}` and `C = 3 E_{5, χ₀, χ₃}` -/

/-- The normalized weight-five Eisenstein series `E_{5, χ₀, χ₃}` on `Γ₀(3)`. -/
noncomputable def eisenstein5Chi0Chi3 (τ : ℍ) : ℂ :=
  TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF
    (1 : DirichletCharacter ℂ 1) chi3 (by decide : (3 : ℤ) ≤ 5) (by decide : 1 * 3 ∣ 3) τ

/-- Unfolded definition of `eisenstein5Chi0Chi3`. -/
theorem eisenstein5Chi0Chi3_def (τ : ℍ) :
    eisenstein5Chi0Chi3 τ =
      TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF
        (1 : DirichletCharacter ℂ 1) chi3 (by decide : (3 : ℤ) ≤ 5) (by decide : 1 * 3 ∣ 3) τ := by
  rw [eisenstein5Chi0Chi3]

/-- The integral `q`-series `C(q) = 1 + 3 ∑_{n ≥ 1} (∑_{d ∣ n} χ₃(d) d⁴) q^n ∈ ℤ⟦X⟧`. -/
noncomputable def cSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 1 else 3 * ∑ d ∈ n.divisors, chi3Int d * (d : ℤ) ^ 4

/-- Constant term `cSeries.coeff 0 = 1`. -/
@[simp]
theorem cSeries_coeff_zero : cSeries.coeff 0 = 1 := by
  simp [cSeries]

/-- Positive coefficients `cSeries.coeff n = 3 ∑_{d ∣ n} χ₃(d) d⁴` for `n ≥ 1`. -/
theorem cSeries_coeff_pos {n : ℕ} (hn : 1 ≤ n) :
    cSeries.coeff n = 3 * ∑ d ∈ n.divisors, chi3Int d * (d : ℤ) ^ 4 := by
  have hn0 : n ≠ 0 := by omega
  simp [cSeries, hn0]

private theorem chi3_isPrimitive : chi3.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (DirichletCharacter.conductor_dvd_level chi3)
    with h1 | h3
  · exfalso
    have htriv : chi3 = 1 := (DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h1
    have hval := congrFun (congrArg DFunLike.coe htriv) (-1 : ZMod 3)
    rw [MulChar.one_apply isUnit_one.neg, chi3_neg_one] at hval
    norm_num at hval
  · exact h3

private theorem chi3_inv_eq_self : chi3⁻¹ = chi3 := by
  ext a
  have ha : a = 1 ∨ a = -1 := by
    have h0 : (a : ZMod 3) ≠ 0 := a.ne_zero
    have hlt : (a : ZMod 3).val < 3 := ZMod.val_lt _
    have hne : (a : ZMod 3).val ≠ 0 := fun h ↦ h0 ((ZMod.val_eq_zero _).mp h)
    have hv : (a : ZMod 3).val = 1 ∨ (a : ZMod 3).val = 2 := by omega
    rcases hv with h | h
    · left; apply Units.ext
      rw [← ZMod.natCast_zmod_val (a : ZMod 3), h, Units.val_one, Nat.cast_one]
    · right; apply Units.ext
      rw [← ZMod.natCast_zmod_val (a : ZMod 3), h, Units.val_neg, Units.val_one]; decide
  rw [MulChar.inv_apply']
  rcases ha with rfl | rfl <;> simp

private theorem qExpansion_eisenstein5Chi0Chi3_pos {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 eisenstein5Chi0Chi3).coeff n =
      ∑ d ∈ n.divisors, (chi3Int d : ℂ) * (d : ℂ) ^ 4 := by
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * chi3 (-1) = (-1 : ℂ) ^ (5 : ℤ) := by
    simp only [chi3_neg_one]; norm_num
  have hcoeff := TauCeti.EisensteinSeries.qExpansion_normalizedCharEisensteinSeriesMF_coeff
    (1 : DirichletCharacter ℂ 1) chi3 (by decide : (3 : ℤ) ≤ 5) (by decide : 1 * 3 ∣ 3)
    hpar chi3_isPrimitive hn
  change (qExpansion 1 (TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF
    (1 : DirichletCharacter ℂ 1) chi3 (by decide : (3 : ℤ) ≤ 5)
    (by decide : 1 * 3 ∣ 3))).coeff n = _
  rw [hcoeff, DirichletCharacter.twistedDivisorSum_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp [chi3_natCast]

private theorem exp_two_pi_i_div_three :
    Complex.exp (2 * Real.pi * Complex.I / 3) = -1 / 2 + Complex.I * Real.sqrt 3 / 2 ∧
      Complex.exp (4 * Real.pi * Complex.I / 3) = -1 / 2 - Complex.I * Real.sqrt 3 / 2 := by
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc1 : Complex.exp (2 * Real.pi * Complex.I / 3) = -1 / 2 + Complex.I * Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hcos, hsin]
    push_cast; ring
  have hc2 : Complex.exp (4 * Real.pi * Complex.I / 3) = -1 / 2 - Complex.I * Real.sqrt 3 / 2 := by
    have h4 : 4 * (Real.pi : ℂ) * Complex.I / 3 =
        2 * Real.pi * Complex.I + (-((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h4, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, Complex.exp_mul_I,
      show -((2 * Real.pi / 3 : ℝ) : ℂ) = ((-(2 * Real.pi / 3) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hcos, hsin]
    push_cast; ring
  exact ⟨hc1, hc2⟩

private theorem gaussSum_chi3_stdAddChar :
    gaussSum chi3 ZMod.stdAddChar = Complex.I * Real.sqrt 3 := by
  rw [gaussSum, show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [MulChar.map_zero, zero_mul, zero_add]
  have h1 : chi3 (1 : ZMod 3) = 1 := map_one _
  have h2 : chi3 (2 : ZMod 3) = -1 := by
    have : (2 : ZMod 3) = (-1 : ZMod 3) := by decide
    rw [this, chi3_neg_one]
  have he1 : ZMod.stdAddChar (1 : ZMod 3) = Complex.exp (2 * Real.pi * Complex.I / 3) := by
    rw [show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) from rfl, ZMod.stdAddChar_coe]
    push_cast; ring_nf
  have he2 : ZMod.stdAddChar (2 : ZMod 3) = Complex.exp (4 * Real.pi * Complex.I / 3) := by
    rw [show (2 : ZMod 3) = ((2 : ℤ) : ZMod 3) from rfl, ZMod.stdAddChar_coe]
    push_cast; ring_nf
  rw [h1, h2, one_mul, neg_one_mul, he1, he2,
    exp_two_pi_i_div_three.1, exp_two_pi_i_div_three.2]
  ring

private theorem cexp_chi3_diff (n : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I * (1 / 3 : ℝ) * n) -
      Complex.exp (2 * Real.pi * Complex.I * (-1 / 3 : ℝ) * n)) / (2 * Complex.I) =
      (Real.sqrt 3 / 2 : ℂ) * (chi3Int n : ℂ) := by
  obtain ⟨q, hq⟩ : ∃ q, n = 3 * q + n % 3 := ⟨n / 3, (Nat.div_add_mod n 3).symm⟩
  rw [← chi3Int_mod_three]
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · rw [hq, h0]; push_cast
    have hchi : chi3Int ((3 * (q : ℤ) + 0) % 3) = 0 := by
      rw [show (3 * (q : ℤ) + 0) % 3 = 0 by omega, chi3Int_zero]
    rw [hchi]; push_cast
    have he1 : 2 * (Real.pi : ℂ) * Complex.I * (1 / 3) * (3 * (q : ℂ) + 0) =
        (q : ℂ) * (2 * Real.pi * Complex.I) := by ring
    have he2 : 2 * (Real.pi : ℂ) * Complex.I * (-1 / 3) * (3 * (q : ℂ) + 0) =
        ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [he1, he2, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow,
      Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div, mul_zero]
  · rw [hq, h1]; push_cast
    have hchi : chi3Int ((3 * (q : ℤ) + 1) % 3) = 1 := by
      rw [show (3 * (q : ℤ) + 1) % 3 = 1 by omega, chi3Int_one]
    rw [hchi]; push_cast
    have he1 : 2 * (Real.pi : ℂ) * Complex.I * (1 / 3) * (3 * (q : ℂ) + 1) =
        (q : ℂ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I / 3 := by ring
    have he2 : 2 * (Real.pi : ℂ) * Complex.I * (-1 / 3) * (3 * (q : ℂ) + 1) =
        ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (4 * Real.pi * Complex.I / 3 - 2 * Real.pi * Complex.I) := by push_cast; ring
    have he2' : Complex.exp (4 * (Real.pi : ℂ) * Complex.I / 3 - 2 * Real.pi * Complex.I) =
        Complex.exp (4 * Real.pi * Complex.I / 3) := by
      rw [sub_eq_add_neg, Complex.exp_add,
        show -(2 * (Real.pi : ℂ) * Complex.I) = ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [he1, he2, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul,
      Complex.exp_two_pi_mul_I, one_pow, one_mul, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      he2', exp_two_pi_i_div_three.1, exp_two_pi_i_div_three.2]
    field_simp [Complex.I_ne_zero]; ring
  · rw [hq, h2]; push_cast
    have hchi : chi3Int ((3 * (q : ℤ) + 2) % 3) = -1 := by
      rw [show (3 * (q : ℤ) + 2) % 3 = 2 by omega, chi3Int_two]
    rw [hchi]; push_cast
    have he1 : 2 * (Real.pi : ℂ) * Complex.I * (1 / 3) * (3 * (q : ℂ) + 2) =
        (q : ℂ) * (2 * Real.pi * Complex.I) + 4 * Real.pi * Complex.I / 3 := by ring
    have he2 : 2 * (Real.pi : ℂ) * Complex.I * (-1 / 3) * (3 * (q : ℂ) + 2) =
        ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (2 * Real.pi * Complex.I / 3 - 2 * Real.pi * Complex.I) := by push_cast; ring
    have he2' : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3 - 2 * Real.pi * Complex.I) =
        Complex.exp (2 * Real.pi * Complex.I / 3) := by
      rw [sub_eq_add_neg, Complex.exp_add,
        show -(2 * (Real.pi : ℂ) * Complex.I) = ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [he1, he2, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul,
      Complex.exp_two_pi_mul_I, one_pow, one_mul, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      he2', exp_two_pi_i_div_three.1, exp_two_pi_i_div_three.2]
    field_simp [Complex.I_ne_zero]; ring

private theorem sinZeta_one_third_five :
    HurwitzZeta.sinZeta (1 / 3 : ℝ) 5 = 2 * (Real.pi : ℂ) ^ 5 / 729 := by
  have h := HurwitzZeta.sinZeta_two_mul_nat_add_one (k := 2) (by decide)
    (by norm_num : (1 / 3 : ℝ) ∈ Set.Icc 0 1)
  have hrat : (Polynomial.bernoulli 5).eval (1 / 3 : ℚ) = -5 / 243 := by
    have hb3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
    have hb4 : _root_.bernoulli 4 = -1 / 30 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]
    have hb5 : _root_.bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
    have hc : (5 : ℕ).choose 0 = 1 ∧ (5 : ℕ).choose 1 = 5 ∧ (5 : ℕ).choose 2 = 10 ∧
        (5 : ℕ).choose 3 = 10 ∧ (5 : ℕ).choose 4 = 5 ∧ (5 : ℕ).choose 5 = 1 := by decide
    simp only [Polynomial.bernoulli_def, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
      show 5 - 1 = 4 from rfl, show 5 - 2 = 3 from rfl, show 5 - 3 = 2 from rfl,
      show 5 - 4 = 1 from rfl, show 5 - 5 = 0 from rfl,
      hb3, hb4, hb5, bernoulli_zero, bernoulli_one, bernoulli_two,
      hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
    norm_num
  have heval : ((Polynomial.bernoulli 5).map (algebraMap ℚ ℂ)).eval ((1 / 3 : ℝ) : ℂ) =
      (-5 / 243 : ℂ) := by
    rw [show ((1 / 3 : ℝ) : ℂ) = algebraMap ℚ ℂ (1 / 3 : ℚ) by norm_num,
      Polynomial.eval_map, Polynomial.eval₂_hom, hrat]
    norm_num
  have hfac5 : Nat.factorial (2 * 2 + 1) = 120 := by decide
  rw [show 2 * 2 + 1 = 5 from rfl, hfac5] at h
  rw [show (2 : ℂ) * ↑(2 : ℕ) + 1 = 5 by norm_num] at h
  rw [h, heval]
  push_cast; ring

private theorem hasSum_chi3_nat_div_pow_five :
    HasSum (fun n : ℕ ↦ (chi3Int n : ℂ) / (n : ℂ) ^ 5)
      (4 * (Real.pi : ℂ) ^ 5 / (729 * Real.sqrt 3)) := by
  have hexp1 := HurwitzZeta.hasSum_expZeta_of_one_lt_re (1 / 3 : ℝ) (by norm_num : 1 < (5 : ℂ).re)
  have hexp2 := HurwitzZeta.hasSum_expZeta_of_one_lt_re (-1 / 3 : ℝ) (by norm_num : 1 < (5 : ℂ).re)
  have hsin_has : HasSum (fun n : ℕ ↦ (Real.sqrt 3 / 2 : ℂ) * (chi3Int n : ℂ) / (n : ℂ) ^ 5)
      (HurwitzZeta.sinZeta (1 / 3 : ℝ) 5) := by
    have hdiff := (hexp1.sub hexp2).div_const (2 * Complex.I)
    have hneg : ((-1 / 3 : ℝ) : UnitAddCircle) = -((1 / 3 : ℝ) : UnitAddCircle) := by
      rw [neg_div, AddCircle.coe_neg]
    rw [hneg, ← HurwitzZeta.sinZeta_eq] at hdiff
    have hfn :
        (fun n : ℕ ↦ (Complex.exp (2 * Real.pi * Complex.I * (1 / 3 : ℝ) * n) / (n : ℂ) ^ 5 -
          Complex.exp (2 * Real.pi * Complex.I * (-1 / 3 : ℝ) * n) / (n : ℂ) ^ 5) /
          (2 * Complex.I)) =
        fun n : ℕ ↦ (Real.sqrt 3 / 2 : ℂ) * (chi3Int n : ℂ) / (n : ℂ) ^ 5 := by
      ext n
      rw [div_sub_div_same, div_div, mul_comm ((n : ℂ) ^ 5), ← div_div, cexp_chi3_diff]
    have h5 : (5 : ℂ) = ((5 : ℕ) : ℂ) := by norm_num
    simpa only [h5, Complex.cpow_natCast, hfn] using hdiff
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hmul := hsin_has.mul_left (2 / (Real.sqrt 3 : ℂ))
  rw [sinZeta_one_third_five] at hmul
  have hfn :
      (fun n : ℕ ↦ (2 / (Real.sqrt 3 : ℂ)) *
        ((Real.sqrt 3 / 2 : ℂ) * (chi3Int n : ℂ) / (n : ℂ) ^ 5)) =
      fun n : ℕ ↦ (chi3Int n : ℂ) / (n : ℂ) ^ 5 := by
    ext n; field_simp [hs3]
  have hval : (2 / (Real.sqrt 3 : ℂ)) * (2 * (Real.pi : ℂ) ^ 5 / 729) =
      4 * (Real.pi : ℂ) ^ 5 / (729 * Real.sqrt 3) := by ring
  rwa [hfn, hval] at hmul

private lemma chi3Int_neg (n : ℤ) : chi3Int (-n) = -chi3Int n := by
  simp only [chi3Int_def]
  split_ifs <;> omega

private theorem tsum_chi3_int_zpow_neg_five :
    (∑' d : ℤ, chi3 (d : ZMod 3) * (d : ℂ) ^ (-5 : ℤ)) =
      8 * (Real.pi : ℂ) ^ 5 / (729 * Real.sqrt 3) := by
  have hnat := hasSum_chi3_nat_div_pow_five
  have h1 : HasSum (fun n : ℕ ↦ chi3 ((n : ℤ) : ZMod 3) * ((n : ℤ) : ℂ) ^ (-5 : ℤ))
      (4 * (Real.pi : ℂ) ^ 5 / (729 * Real.sqrt 3)) := by
    have hfn : (fun n : ℕ ↦ (chi3Int n : ℂ) / (n : ℂ) ^ 5) =
        fun n : ℕ ↦ chi3 ((n : ℤ) : ZMod 3) * ((n : ℤ) : ℂ) ^ (-5 : ℤ) := by
      ext n
      rw [chi3_intCast, zpow_neg, show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast,
        Int.cast_natCast, div_eq_mul_inv]
    rwa [← hfn]
  have h2 : HasSum (fun n : ℕ ↦ chi3 (Int.negSucc n : ZMod 3) * (Int.negSucc n : ℂ) ^ (-5 : ℤ))
      (4 * (Real.pi : ℂ) ^ 5 / (729 * Real.sqrt 3)) := by
    have hshift : HasSum (fun m : ℕ ↦ (chi3Int (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ) ^ 5)
        (4 * (Real.pi : ℂ) ^ 5 / (729 * Real.sqrt 3)) := by
      have hdrop := (hasSum_nat_add_iff' 1).mpr hnat
      simpa [Finset.sum_range_one] using hdrop
    have hfn : (fun m : ℕ ↦ (chi3Int (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ) ^ 5) =
        fun n : ℕ ↦ chi3 (Int.negSucc n : ZMod 3) * (Int.negSucc n : ℂ) ^ (-5 : ℤ) := by
      ext n
      rw [Int.negSucc_eq, chi3_intCast, chi3Int_neg, Int.cast_neg, Int.cast_neg,
        Int.cast_add, Int.cast_natCast, Int.cast_one, zpow_neg,
        show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast,
        show (-(((n : ℂ) + 1))) ^ 5 = -(((n : ℂ) + 1) ^ 5) by ring, inv_neg, div_eq_mul_inv]
      push_cast; ring
    rwa [← hfn]
  have hsum_elim : HasSum
      ((fun d : ℤ ↦ chi3 (d : ZMod 3) * (d : ℂ) ^ (-5 : ℤ)) ∘ Equiv.intEquivNatSumNat.symm)
      (4 * (Real.pi : ℂ) ^ 5 / (729 * Real.sqrt 3) +
        4 * (Real.pi : ℂ) ^ 5 / (729 * Real.sqrt 3)) :=
    HasSum.sum
      (f := (fun d : ℤ ↦ chi3 (d : ZMod 3) * (d : ℂ) ^ (-5 : ℤ)) ∘ Equiv.intEquivNatSumNat.symm)
      h1 h2
  rw [(Equiv.intEquivNatSumNat.symm.hasSum_iff.mp hsum_elim).tsum_eq]
  ring

private theorem qExpansion_eisenstein5Chi0Chi3_zero :
    (qExpansion 1 eisenstein5Chi0Chi3).coeff 0 = 1 / 3 := by
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * chi3 (-1) = (-1 : ℂ) ^ (5 : ℕ) := by
    simp only [chi3_neg_one]; norm_num
  have hdef := TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF_def
    (1 : DirichletCharacter ℂ 1) chi3 (by decide : (3 : ℤ) ≤ 5) (by decide : 1 * 3 ∣ 3)
  change (qExpansion 1 (TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF
    (1 : DirichletCharacter ℂ 1) chi3 (by decide : (3 : ℤ) ≤ 5)
    (by decide : 1 * 3 ∣ 3))).coeff 0 = _
  rw [hdef, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map 3),
    PowerSeries.coeff_smul,
    TauCeti.EisensteinSeries.qExpansion_charEisensteinSeriesMF_coeff
      (1 : DirichletCharacter ℂ 1) chi3 (by decide : (3 : ℤ) ≤ 5) (by decide : 1 * 3 ∣ 3)
      hpar 0]
  have h1_0 : (1 : DirichletCharacter ℂ 1) 0 = 1 := by
    rw [Subsingleton.elim (0 : ZMod 1) 1, map_one]
  simp only [↓reduceIte, chi3_inv_eq_self, gaussSum_chi3_stdAddChar, smul_eq_mul]
  rw [h1_0, one_mul]
  change (2 * (-2 * (Real.pi : ℂ) * Complex.I) ^ 5 /
    (((5 - 1).factorial : ℂ) * (3 : ℂ) ^ 5) * (Complex.I * Real.sqrt 3))⁻¹ *
      (∑' d : ℤ, chi3 (d : ZMod 3) * (d : ℂ) ^ (-5 : ℤ)) = 1 / 3
  rw [tsum_chi3_int_zpow_neg_five]
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI5 : Complex.I ^ 5 = Complex.I := by
    calc Complex.I ^ 5 = (Complex.I ^ 2) ^ 2 * Complex.I := by ring
      _ = Complex.I := by rw [hI2]; ring
  have hneg2 : (-2 * (Real.pi : ℂ) * Complex.I) ^ 5 = -32 * (Real.pi : ℂ) ^ 5 * Complex.I := by
    calc (-2 * (Real.pi : ℂ) * Complex.I) ^ 5 = -32 * (Real.pi : ℂ) ^ 5 * Complex.I ^ 5 := by ring
      _ = -32 * (Real.pi : ℂ) ^ 5 * Complex.I := by rw [hI5]
  rw [hneg2]
  norm_num [Nat.factorial]
  field_simp [hpi, hI, hs3]
  rw [hsq3]; norm_num

private theorem formCMF_isHolomorphic : formCMF.IsHolomorphic := by
  rw [WeaklyHolomorphicModularFormGamma0ThreeChi3.isHolomorphic_def]
  refine ⟨fun n hn ↦ ?_, formCMF_isHolomorphicAtZero⟩
  rw [formCMF_qExpansionInfty]
  exact coeff_cLaurent_of_lt_zero ℂ hn

private noncomputable def formCMF1 : ModularForm gamma1Three 5 :=
  toModularFormGamma1Five formCMF formCMF_isHolomorphic

private noncomputable def eisenstein5Chi0Chi3MF1 : ModularForm gamma1Three 5 :=
  TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF
    (1 : DirichletCharacter ℂ 1) chi3 (by decide : (3 : ℤ) ≤ 5) (by decide : 1 * 3 ∣ 3)

private theorem qExpansion_formC_eq :
    qExpansion 1 formC =
      (thetaSeriesQ.map (Int.castRingHom ℚ) * uSeriesQ).map (algebraMap ℚ ℂ) := by
  have hform : formC = weightThreeTheta * ⇑uMF :=
    funext fun z ↦ by rw [formC_def, normalizedDeriv_hauptmodulT_div]; rfl
  have hau : AnalyticAt ℂ (cuspFunction 1 ⇑uMF) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero uMF one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 3)
  have hθm : thetaSeriesQ.map (Int.castRingHom ℂ) =
      (thetaSeriesQ.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    ext n; simp
  rw [hform, UpperHalfPlane.qExpansion_mul analyticAt_cuspFunction_theta hau,
    qExpansion_thetaSeriesQ_eq, qExpansion_uMF_eq, hθm, ← map_mul]

private lemma uSeriesQ_coeff_initial :
    uSeriesQ.coeff 0 = 1 ∧ uSeriesQ.coeff 1 = 12 ∧
      uSeriesQ.coeff 2 = 36 ∧ uSeriesQ.coeff 3 = 12 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [uSeriesQ_def, PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
      smul_eq_mul, coeff_e2_1SeriesQ, e2_3SeriesQ_coeff]; norm_num
  · rw [uSeriesQ_def, PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
      smul_eq_mul, coeff_e2_1SeriesQ, e2_3SeriesQ_coeff]
    simp [ArithmeticFunction.sigma_apply]; norm_num
  · rw [uSeriesQ_def, PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
      smul_eq_mul, coeff_e2_1SeriesQ, e2_3SeriesQ_coeff]
    simp [ArithmeticFunction.sigma_apply, show (2 : ℕ).divisors = {1, 2} from by decide]
    norm_num
  · rw [uSeriesQ_def, PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
      smul_eq_mul, coeff_e2_1SeriesQ, e2_3SeriesQ_coeff]
    simp [ArithmeticFunction.sigma_apply, show (3 : ℕ).divisors = {1, 3} from by decide]
    norm_num

/-- **Proposition (Eisenstein identity)**: `C(τ) = 3 E_{5, χ₀, χ₃}(τ)` for all `τ ∈ ℍ`. -/
theorem formC_eq_three_mul_eisenstein5Chi0Chi3 (τ : ℍ) :
    formC τ = 3 * eisenstein5Chi0Chi3 τ := by
  have hmf : formCMF1 = (3 : ℂ) • eisenstein5Chi0Chi3MF1 := by
    refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
    have hcard : Nat.card (𝒮ℒ ⧸ gamma1Three.subgroupOf 𝒮ℒ) = 8 := by
      rw [← Subgroup.index_eq_card, ← Subgroup.relIndex,
        MonoidHom.range_eq_map (Matrix.SpecialLinearGroup.mapGL ℝ), ← Subgroup.relIndex_comap,
        Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective,
        Subgroup.relIndex_top_right,
        CongruenceSubgroup.Gamma1_prime_index (by decide : Nat.Prime 3)]
      norm_num
    have hw : gamma1Three.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma1 3
    rw [hcard] at hi
    rw [hw]
    have hi3 : i ≤ 3 := by omega
    have h1 : (1 : ℝ) ∈ gamma1Three.strictPeriods := TauCeti.one_mem_strictPeriods_Gamma1_map 3
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h1, PowerSeries.coeff_smul,
      smul_eq_mul]
    have hcoeC : (⇑formCMF1 : ℍ → ℂ) = formC := funext fun z ↦ by
      rw [formCMF1, toModularFormGamma1Five_apply, formCMF_apply]
    have hcoeE : (⇑eisenstein5Chi0Chi3MF1 : ℍ → ℂ) = eisenstein5Chi0Chi3 := funext fun z ↦
      (eisenstein5Chi0Chi3_def z).symm
    rw [hcoeC, hcoeE, qExpansion_formC_eq, PowerSeries.coeff_map]
    obtain ⟨hθ0, hθ1, hθ2, hθ3⟩ := thetaSeriesQ_coeff_initial
    obtain ⟨hu0, hu1, hu2, hu3⟩ := uSeriesQ_coeff_initial
    interval_cases i
    · rw [qExpansion_eisenstein5Chi0Chi3_zero, PowerSeries.coeff_mul,
        show (Finset.HasAntidiagonal.antidiagonal 0 : Finset (ℕ × ℕ)) = {(0, 0)} from by decide,
        Finset.sum_singleton, PowerSeries.coeff_map]
      simp [hθ0, hu0]
    · rw [qExpansion_eisenstein5Chi0Chi3_pos one_ne_zero, PowerSeries.coeff_mul,
        show (Finset.HasAntidiagonal.antidiagonal 1 : Finset (ℕ × ℕ)) =
          {(0, 1), (1, 0)} from by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton,
        PowerSeries.coeff_map, PowerSeries.coeff_map,
        show (1 : ℕ).divisors = {1} from by decide, Finset.sum_singleton]
      simp [hθ0, hθ1, hu0, hu1, chi3Int_def]; norm_num
    · rw [qExpansion_eisenstein5Chi0Chi3_pos (by decide), PowerSeries.coeff_mul,
        show (Finset.HasAntidiagonal.antidiagonal 2 : Finset (ℕ × ℕ)) =
          {(0, 2), (1, 1), (2, 0)} from by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map,
        show (2 : ℕ).divisors = {1, 2} from by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [hθ0, hθ1, hθ2, hu0, hu1, hu2, chi3Int_def]; norm_num
    · rw [qExpansion_eisenstein5Chi0Chi3_pos (by decide), PowerSeries.coeff_mul,
        show (Finset.HasAntidiagonal.antidiagonal 3 : Finset (ℕ × ℕ)) =
          {(0, 3), (1, 2), (2, 1), (3, 0)} from by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton,
        PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map,
        show (3 : ℕ).divisors = {1, 3} from by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [hθ0, hθ1, hθ2, hθ3, hu0, hu1, hu2, hu3, chi3Int_def]; norm_num
  have hval := congrFun (congrArg DFunLike.coe hmf) τ
  simpa [formCMF1, eisenstein5Chi0Chi3MF1, eisenstein5Chi0Chi3] using hval

private theorem laurentD_ofPowerSeries {R : Type*} [CommRing R] (P : PowerSeries R) :
    laurentD R ((P : PowerSeries R) : R⸨X⸩) = ((psD P : PowerSeries R) : R⸨X⸩) := by
  ext n
  rw [coeff_laurentD]
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    rw [coeff_ofPowerSeries_natCast, coeff_ofPowerSeries_natCast, coeff_psD,
      zsmul_eq_mul, Int.cast_natCast]
  · rw [coeff_ofPowerSeries_of_lt_zero R _ (not_le.mp hn),
      coeff_ofPowerSeries_of_lt_zero R _ (not_le.mp hn), smul_zero]

/-- Agreement of the formal Laurent series `cLaurent ℚ` with `cSeries`. -/
theorem cLaurent_eq_cSeries :
    cLaurent ℚ = ((cSeries.map (Int.castRingHom ℚ) : PowerSeries ℚ) : ℚ⸨X⸩) := by
  have hTL_ne : tLaurent ℚ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun s : ℚ⸨X⸩ ↦ s.coeff 1) h0
    rw [coeff_tLaurent_one, HahnSeries.coeff_zero] at h1
    exact one_ne_zero h1
  have hLD_quot : laurentD ℚ (tLaurent ℚ) / tLaurent ℚ = ((uSeriesQ : PowerSeries ℚ) : ℚ⸨X⸩) := by
    have hLD : laurentD ℚ (tLaurent ℚ) =
        ((psD (tSeries.map (Int.castRingHom ℚ)) : PowerSeries ℚ) : ℚ⸨X⸩) := by
      rw [tLaurent_def, laurentD_ofPowerSeries]
    rw [hLD, psD_tSeriesQ, map_mul, ← tLaurent_def, mul_div_cancel_left₀ _ hTL_ne]
  rw [cLaurent_def, hLD_quot, thetaLaurent_def, ← map_mul]
  congr 1
  apply PowerSeries.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  rw [← qExpansion_formC_eq]
  have hfc : formC = (3 : ℂ) • eisenstein5Chi0Chi3 :=
    funext formC_eq_three_mul_eisenstein5Chi0Chi3
  have hq3 : qExpansion 1 formC = (3 : ℂ) • qExpansion 1 eisenstein5Chi0Chi3 := by
    have h1 : (1 : ℝ) ∈ gamma1Three.strictPeriods := TauCeti.one_mem_strictPeriods_Gamma1_map 3
    have hcoeE : (⇑eisenstein5Chi0Chi3MF1 : ℍ → ℂ) = eisenstein5Chi0Chi3 :=
      funext fun z ↦ (eisenstein5Chi0Chi3_def z).symm
    rw [hfc, ← hcoeE]
    exact ModularForm.qExpansion_smul one_pos h1 (3 : ℂ) eisenstein5Chi0Chi3MF1
  ext n
  rw [hq3, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_map, PowerSeries.coeff_map]
  cases n with
  | zero => rw [qExpansion_eisenstein5Chi0Chi3_zero, cSeries_coeff_zero]; norm_num
  | succ m =>
    rw [qExpansion_eisenstein5Chi0Chi3_pos (Nat.succ_ne_zero m), cSeries_coeff_pos (Nat.succ_pos m)]
    simp only [eq_intCast, map_mul, map_ofNat, map_sum, map_pow, map_intCast, map_natCast]

/-! ### 2. Lagrange–Buermann Extraction, Integrality, and Eisenstein Tower -/

private theorem laurentD_one {R : Type*} [CommRing R] : laurentD R 1 = 0 := by
  ext n
  rw [coeff_laurentD, HahnSeries.coeff_one]
  split_ifs with h0
  · subst h0; simp
  · simp

private theorem laurentD_zpow_neg (d : ℕ) (f : ℚ⸨X⸩) (hf : f ≠ 0) :
    laurentD ℚ (f ^ (-(d : ℤ))) = -(d : ℚ) • (laurentD ℚ f / f ^ (d + 1)) := by
  have hsmul : ∀ (c : ℚ) (g : ℚ⸨X⸩), c • g = HahnSeries.single (0 : ℤ) c * g :=
    fun c g ↦ by ext n; simp
  induction d with
  | zero => simp [laurentD_one]
  | succ d ih =>
    have hpow : f ^ (-((d + 1 : ℕ) : ℤ)) = f ^ (-(d : ℤ)) * f⁻¹ := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hf, zpow_neg_one]
    have hinv : laurentD ℚ f⁻¹ = -(laurentD ℚ f / f ^ 2) := by
      have h0 : laurentD ℚ (f⁻¹ * f) = 0 := by rw [inv_mul_cancel₀ hf, laurentD_one]
      rw [laurentD_mul] at h0
      have hsolve : laurentD ℚ f⁻¹ * f = -(f⁻¹ * laurentD ℚ f) := eq_neg_of_add_eq_zero_left h0
      calc
        laurentD ℚ f⁻¹ = (laurentD ℚ f⁻¹ * f) * f⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hf, mul_one]
        _ = (-(f⁻¹ * laurentD ℚ f)) * f⁻¹ := by rw [hsolve]
        _ = -(laurentD ℚ f / f ^ 2) := by
          rw [neg_mul, div_eq_mul_inv, sq, mul_inv]; ring
    rw [hpow, laurentD_mul, ih, hinv, zpow_neg, zpow_natCast, _root_.neg_smul, _root_.neg_smul,
      hsmul, hsmul, Nat.cast_add, Nat.cast_one, HahnSeries.single_add, HahnSeries.single_zero_one]
    have hd1 : f ^ (d + 1) = f ^ d * f := pow_succ f d
    have hd2 : f ^ (d + 1 + 1) = f ^ d * f * f := by rw [pow_succ, hd1]
    rw [hd1, hd2]
    field_simp [hf, pow_ne_zero d hf]
    ring

/-- **Proposition (Lagrange–Buermann coefficient extraction)**:
`B_m = CT_q(C(q) / t(q)^m)` for every `m ≥ 0`. -/
theorem lagrange_buermann_coeff (m : ℕ) :
    constTerm (cLaurent ℚ / (tLaurent ℚ) ^ m) = altHypergeomCubeCoeff m := by
  set B : PowerSeries ℚ := altHypergeomCubeSeries
  set T : PowerSeries ℚ := tSeries.map (Int.castRingHom ℚ)
  set Θ : PowerSeries ℚ := thetaSeriesQ.map (Int.castRingHom ℚ)
  have hT_subst : HasSubst T := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, coeff_tSeries_zero,
      map_zero])
  have hB_subst : B.subst T = Θ := prop_modparam_powerSeries
  have hTL_ne : tLaurent ℚ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun s : ℚ⸨X⸩ ↦ s.coeff 1) h0
    rw [coeff_tLaurent_one, HahnSeries.coeff_zero] at h1
    exact one_ne_zero h1
  let R : PowerSeries ℚ := PowerSeries.mk fun k ↦ B.coeff (k + m + 1)
  have hB_decomp : B = (∑ n ∈ Finset.range (m + 1), B.coeff n • PowerSeries.X ^ n) +
      PowerSeries.X ^ (m + 1) * R := by
    ext k
    rw [map_add, map_sum]
    by_cases hkm : k < m + 1
    · rw [Finset.sum_eq_single k, PowerSeries.coeff_X_pow_mul',
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hkm)), add_zero,
        PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
      · intro n _ hnk
        rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnk.symm), mul_zero]
      · intro hk_nmem; exact absurd (Finset.mem_range.mpr hkm) hk_nmem
    · have hge : m + 1 ≤ k := not_lt.mp hkm
      rw [Finset.sum_eq_zero (fun n hn ↦ by
          have hnm : n < m + 1 := Finset.mem_range.mp hn
          have hne : k ≠ n := by omega
          rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]),
        zero_add, PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd hge h)]
      simp only [R, PowerSeries.coeff_mk]
      rw [show k - (m + 1) + m + 1 = k by omega]
  have h_subst_sum : ∀ (s : Finset ℕ) (f : ℕ → PowerSeries ℚ),
      (∑ n ∈ s, f n).subst T = ∑ n ∈ s, (f n).subst T := by
    classical
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [← map_zero (PowerSeries.C (R := ℚ)), PowerSeries.subst_C]
      rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, PowerSeries.subst_add hT_subst, ih, Finset.sum_insert ha]
  have hΘ_decomp : Θ = (∑ n ∈ Finset.range (m + 1), B.coeff n • T ^ n) +
      T ^ (m + 1) * R.subst T := by
    rw [← hB_subst]
    nth_rw 1 [hB_decomp]
    rw [PowerSeries.subst_add hT_subst, h_subst_sum, PowerSeries.subst_mul hT_subst,
      PowerSeries.subst_pow hT_subst, PowerSeries.subst_X hT_subst]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [PowerSeries.subst_smul hT_subst, PowerSeries.subst_pow hT_subst,
      PowerSeries.subst_X hT_subst]
  have h_ofPS_smul : ∀ (c : ℚ) (P : PowerSeries ℚ),
      ((c • P : PowerSeries ℚ) : ℚ⸨X⸩) = c • ((P : PowerSeries ℚ) : ℚ⸨X⸩) := by
    intro c P; ext k
    by_cases hk : 0 ≤ k
    · lift k to ℕ using hk
      simp [HahnSeries.ofPowerSeries_apply_coeff]
    · rw [HahnSeries.coeff_smul, coeff_ofPowerSeries_of_lt_zero ℚ _ (not_le.mp hk),
        coeff_ofPowerSeries_of_lt_zero ℚ _ (not_le.mp hk), smul_zero]
  have hΘL : thetaLaurent ℚ =
      (∑ n ∈ Finset.range (m + 1), B.coeff n • (tLaurent ℚ) ^ n) +
        (tLaurent ℚ) ^ (m + 1) * ((R.subst T : PowerSeries ℚ) : ℚ⸨X⸩) := by
    rw [thetaLaurent_def]
    change ((Θ : PowerSeries ℚ) : ℚ⸨X⸩) = _
    rw [hΘ_decomp, map_add, map_sum, map_mul, map_pow]
    congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [h_ofPS_smul, map_pow, ← tLaurent_def]
    · rw [← tLaurent_def]
  have hcDiv : cLaurent ℚ / (tLaurent ℚ) ^ m =
      (∑ n ∈ Finset.range (m + 1),
        B.coeff n • ((tLaurent ℚ) ^ n * laurentD ℚ (tLaurent ℚ) / (tLaurent ℚ) ^ (m + 1))) +
        ((R.subst T : PowerSeries ℚ) : ℚ⸨X⸩) * laurentD ℚ (tLaurent ℚ) := by
    rw [cLaurent_def, hΘL, add_mul, add_div, Finset.sum_mul, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [smul_mul_assoc, smul_div_assoc, pow_succ]
      field_simp [hTL_ne, pow_ne_zero m hTL_ne]
    · rw [pow_succ]
      field_simp [hTL_ne, pow_ne_zero m hTL_ne]
  rw [hcDiv, constTerm_add, constTerm_def, constTerm_def, HahnSeries.coeff_sum]
  have hrem0 : (((R.subst T : PowerSeries ℚ) : ℚ⸨X⸩) * laurentD ℚ (tLaurent ℚ)).coeff 0 = 0 := by
    have hLD_ps : laurentD ℚ (tLaurent ℚ) = ((psD T : PowerSeries ℚ) : ℚ⸨X⸩) := by
      rw [tLaurent_def, laurentD_ofPowerSeries]
    rw [hLD_ps, ← map_mul, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
    have h0 : PowerSeries.constantCoeff (psD T) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_psD]; simp
    rw [h0, mul_zero]
  rw [hrem0, add_zero, Finset.sum_eq_single m]
  · simp only [HahnSeries.coeff_smul, smul_eq_mul]
    have hpowm : (tLaurent ℚ) ^ m * laurentD ℚ (tLaurent ℚ) / (tLaurent ℚ) ^ (m + 1) =
        laurentD ℚ (tLaurent ℚ) / tLaurent ℚ := by
      rw [pow_succ]; field_simp [hTL_ne, pow_ne_zero m hTL_ne]
    rw [hpowm]
    have hquot1 : (laurentD ℚ (tLaurent ℚ) / tLaurent ℚ).coeff 0 = 1 := by
      have hmul : laurentD ℚ (tLaurent ℚ) / tLaurent ℚ =
          ((psD T : PowerSeries ℚ) : ℚ⸨X⸩) * (HahnSeries.single (-1 : ℤ) (1 : ℚ) * hLaurent ℚ) := by
        rw [div_eq_mul_inv, inv_tLaurent_eq, tLaurent_def, laurentD_ofPowerSeries]
      rw [hmul, ← mul_assoc, mul_comm _ (HahnSeries.single (-1 : ℤ) (1 : ℚ)), mul_assoc,
        hLaurent_def, ← map_mul, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, zero_add,
        show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_mul,
        show (Finset.HasAntidiagonal.antidiagonal 1 : Finset (ℕ × ℕ)) =
          {(0, 1), (1, 0)} from by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [T, coeff_psD, coeff_tSeries_one, coeff_hSeries_zero]
    rw [hquot1, mul_one]
    simp [B]
  · intro n hn hnm
    have hlt : n < m := by simp only [Finset.mem_range] at hn; omega
    set d : ℕ := m - n
    have hm_eq : m + 1 = n + (d + 1) := by omega
    have hquot : (tLaurent ℚ) ^ n * laurentD ℚ (tLaurent ℚ) / (tLaurent ℚ) ^ (m + 1) =
        (-(d : ℚ))⁻¹ • laurentD ℚ ((tLaurent ℚ) ^ (-(d : ℤ))) := by
      have hd_ne : -(d : ℚ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
      rw [laurentD_zpow_neg d (tLaurent ℚ) hTL_ne, smul_smul,
        inv_mul_cancel₀ hd_ne, one_smul, hm_eq, pow_add]
      field_simp [hTL_ne, pow_ne_zero n hTL_ne, pow_ne_zero (d + 1) hTL_ne]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [hquot, HahnSeries.coeff_smul, smul_eq_mul, coeff_zero_laurentD, mul_zero, mul_zero]
  · intro hm_nmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_nmem

/-- **Corollary (Integrality of `B_m`)**: `B_m ∈ ℤ` for all `m ≥ 0`. -/
theorem altHypergeomCubeCoeff_isInt (m : ℕ) :
    ∃ b : ℤ, altHypergeomCubeCoeff m = b := by
  rw [← lagrange_buermann_coeff m, constTerm_def, cLaurent_eq_cSeries, div_eq_mul_inv]
  have hinv_pow : ((tLaurent ℚ) ^ m)⁻¹ =
      HahnSeries.single (-(m : ℤ)) (1 : ℚ) * (hLaurent ℚ) ^ m := by
    rw [← inv_pow, inv_tLaurent_eq, mul_pow]
    congr 1
    induction m with
    | zero => simp [HahnSeries.single_zero_one]
    | succ k ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one]
      congr 1; push_cast; ring
  rw [hinv_pow]
  have hprod : ((cSeries.map (Int.castRingHom ℚ) : PowerSeries ℚ) : ℚ⸨X⸩) *
      (HahnSeries.single (-(m : ℤ)) (1 : ℚ) * (hLaurent ℚ) ^ m) =
      HahnSeries.single (-(m : ℤ)) (1 : ℚ) *
        (((cSeries * hSeries ^ m).map (Int.castRingHom ℚ) : PowerSeries ℚ) : ℚ⸨X⸩) := by
    rw [hLaurent_def, mul_left_comm _ (HahnSeries.single (-(m : ℤ)) (1 : ℚ)),
      ← map_pow (HahnSeries.ofPowerSeries ℤ ℚ), ← map_mul (HahnSeries.ofPowerSeries ℤ ℚ),
      ← map_pow (PowerSeries.map (Int.castRingHom ℚ)),
      ← map_mul (PowerSeries.map (Int.castRingHom ℚ))]
  rw [hprod, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, zero_add,
    HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map]
  exact ⟨(cSeries * hSeries ^ m).coeff m, rfl⟩

/-- **Corollary (Integrality of `A_m`)**: `A_m ∈ ℤ` for all `m ≥ 0`. -/
theorem hypergeomCubeCoeff_isInt (m : ℕ) :
    ∃ a : ℤ, hypergeomCubeCoeff m = a := by
  obtain ⟨b, hb⟩ := altHypergeomCubeCoeff_isInt m
  refine ⟨(-1 : ℤ) ^ m * b, ?_⟩
  rw [hypergeomCubeCoeff_eq_neg_one_pow_mul, hb]
  push_cast; ring

/-- **Remark `rem:eis-tower` (Elementary `p^{4r}` tower for Eisenstein coefficients)**:
for every prime `p` and integers `m, r ≥ 1`, `p^{4r} ∣ c_{m p^r} - c_{m p^{r-1}}`. -/
theorem eisensteinCoeff_congr_tower (p : ℕ) (hp : Nat.Prime p)
    (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (p : ℤ) ^ (4 * r) ∣ cSeries.coeff (m * p ^ r) - cSeries.coeff (m * p ^ (r - 1)) := by
  have hp_pos : 0 < p := hp.pos
  have hm0 : m ≠ 0 := by omega
  have hmr1 : 1 ≤ m * p ^ r := Nat.mul_pos hm (pow_pos hp_pos r)
  have hmr0 : 1 ≤ m * p ^ (r - 1) := Nat.mul_pos hm (pow_pos hp_pos (r - 1))
  rw [cSeries_coeff_pos hmr1, cSeries_coeff_pos hmr0, ← mul_sub]
  let a : ℕ := m.factorization p
  let m₀ : ℕ := m / p ^ a
  have hm_eq : p ^ a * m₀ = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
  have hp_ndvd_m₀ : ¬ p ∣ m₀ := Nat.not_dvd_ordCompl hp hm0
  have hcop : ∀ k : ℕ, Nat.Coprime (p ^ k) m₀ := fun k ↦
    (hp.coprime_iff_not_dvd.mpr hp_ndvd_m₀).pow_left k
  let σ4 : ℕ → ℤ := fun n ↦ ∑ d ∈ n.divisors, chi3Int d * (d : ℤ) ^ 4
  have hmult : ∀ k : ℕ, σ4 (p ^ k * m₀) = σ4 (p ^ k) * σ4 m₀ := by
    intro k
    dsimp only [σ4]
    have hdiv : (p ^ k * m₀).divisors =
        ((p ^ k).divisors ×ˢ m₀.divisors).image (fun x ↦ x.1 * x.2) := by
      rw [Nat.Coprime.divisors_mul (hcop k)]
      ext d
      simp only [Finset.mem_map, Finset.mem_image, Subtype.exists]
      exact ⟨fun ⟨a, ha, _, heq⟩ ↦ ⟨a, ha, heq⟩,
        fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, Finset.mem_attach _ _, heq⟩⟩
    have hinj : Set.InjOn (fun x : ℕ × ℕ ↦ x.1 * x.2)
        (((p ^ k).divisors ×ˢ m₀.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h₁ h₂
      have hcop12 : Nat.Coprime a₁ b₂ :=
        ((hcop k).coprime_dvd_left h₁.1.1).coprime_dvd_right h₂.2.1
      have hcop21 : Nat.Coprime a₂ b₁ :=
        ((hcop k).coprime_dvd_left h₂.1.1).coprime_dvd_right h₁.2.1
      have ha12 : a₁ ∣ a₂ := hcop12.dvd_of_dvd_mul_right ⟨b₁, by linarith⟩
      have ha21 : a₂ ∣ a₁ := hcop21.dvd_of_dvd_mul_right ⟨b₂, by linarith⟩
      have ha : a₁ = a₂ := Nat.dvd_antisymm ha12 ha21
      have ha_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos h₁.1.1 (pow_pos hp_pos k)
      rw [← ha] at heq
      have hb : b₁ = b₂ := Nat.mul_left_cancel ha_pos heq
      exact Prod.ext ha hb
    rw [hdiv, Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy), Finset.sum_product,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
    push_cast
    rw [chi3Int_mul]
    ring
  have hpow_sum : ∀ k : ℕ,
      σ4 (p ^ k) = ∑ i ∈ Finset.range (k + 1), chi3Int ((p : ℤ) ^ i) * (p : ℤ) ^ (4 * i) := by
    intro k
    dsimp only [σ4]
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    rw [← pow_mul, mul_comm i 4]
  have h1 : m * p ^ r = p ^ (a + r) * m₀ := by
    calc m * p ^ r = (p ^ a * m₀) * p ^ r := by rw [hm_eq]
      _ = p ^ (a + r) * m₀ := by rw [pow_add]; ring
  have h0 : m * p ^ (r - 1) = p ^ (a + r - 1) * m₀ := by
    calc m * p ^ (r - 1) = (p ^ a * m₀) * p ^ (r - 1) := by rw [hm_eq]
      _ = (p ^ a * p ^ (r - 1)) * m₀ := by ring
      _ = p ^ (a + (r - 1)) * m₀ := by rw [← pow_add]
      _ = p ^ (a + r - 1) * m₀ := by congr 2; omega
  have har : a + r - 1 + 1 = a + r := by omega
  have har' : a + r - 1 + 1 - 1 + 1 = a + r - 1 + 1 := by omega
  change (p : ℤ) ^ (4 * r) ∣ 3 * (σ4 (m * p ^ r) - σ4 (m * p ^ (r - 1)))
  rw [h1, h0, hmult (a + r), hmult (a + r - 1), ← sub_mul, hpow_sum (a + r), hpow_sum (a + r - 1),
    ← har, Finset.sum_range_succ, har', add_sub_cancel_left]
  refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _) _
  exact pow_dvd_pow (p : ℤ) (by omega : 4 * r ≤ 4 * (a + r - 1 + 1))

end Papers.arxiv_2606_15462
