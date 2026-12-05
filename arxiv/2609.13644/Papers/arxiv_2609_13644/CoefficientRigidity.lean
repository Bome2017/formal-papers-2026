module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Na Zhang, "Basis Rigidity of
   the AES S-box and Generic Rigidity of Inversion under Affine Transformations",
   arXiv:2609.13644 (v1), https://arxiv.org/abs/2609.13644. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13644.InversionEquiv
public import Papers.arxiv_2609_13644.LinearizedCoeffs

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.GroupTheory.OrderOfElement

/-!
# Coefficient Compatibility and Deterministic Basis Rigidity

This module formalizes Section 2.3 (`\label{subsec:coefficient-rigidity}`) of
`arXiv:2609.13644v1` under standard Lean axioms:

1. **Linearized polynomial support and coefficient ratios**: for an `\mathbb{F}_2`-linear
   endomorphism `L : F \toₗ[\mathbb{Z}/2\mathbb{Z}] F` with linearized polynomial coefficients
   `\lambda_i`, we define the support `S_L = \{i : \lambda_i \neq 0\}` (`linearizedSupport`), the
   unit coefficients `\lambda_i \in F^\times` (`coeffUnit`), and the compatibility ratios
   `\Gamma_{ij} = \lambda_j^{2^i + 1} / \lambda_i^{2^j + 1} \in F^\times` (`coeffRatioUnit`).
2. **Coefficient compatibility (`\label{prop:coefficient-compatibility}`, Proposition 7)**: whenever
   `T_{a,r} = M_a \sigma^r \in \mathrm{Stab}(A \circ J_n)` with `n = \dim_{\mathbb{F}_2} F \ge 4`
   and `0 \le r < n`, we have `a^{2^i + 1} = \lambda_i^{1 - 2^r}` for every `i \in S_A` and
   `\Gamma_{ij}^{1 - 2^r} = 1` for all `i, j \in S_A`.
3. **Deterministic coefficient rigidity criterion (`\label{thm:coefficient-rigidity}`, Theorem 8
   and `\label{rem:lambda-zero}`, Remark 1)**: if
   `\gcd(2^n - 1, \{2^i + 1 : i \in S_A\}) = 1` (which holds automatically whenever
   `\lambda_0 \neq 0`) and for every `1 \le r < n` there exist `i, j \in S_A` with
   `\mathrm{ord}(\Gamma_{ij}) \nmid 2^r - 1`, then `\mathrm{Stab}(A \circ J_n) = \{I\}` and
   `A \circ J_n` is basis rigid.

## Main declarations

* `Papers.arxiv_2609_13644.linearizedSupport`: support `S_L = \{i : \lambda_i \neq 0\}` of the
  linearized polynomial coefficients of `L`.
* `Papers.arxiv_2609_13644.coeffUnit`: nonzero linearized coefficient `\lambda_i \in F^\times`
  for `i \in S_L`.
* `Papers.arxiv_2609_13644.coeffRatioUnit`: coefficient ratio
  `\Gamma_{ij} = \lambda_j^{2^i + 1} / \lambda_i^{2^j + 1} \in F^\times` for `i, j \in S_L`.
* `Papers.arxiv_2609_13644.coefficient_compatibility`: coefficient equations for semilinear
  elements of `\mathrm{Stab}(A \circ J_n)` (`\label{prop:coefficient-compatibility}`).
* `Papers.arxiv_2609_13644.linearStabilizer_comp_fieldInv_eq_bot_of_coeff`,
  `Papers.arxiv_2609_13644.isBasisRigid_comp_fieldInv_of_coeff`: deterministic rigidity
  criterion (`\label{thm:coefficient-rigidity}`).
* `Papers.arxiv_2609_13644.gcd_coeff_exponents_eq_one_of_coeff_zero_ne_zero`: automatic coprime
  exponent condition when `\lambda_0 \neq 0` (`\label{rem:lambda-zero}`).

## Source correspondence

* `main.tex` (`arXiv:2609.13644v1`, Section 2.3):
  * `\label{prop:coefficient-compatibility}` (Proposition 7): `linearizedSupport`, `coeffUnit`,
    `coeffRatioUnit`, `coefficient_compatibility`, `coefficient_compatibility_val`,
    `coefficient_compatibility_ratio_natPow`
  * `\label{thm:coefficient-rigidity}` (Theorem 8):
    `linearStabilizer_comp_fieldInv_eq_bot_of_coeff`, `isBasisRigid_comp_fieldInv_of_coeff`
  * `\label{rem:lambda-zero}` (Remark 1): `gcd_coeff_exponents_eq_one_of_coeff_zero_ne_zero`,
    `linearStabilizer_comp_fieldInv_eq_bot_of_coeff_zero`,
    `isBasisRigid_comp_fieldInv_of_coeff_zero`
-/

public section

namespace Papers.arxiv_2609_13644

/-! ### 1. Linearized Support and Coefficient Ratios -/

section SupportAndRatios

variable {F : Type*} [Field F] [Finite F] [CharP F 2] [Algebra (ZMod 2) F]

/-- Support `S_L = \{i : \lambda_i \neq 0\}` of the linearized polynomial coefficients of an
`\mathbb{F}_2`-linear endomorphism `L : F \toₗ[\mathbb{Z}/2\mathbb{Z}] F`. -/
noncomputable def linearizedSupport (L : F →ₗ[ZMod 2] F) :
    Finset (Fin (Module.finrank (ZMod 2) F)) :=
  @Finset.filter _ (fun i ↦ linearizedCoeffs L i ≠ 0) (Classical.decPred _) Finset.univ

theorem linearizedSupport_def (L : F →ₗ[ZMod 2] F) :
    linearizedSupport L =
      @Finset.filter _ (fun i ↦ linearizedCoeffs L i ≠ 0) (Classical.decPred _) Finset.univ := by
  unfold linearizedSupport
  rfl

@[simp, grind =]
theorem mem_linearizedSupport {L : F →ₗ[ZMod 2] F} {i : Fin (Module.finrank (ZMod 2) F)} :
    i ∈ linearizedSupport L ↔ linearizedCoeffs L i ≠ 0 := by
  classical
  unfold linearizedSupport
  simp

/-- The nonzero linearized polynomial coefficient `\lambda_i \in F^\times` for `i \in S_L`. -/
noncomputable def coeffUnit {L : F →ₗ[ZMod 2] F} {i : Fin (Module.finrank (ZMod 2) F)}
    (hi : i ∈ linearizedSupport L) : Fˣ :=
  Units.mk0 (linearizedCoeffs L i) (mem_linearizedSupport.mp hi)

@[simp]
theorem val_coeffUnit {L : F →ₗ[ZMod 2] F} {i : Fin (Module.finrank (ZMod 2) F)}
    (hi : i ∈ linearizedSupport L) :
    (coeffUnit hi : F) = linearizedCoeffs L i := by
  unfold coeffUnit
  rfl

/-- Coefficient compatibility ratio
`\Gamma_{ij} = \lambda_j^{2^i + 1} / \lambda_i^{2^j + 1} \in F^\times` for `i, j \in S_L`. -/
noncomputable def coeffRatioUnit {L : F →ₗ[ZMod 2] F} {i j : Fin (Module.finrank (ZMod 2) F)}
    (hi : i ∈ linearizedSupport L) (hj : j ∈ linearizedSupport L) : Fˣ :=
  (coeffUnit hj) ^ (2 ^ i.val + 1) * ((coeffUnit hi) ^ (2 ^ j.val + 1))⁻¹

theorem coeffRatioUnit_def {L : F →ₗ[ZMod 2] F} {i j : Fin (Module.finrank (ZMod 2) F)}
    (hi : i ∈ linearizedSupport L) (hj : j ∈ linearizedSupport L) :
    coeffRatioUnit hi hj =
      (coeffUnit hj) ^ (2 ^ i.val + 1) * ((coeffUnit hi) ^ (2 ^ j.val + 1))⁻¹ := by
  unfold coeffRatioUnit
  rfl

theorem val_coeffRatioUnit {L : F →ₗ[ZMod 2] F} {i j : Fin (Module.finrank (ZMod 2) F)}
    (hi : i ∈ linearizedSupport L) (hj : j ∈ linearizedSupport L) :
    (coeffRatioUnit hi hj : F) =
      (linearizedCoeffs L j) ^ (2 ^ i.val + 1) *
        ((linearizedCoeffs L i) ^ (2 ^ j.val + 1))⁻¹ := by
  unfold coeffRatioUnit
  simp

end SupportAndRatios

/-! ### 2. Coefficient Compatibility (`prop:coefficient-compatibility`) -/

section CoefficientCompatibility

private lemma conj_semilinearCand_of_mem_linearStabilizer {F : Type*} [Field F] [Finite F]
    [CharP F 2] [Algebra (ZMod 2) F] (hn : 4 ≤ Module.finrank (ZMod 2) F)
    (A : F ≃ₗ[ZMod 2] F) (a : Fˣ) (r : ℕ)
    (hstab : semilinearCand a r ∈ linearStabilizer (transformedInv A 0)) :
    (A : F →ₗ[ZMod 2] F) ∘ₗ (semilinearConjCand a r).toLinearMap =
      (semilinearCand a r).toLinearMap ∘ₗ (A : F →ₗ[ZMod 2] F) := by
  obtain ⟨a', r', _, hcand_eq, hconj, _⟩ :=
    (mem_linearStabilizer_transformedInv_iff_semilinear hn A 0 (semilinearCand a r)).mp hstab
  have ha_eq : a = a' := by
    apply Units.ext
    have h1 := congrFun (congrArg DFunLike.coe hcand_eq) 1
    simpa [semilinearCand_apply] using h1
  have hpow_eq : ∀ x : F, x ^ (2 ^ r) = x ^ (2 ^ r') := by
    intro x
    have hx := congrFun (congrArg DFunLike.coe hcand_eq) x
    simp only [semilinearCand_apply, ha_eq] at hx
    exact mul_left_cancel₀ (Units.ne_zero a') hx
  have hconj_ar : A⁻¹ * semilinearCand a r * A = semilinearConjCand a r := by
    rw [hcand_eq, hconj]
    ext x
    simp [semilinearConjCand_apply, ha_eq, hpow_eq x]
  have hcomm : semilinearCand a r * A = A * semilinearConjCand a r := by
    calc
      semilinearCand a r * A = A * (A⁻¹ * semilinearCand a r * A) := by
        simp [mul_assoc]
      _ = A * semilinearConjCand a r := by rw [hconj_ar]
  ext x
  exact (congrFun (congrArg DFunLike.coe hcomm) x).symm

/-- Coefficient compatibility (`arXiv:2609.13644v1`, `\label{prop:coefficient-compatibility}`,
Proposition 7): if `T_{a,r} = M_a \sigma^r \in \mathrm{Stab}(A \circ J_n)` with
`n = \dim_{\mathbb{F}_2} F \ge 4` and `0 \le r < n`, then `a^{2^i + 1} = \lambda_i^{1 - 2^r}` for
every `i \in S_A`, and `\Gamma_{ij}^{1 - 2^r} = 1` for every `i, j \in S_A`. -/
theorem coefficient_compatibility {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (hn : 4 ≤ Module.finrank (ZMod 2) F)
    (A : F ≃ₗ[ZMod 2] F) (a : Fˣ) (r : ℕ) (_hr : r < Module.finrank (ZMod 2) F)
    (hstab : semilinearCand a r ∈ linearStabilizer (transformedInv A 0)) :
    (∀ (i : Fin (Module.finrank (ZMod 2) F))
      (hi : i ∈ linearizedSupport (A : F →ₗ[ZMod 2] F)),
      a ^ (2 ^ i.val + 1) = (coeffUnit hi) ^ (1 - (2 ^ r : ℤ))) ∧
    (∀ (i j : Fin (Module.finrank (ZMod 2) F))
      (hi : i ∈ linearizedSupport (A : F →ₗ[ZMod 2] F))
      (hj : j ∈ linearizedSupport (A : F →ₗ[ZMod 2] F)),
      (coeffRatioUnit hi hj) ^ (1 - (2 ^ r : ℤ)) = 1) := by
  let L : F →ₗ[ZMod 2] F := (A : F →ₗ[ZMod 2] F)
  have hcomp := conj_semilinearCand_of_mem_linearStabilizer hn A a r hstab
  have hsingle : ∀ (i : Fin (Module.finrank (ZMod 2) F))
      (hi : i ∈ linearizedSupport L),
      a ^ (2 ^ i.val + 1) = (coeffUnit hi) ^ (1 - (2 ^ r : ℤ)) := by
    intro i hi
    have hcoeff := linearizedCoeffs_eq_of_comp_semilinear_eq L a r hcomp i
    have hunitF :
        ((a * (coeffUnit hi) ^ (2 ^ r) : Fˣ) : F) =
          ((coeffUnit hi * (a⁻¹) ^ (2 ^ i.val) : Fˣ) : F) := by
      simpa [val_coeffUnit] using hcoeff
    have hunit : a * (coeffUnit hi) ^ (2 ^ r) = coeffUnit hi * (a⁻¹) ^ (2 ^ i.val) :=
      Units.ext hunitF
    have hpow_add : a ^ (2 ^ i.val + 1) = (coeffUnit hi) * ((coeffUnit hi) ^ (2 ^ r))⁻¹ := by
      calc
        a ^ (2 ^ i.val + 1) = a * a ^ (2 ^ i.val) := by
          rw [pow_add, pow_one, mul_comm]
        _ = (a * (coeffUnit hi) ^ (2 ^ r)) * ((coeffUnit hi) ^ (2 ^ r))⁻¹ * a ^ (2 ^ i.val) := by
          rw [mul_inv_cancel_right]
        _ = (coeffUnit hi * (a⁻¹) ^ (2 ^ i.val)) *
              ((coeffUnit hi) ^ (2 ^ r))⁻¹ * a ^ (2 ^ i.val) := by
          rw [hunit]
        _ = (coeffUnit hi) * ((coeffUnit hi) ^ (2 ^ r))⁻¹ *
              ((a⁻¹) ^ (2 ^ i.val) * a ^ (2 ^ i.val)) := by
          ac_rfl
        _ = (coeffUnit hi) * ((coeffUnit hi) ^ (2 ^ r))⁻¹ := by
          rw [inv_pow, inv_mul_cancel, mul_one]
    rw [hpow_add, zpow_sub, zpow_one]
    norm_cast
  refine ⟨hsingle, fun i j hi hj ↦ ?_⟩
  let u := coeffUnit hi
  let v := coeffUnit hj
  let m := 2 ^ i.val + 1
  let k := 2 ^ j.val + 1
  let e : ℤ := 1 - (2 ^ r : ℤ)
  have hu : a ^ m = u ^ e := hsingle i hi
  have hv : a ^ k = v ^ e := hsingle j hj
  have hcross : (v ^ e) ^ m = (u ^ e) ^ k := by
    calc
      (v ^ e) ^ m = (a ^ k) ^ m := by rw [hv]
      _ = a ^ (k * m) := (pow_mul a k m).symm
      _ = a ^ (m * k) := by rw [Nat.mul_comm]
      _ = (a ^ m) ^ k := pow_mul a m k
      _ = (u ^ e) ^ k := by rw [hu]
  change (v ^ m * (u ^ k)⁻¹) ^ e = 1
  rw [mul_zpow, inv_zpow, ← zpow_natCast v m, ← zpow_natCast u k,
    ← zpow_mul, ← zpow_mul, mul_comm (m : ℤ) e, mul_comm (k : ℤ) e,
    zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hcross, mul_inv_cancel]

/-- Field-level first identity of `\label{prop:coefficient-compatibility}`:
`a^{2^i + 1} = \lambda_i (\lambda_i^{2^r})^{-1}` in `F`. -/
theorem coefficient_compatibility_val {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (hn : 4 ≤ Module.finrank (ZMod 2) F)
    (A : F ≃ₗ[ZMod 2] F) (a : Fˣ) (r : ℕ) (hr : r < Module.finrank (ZMod 2) F)
    (hstab : semilinearCand a r ∈ linearStabilizer (transformedInv A 0))
    {i : Fin (Module.finrank (ZMod 2) F)}
    (hi : i ∈ linearizedSupport (A : F →ₗ[ZMod 2] F)) :
    (a : F) ^ (2 ^ i.val + 1) =
      linearizedCoeffs (A : F →ₗ[ZMod 2] F) i *
        ((linearizedCoeffs (A : F →ₗ[ZMod 2] F) i) ^ (2 ^ r))⁻¹ := by
  have h1 := (coefficient_compatibility hn A a r hr hstab).1 i hi
  have h1F := congrArg Units.val h1
  rw [Units.val_pow_eq_pow_val, zpow_sub, zpow_one, Units.val_mul,
    Units.val_inv_eq_inv_val] at h1F
  norm_cast at h1F
  simpa [val_coeffUnit] using congrArg Units.val h1F

/-- Natural-number exponent form of the ratio identity in `\label{prop:coefficient-compatibility}`:
`\Gamma_{ij}^{2^r - 1} = 1` in `F^\times`. -/
theorem coefficient_compatibility_ratio_natPow {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (hn : 4 ≤ Module.finrank (ZMod 2) F)
    (A : F ≃ₗ[ZMod 2] F) (a : Fˣ) (r : ℕ) (hr : r < Module.finrank (ZMod 2) F)
    (hstab : semilinearCand a r ∈ linearStabilizer (transformedInv A 0))
    {i j : Fin (Module.finrank (ZMod 2) F)}
    (hi : i ∈ linearizedSupport (A : F →ₗ[ZMod 2] F))
    (hj : j ∈ linearizedSupport (A : F →ₗ[ZMod 2] F)) :
    (coeffRatioUnit hi hj) ^ (2 ^ r - 1) = 1 := by
  have h2 := (coefficient_compatibility hn A a r hr hstab).2 i j hi hj
  have hcast : ((2 ^ r - 1 : ℕ) : ℤ) = -(1 - (2 ^ r : ℤ)) := by
    rw [Nat.cast_sub (Nat.one_le_two_pow (n := r)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [← zpow_natCast, hcast, zpow_neg, h2, inv_one]

end CoefficientCompatibility

/-! ### 3. Deterministic Rigidity Criterion (`thm:coefficient-rigidity` and `rem:lambda-zero`) -/

section DeterministicRigidity

/-- Deterministic coefficient rigidity criterion (`arXiv:2609.13644v1`,
`\label{thm:coefficient-rigidity}`, Theorem 8): for `n = \dim_{\mathbb{F}_2} F \ge 4`, if
`\gcd(2^n - 1, \{2^i + 1 : i \in S_A\}) = 1` and for every `1 \le r < n` there exist
`i, j \in S_A` with `\mathrm{ord}(\Gamma_{ij}) \nmid 2^r - 1`, then
`\mathrm{Stab}(A \circ J_n) = \{I\}`. -/
theorem linearStabilizer_comp_fieldInv_eq_bot_of_coeff {F : Type*} [Field F] [Finite F]
    [CharP F 2] [Algebra (ZMod 2) F] (hn : 4 ≤ Module.finrank (ZMod 2) F)
    (A : F ≃ₗ[ZMod 2] F)
    (hgcd : Nat.gcd (2 ^ Module.finrank (ZMod 2) F - 1)
      ((linearizedSupport (A : F →ₗ[ZMod 2] F)).gcd fun i ↦ 2 ^ i.val + 1) = 1)
    (hord : ∀ r : ℕ, 1 ≤ r → r < Module.finrank (ZMod 2) F →
      ∃ (i j : Fin (Module.finrank (ZMod 2) F))
        (hi : i ∈ linearizedSupport (A : F →ₗ[ZMod 2] F))
        (hj : j ∈ linearizedSupport (A : F →ₗ[ZMod 2] F)),
        ¬ (orderOf (coeffRatioUnit hi hj) ∣ 2 ^ r - 1)) :
    linearStabilizer (transformedInv A 0) = ⊥ := by
  let _ := Fintype.ofFinite F
  classical
  rw [eq_bot_iff]
  intro T hT
  rw [Subgroup.mem_bot]
  obtain ⟨a, r, hr, hT_eq, _, _⟩ :=
    (mem_linearStabilizer_transformedInv_iff_semilinear hn A 0 T).mp hT
  subst hT_eq
  by_cases hr0 : r = 0
  · subst hr0
    have hpow_one : ∀ i ∈ linearizedSupport (A : F →ₗ[ZMod 2] F),
        a ^ (2 ^ i.val + 1) = 1 := by
      intro i hi
      have h1 := (coefficient_compatibility hn A a 0 hr hT).1 i hi
      simpa using h1
    have hdvd_finset :
        orderOf a ∣ (linearizedSupport (A : F →ₗ[ZMod 2] F)).gcd fun i ↦ 2 ^ i.val + 1 :=
      Finset.dvd_gcd fun i hi ↦ orderOf_dvd_of_pow_eq_one (hpow_one i hi)
    have hcard_units : Fintype.card Fˣ = 2 ^ Module.finrank (ZMod 2) F - 1 := by
      rw [Fintype.card_units, Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card]
    have hdvd_card : orderOf a ∣ 2 ^ Module.finrank (ZMod 2) F - 1 := by
      rw [← hcard_units]
      exact orderOf_dvd_card
    have hdvd_gcd : orderOf a ∣
        Nat.gcd (2 ^ Module.finrank (ZMod 2) F - 1)
          ((linearizedSupport (A : F →ₗ[ZMod 2] F)).gcd fun i ↦ 2 ^ i.val + 1) :=
      Nat.dvd_gcd hdvd_card hdvd_finset
    rw [hgcd, Nat.dvd_one, orderOf_eq_one_iff] at hdvd_gcd
    subst hdvd_gcd
    ext x
    simp
  · obtain ⟨i, j, hi, hj, hnot_dvd⟩ := hord r (Nat.one_le_iff_ne_zero.mpr hr0) hr
    have hratio_pow := coefficient_compatibility_ratio_natPow hn A a r hr hT hi hj
    exact False.elim (hnot_dvd (orderOf_dvd_of_pow_eq_one hratio_pow))

/-- Basis rigidity corollary of `\label{thm:coefficient-rigidity}`: under the hypotheses of
`linearStabilizer_comp_fieldInv_eq_bot_of_coeff`, `A \circ J_n` is basis rigid. -/
theorem isBasisRigid_comp_fieldInv_of_coeff {F : Type*} [Field F] [Finite F]
    [CharP F 2] [Algebra (ZMod 2) F] (hn : 4 ≤ Module.finrank (ZMod 2) F)
    (A : F ≃ₗ[ZMod 2] F)
    (hgcd : Nat.gcd (2 ^ Module.finrank (ZMod 2) F - 1)
      ((linearizedSupport (A : F →ₗ[ZMod 2] F)).gcd fun i ↦ 2 ^ i.val + 1) = 1)
    (hord : ∀ r : ℕ, 1 ≤ r → r < Module.finrank (ZMod 2) F →
      ∃ (i j : Fin (Module.finrank (ZMod 2) F))
        (hi : i ∈ linearizedSupport (A : F →ₗ[ZMod 2] F))
        (hj : j ∈ linearizedSupport (A : F →ₗ[ZMod 2] F)),
        ¬ (orderOf (coeffRatioUnit hi hj) ∣ 2 ^ r - 1)) :
    IsBasisRigid (Module.finrank (ZMod 2) F) (transformedInv A 0) :=
  (isBasisRigid_iff_linearStabilizer_eq_bot (transformedInv A 0)
    ⟨Module.finBasis (ZMod 2) F⟩).mpr
    (linearStabilizer_comp_fieldInv_eq_bot_of_coeff hn A hgcd hord)

/-- Automatic coprime exponent condition (`arXiv:2609.13644v1`, `\label{rem:lambda-zero}`,
Remark 1): if `\lambda_0 \neq 0`, then `0 \in S_A` contributes `2^0 + 1 = 2`, whereas `2^n - 1`
is odd, forcing `\gcd(2^n - 1, \{2^i + 1 : i \in S_A\}) = 1`. -/
theorem gcd_coeff_exponents_eq_one_of_coeff_zero_ne_zero {F : Type*} [Field F] [Finite F]
    [CharP F 2] [Algebra (ZMod 2) F] (A : F ≃ₗ[ZMod 2] F)
    (h0 : linearizedCoeffs (A : F →ₗ[ZMod 2] F) ⟨0, Module.finrank_pos⟩ ≠ 0) :
    Nat.gcd (2 ^ Module.finrank (ZMod 2) F - 1)
      ((linearizedSupport (A : F →ₗ[ZMod 2] F)).gcd fun i ↦ 2 ^ i.val + 1) = 1 := by
  let i₀ : Fin (Module.finrank (ZMod 2) F) := ⟨0, Module.finrank_pos⟩
  have hi₀ : i₀ ∈ linearizedSupport (A : F →ₗ[ZMod 2] F) := mem_linearizedSupport.mpr h0
  have hdvd2 : ((linearizedSupport (A : F →ₗ[ZMod 2] F)).gcd fun i ↦ 2 ^ i.val + 1) ∣ 2 :=
    Finset.gcd_dvd hi₀
  set g := Nat.gcd (2 ^ Module.finrank (ZMod 2) F - 1)
    ((linearizedSupport (A : F →ₗ[ZMod 2] F)).gcd fun i ↦ 2 ^ i.val + 1)
  have hg_dvd2 : g ∣ 2 := Nat.dvd_trans (Nat.gcd_dvd_right _ _) hdvd2
  have hg_dvd_odd : g ∣ 2 ^ Module.finrank (ZMod 2) F - 1 := Nat.gcd_dvd_left _ _
  rcases (Nat.dvd_prime Nat.prime_two).mp hg_dvd2 with hg1 | hg2
  · exact hg1
  · exfalso
    rw [hg2] at hg_dvd_odd
    have hn_pos : 1 ≤ Module.finrank (ZMod 2) F := Module.finrank_pos
    have hpow_even : 2 ∣ 2 ^ Module.finrank (ZMod 2) F :=
      dvd_pow_self 2 (Nat.one_le_iff_ne_zero.mp hn_pos)
    have hpow_pos : 1 ≤ 2 ^ Module.finrank (ZMod 2) F := Nat.one_le_two_pow
    omega

/-- Simplified rigidity criterion combining Theorem 8 (`\label{thm:coefficient-rigidity}`) and
Remark 1 (`\label{rem:lambda-zero}`) when `\lambda_0 \neq 0`. -/
theorem linearStabilizer_comp_fieldInv_eq_bot_of_coeff_zero {F : Type*} [Field F] [Finite F]
    [CharP F 2] [Algebra (ZMod 2) F] (hn : 4 ≤ Module.finrank (ZMod 2) F)
    (A : F ≃ₗ[ZMod 2] F)
    (h0 : linearizedCoeffs (A : F →ₗ[ZMod 2] F) ⟨0, Module.finrank_pos⟩ ≠ 0)
    (hord : ∀ r : ℕ, 1 ≤ r → r < Module.finrank (ZMod 2) F →
      ∃ (i j : Fin (Module.finrank (ZMod 2) F))
        (hi : i ∈ linearizedSupport (A : F →ₗ[ZMod 2] F))
        (hj : j ∈ linearizedSupport (A : F →ₗ[ZMod 2] F)),
        ¬ (orderOf (coeffRatioUnit hi hj) ∣ 2 ^ r - 1)) :
    linearStabilizer (transformedInv A 0) = ⊥ :=
  linearStabilizer_comp_fieldInv_eq_bot_of_coeff hn A
    (gcd_coeff_exponents_eq_one_of_coeff_zero_ne_zero A h0) hord

/-- Basis rigidity corollary combining Theorem 8 (`\label{thm:coefficient-rigidity}`) and
Remark 1 (`\label{rem:lambda-zero}`) when `\lambda_0 \neq 0`. -/
theorem isBasisRigid_comp_fieldInv_of_coeff_zero {F : Type*} [Field F] [Finite F]
    [CharP F 2] [Algebra (ZMod 2) F] (hn : 4 ≤ Module.finrank (ZMod 2) F)
    (A : F ≃ₗ[ZMod 2] F)
    (h0 : linearizedCoeffs (A : F →ₗ[ZMod 2] F) ⟨0, Module.finrank_pos⟩ ≠ 0)
    (hord : ∀ r : ℕ, 1 ≤ r → r < Module.finrank (ZMod 2) F →
      ∃ (i j : Fin (Module.finrank (ZMod 2) F))
        (hi : i ∈ linearizedSupport (A : F →ₗ[ZMod 2] F))
        (hj : j ∈ linearizedSupport (A : F →ₗ[ZMod 2] F)),
        ¬ (orderOf (coeffRatioUnit hi hj) ∣ 2 ^ r - 1)) :
    IsBasisRigid (Module.finrank (ZMod 2) F) (transformedInv A 0) :=
  isBasisRigid_comp_fieldInv_of_coeff hn A
    (gcd_coeff_exponents_eq_one_of_coeff_zero_ne_zero A h0) hord

end DeterministicRigidity

end Papers.arxiv_2609_13644
