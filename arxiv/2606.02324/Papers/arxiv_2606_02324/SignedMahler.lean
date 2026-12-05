module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Cao Minh, Nguyen Vu Hoang Minh, Dung
   Nguyen, Tung T. Nguyen, Nguyen Duy Tan, Duong Tran, "Cyclotomic factors of rational necklace
   functions", arXiv:2606.02324 (v1), https://arxiv.org/abs/2606.02324. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2606_02324.Defs

import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Signed Mahler Algebra, Substitutions, Complex Evaluation, and Basic Examples

This module formalizes the first part of Section 3 of `arXiv:2606.02324v1` (lines 937–959, 987):

1. **Signed Mahler algebra and action (Definition 3.1)**: the odd-exponent signed substitution
   endomorphisms `signSubst` ($f(X) \mapsto f(\varepsilon X)$) and `signedSubst`
   ($f(X) \mapsto f(\varepsilon X^m) = f((\varepsilon X)^m)$), the signed Mahler action
   `signedMahlerAction` of $R^\pm = \mathbb{Z}[\{\pm 1\} \times \mathbb{Z}^{\mathrm{odd}}]$ on
   $\mathbb{Q}(X)$, its annihilator ideal `signedMahlerAnnihilator`, the symmetry generators
   `signedSymmetryPlus` and `signedSymmetryMinus`, the embedding `oddMahlerToSigned`, and the
   signed Möbius–Mahler element `signedPsi`.
2. **Complex signed evaluation**: `signedPow` ($\xi^{(\varepsilon, m)} = \varepsilon \xi^m$) and
   pole-freeness / evaluation compatibility for `signSubst`, `signedSubst`, and
   `signedMahlerAction`.
3. **Examples 3.2 and 3.3**: characterization of odd and even rational functions via
   `signedSymmetryPlus`/`signedSymmetryMinus`, action on odd powers $X^n$, and the symmetry
   $f_2(X) + f_2(-1/X) = 0$ for $f_2(X) = X / (1 + X^2)$.

Modular reductions, cyclotomic factor criteria (Propositions 3.4–3.5, Theorem 3.6, Example 3.7,
Lemmas 3.8–3.9, and Theorems 3.10–3.11) continue in `SignedCongruence.lean`.

## Main declarations

- `Papers.«arxiv-2606.02324».mkOddInt`, `Papers.«arxiv-2606.02324».negOneOddInt`,
  `Papers.«arxiv-2606.02324».oddToNonZeroInt`, `Papers.«arxiv-2606.02324».flipSign`
- `Papers.«arxiv-2606.02324».signSubst`, `Papers.«arxiv-2606.02324».signedSubst`,
  `Papers.«arxiv-2606.02324».signedSubst_eq_substZPow_comp_signSubst`
- `Papers.«arxiv-2606.02324».signedMahlerAction`,
  `Papers.«arxiv-2606.02324».signedMahlerAnnihilator`,
  `Papers.«arxiv-2606.02324».signedSymmetryPlus`, `Papers.«arxiv-2606.02324».signedSymmetryMinus`
- `Papers.«arxiv-2606.02324».oddMahlerToSigned`, `Papers.«arxiv-2606.02324».signedPsi`,
  `Papers.«arxiv-2606.02324».signedMahlerAction_signedPsi`
- `Papers.«arxiv-2606.02324».signedPow`,
  `Papers.«arxiv-2606.02324».isDefinedAt_signedMahlerAction_and_evalComplex`

## Source correspondence

- `REU2025_arxiv.tex` (`arXiv:2606.02324v1`):
  - Definition 3.1 & action (lines 944–951): `oddToNonZeroInt`, `signSubst`, `signedSubst`,
    `signedSubst_eq_substZPow_comp_signSubst`, `signedMahlerAction`, `signedMahlerAnnihilator`,
    `oddMahlerToSigned`, `signedPsi`, `signedMahlerAction_signedPsi`.
  - Examples 3.2 & 3.3 (lines 952–959): `signedMahlerAction_signedSymmetryPlus`,
    `signedSymmetryPlus_mem_annihilator_iff`, `signedMahlerAction_negOne_one_X_zpow`,
    `signedMahlerAction_negOne_negOne_X_zpow`, `example33_ratFunc_symmetry`.
  - Complex signed power (line 987): `signedPow`, `isDefinedAt_signSubst_and_evalComplex`,
    `isDefinedAt_signedSubst_and_evalComplex`, `isDefinedAt_signedMahlerAction_and_evalComplex`.
-/

public section

namespace Papers.arxiv_2606_02324

open Polynomial
open scoped ArithmeticFunction.Moebius nonZeroDivisors

/-! ### Signed Mahler Algebra Carriers and Substitutions -/

private lemma int_units_mul_self (ε : ℤˣ) : ε * ε = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> decide

private lemma int_units_coe_mul_self (ε : ℤˣ) : (ε : ℤ) * (ε : ℤ) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> decide

private lemma int_units_zpow_of_odd {K : Type*} [DivisionRing K] (ε : ℤˣ) {m : ℤ} (hm : Odd m) :
    ((ε : ℤ) : K) ^ m = ((ε : ℤ) : K) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · obtain ⟨k, rfl⟩ := hm
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul, zpow_two, neg_one_mul, neg_neg,
      one_zpow, zpow_one, one_mul]

private lemma zsmul_zpow_of_odd {K : Type*} [Field K] (ε : ℤˣ) (x : K) {m : ℤ} (hm : Odd m) :
    ((ε : ℤ) • x) ^ m = (ε : ℤ) • (x ^ m) := by
  rw [zsmul_eq_mul, mul_zpow, int_units_zpow_of_odd ε hm, zsmul_eq_mul]

private lemma end_finset_sum_apply_signed {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (s : Finset ι) (L : ι → Module.End R M) (x : M) :
    (∑ i ∈ s, L i) x = ∑ i ∈ s, L i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma ratFunc_algHom_ext_X {φ ψ : RatFunc ℚ →ₐ[ℚ] RatFunc ℚ}
    (hX : φ RatFunc.X = ψ RatFunc.X) : φ = ψ := by
  apply AlgHom.ext; intro f
  have hpoly : ∀ p : ℚ[X],
      φ (algebraMap ℚ[X] (RatFunc ℚ) p) = ψ (algebraMap ℚ[X] (RatFunc ℚ) p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add g h hg hh => rw [map_add, map_add, map_add, hg, hh]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul,
        map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, hX]
      have hC : RatFunc.C c = algebraMap ℚ (RatFunc ℚ) c := by simp
      rw [hC, AlgHom.commutes, AlgHom.commutes]
  conv_lhs => rw [← RatFunc.num_div_denom f]
  conv_rhs => rw [← RatFunc.num_div_denom f]
  rw [map_div₀, map_div₀, hpoly f.num, hpoly f.denom]

private lemma aeval_sign_X_eq_comp (ε : ℤˣ) (p : ℚ[X]) :
    Polynomial.aeval ((ε : ℤ) • (RatFunc.X : RatFunc ℚ)) p =
      algebraMap ℚ[X] (RatFunc ℚ) (p.comp ((ε : ℤ) • X)) := by
  induction p using Polynomial.induction_on' with
  | add g h hg hh => rw [map_add, hg, hh, Polynomial.add_comp, map_add]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.monomial_comp, map_mul, map_pow, map_zsmul,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    have hC : (algebraMap ℚ (RatFunc ℚ)) c = RatFunc.C c := by simp
    rw [hC]

/-- Named constructor for `oddIntSubmonoid` from an odd integer. -/
def mkOddInt (m : ℤ) (hm : Odd m) : oddIntSubmonoid :=
  ⟨m, mem_oddIntSubmonoid_iff.mpr hm⟩

@[simp, grind =]
theorem coe_mkOddInt (m : ℤ) (hm : Odd m) : (mkOddInt m hm : ℤ) = m := by rfl

/-- Canonical element $-1 \in \mathbb{Z}^{\mathrm{odd}}$. -/
def negOneOddInt : oddIntSubmonoid := mkOddInt (-1) (odd_neg.mpr odd_one)

@[simp, grind =]
theorem coe_negOneOddInt : (negOneOddInt : ℤ) = -1 := by rfl

/-- Canonical injective monoid homomorphism $\mathbb{Z}^{\mathrm{odd}} \hookrightarrow
\mathbb{Z}^\circ$. -/
def oddToNonZeroInt : oddIntSubmonoid →* ℤ⁰ where
  toFun m := ⟨(m : ℤ), mem_nonZeroDivisors_of_ne_zero (oddIntSubmonoid_coe_ne_zero m)⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

@[simp, grind =]
theorem coe_oddToNonZeroInt (m : oddIntSubmonoid) : (oddToNonZeroInt m : ℤ) = (m : ℤ) := by rfl

theorem oddToNonZeroInt_injective : Function.Injective oddToNonZeroInt := by
  intro a b h
  exact Subtype.ext (congrArg (fun x : ℤ⁰ ↦ (x : ℤ)) h)

@[simp]
theorem oddToNonZeroInt_negOneOddInt : oddToNonZeroInt negOneOddInt = negOneNonZeroInt :=
  Subtype.ext (by rw [coe_oddToNonZeroInt, coe_negOneOddInt, coe_negOneNonZeroInt])

/-- Sign-flip involution $(\varepsilon, m) \mapsto (-\varepsilon, m)$ on
$\{\pm 1\} \times \mathbb{Z}^{\mathrm{odd}}$. -/
def flipSign (g : ℤˣ × oddIntSubmonoid) : ℤˣ × oddIntSubmonoid := (-g.1, g.2)

theorem flipSign_def (g : ℤˣ × oddIntSubmonoid) : flipSign g = (-g.1, g.2) := by rfl

@[simp, grind =]
theorem flipSign_flipSign (g : ℤˣ × oddIntSubmonoid) : flipSign (flipSign g) = g := by
  ext <;> simp [flipSign]

theorem flipSign_involutive : Function.Involutive flipSign := flipSign_flipSign

theorem mem_image_flipSign_iff {s : Finset (ℤˣ × oddIntSubmonoid)} {g : ℤˣ × oddIntSubmonoid} :
    g ∈ s.image flipSign ↔ flipSign g ∈ s := by
  constructor
  · intro hg
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
    simpa using hh
  · intro hg
    exact Finset.mem_image.mpr ⟨flipSign g, hg, flipSign_flipSign g⟩

/-- Injectivity of the signed polynomial evaluation $p(X) \mapsto p(\varepsilon X)$ in
$\mathbb{Q}(X)$ for $\varepsilon \in \{\pm 1\}$. -/
theorem aeval_sign_X_injective (ε : ℤˣ) :
    Function.Injective
      (Polynomial.aeval ((ε : ℤ) • (RatFunc.X : RatFunc ℚ)) : ℚ[X] →ₐ[ℚ] RatFunc ℚ) := by
  intro p q hpq
  rw [aeval_sign_X_eq_comp ε p, aeval_sign_X_eq_comp ε q] at hpq
  have hEq : p.comp ((ε : ℤ) • X) = q.comp ((ε : ℤ) • X) := RatFunc.algebraMap_injective ℚ hpq
  have hinv : ∀ r : ℚ[X], (r.comp ((ε : ℤ) • X)).comp ((ε : ℤ) • X) = r := by
    intro r
    rw [Polynomial.comp_assoc, zsmul_eq_mul, Polynomial.mul_comp, Polynomial.intCast_comp,
      Polynomial.X_comp, ← mul_assoc, ← Int.cast_mul, int_units_coe_mul_self,
      Int.cast_one, one_mul, Polynomial.comp_X]
  rw [← hinv p, hEq, hinv q]

/-- The $\mathbb{Q}$-algebra endomorphism $f(X) \mapsto f(\varepsilon X)$ of $\mathbb{Q}(X)$ for
$\varepsilon \in \{\pm 1\}$. -/
noncomputable def signSubst (ε : ℤˣ) : RatFunc ℚ →ₐ[ℚ] RatFunc ℚ :=
  { RatFunc.liftRingHom
      (Polynomial.aeval ((ε : ℤ) • (RatFunc.X : RatFunc ℚ)) : ℚ[X] →ₐ[ℚ] RatFunc ℚ).toRingHom
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_sign_X_injective ε)) with
    commutes' c := by simp }

theorem signSubst_def (ε : ℤˣ) :
    signSubst ε =
      { RatFunc.liftRingHom
          (Polynomial.aeval ((ε : ℤ) • (RatFunc.X : RatFunc ℚ)) : ℚ[X] →ₐ[ℚ] RatFunc ℚ).toRingHom
          (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_sign_X_injective ε)) with
        commutes' c := by simp } := by
  rfl

theorem signSubst_apply_div (ε : ℤˣ) (p q : ℚ[X]) :
    signSubst ε (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) =
      Polynomial.aeval ((ε : ℤ) • (RatFunc.X : RatFunc ℚ)) p /
        Polynomial.aeval ((ε : ℤ) • (RatFunc.X : RatFunc ℚ)) q :=
  RatFunc.liftRingHom_apply_div
    (Polynomial.aeval ((ε : ℤ) • (RatFunc.X : RatFunc ℚ)) : ℚ[X] →ₐ[ℚ] RatFunc ℚ).toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_sign_X_injective ε)) p q

@[simp, grind =]
theorem signSubst_algebraMap (ε : ℤˣ) (p : ℚ[X]) :
    signSubst ε (algebraMap ℚ[X] (RatFunc ℚ) p) =
      Polynomial.aeval ((ε : ℤ) • (RatFunc.X : RatFunc ℚ)) p := by
  simpa using signSubst_apply_div ε p 1

@[simp, grind =]
theorem signSubst_X (ε : ℤˣ) : signSubst ε RatFunc.X = (ε : ℤ) • RatFunc.X := by
  conv_lhs => rw [← RatFunc.algebraMap_X]
  rw [signSubst_algebraMap, Polynomial.aeval_X]

@[simp]
theorem signSubst_one : signSubst 1 = AlgHom.id ℚ (RatFunc ℚ) :=
  ratFunc_algHom_ext_X (by simp)

theorem signSubst_comp (ε₁ ε₂ : ℤˣ) :
    (signSubst ε₁).comp (signSubst ε₂) = signSubst (ε₁ * ε₂) := by
  apply ratFunc_algHom_ext_X
  rw [AlgHom.comp_apply, signSubst_X, map_zsmul, signSubst_X, signSubst_X, smul_smul,
    Units.val_mul, mul_comm]

@[simp]
theorem signSubst_signSubst (ε₁ ε₂ : ℤˣ) (f : RatFunc ℚ) :
    signSubst ε₁ (signSubst ε₂ f) = signSubst (ε₁ * ε₂) f :=
  AlgHom.congr_fun (signSubst_comp ε₁ ε₂) f

/-- Because $m \in \mathbb{Z}^{\mathrm{odd}}$ is odd, $f((\varepsilon X)^m) = f(\varepsilon X^m)$.
-/
theorem signSubst_comp_substZPow_odd (ε : ℤˣ) (m : oddIntSubmonoid) :
    (signSubst ε).comp (substZPow (oddToNonZeroInt m)) =
      (substZPow (oddToNonZeroInt m)).comp (signSubst ε) := by
  apply ratFunc_algHom_ext_X
  simp only [AlgHom.comp_apply, substZPow_X, coe_oddToNonZeroInt, map_zpow₀, signSubst_X,
    map_zsmul]
  exact zsmul_zpow_of_odd ε RatFunc.X (oddIntSubmonoid_coe_odd m)

/-- The signed Mahler substitution endomorphism $f(X) \mapsto f((\varepsilon X)^m) =
f(\varepsilon X^m)$ for $(\varepsilon, m) \in \{\pm 1\} \times \mathbb{Z}^{\mathrm{odd}}$. -/
noncomputable def signedSubst (g : ℤˣ × oddIntSubmonoid) : RatFunc ℚ →ₐ[ℚ] RatFunc ℚ :=
  (signSubst g.1).comp (substZPow (oddToNonZeroInt g.2))

theorem signedSubst_def (g : ℤˣ × oddIntSubmonoid) :
    signedSubst g = (signSubst g.1).comp (substZPow (oddToNonZeroInt g.2)) := by rfl

/-- Explicit identity $f((\varepsilon X)^m) = f(\varepsilon X^m)$ for
$g = (\varepsilon, m) \in \{\pm 1\} \times \mathbb{Z}^{\mathrm{odd}}$. -/
theorem signedSubst_eq_substZPow_comp_signSubst (g : ℤˣ × oddIntSubmonoid) :
    signedSubst g = (substZPow (oddToNonZeroInt g.2)).comp (signSubst g.1) :=
  signSubst_comp_substZPow_odd g.1 g.2

@[simp, grind =]
theorem signedSubst_X (g : ℤˣ × oddIntSubmonoid) :
    signedSubst g RatFunc.X = (g.1 : ℤ) • ((RatFunc.X : RatFunc ℚ) ^ (g.2 : ℤ)) := by
  rw [signedSubst_eq_substZPow_comp_signSubst]
  simp

@[simp]
theorem signedSubst_one : signedSubst 1 = AlgHom.id ℚ (RatFunc ℚ) :=
  ratFunc_algHom_ext_X (by simp)

theorem signedSubst_comp (g₁ g₂ : ℤˣ × oddIntSubmonoid) :
    (signedSubst g₁).comp (signedSubst g₂) = signedSubst (g₁ * g₂) := by
  apply ratFunc_algHom_ext_X
  rw [AlgHom.comp_apply, signedSubst_X, map_zsmul, map_zpow₀, signedSubst_X,
    zsmul_zpow_of_odd g₁.1 _ (oddIntSubmonoid_coe_odd g₂.2), smul_smul, ← zpow_mul,
    signedSubst_X, Prod.fst_mul, Prod.snd_mul, Units.val_mul, Submonoid.coe_mul,
    mul_comm (g₂.1 : ℤ)]

@[simp]
theorem signedSubst_signedSubst (g₁ g₂ : ℤˣ × oddIntSubmonoid) (f : RatFunc ℚ) :
    signedSubst g₁ (signedSubst g₂ f) = signedSubst (g₁ * g₂) f :=
  AlgHom.congr_fun (signedSubst_comp g₁ g₂) f

/-- Action of the signed Mahler algebra $R^\pm = \mathbb{Z}[\{\pm 1\} \times
\mathbb{Z}^{\mathrm{odd}}]$ on $\mathbb{Q}(X)$ sending
$\sum a_{\varepsilon, m} [(\varepsilon, m)]$ to $f(X) \mapsto \sum a_{\varepsilon, m}
f(\varepsilon X^m)$. -/
noncomputable def signedMahlerAction :
    MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid) →+* Module.End ℚ (RatFunc ℚ) :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom (Module.End ℚ (RatFunc ℚ)))
    { toFun g := (signedSubst g).toLinearMap
      map_one' := by ext f; simp
      map_mul' g₁ g₂ := by ext f; simp [mul_apply_eq_comp] }
    fun x y ↦ by ext f; simp [mul_apply_eq_comp]

theorem signedMahlerAction_def :
    signedMahlerAction =
      MonoidAlgebra.liftNCRingHom (Int.castRingHom (Module.End ℚ (RatFunc ℚ)))
        { toFun g := (signedSubst g).toLinearMap
          map_one' := by ext f; simp
          map_mul' g₁ g₂ := by ext f; simp [mul_apply_eq_comp] }
        (fun x y ↦ by ext f; simp [mul_apply_eq_comp]) := by
  rfl

@[simp, grind =]
theorem signedMahlerAction_single (g : ℤˣ × oddIntSubmonoid) (c : ℤ) (f : RatFunc ℚ) :
    signedMahlerAction (MonoidAlgebra.single g c) f = c • signedSubst g f := by
  rw [signedMahlerAction_def, MonoidAlgebra.liftNCRingHom_single]
  simp [mul_apply_eq_comp]

theorem signedMahlerAction_eq_sum_support (α : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid))
    (f : RatFunc ℚ) :
    signedMahlerAction α f = ∑ g ∈ α.coeff.support, α.coeff g • signedSubst g f := by
  conv_lhs => rw [monoidAlgebra_eq_sum_support α]
  rw [map_sum, end_finset_sum_apply_signed]
  simp

/-- The signed Mahler annihilator ideal $\mathrm{Ann}_{R^\pm}(f) = \{r \in R^\pm \mid r f = 0\}$.
-/
noncomputable def signedMahlerAnnihilator (f : RatFunc ℚ) :
    Ideal (MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)) where
  carrier := {r | signedMahlerAction r f = 0}
  add_mem' {a b} ha hb := by
    change signedMahlerAction (a + b) f = 0
    rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  zero_mem' := by change signedMahlerAction 0 f = 0; simp
  smul_mem' c {a} ha := by
    change signedMahlerAction (c * a) f = 0
    rw [map_mul, mul_apply_eq_comp, ha, map_zero]

theorem signedMahlerAnnihilator_def (f : RatFunc ℚ) :
    (signedMahlerAnnihilator f : Set (MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid))) =
      {r | signedMahlerAction r f = 0} := by
  rfl

@[simp, grind =]
theorem mem_signedMahlerAnnihilator_iff {f : RatFunc ℚ}
    {r : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)} :
    r ∈ signedMahlerAnnihilator f ↔ signedMahlerAction r f = 0 :=
  Iff.rfl

/-- Odd-function symmetry generator $[(1, 1)] + [(-1, 1)] \in R^\pm$. -/
noncomputable def signedSymmetryPlus : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid) :=
  MonoidAlgebra.single (1, 1) 1 + MonoidAlgebra.single (-1, 1) 1

theorem signedSymmetryPlus_def :
    signedSymmetryPlus = MonoidAlgebra.single (1, 1) 1 + MonoidAlgebra.single (-1, 1) 1 := by rfl

/-- Even-function symmetry generator $[(1, 1)] - [(-1, 1)] \in R^\pm$. -/
noncomputable def signedSymmetryMinus : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid) :=
  MonoidAlgebra.single (1, 1) 1 - MonoidAlgebra.single (-1, 1) 1

theorem signedSymmetryMinus_def :
    signedSymmetryMinus = MonoidAlgebra.single (1, 1) 1 - MonoidAlgebra.single (-1, 1) 1 := by rfl

/-- Canonical embedding $\mathbb{Z}^{\mathrm{odd}} \hookrightarrow \{\pm 1\} \times
\mathbb{Z}^{\mathrm{odd}}$ sending $e \mapsto (1, e)$. -/
def oddToSigned : oddIntSubmonoid →* ℤˣ × oddIntSubmonoid where
  toFun e := (1, e)
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

@[simp, grind =]
theorem oddToSigned_apply (e : oddIntSubmonoid) : oddToSigned e = (1, e) := by rfl

theorem oddToSigned_injective : Function.Injective oddToSigned := fun _ _ h ↦ congrArg Prod.snd h

/-- Canonical embedding $\mathbb{Z}[\mathbb{Z}^{\mathrm{odd}}] \hookrightarrow R^\pm$ sending
$[e] \mapsto [(1, e)]$. -/
noncomputable def oddMahlerToSigned :
    MonoidAlgebra ℤ oddIntSubmonoid →+* MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid) :=
  MonoidAlgebra.mapDomainRingHom ℤ oddToSigned

theorem oddMahlerToSigned_def :
    oddMahlerToSigned = MonoidAlgebra.mapDomainRingHom ℤ oddToSigned := by rfl

@[simp, grind =]
theorem oddMahlerToSigned_single (e : oddIntSubmonoid) (c : ℤ) :
    oddMahlerToSigned (MonoidAlgebra.single e c) = MonoidAlgebra.single (1, e) c := by
  simp [oddMahlerToSigned]

theorem oddMahlerToSigned_injective : Function.Injective oddMahlerToSigned :=
  MonoidAlgebra.mapDomain_injective oddToSigned_injective

/-- Möbius–Mahler element $\psi_n \in \mathbb{Z}[\mathbb{Z}^{\mathrm{odd}}]$ summing over odd
divisors of $n$. -/
noncomputable def oddPsi (n : ℕ) : MonoidAlgebra ℤ oddIntSubmonoid :=
  ∑ d ∈ n.divisors, if hd : Odd (d : ℤ) then MonoidAlgebra.single (mkOddInt (d : ℤ) hd) (μ d) else 0

theorem oddPsi_def (n : ℕ) :
    oddPsi n =
      ∑ d ∈ n.divisors,
        if hd : Odd (d : ℤ) then MonoidAlgebra.single (mkOddInt (d : ℤ) hd) (μ d) else 0 := by
  rfl

/-- Embedded Möbius–Mahler element $\psi_n \in R^\pm$ for odd $n$. -/
noncomputable def signedPsi (n : ℕ) : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid) :=
  oddMahlerToSigned (oddPsi n)

theorem signedPsi_def (n : ℕ) : signedPsi n = oddMahlerToSigned (oddPsi n) := by rfl

theorem signedPsi_eq_sum_divisors (n : ℕ) :
    signedPsi n =
      ∑ d ∈ n.divisors,
        if hd : Odd (d : ℤ) then MonoidAlgebra.single (1, mkOddInt (d : ℤ) hd) (μ d) else 0 := by
  rw [signedPsi_def, oddPsi_def, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hd : Odd (d : ℤ)
  · rw [dite_eq_left hd, dite_eq_left hd, oddMahlerToSigned_single]
  · rw [dite_eq_right hd, dite_eq_right hd, map_zero]

/-- For odd $n$, the signed Mahler action of $\psi_n \in R^\pm$ agrees with the generalized
necklace rational function $M_n(f)$. -/
theorem signedMahlerAction_signedPsi {n : ℕ} (hn : Odd n) (f : RatFunc ℚ) :
    signedMahlerAction (signedPsi n) f = necklaceRatFunc n f := by
  rw [signedPsi_eq_sum_divisors, necklaceRatFunc_def, mahlerPsi_eq_sum_divisors,
    map_sum, map_sum, end_finset_sum_apply_signed, end_finset_sum_apply_signed]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (Nat.mem_divisors.mp hd).2 hdvd)
  have hd_odd : Odd (d : ℤ) := by
    obtain ⟨k, hk⟩ := hn.of_dvd_nat hdvd
    exact ⟨(k : ℤ), by exact_mod_cast hk⟩
  rw [dite_eq_left hd_odd, dite_eq_left hd_pos, signedMahlerAction_single, mahlerAction_single,
    signedSubst_def, AlgHom.comp_apply, signSubst_one, AlgHom.id_apply]
  have hEq : oddToNonZeroInt (mkOddInt (d : ℤ) hd_odd) =
      ⟨(d : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩ :=
    Subtype.ext rfl
  rw [hEq]

/-! ### Complex Signed Evaluation and Pole-Freeness -/

/-- Complex signed power $\xi^{(\varepsilon, m)} = \varepsilon \xi^m \in \mathbb{C}$ for
$(\varepsilon, m) \in \{\pm 1\} \times \mathbb{Z}^{\mathrm{odd}}$. -/
noncomputable def signedPow (ξ : ℂ) (g : ℤˣ × oddIntSubmonoid) : ℂ :=
  (g.1 : ℤ) • ξ ^ (g.2 : ℤ)

theorem signedPow_def (ξ : ℂ) (g : ℤˣ × oddIntSubmonoid) :
    signedPow ξ g = (g.1 : ℤ) • ξ ^ (g.2 : ℤ) := by rfl

@[simp]
theorem signedPow_flipSign (ξ : ℂ) (g : ℤˣ × oddIntSubmonoid) :
    signedPow ξ (flipSign g) = -signedPow ξ g := by
  simp [signedPow, flipSign]

/-- Sign substitution $f(\varepsilon X)$ preserves definedness and evaluates as
$f(\varepsilon \xi)$. -/
theorem isDefinedAt_signSubst_and_evalComplex {f : RatFunc ℚ} {ε : ℤˣ} {ξ : ℂ}
    (hf : isDefinedAt f ((ε : ℤ) • ξ)) :
    isDefinedAt (signSubst ε f) ξ ∧
      evalComplex (signSubst ε f) ξ = evalComplex f ((ε : ℤ) • ξ) := by
  have heval : ∀ r : ℚ[X],
      Polynomial.aeval ξ (r.comp ((ε : ℤ) • X)) = Polynomial.aeval ((ε : ℤ) • ξ) r := by
    intro r
    rw [Polynomial.aeval_comp, map_zsmul, Polynomial.aeval_X]
  have hdiv : signSubst ε f =
      algebraMap ℚ[X] (RatFunc ℚ) (f.num.comp ((ε : ℤ) • X)) /
        algebraMap ℚ[X] (RatFunc ℚ) (f.denom.comp ((ε : ℤ) • X)) := by
    conv_lhs => rw [← RatFunc.num_div_denom f]
    rw [signSubst_apply_div, aeval_sign_X_eq_comp, aeval_sign_X_eq_comp]
  have hQ : Polynomial.aeval ξ (f.denom.comp ((ε : ℤ) • X)) ≠ 0 := by
    rw [heval]
    exact (isDefinedAt_iff _ _).mp hf
  exact ⟨(isDefinedAt_iff_exists_div _ _).mpr ⟨_, _, hdiv, hQ⟩,
    by rw [evalComplex_eq_div_of_eq_div hdiv hQ, heval, heval, ← evalComplex_eq_num_div_denom]⟩

@[simp]
theorem isDefinedAt_signSubst_iff (f : RatFunc ℚ) (ε : ℤˣ) (ξ : ℂ) :
    isDefinedAt (signSubst ε f) ξ ↔ isDefinedAt f ((ε : ℤ) • ξ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (isDefinedAt_signSubst_and_evalComplex h).1⟩
  have hξ : (ε : ℤ) • ((ε : ℤ) • ξ) = ξ := by
    rw [smul_smul, int_units_coe_mul_self, one_zsmul]
  have h1 := (isDefinedAt_signSubst_and_evalComplex (f := signSubst ε f) (ε := ε)
    (ξ := (ε : ℤ) • ξ) (hξ.symm ▸ h)).1
  rwa [signSubst_signSubst, int_units_mul_self, signSubst_one, AlgHom.id_apply] at h1

/-- Signed substitution $f(\varepsilon X^m)$ preserves definedness and evaluates as
$f(\xi^{(\varepsilon, m)})$ whenever $(m : \mathbb{Z}) > 0$ or $\xi \neq 0$. -/
theorem isDefinedAt_signedSubst_and_evalComplex {f : RatFunc ℚ} {g : ℤˣ × oddIntSubmonoid}
    {ξ : ℂ} (hgξ : (g.2 : ℤ) < 0 → ξ ≠ 0) (hf : isDefinedAt f (signedPow ξ g)) :
    isDefinedAt (signedSubst g f) ξ ∧
      evalComplex (signedSubst g f) ξ = evalComplex f (signedPow ξ g) := by
  have hpow : ((g.1 : ℤ) • ξ) ^ (g.2 : ℤ) = signedPow ξ g :=
    zsmul_zpow_of_odd g.1 ξ (oddIntSubmonoid_coe_odd g.2)
  have hneg : ((oddToNonZeroInt g.2 : ℤ) < 0) → (g.1 : ℤ) • ξ ≠ 0 := by
    intro hlt h0
    have hξ0 : ξ = 0 := by
      have h1 := congrArg ((g.1 : ℤ) • ·) h0
      rw [smul_smul, int_units_coe_mul_self, one_zsmul, smul_zero] at h1
      exact h1
    exact hgξ hlt hξ0
  have hf' : isDefinedAt f (((g.1 : ℤ) • ξ) ^ (oddToNonZeroInt g.2 : ℤ)) := by
    rw [coe_oddToNonZeroInt, hpow]
    exact hf
  obtain ⟨hd1, he1⟩ := isDefinedAt_substZPow_and_evalComplex (m := oddToNonZeroInt g.2) hneg hf'
  obtain ⟨hd2, he2⟩ := isDefinedAt_signSubst_and_evalComplex (ε := g.1) hd1
  rw [signedSubst_def, AlgHom.comp_apply]
  refine ⟨hd2, he2.trans ?_⟩
  rw [he1, coe_oddToNonZeroInt, hpow]

/-- Evaluation of $\alpha f$ at $\xi \in \mathbb{C}$ for $\alpha \in R^\pm$. -/
theorem isDefinedAt_signedMahlerAction_and_evalComplex
    {α : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)} {f : RatFunc ℚ} {ξ : ℂ}
    (hξ : ∀ g ∈ α.coeff.support, (g.2 : ℤ) < 0 → ξ ≠ 0)
    (hf : ∀ g ∈ α.coeff.support, isDefinedAt f (signedPow ξ g)) :
    isDefinedAt (signedMahlerAction α f) ξ ∧
      evalComplex (signedMahlerAction α f) ξ =
        ∑ g ∈ α.coeff.support, α.coeff g • evalComplex f (signedPow ξ g) := by
  rw [signedMahlerAction_eq_sum_support]
  have hterm : ∀ g ∈ α.coeff.support,
      isDefinedAt (α.coeff g • signedSubst g f) ξ ∧
        evalComplex (α.coeff g • signedSubst g f) ξ =
          α.coeff g • evalComplex f (signedPow ξ g) := by
    intro g hg
    obtain ⟨hd, he⟩ := isDefinedAt_signedSubst_and_evalComplex (hξ g hg) (hf g hg)
    exact ⟨isDefinedAt_zsmul (α.coeff g) hd, by rw [evalComplex_zsmul (α.coeff g) hd, he]⟩
  refine ⟨isDefinedAt_sum α.coeff.support _ fun g hg ↦ (hterm g hg).1, ?_⟩
  rw [evalComplex_sum α.coeff.support _ fun g hg ↦ (hterm g hg).1]
  exact Finset.sum_congr rfl fun g hg ↦ (hterm g hg).2

/-- For nonzero $\xi \in \mathbb{C}$, if $f \in \mathbb{Q}(X)$ is defined at
$\xi^{(\varepsilon, m)}$ for every $(\varepsilon, m) \in \mathrm{Supp}(\alpha)$, then the signed
Mahler action $\alpha f$ is defined at $\xi$. -/
theorem isDefinedAt_signedMahlerAction_of_ne_zero
    {α : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)} {f : RatFunc ℚ} {ξ : ℂ}
    (hξ : ξ ≠ 0) (hf : ∀ g ∈ α.coeff.support, isDefinedAt f (signedPow ξ g)) :
    isDefinedAt (signedMahlerAction α f) ξ :=
  (isDefinedAt_signedMahlerAction_and_evalComplex (fun _ _ _ ↦ hξ) hf).1

/-- For nonzero $\xi \in \mathbb{C}$, if $f \in \mathbb{Q}(X)$ is defined at
$\xi^{(\varepsilon, m)}$ for every $(\varepsilon, m) \in \mathrm{Supp}(\alpha)$, then
$(\alpha f)(\xi) = \sum_{g \in \mathrm{Supp}(\alpha)} \alpha(g)\,f(\xi^g)$. -/
theorem evalComplex_signedMahlerAction_of_ne_zero
    {α : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)} {f : RatFunc ℚ} {ξ : ℂ}
    (hξ : ξ ≠ 0) (hf : ∀ g ∈ α.coeff.support, isDefinedAt f (signedPow ξ g)) :
    evalComplex (signedMahlerAction α f) ξ =
      ∑ g ∈ α.coeff.support, α.coeff g • evalComplex f (signedPow ξ g) :=
  (isDefinedAt_signedMahlerAction_and_evalComplex (fun _ _ _ ↦ hξ) hf).2

/-! ### Examples 3.2 and 3.3 -/

/-- Action of $[(1, 1)] + [(-1, 1)]$ on $f(X) \in \mathbb{Q}(X)$ gives $f(X) + f(-X)$. -/
@[simp]
theorem signedMahlerAction_signedSymmetryPlus (f : RatFunc ℚ) :
    signedMahlerAction signedSymmetryPlus f = f + signSubst (-1) f := by
  simp [signedSymmetryPlus, map_add, signedSubst]

/-- An element $f \in \mathbb{Q}(X)$ is annihilated by $[(1, 1)] + [(-1, 1)]$ if and only if
$f(-X) = -f(X)$. -/
theorem signedSymmetryPlus_mem_annihilator_iff (f : RatFunc ℚ) :
    signedSymmetryPlus ∈ signedMahlerAnnihilator f ↔ signSubst (-1) f = -f := by
  rw [mem_signedMahlerAnnihilator_iff, signedMahlerAction_signedSymmetryPlus,
    add_eq_zero_iff_eq_neg']

@[simp]
theorem signedMahlerAction_signedSymmetryMinus (f : RatFunc ℚ) :
    signedMahlerAction signedSymmetryMinus f = f - signSubst (-1) f := by
  simp [signedSymmetryMinus, map_sub, signedSubst]

theorem signedSymmetryMinus_mem_annihilator_iff (f : RatFunc ℚ) :
    signedSymmetryMinus ∈ signedMahlerAnnihilator f ↔ signSubst (-1) f = f := by
  rw [mem_signedMahlerAnnihilator_iff, signedMahlerAction_signedSymmetryMinus, sub_eq_zero, eq_comm]

/-- For odd $n \in \mathbb{Z}$, $[(-1, 1)] \cdot X^n = -X^n$. -/
theorem signedMahlerAction_negOne_one_X_zpow {n : ℤ} (hn : Odd n) :
    signedMahlerAction (MonoidAlgebra.single (-1, 1) 1) ((RatFunc.X : RatFunc ℚ) ^ n) =
      -((RatFunc.X : RatFunc ℚ) ^ n) := by
  rw [signedMahlerAction_single, one_zsmul, map_zpow₀, signedSubst_X]
  simpa using zsmul_zpow_of_odd (-1 : ℤˣ) (RatFunc.X : RatFunc ℚ) hn

/-- For odd $n \in \mathbb{Z}$, $[(-1, -1)] \cdot X^n = -X^{-n}$. -/
theorem signedMahlerAction_negOne_negOne_X_zpow {n : ℤ} (hn : Odd n) :
    signedMahlerAction (MonoidAlgebra.single (-1, negOneOddInt) 1) ((RatFunc.X : RatFunc ℚ) ^ n) =
      -((RatFunc.X : RatFunc ℚ) ^ (-n)) := by
  rw [signedMahlerAction_single, one_zsmul, map_zpow₀, signedSubst_X, coe_negOneOddInt,
    zsmul_zpow_of_odd (-1 : ℤˣ) _ hn, ← zpow_mul]
  simp

/-- The rational function $X / (1 + X^2)$ is annihilated by $[(1, 1)] + [(-1, -1)]$ in the signed
Mahler algebra. -/
theorem example33_ratFunc_symmetry :
    MonoidAlgebra.single (1, 1) 1 + MonoidAlgebra.single (-1, negOneOddInt) 1 ∈
      signedMahlerAnnihilator ((RatFunc.X : RatFunc ℚ) / (1 + RatFunc.X ^ 2)) := by
  rw [mem_signedMahlerAnnihilator_iff, map_add, LinearMap.add_apply, signedMahlerAction_single,
    signedMahlerAction_single, one_zsmul, one_zsmul]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hX2 : (RatFunc.X : RatFunc ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have h1 : signedSubst (1, 1) ((RatFunc.X : RatFunc ℚ) / (1 + RatFunc.X ^ 2)) =
      RatFunc.X / (1 + RatFunc.X ^ 2) := by
    change signedSubst 1 _ = _; simp
  have h2 : signedSubst (-1, negOneOddInt) ((RatFunc.X : RatFunc ℚ) / (1 + RatFunc.X ^ 2)) =
      -(RatFunc.X / (1 + RatFunc.X ^ 2)) := by
    rw [map_div₀, map_add, map_one, map_pow, signedSubst_X, coe_negOneOddInt]
    simp only [Units.val_neg, Units.val_one, neg_smul, one_zsmul, zpow_neg_one, neg_sq]
    rw [← mul_div_mul_right _ _ hX2]
    have hnum : -(RatFunc.X : RatFunc ℚ)⁻¹ * RatFunc.X ^ 2 = -RatFunc.X := by
      rw [sq, neg_mul, ← mul_assoc, inv_mul_cancel₀ hX, one_mul]
    have hden : (1 + (RatFunc.X : RatFunc ℚ)⁻¹ ^ 2) * RatFunc.X ^ 2 = 1 + RatFunc.X ^ 2 := by
      rw [add_mul, one_mul, inv_pow, inv_mul_cancel₀ hX2, add_comm]
    rw [hnum, hden, neg_div]
  rw [h1, h2, add_neg_cancel]

end Papers.arxiv_2606_02324
