module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "On Factoring
   Quantum-Plane Skew Polynomials over $\mathbb{Q}(ω)(t)$", arXiv:2607.02751,
   https://arxiv.org/abs/2607.02751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.OreExtension.Basic

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.FieldTheory.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Cyclic Skew Polynomial Rings, Right Division, and Center

This module develops the general algebraic theory of skew polynomial rings `R = L[x; σ]`
(`TauCeti.OreExtension (σ : L →ₐ[F] L) 0`) for a field automorphism `σ : L ≃ₐ[F] L`,
covering `x`-degree, leading coefficients, right Euclidean division, left PID structure,
monic greatest common right divisors (`gcrd`), and the center `Z(L[x; σ]) = F[x^m]` when `σ`
is cyclic of order `m` with fixed field `F`.

It is instantiated in all four settings of Giesbrecht (`arXiv:2607.02751`): `K(t)[x; σ]`,
its characteristic-zero specializations `L_a[x; σ_a]`, its finite-field reductions
`λ_{a,q}[x; σ̄_{a,q}]`, and `ℚ̄(t)[x; σ]`.

## Main definitions

* `Papers.arxiv_2607_02751.SkewRing`: the skew polynomial ring `L[x; σ]` as an Ore extension.
* `Papers.arxiv_2607_02751.degX` and `Papers.arxiv_2607_02751.lcX`: degree and leading
  coefficient in `x`.
* `Papers.arxiv_2607_02751.IsMonic`, `monicAssociate`, `IsRightDvd`.
* `Papers.arxiv_2607_02751.rdiv`, `rrem`, and `gcrd`.
* `Papers.arxiv_2607_02751.IsCyclicFixed` and `centralEmbed`.

## Main results

* `Papers.arxiv_2607_02751.exists_unique_monic_generator_leftIdeal`: `L[x; σ]` is a left PID.
* `Papers.arxiv_2607_02751.exists_leftBezout`: left Bézout identity for `gcrd`.
* `Papers.arxiv_2607_02751.mem_center_iff`: `Z(L[x; σ]) = F[x^m]`.
-/

public noncomputable section

namespace Papers.arxiv_2607_02751

open TauCeti
open scoped Polynomial

section BasicSkew

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- The skew polynomial ring `L[x; σ]` with commutation rule `x * a = σ(a) * x`,
realized via `TauCeti.OreExtension` with zero derivation. -/
abbrev SkewRing (σ : L ≃ₐ[F] L) : Type _ :=
  OreExtension (σ : L →ₐ[F] L) 0

variable {σ : L ≃ₐ[F] L}

/-- The `x`-degree of a skew polynomial (`0` for the zero polynomial). -/
def degX (p : SkewRing σ) : ℕ :=
  p.toFinsupp.support.sup id

/-- The leading `x`-coefficient of a skew polynomial. -/
def lcX (p : SkewRing σ) : L :=
  OreExtension.coeff p (degX p)

theorem coeff_degX (p : SkewRing σ) : OreExtension.coeff p (degX p) = lcX p := by rfl

@[simp]
theorem degX_zero : degX (0 : SkewRing σ) = 0 := by
  simp [degX]

theorem degX_le_iff {p : SkewRing σ} {n : ℕ} :
    degX p ≤ n ↔ ∀ i, n < i → OreExtension.coeff p i = 0 := by
  simp only [degX, Finset.sup_le_iff, id_eq, Finsupp.mem_support_iff, ← OreExtension.coeff_def]
  exact ⟨fun h i hi => by_contra fun hn => (not_le_of_gt hi) (h i hn),
    fun h i hi => le_of_not_gt fun hn => hi (h i hn)⟩

theorem coeff_eq_zero_of_degX_lt {p : SkewRing σ} {n : ℕ} (h : degX p < n) :
    OreExtension.coeff p n = 0 :=
  degX_le_iff.mp le_rfl n h

theorem sum_range_monomial_eq (p : SkewRing σ) :
    ∑ i ∈ Finset.range (degX p + 1),
      OreExtension.monomial (σ := (σ : L →ₐ[F] L)) (δ := 0) i (OreExtension.coeff p i) = p := by
  ext n
  rw [OreExtension.finsetSum_coeff]
  by_cases hn : n < degX p + 1
  · rw [Finset.sum_eq_single n]
    · simp [OreExtension.coeff_monomial]
    · intro b _ hbn; simp [OreExtension.coeff_monomial, hbn]
    · intro h; exact absurd (Finset.mem_range.mpr hn) h
  · rw [Finset.sum_eq_zero fun b hb => by
      have hbn : b ≠ n := by rw [Finset.mem_range] at hb; omega
      simp [OreExtension.coeff_monomial, hbn]]
    exact (coeff_eq_zero_of_degX_lt (by omega)).symm

theorem le_degX_of_coeff_ne_zero {p : SkewRing σ} {n : ℕ} (h : OreExtension.coeff p n ≠ 0) :
    n ≤ degX p :=
  le_of_not_gt fun hn => h (coeff_eq_zero_of_degX_lt hn)

theorem degX_monomial_le (n : ℕ) (a : L) :
    degX (OreExtension.monomial (σ := (σ : L →ₐ[F] L)) (δ := 0) n a) ≤ n :=
  degX_le_iff.mpr fun i hi => by simp [OreExtension.coeff_monomial, ne_of_lt hi]

@[simp]
theorem degX_monomial (n : ℕ) {a : L} (ha : a ≠ 0) :
    degX (OreExtension.monomial (σ := (σ : L →ₐ[F] L)) (δ := 0) n a) = n :=
  (degX_monomial_le n a).antisymm (le_degX_of_coeff_ne_zero (by simpa using ha))

@[simp]
theorem degX_C (a : L) : degX (OreExtension.C (σ := (σ : L →ₐ[F] L)) (δ := 0) a) = 0 := by
  rw [← OreExtension.monomial_zero_left]
  exact Nat.eq_zero_of_le_zero (degX_monomial_le (σ := σ) 0 a)

@[simp]
theorem degX_one : degX (1 : SkewRing σ) = 0 := by
  rw [← OreExtension.C_one]
  exact degX_C (σ := σ) (1 : L)

@[simp]
theorem degX_X_pow (n : ℕ) : degX ((OreExtension.X : SkewRing σ) ^ n) = n := by
  rw [OreExtension.X_pow_eq_monomial, degX_monomial n one_ne_zero]

@[simp]
theorem degX_X : degX (OreExtension.X : SkewRing σ) = 1 := by
  simpa using degX_X_pow (σ := σ) 1

@[simp]
theorem lcX_eq_zero {p : SkewRing σ} : lcX p = 0 ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    have hs : p.toFinsupp.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hz =>
      hp (OreExtension.toFinsupp_injective (by simpa using hz))
    have hm := Finset.sup_mem_of_nonempty (f := id) hs
    have hm' : OreExtension.coeff p (degX p) ≠ 0 := by
      simpa [degX, OreExtension.coeff_def] using hm
    exact hm' h
  · rintro rfl
    simp [lcX]

@[simp]
theorem lcX_zero : lcX (0 : SkewRing σ) = 0 := lcX_eq_zero.mpr rfl

@[simp]
theorem lcX_monomial (n : ℕ) (a : L) :
    lcX (OreExtension.monomial (σ := (σ : L →ₐ[F] L)) (δ := 0) n a) = a := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [lcX, degX_monomial n ha]

@[simp]
theorem lcX_C (a : L) : lcX (OreExtension.C (σ := (σ : L →ₐ[F] L)) (δ := 0) a) = a := by
  rw [← OreExtension.monomial_zero_left]
  exact lcX_monomial (σ := σ) 0 a

@[simp]
theorem lcX_one : lcX (1 : SkewRing σ) = 1 := by
  rw [← OreExtension.C_one]
  exact lcX_C (σ := σ) (1 : L)

@[simp]
theorem lcX_X_pow (n : ℕ) : lcX ((OreExtension.X : SkewRing σ) ^ n) = 1 := by
  rw [OreExtension.X_pow_eq_monomial, lcX_monomial]

@[simp]
theorem lcX_X : lcX (OreExtension.X : SkewRing σ) = 1 := by
  simpa using lcX_X_pow (σ := σ) 1

/-- Basic skew commutation rule `X * C a = C (σ a) * X`. -/
@[simp]
theorem X_mul_C_eq (a : L) :
    (OreExtension.X : SkewRing σ) * OreExtension.C a = OreExtension.C (σ a) * OreExtension.X := by
  have h := OreExtension.X_mul_C (σ := (σ : L →ₐ[F] L)) (δ := 0) a
  simp only [SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero] at h
  exact h

/-- Iterated skew commutation rule `X ^ n * C a = C ((σ ^ n) a) * X ^ n`. -/
theorem X_pow_mul_C (n : ℕ) (a : L) :
    (OreExtension.X : SkewRing σ) ^ n * OreExtension.C a =
      OreExtension.C ((σ ^ n) a) * OreExtension.X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, X_mul_C_eq, mul_assoc, ← pow_succ']
    congr 2
    rw [pow_succ']
    rfl

/-- Right-to-left skew commutation rule `C a * X ^ n = X ^ n * C ((σ⁻¹ ^ n) a)`. -/
theorem C_mul_X_pow_eq (n : ℕ) (a : L) :
    OreExtension.C (σ := (σ : L →ₐ[F] L)) (δ := 0) a * OreExtension.X ^ n =
      OreExtension.X ^ n * OreExtension.C ((σ⁻¹ ^ n) a) := by
  rw [X_pow_mul_C]
  congr 2
  have h : (σ ^ n) ((σ⁻¹ ^ n) a) = ((σ ^ n) * (σ⁻¹ ^ n)) a := rfl
  rw [h, inv_pow, mul_inv_cancel, AlgEquiv.one_apply]

theorem degX_add_le (p q : SkewRing σ) : degX (p + q) ≤ max (degX p) (degX q) :=
  degX_le_iff.mpr fun n hn => by
    rw [OreExtension.coeff_add,
      coeff_eq_zero_of_degX_lt (lt_of_le_of_lt (le_max_left _ _) hn),
      coeff_eq_zero_of_degX_lt (lt_of_le_of_lt (le_max_right _ _) hn), add_zero]

theorem degX_neg (q : SkewRing σ) : degX (-q) = degX q := by
  apply le_antisymm
  · rw [degX_le_iff]; intro i hi; rw [OreExtension.coeff_neg, coeff_eq_zero_of_degX_lt hi, neg_zero]
  · rw [degX_le_iff]; intro i hi
    have := coeff_eq_zero_of_degX_lt (p := -q) hi
    rwa [OreExtension.coeff_neg, neg_eq_zero] at this

theorem degX_sub_le (p q : SkewRing σ) : degX (p - q) ≤ max (degX p) (degX q) := by
  rw [sub_eq_add_neg]
  simpa [degX_neg] using degX_add_le p (-q)

theorem degX_X_mul_le (p : SkewRing σ) : degX (OreExtension.X * p) ≤ degX p + 1 := by
  refine degX_le_iff.mpr fun n hn => ?_
  cases n with
  | zero => omega
  | succ n =>
    rw [OreExtension.coeff_X_mul_succ, coeff_eq_zero_of_degX_lt (by omega),
      SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]

theorem degX_X_pow_mul_le (p : SkewRing σ) (m : ℕ) :
    degX (OreExtension.X ^ m * p) ≤ m + degX p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    exact (degX_X_mul_le _).trans (by omega)

theorem coeff_X_pow_mul_add (p : SkewRing σ) (m n : ℕ) :
    OreExtension.coeff (OreExtension.X ^ m * p) (m + n) = (σ ^ m) (OreExtension.coeff p n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, Nat.add_right_comm m 1 n, OreExtension.coeff_X_mul_succ, ih,
      SigmaDerivation.coe_zero, Pi.zero_apply, add_zero]
    rw [pow_succ']
    rfl

theorem degX_mul_le (p q : SkewRing σ) : degX (p * q) ≤ degX p + degX q := by
  refine degX_le_iff.mpr fun n hn => ?_
  rw [← OreExtension.sum_monomial_eq p, Finset.sum_mul, OreExtension.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i ≤ degX p :=
    le_degX_of_coeff_ne_zero (by
      simpa only [OreExtension.coeff_def] using Finsupp.mem_support_iff.mp hi)
  rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, OreExtension.coeff_C_mul,
    coeff_eq_zero_of_degX_lt (lt_of_le_of_lt (degX_X_pow_mul_le q i) (by omega)), mul_zero]

theorem coeff_mul_add_eq_of_degX_le {p q : SkewRing σ} {m n : ℕ}
    (hp : degX p ≤ m) (hq : degX q ≤ n) :
    OreExtension.coeff (p * q) (m + n) =
      OreExtension.coeff p m * (σ ^ m) (OreExtension.coeff q n) := by
  conv_lhs => rw [← OreExtension.sum_monomial_eq p, Finset.sum_mul, OreExtension.finsetSum_coeff]
  calc
    _ = OreExtension.coeff (OreExtension.monomial m (OreExtension.coeff p m) * q) (m + n) := by
      apply Finset.sum_eq_single m
      · intro i hi him
        have hi' : i ≤ m := (le_degX_of_coeff_ne_zero (by
          simpa only [OreExtension.coeff_def] using Finsupp.mem_support_iff.mp hi)).trans hp
        rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, OreExtension.coeff_C_mul,
          coeff_eq_zero_of_degX_lt (lt_of_le_of_lt (degX_X_pow_mul_le q i) (by omega)), mul_zero]
      · intro hm
        have hm' : OreExtension.coeff p m = 0 := by
          simpa only [OreExtension.coeff_def] using Finsupp.notMem_support_iff.mp hm
        rw [hm', map_zero, zero_mul, OreExtension.coeff_zero]
    _ = _ := by
      rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, OreExtension.coeff_C_mul,
        coeff_X_pow_mul_add q m n]

theorem coeff_mul_degX_add_degX (p q : SkewRing σ) :
    OreExtension.coeff (p * q) (degX p + degX q) = lcX p * (σ ^ degX p) (lcX q) :=
  coeff_mul_add_eq_of_degX_le le_rfl le_rfl

theorem degX_mul {p q : SkewRing σ} (hp : p ≠ 0) (hq : q ≠ 0) :
    degX (p * q) = degX p + degX q := by
  refine (degX_mul_le p q).antisymm (le_degX_of_coeff_ne_zero ?_)
  rw [coeff_mul_degX_add_degX]
  exact mul_ne_zero (lcX_eq_zero.not.mpr hp)
    ((map_ne_zero_iff (σ ^ degX p) (σ ^ degX p).injective).mpr (lcX_eq_zero.not.mpr hq))

theorem lcX_mul (p q : SkewRing σ) :
    lcX (p * q) = lcX p * (σ ^ degX p) (lcX q) := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  rw [lcX, degX_mul hp hq, coeff_mul_degX_add_degX]

/-- `L[x; σ]` has no zero divisors. -/
theorem skewRing_noZeroDivisors (σ : L ≃ₐ[F] L) : NoZeroDivisors (SkewRing σ) where
  eq_zero_or_eq_zero_of_mul_eq_zero {p q} hpq := by
    by_cases hp : p = 0
    · exact Or.inl hp
    refine Or.inr ?_
    have ht := congrArg (fun r => OreExtension.coeff r (degX p + degX q)) hpq
    rw [coeff_mul_degX_add_degX, OreExtension.coeff_zero] at ht
    have hq := (mul_eq_zero.mp ht).resolve_left (lcX_eq_zero.not.mpr hp)
    exact lcX_eq_zero.mp ((map_eq_zero_iff (σ ^ degX p) (σ ^ degX p).injective).mp hq)

/-- `L[x; σ]` is a domain. -/
theorem skewRing_isDomain (σ : L ≃ₐ[F] L) : IsDomain (SkewRing σ) := by
  have := skewRing_noZeroDivisors σ
  exact NoZeroDivisors.to_isDomain _

/-- Monicity predicate for skew polynomials: leading coefficient equals `1`. -/
def IsMonic (f : SkewRing σ) : Prop :=
  lcX f = 1

theorem isMonic_iff {f : SkewRing σ} : IsMonic f ↔ lcX f = 1 := by rfl

theorem IsMonic.lcX_eq_one {f : SkewRing σ} (hf : IsMonic f) : lcX f = 1 := hf

theorem IsMonic.ne_zero {f : SkewRing σ} (hf : IsMonic f) : f ≠ 0 := by
  intro h
  rw [IsMonic, h, lcX_zero] at hf
  exact zero_ne_one hf

theorem IsMonic.mul {f g : SkewRing σ} (hf : IsMonic f) (hg : IsMonic g) :
    IsMonic (f * g) := by
  rw [IsMonic, lcX_mul, hf, hg, map_one, one_mul]

theorem isMonic_one : IsMonic (1 : SkewRing σ) := lcX_one

theorem isMonic_X : IsMonic (OreExtension.X : SkewRing σ) := lcX_X

theorem isMonic_X_pow (n : ℕ) : IsMonic ((OreExtension.X : SkewRing σ) ^ n) := lcX_X_pow n

theorem isMonic_list_prod {l : List (SkewRing σ)} (hl : ∀ f ∈ l, IsMonic f) :
    IsMonic l.prod := by
  induction l with
  | nil => exact isMonic_one
  | cons a t ih =>
    rw [List.prod_cons]
    exact (hl a List.mem_cons_self).mul (ih fun f hf => hl f (List.mem_cons_of_mem a hf))

/-- The monic left associate `C (lcX f)⁻¹ * f` of a nonzero skew polynomial `f`. -/
def monicAssociate (f : SkewRing σ) : SkewRing σ :=
  OreExtension.C (lcX f)⁻¹ * f

theorem monicAssociate_mul_lcX (f : SkewRing σ) (hf : f ≠ 0) :
    OreExtension.C (lcX f) * monicAssociate f = f := by
  rw [monicAssociate, ← mul_assoc, ← OreExtension.C_mul,
    mul_inv_cancel₀ (lcX_eq_zero.not.mpr hf), OreExtension.C_one, one_mul]

theorem isMonic_monicAssociate {f : SkewRing σ} (hf : f ≠ 0) :
    IsMonic (monicAssociate f) := by
  rw [IsMonic, monicAssociate, lcX_mul, lcX_C, degX_C, pow_zero, AlgEquiv.one_apply,
    inv_mul_cancel₀ (lcX_eq_zero.not.mpr hf)]

theorem degX_monicAssociate {f : SkewRing σ} (hf : f ≠ 0) :
    degX (monicAssociate f) = degX f := by
  have hlc : (lcX f)⁻¹ ≠ 0 := inv_ne_zero (lcX_eq_zero.not.mpr hf)
  have hC : (OreExtension.C (lcX f)⁻¹ : SkewRing σ) ≠ 0 := by
    intro h
    exact hlc (by simpa using congrArg (fun p => OreExtension.coeff p 0) h)
  rw [monicAssociate, degX_mul hC hf, degX_C, zero_add]

/-- Every skew polynomial of `degX = 0` is a constant `C a`. -/
theorem eq_C_of_degX_eq_zero {f : SkewRing σ} (hf : degX f = 0) :
    f = OreExtension.C (OreExtension.coeff f 0) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [OreExtension.coeff_C, Nat.succ_ne_zero, ↓reduceIte]
    exact coeff_eq_zero_of_degX_lt (by omega)

/-- Units of `L[x; σ]` are precisely the nonzero constants. -/
theorem isUnit_iff_degX_eq_zero {f : SkewRing σ} :
    IsUnit f ↔ f ≠ 0 ∧ degX f = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : (u : SkewRing σ) ≠ 0 := u.ne_zero
    have h2 : ((u⁻¹ : (SkewRing σ)ˣ) : SkewRing σ) ≠ 0 := u⁻¹.ne_zero
    have hmul : degX ((u : SkewRing σ) * ((u⁻¹ : (SkewRing σ)ˣ) : SkewRing σ)) = 0 := by
      rw [Units.mul_inv, degX_one]
    rw [degX_mul h1 h2] at hmul
    exact ⟨h1, by omega⟩
  · rintro ⟨hf, hdeg⟩
    set c : L := OreExtension.coeff f 0
    have hEq : f = OreExtension.C c := eq_C_of_degX_eq_zero hdeg
    have hc : c ≠ 0 := by
      intro hc
      rw [hc, map_zero] at hEq
      exact hf hEq
    refine ⟨⟨f, OreExtension.C c⁻¹, ?_, ?_⟩, rfl⟩
    · rw [hEq, ← OreExtension.C_mul, mul_inv_cancel₀ hc, OreExtension.C_one]
    · rw [hEq, ← OreExtension.C_mul, inv_mul_cancel₀ hc, OreExtension.C_one]

/-- A monic skew polynomial of degree `0` equals `1`. -/
theorem eq_one_of_isMonic_of_degX_eq_zero {f : SkewRing σ}
    (hm : IsMonic f) (hd : degX f = 0) : f = 1 := by
  rw [eq_C_of_degX_eq_zero hd]
  have : OreExtension.coeff f 0 = 1 := by
    rw [← hd]
    exact hm
  rw [this, OreExtension.C_one]

/-- Right divisibility: `h` is a right divisor of `g` if `g = q * h` for some `q`. -/
def IsRightDvd (h g : SkewRing σ) : Prop :=
  ∃ q : SkewRing σ, g = q * h

/-- Semantic characterization of right divisibility. -/
theorem isRightDvd_iff {h g : SkewRing σ} : IsRightDvd h g ↔ ∃ q : SkewRing σ, g = q * h :=
  Iff.rfl

theorem isRightDvd_refl (g : SkewRing σ) : IsRightDvd g g := ⟨1, (one_mul g).symm⟩

theorem isRightDvd_trans {a b c : SkewRing σ} (hab : IsRightDvd a b) (hbc : IsRightDvd b c) :
    IsRightDvd a c := by
  rcases hab with ⟨q₁, rfl⟩
  rcases hbc with ⟨q₂, rfl⟩
  exact ⟨q₂ * q₁, by rw [mul_assoc]⟩

theorem isRightDvd_zero (h : SkewRing σ) : IsRightDvd h 0 := ⟨0, (zero_mul h).symm⟩

theorem isRightDvd_mul_left (q h : SkewRing σ) : IsRightDvd h (q * h) := ⟨q, rfl⟩

theorem isRightDvd_add {h a b : SkewRing σ} (ha : IsRightDvd h a) (hb : IsRightDvd h b) :
    IsRightDvd h (a + b) := by
  rcases ha with ⟨q₁, rfl⟩
  rcases hb with ⟨q₂, rfl⟩
  exact ⟨q₁ + q₂, (add_mul q₁ q₂ h).symm⟩

theorem isRightDvd_sub {h a b : SkewRing σ} (ha : IsRightDvd h a) (hb : IsRightDvd h b) :
    IsRightDvd h (a - b) := by
  rcases ha with ⟨q₁, rfl⟩
  rcases hb with ⟨q₂, rfl⟩
  exact ⟨q₁ - q₂, (sub_mul q₁ q₂ h).symm⟩

theorem one_isRightDvd (g : SkewRing σ) : IsRightDvd 1 g := ⟨g, (mul_one g).symm⟩

theorem isRightDvd_of_isUnit {u : SkewRing σ} (hu : IsUnit u) (g : SkewRing σ) :
    IsRightDvd u g := by
  rcases hu with ⟨u, rfl⟩
  exact ⟨g * ↑u⁻¹, by rw [mul_assoc, Units.inv_mul, mul_one]⟩

/-- Constant coefficient of a right multiple of `X` is `0`, and conversely. -/
theorem isRightDvd_X_iff (f : SkewRing σ) :
    IsRightDvd (OreExtension.X : SkewRing σ) f ↔ OreExtension.coeff f 0 = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    induction q using OreExtension.induction_on with
    | zero => simp
    | add n a p _ _ ih =>
      rw [add_mul, OreExtension.coeff_add, ih, add_zero, ← OreExtension.C_mul_X_pow_eq_monomial,
        mul_assoc, OreExtension.coeff_C_mul, ← pow_succ, OreExtension.X_pow_eq_monomial,
        OreExtension.coeff_monomial]
      simp
  · intro h0
    refine ⟨∑ n ∈ f.toFinsupp.support, OreExtension.monomial (n - 1) (OreExtension.coeff f n), ?_⟩
    rw [Finset.sum_mul]
    conv_lhs => rw [← OreExtension.sum_monomial_eq f]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hne : n ≠ 0 := by
      intro h
      subst h
      have : OreExtension.coeff f 0 ≠ 0 := by
        simpa [OreExtension.coeff_def] using Finsupp.mem_support_iff.mp hn
      exact this h0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [Nat.succ_sub_one, ← OreExtension.C_mul_X_pow_eq_monomial,
      ← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ]

/-- `X` is a normal element: left multiples of `X` are right multiples of `X`. -/
theorem X_mul_eq_mul_X (p : SkewRing σ) :
    ∃ q : SkewRing σ, (OreExtension.X : SkewRing σ) * p = q * OreExtension.X := by
  let φ : SkewRing σ →ₐ[F] SkewRing σ :=
    OreExtension.mapAlgHom (σ : L →ₐ[F] L) (fun _ => rfl)
      (fun a => by simp [SigmaDerivation.coe_zero])
  refine ⟨φ p, ?_⟩
  induction p using OreExtension.induction_on with
  | zero => simp
  | add n a p _ _ ih =>
    rw [mul_add, map_add, add_mul, ih]
    congr 1
    rw [OreExtension.mapAlgHom_monomial, ← OreExtension.C_mul_X_pow_eq_monomial,
      ← OreExtension.C_mul_X_pow_eq_monomial, ← mul_assoc, X_mul_C_eq, mul_assoc, mul_assoc,
      ← pow_succ', ← pow_succ]
    rfl

/-- Every right multiple of `X` is a left multiple of `X`. -/
theorem mul_X_eq_X_mul (p : SkewRing σ) :
    ∃ q : SkewRing σ, p * (OreExtension.X : SkewRing σ) = OreExtension.X * q := by
  let σinv : L →ₐ[F] L := (σ⁻¹ : L ≃ₐ[F] L).toAlgHom
  let φ : SkewRing σ →ₐ[F] SkewRing σ :=
    OreExtension.mapAlgHom σinv
      (fun a => by change σ⁻¹ (σ a) = σ (σ⁻¹ a); simp)
      (fun a => by simp [SigmaDerivation.coe_zero])
  refine ⟨φ p, ?_⟩
  induction p using OreExtension.induction_on with
  | zero => simp
  | add n a p _ _ ih =>
    rw [add_mul, map_add, mul_add, ih]
    congr 1
    rw [OreExtension.mapAlgHom_monomial, ← OreExtension.C_mul_X_pow_eq_monomial,
      ← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ, ← mul_assoc, X_mul_C_eq]
    have hinv : σ (σinv a) = a := σ.apply_symm_apply a
    rw [hinv, mul_assoc, ← pow_succ']

/-- `X` is irreducible in `L[x; σ]`. -/
theorem irreducible_X : Irreducible (OreExtension.X : SkewRing σ) := by
  refine ⟨?_, ?_⟩
  · intro hu
    have := (isUnit_iff_degX_eq_zero.mp hu).2
    rw [degX_X] at this
    omega
  · intro a b hab
    have hXne : (OreExtension.X : SkewRing σ) ≠ 0 := isMonic_X.ne_zero
    have ha : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact hXne hab
    have hb : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact hXne hab
    have hdeg : degX a + degX b = 1 := by
      rw [← degX_mul ha hb, ← hab, degX_X]
    by_cases hda : degX a = 0
    · exact Or.inl (isUnit_iff_degX_eq_zero.mpr ⟨ha, hda⟩)
    · exact Or.inr (isUnit_iff_degX_eq_zero.mpr ⟨hb, by omega⟩)

/-! ### Right Euclidean division, left PID property, and `gcrd` -/

/-- Existence of right Euclidean division in `L[x; σ]`. -/
theorem exists_rdiv_rrem (g h : SkewRing σ) (hh : h ≠ 0) :
    ∃ q r : SkewRing σ, g = q * h + r ∧ (r = 0 ∨ degX r < degX h) := by
  suffices ∀ n : ℕ, ∀ g : SkewRing σ, degX g ≤ n →
      ∃ q r : SkewRing σ, g = q * h + r ∧ (r = 0 ∨ degX r < degX h) by
    exact this (degX g) g le_rfl
  intro n
  induction n with
  | zero =>
    intro g hg
    by_cases h0 : g = 0
    · exact ⟨0, 0, by simp [h0], Or.inl rfl⟩
    by_cases hh0 : degX h = 0
    · have hgu : IsUnit h := isUnit_iff_degX_eq_zero.mpr ⟨hh, hh0⟩
      rcases isRightDvd_of_isUnit hgu g with ⟨q, hq⟩
      exact ⟨q, 0, by simp [hq], Or.inl rfl⟩
    · exact ⟨0, g, by simp, Or.inr (by omega)⟩
  | succ n ih =>
    intro g hg
    by_cases hlt : degX g < degX h
    · exact ⟨0, g, by simp, Or.inr hlt⟩
    · have hle : degX h ≤ degX g := not_lt.mp hlt
      by_cases hg0 : g = 0
      · exact ⟨0, 0, by simp [hg0], Or.inl rfl⟩
      let k : ℕ := degX g - degX h
      have hkh : k + degX h = degX g := Nat.sub_add_cancel hle
      have hσhlc : (σ ^ k) (lcX h) ≠ 0 :=
        (map_ne_zero_iff (σ ^ k) (σ ^ k).injective).mpr (lcX_eq_zero.not.mpr hh)
      let c : L := lcX g * ((σ ^ k) (lcX h))⁻¹
      let g' : SkewRing σ := g - OreExtension.monomial k c * h
      have hg'deg : degX g' ≤ n := by
        refine degX_le_iff.mpr fun i hi => ?_
        have hdeg_term : degX (OreExtension.monomial k c * h) ≤ degX g := by
          refine (degX_mul_le _ _).trans ?_
          have := degX_monomial_le (σ := σ) k c
          omega
        by_cases hig : degX g < i
        · dsimp only [g']
          rw [OreExtension.coeff_sub, coeff_eq_zero_of_degX_lt hig,
            coeff_eq_zero_of_degX_lt (lt_of_le_of_lt hdeg_term hig), sub_zero]
        · have heq : i = degX g := by omega
          subst heq
          dsimp only [g']
          rw [OreExtension.coeff_sub]
          have h1 : OreExtension.coeff (OreExtension.monomial k c * h) (k + degX h) =
              OreExtension.coeff (OreExtension.monomial k c) k *
                (σ ^ k) (OreExtension.coeff h (degX h)) :=
            coeff_mul_add_eq_of_degX_le (degX_monomial_le k c) le_rfl
          rw [← hkh, h1, OreExtension.coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h),
            hkh]
          change lcX g - c * (σ ^ k) (lcX h) = 0
          dsimp only [c]
          rw [mul_assoc, inv_mul_cancel₀ hσhlc, mul_one, sub_self]
      rcases ih g' hg'deg with ⟨q', r, hq', hr⟩
      refine ⟨OreExtension.monomial k c + q', r, ?_, hr⟩
      calc g = OreExtension.monomial k c * h + g' := by simp [g']
        _ = OreExtension.monomial k c * h + (q' * h + r) := by rw [hq']
        _ = (OreExtension.monomial k c + q') * h + r := by rw [add_mul, add_assoc]

/-- Uniqueness of right Euclidean quotient and remainder in `L[x; σ]`. -/
theorem rdiv_rrem_unique {g h q₁ q₂ r₁ r₂ : SkewRing σ} (hh : h ≠ 0)
    (h1 : g = q₁ * h + r₁) (h2 : g = q₂ * h + r₂)
    (hr₁ : r₁ = 0 ∨ degX r₁ < degX h)
    (hr₂ : r₂ = 0 ∨ degX r₂ < degX h) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hsub : (q₁ - q₂) * h = r₂ - r₁ := by
    rw [sub_mul]
    have : q₁ * h + r₁ = q₂ * h + r₂ := h1.symm.trans h2
    exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, this, add_sub_cancel_left])
  have hq : q₁ = q₂ := by
    by_contra hne
    have hqne : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_lhs : degX ((q₁ - q₂) * h) = degX (q₁ - q₂) + degX h := degX_mul hqne hh
    have hne_rhs : r₂ - r₁ ≠ 0 := by
      rw [← hsub]
      have := skewRing_isDomain σ
      exact mul_ne_zero hqne hh
    have hdeg_rhs : degX (r₂ - r₁) < degX h := by
      rcases hr₁ with rfl | hlt₁ <;> rcases hr₂ with rfl | hlt₂
      · exfalso; exact hne_rhs (sub_self 0)
      · simpa using hlt₂
      · simpa [degX_neg] using hlt₁
      · exact (degX_sub_le r₂ r₁).trans_lt (max_lt hlt₂ hlt₁)
    rw [hsub] at hdeg_lhs
    omega
  refine ⟨hq, ?_⟩
  subst hq
  rw [sub_self, zero_mul] at hsub
  exact (sub_eq_zero.mp hsub.symm).symm

/-- Right Euclidean quotient of `g` by `h` in `L[x; σ]` (defined as `0` when `h = 0`). -/
def rdiv (g h : SkewRing σ) : SkewRing σ := by
  classical
  exact if hh : h = 0 then 0 else (exists_rdiv_rrem g h hh).choose

/-- Right Euclidean remainder of `g` by `h` in `L[x; σ]` (defined as `g` when `h = 0`). -/
def rrem (g h : SkewRing σ) : SkewRing σ := by
  classical
  exact if hh : h = 0 then g else (exists_rdiv_rrem g h hh).choose_spec.choose

/-- Division identity `g = rdiv g h * h + rrem g h`. -/
theorem rdiv_mul_add_rrem (g h : SkewRing σ) :
    g = rdiv g h * h + rrem g h := by
  classical
  by_cases hh : h = 0
  · simp [rdiv, rrem, hh]
  · simp only [rdiv, rrem, hh, ↓reduceDIte]
    exact (exists_rdiv_rrem g h hh).choose_spec.choose_spec.1

/-- Remainder degree bound for nonzero divisor `h`. -/
theorem rrem_eq_zero_or_degX_lt (g : SkewRing σ) {h : SkewRing σ} (hh : h ≠ 0) :
    rrem g h = 0 ∨ degX (rrem g h) < degX h := by
  classical
  simp only [rrem, hh, ↓reduceDIte]
  exact (exists_rdiv_rrem g h hh).choose_spec.choose_spec.2

/-- Exact right-division test: `rrem g h = 0 ↔ IsRightDvd h g` for nonzero `h`. -/
theorem rrem_eq_zero_iff_isRightDvd (g : SkewRing σ) {h : SkewRing σ} (hh : h ≠ 0) :
    rrem g h = 0 ↔ IsRightDvd h g := by
  constructor
  · intro hr
    refine ⟨rdiv g h, ?_⟩
    have := rdiv_mul_add_rrem g h
    rwa [hr, add_zero] at this
  · rintro ⟨q, rfl⟩
    exact (rdiv_rrem_unique hh (rdiv_mul_add_rrem (q * h) h) (add_zero (q * h)).symm
      (rrem_eq_zero_or_degX_lt (q * h) hh) (Or.inl rfl)).2

/-- Left PID theorem: every nonzero left ideal of `L[x; σ]` is generated by a unique monic
skew polynomial. -/
theorem exists_unique_monic_generator_leftIdeal (I : Submodule (SkewRing σ) (SkewRing σ))
    (hI : I ≠ ⊥) :
    ∃! g : SkewRing σ, IsMonic g ∧ I = Submodule.span (SkewRing σ) {g} := by
  classical
  have hne : ∃ n : ℕ, ∃ p ∈ I, p ≠ 0 ∧ degX p = n := by
    have hbot : ∃ p ∈ I, p ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hI
      exact le_antisymm (fun p hp => by simp [hall p hp]) bot_le
    rcases hbot with ⟨p, hp, hp0⟩
    exact ⟨degX p, p, hp, hp0, rfl⟩
  have hd_spec := Nat.find_spec hne
  rcases hd_spec with ⟨p₀, hp₀I, hp₀ne, hp₀deg⟩
  let g := monicAssociate p₀
  have hgM : IsMonic g := isMonic_monicAssociate hp₀ne
  have hgI : g ∈ I := I.smul_mem (OreExtension.C (lcX p₀)⁻¹) hp₀I
  have hgdeg : degX g = Nat.find hne := by
    rw [degX_monicAssociate hp₀ne, hp₀deg]
  have hspan : I = Submodule.span (SkewRing σ) {g} := by
    apply le_antisymm
    · intro x hx
      have hrI : rrem x g ∈ I := by
        have h1 := rdiv_mul_add_rrem x g
        have h2 : rrem x g = x - rdiv x g * g := eq_sub_of_add_eq' h1.symm
        rw [h2]
        exact I.sub_mem hx (I.smul_mem (rdiv x g) hgI)
      have hr0 : rrem x g = 0 := by
        rcases rrem_eq_zero_or_degX_lt x hgM.ne_zero with hr | hlt
        · exact hr
        · by_cases hrz : rrem x g = 0
          · exact hrz
          · exfalso
            have hmin := Nat.find_min hne (m := degX (rrem x g)) (by rwa [← hgdeg])
            exact hmin ⟨rrem x g, hrI, hrz, rfl⟩
      rw [rrem_eq_zero_iff_isRightDvd x hgM.ne_zero] at hr0
      rcases hr0 with ⟨q, rfl⟩
      rw [Submodule.mem_span_singleton]
      exact ⟨q, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hgI
  refine ⟨g, ⟨hgM, hspan⟩, ?_⟩
  rintro g' ⟨hg'M, hg'span⟩
  have h1 : g' ∈ Submodule.span (SkewRing σ) {g} := by
    rw [← hspan, hg'span]; exact Submodule.subset_span (Set.mem_singleton g')
  have h2 : g ∈ Submodule.span (SkewRing σ) {g'} := by
    rw [← hg'span, hspan]; exact Submodule.subset_span (Set.mem_singleton g)
  rw [Submodule.mem_span_singleton] at h1 h2
  rcases h1 with ⟨q₁, hq₁⟩
  rcases h2 with ⟨q₂, hq₂⟩
  have hq₁ne : q₁ ≠ 0 := by
    intro h; rw [h, smul_eq_mul, zero_mul] at hq₁; exact hg'M.ne_zero hq₁.symm
  have hq₂ne : q₂ ≠ 0 := by
    intro h; rw [h, smul_eq_mul, zero_mul] at hq₂; exact hgM.ne_zero hq₂.symm
  have hdeg1 : degX g' = degX q₁ + degX g := by
    rw [← hq₁, smul_eq_mul, degX_mul hq₁ne hgM.ne_zero]
  have hdeg2 : degX g = degX q₂ + degX g' := by
    rw [← hq₂, smul_eq_mul, degX_mul hq₂ne hg'M.ne_zero]
  have hq₁deg : degX q₁ = 0 := by omega
  have hq₁lc : lcX q₁ = 1 := by
    have := congrArg lcX hq₁
    rw [smul_eq_mul, lcX_mul, hgM, hg'M, map_one, mul_one] at this
    exact this
  have hq₁one : q₁ = 1 := eq_one_of_isMonic_of_degX_eq_zero hq₁lc hq₁deg
  rw [← hq₁, hq₁one, smul_eq_mul, one_mul]

/-- The monic greatest common right divisor `gcrd(a, b)` of two skew polynomials
(defined as `0` if both are `0`). -/
def gcrd (a b : SkewRing σ) : SkewRing σ := by
  classical
  exact if h : Submodule.span (SkewRing σ) {a} ⊔ Submodule.span (SkewRing σ) {b} = ⊥ then 0
  else (exists_unique_monic_generator_leftIdeal
    (Submodule.span (SkewRing σ) {a} ⊔ Submodule.span (SkewRing σ) {b}) h).choose

theorem span_gcrd (a b : SkewRing σ) :
    Submodule.span (SkewRing σ) {gcrd a b} =
      Submodule.span (SkewRing σ) {a} ⊔ Submodule.span (SkewRing σ) {b} := by
  classical
  by_cases h : Submodule.span (SkewRing σ) {a} ⊔ Submodule.span (SkewRing σ) {b} = ⊥
  · simp [gcrd, h]
  · simp only [gcrd, h, ↓reduceDIte]
    exact (exists_unique_monic_generator_leftIdeal _ h).choose_spec.1.2.symm

theorem gcrd_isMonic {a b : SkewRing σ} (h : a ≠ 0 ∨ b ≠ 0) : IsMonic (gcrd a b) := by
  classical
  have hne : Submodule.span (SkewRing σ) {a} ⊔ Submodule.span (SkewRing σ) {b} ≠ ⊥ := by
    intro hbot
    rcases h with ha | hb
    · have : a ∈ (⊥ : Submodule (SkewRing σ) (SkewRing σ)) :=
        hbot ▸ Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton a))
      exact ha this
    · have : b ∈ (⊥ : Submodule (SkewRing σ) (SkewRing σ)) :=
        hbot ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton b))
      exact hb this
  simp only [gcrd, hne, ↓reduceDIte]
  exact (exists_unique_monic_generator_leftIdeal _ hne).choose_spec.1.1

theorem gcrd_isRightDvd_left (a b : SkewRing σ) : IsRightDvd (gcrd a b) a := by
  have ha : a ∈ Submodule.span (SkewRing σ) {gcrd a b} := by
    rw [span_gcrd]
    exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton a))
  rw [Submodule.mem_span_singleton] at ha
  rcases ha with ⟨q, hq⟩
  exact ⟨q, hq.symm⟩

theorem gcrd_isRightDvd_right (a b : SkewRing σ) : IsRightDvd (gcrd a b) b := by
  have hb : b ∈ Submodule.span (SkewRing σ) {gcrd a b} := by
    rw [span_gcrd]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton b))
  rw [Submodule.mem_span_singleton] at hb
  rcases hb with ⟨q, hq⟩
  exact ⟨q, hq.symm⟩

/-- Left Bézout identity: `gcrd a b = u * a + v * b`. -/
theorem exists_leftBezout (a b : SkewRing σ) :
    ∃ u v : SkewRing σ, u * a + v * b = gcrd a b := by
  have hg : gcrd a b ∈ Submodule.span (SkewRing σ) {a} ⊔ Submodule.span (SkewRing σ) {b} := by
    rw [← span_gcrd]
    exact Submodule.subset_span (Set.mem_singleton _)
  rw [Submodule.mem_sup] at hg
  rcases hg with ⟨x, hx, y, hy, hxy⟩
  rw [Submodule.mem_span_singleton] at hx hy
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  exact ⟨u, v, hxy⟩

theorem isRightDvd_gcrd {d a b : SkewRing σ}
    (ha : IsRightDvd d a) (hb : IsRightDvd d b) : IsRightDvd d (gcrd a b) := by
  rcases exists_leftBezout a b with ⟨u, v, huv⟩
  rw [← huv]
  exact isRightDvd_add (isRightDvd_trans ha ⟨u, rfl⟩) (isRightDvd_trans hb ⟨v, rfl⟩)

/-- Irreducibility in `L[x; σ]` is equivalent to having positive degree and no proper right
divisor. -/
theorem irreducible_iff_no_proper_rightDvd {f : SkewRing σ} :
    Irreducible f ↔
      0 < degX f ∧ ∀ h : SkewRing σ, IsRightDvd h f →
        degX h = 0 ∨ degX h = degX f := by
  constructor
  · intro hf
    have hf0 : f ≠ 0 := hf.ne_zero
    have hpos : 0 < degX f := by
      by_contra h
      have h0 : degX f = 0 := by omega
      exact hf.not_isUnit (isUnit_iff_degX_eq_zero.mpr ⟨hf0, h0⟩)
    refine ⟨hpos, fun h ⟨q, hq⟩ => ?_⟩
    have hq0 : q ≠ 0 := by intro h0; rw [h0, zero_mul] at hq; exact hf0 hq
    have hh0 : h ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hf0 hq
    rcases hf.isUnit_or_isUnit hq with hqu | hhu
    · right
      have hqd := (isUnit_iff_degX_eq_zero.mp hqu).2
      rw [hq, degX_mul hq0 hh0, hqd, zero_add]
    · left
      exact (isUnit_iff_degX_eq_zero.mp hhu).2
  · rintro ⟨hpos, hnodvd⟩
    have hf0 : f ≠ 0 := by intro h; rw [h, degX_zero] at hpos; omega
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have := (isUnit_iff_degX_eq_zero.mp hu).2; omega
    · have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact hf0 hab
      have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact hf0 hab
      have hdeg : degX f = degX a + degX b := by
        rw [hab, degX_mul ha0 hb0]
      rcases hnodvd b ⟨a, hab⟩ with hb | hb
      · exact Or.inr (isUnit_iff_degX_eq_zero.mpr ⟨hb0, hb⟩)
      · exact Or.inl (isUnit_iff_degX_eq_zero.mpr ⟨ha0, by omega⟩)

/-- Every monic skew polynomial admits a complete factorization into monic irreducibles. -/
theorem exists_monic_irreducible_factorization (f : SkewRing σ) (hf : IsMonic f) :
    ∃ l : List (SkewRing σ), f = l.prod ∧ ∀ h ∈ l, IsMonic h ∧ Irreducible h := by
  suffices ∀ n : ℕ, ∀ f : SkewRing σ, IsMonic f → degX f ≤ n →
      ∃ l : List (SkewRing σ), f = l.prod ∧ ∀ h ∈ l, IsMonic h ∧ Irreducible h by
    exact this (degX f) f hf le_rfl
  intro n
  induction n with
  | zero =>
    intro f hf hdeg
    exact ⟨[], by simp [eq_one_of_isMonic_of_degX_eq_zero hf (Nat.eq_zero_of_le_zero hdeg)],
      by simp⟩
  | succ n ih =>
    intro f hf hdeg
    by_cases h0 : degX f = 0
    · exact ⟨[], by simp [eq_one_of_isMonic_of_degX_eq_zero hf h0], by simp⟩
    by_cases hirr : Irreducible f
    · exact ⟨[f], by simp, fun h hh => by
        simp only [List.mem_singleton] at hh; subst hh; exact ⟨hf, hirr⟩⟩
    · rw [irreducible_iff_no_proper_rightDvd] at hirr
      push Not at hirr
      rcases hirr (Nat.pos_of_ne_zero h0) with ⟨h, ⟨q, hq⟩, hne0, hne_f⟩
      have hh0 : h ≠ 0 := by intro hz; rw [hz, mul_zero] at hq; exact hf.ne_zero hq
      let h' := monicAssociate h
      have hh'M : IsMonic h' := isMonic_monicAssociate hh0
      have hh'deg : degX h' = degX h := degX_monicAssociate hh0
      let q' := q * OreExtension.C (lcX h)
      have hf_eq : f = q' * h' := by
        rw [hq, show q' * h' = q * (OreExtension.C (lcX h) * monicAssociate h) by
          simp [q', h', mul_assoc], monicAssociate_mul_lcX h hh0]
      have hq'0 : q' ≠ 0 := by intro hz; rw [hz, zero_mul] at hf_eq; exact hf.ne_zero hf_eq
      have hdeg_sum : degX f = degX q' + degX h' := by
        rw [hf_eq, degX_mul hq'0 hh'M.ne_zero]
      have hq'M : IsMonic q' := by
        have := congrArg lcX hf_eq
        rw [hf, lcX_mul, hh'M, map_one, mul_one] at this
        exact this.symm
      have hq'le : degX q' ≤ n := by omega
      have hh'le : degX h' ≤ n := by omega
      rcases ih q' hq'M hq'le with ⟨lq, hlq, hlq_spec⟩
      rcases ih h' hh'M hh'le with ⟨lh, hlh, hlh_spec⟩
      refine ⟨lq ++ lh, by rw [List.prod_append, ← hlq, ← hlh, hf_eq], ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hlq_spec x hx
      · exact hlh_spec x hx

/-- Strip the maximal right power of `X` from a monic skew polynomial. -/
theorem exists_strip_X (f : SkewRing σ) (hf : IsMonic f) :
    ∃ (f₀ : SkewRing σ) (ε : ℕ),
      IsMonic f₀ ∧ f = f₀ * OreExtension.X ^ ε ∧
        (f₀ = 1 ∨ ¬ IsRightDvd (OreExtension.X : SkewRing σ) f₀) := by
  suffices ∀ n : ℕ, ∀ f : SkewRing σ, IsMonic f → degX f ≤ n →
      ∃ (f₀ : SkewRing σ) (ε : ℕ),
        IsMonic f₀ ∧ f = f₀ * OreExtension.X ^ ε ∧
          (f₀ = 1 ∨ ¬ IsRightDvd (OreExtension.X : SkewRing σ) f₀) by
    exact this (degX f) f hf le_rfl
  intro n
  induction n with
  | zero =>
    intro f hf hdeg
    exact ⟨1, 0, isMonic_one, by simp [eq_one_of_isMonic_of_degX_eq_zero hf
      (Nat.eq_zero_of_le_zero hdeg)], Or.inl rfl⟩
  | succ n ih =>
    intro f hf hdeg
    by_cases hX : IsRightDvd (OreExtension.X : SkewRing σ) f
    · rcases hX with ⟨q, hq⟩
      have hq0 : q ≠ 0 := by intro hz; rw [hz, zero_mul] at hq; exact hf.ne_zero hq
      have hqM : IsMonic q := by
        have := congrArg lcX hq
        rw [hf, lcX_mul, lcX_X, map_one, mul_one] at this
        exact this.symm
      have hqdeg : degX q ≤ n := by
        have : degX f = degX q + 1 := by
          rw [hq, degX_mul hq0 isMonic_X.ne_zero, degX_X]
        omega
      rcases ih q hqM hqdeg with ⟨f₀, ε, hf₀M, hqf₀, hcond⟩
      refine ⟨f₀, ε + 1, hf₀M, ?_, hcond⟩
      rw [hq, hqf₀, mul_assoc, ← pow_succ]
    · exact ⟨f, 0, hf, by simp, Or.inr hX⟩

end BasicSkew

/-! ### Cyclic automorphisms and center `Z(L[x; σ]) = F[x^m]` -/

section CyclicCenter

/-- A cyclic field automorphism `σ : L ≃ₐ[F] L` of exact order `m > 0` whose fixed field is `F`
and with `[L : F] = m`. -/
structure IsCyclicFixed (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (m : ℕ) : Prop where
  /-- The order `m` is positive. -/
  pos : 0 < m
  /-- `σ ^ m = 1`. -/
  pow_eq_one : σ ^ m = 1
  /-- The fixed field of `σ` is `F`. -/
  fixed_eq : ∀ a : L, σ a = a ↔ a ∈ Set.range (algebraMap F L)
  /-- `[L : F] = m`. -/
  finrank_eq : Module.finrank F L = m

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- The order of `σ` equals `m` under `IsCyclicFixed F σ m`. -/
theorem IsCyclicFixed.orderOf_eq {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) :
    orderOf σ = m := by
  classical
  let G : Subgroup (L ≃ₐ[F] L) := Subgroup.zpowers σ
  have hfinOrder : IsOfFinOrder σ := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, h.pos, h.pow_eq_one⟩
  have hfinG : Finite G := by
    have hcard_pos : 0 < Nat.card G := by
      rw [Nat.card_zpowers]
      exact hfinOrder.orderOf_pos
    exact Nat.finite_of_card_ne_zero hcard_pos.ne'
  let _ : Fintype G := Fintype.ofFinite G
  have hcard : Fintype.card G = orderOf σ := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
  have hdim_fixed : Module.finrank (FixedPoints.subfield G L) L = Fintype.card G :=
    FixedPoints.finrank_eq_card G L
  let φ : F →+* FixedPoints.subfield G L :=
    { toFun := fun c => ⟨algebraMap F L c, fun ⟨g, _⟩ => g.commutes c⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  let e : F ≃+* FixedPoints.subfield G L :=
    RingEquiv.ofBijective φ
      ⟨fun x y hxy => (algebraMap F L).injective (congrArg Subtype.val hxy),
       fun ⟨a, ha⟩ => by
         have hσ : σ a = a := ha ⟨σ, Subgroup.mem_zpowers σ⟩
         rcases (h.fixed_eq a).mp hσ with ⟨c, hc⟩
         exact ⟨c, Subtype.ext hc⟩⟩
  have hdim_eq : Module.finrank (FixedPoints.subfield G L) L = Module.finrank F L := by
    let _ : Algebra F (FixedPoints.subfield G L) := φ.toAlgebra
    have : IsScalarTower F (FixedPoints.subfield G L) L :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    let eAlg : F ≃ₐ[F] FixedPoints.subfield G L := AlgEquiv.ofRingEquiv (f := e) fun _ => rfl
    have h1 : Module.finrank F (FixedPoints.subfield G L) = 1 := by
      rw [← eAlg.toLinearEquiv.finrank_eq, Module.finrank_self]
    have hmul := Module.finrank_mul_finrank F (FixedPoints.subfield G L) L
    rw [h1, one_mul] at hmul
    exact hmul
  rw [hdim_eq, h.finrank_eq, hcard] at hdim_fixed
  exact hdim_fixed.symm

/-- `σ ^ k = 1 ↔ m ∣ k` under `IsCyclicFixed F σ m`. -/
theorem IsCyclicFixed.pow_eq_one_iff {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) (k : ℕ) :
    σ ^ k = 1 ↔ m ∣ k := by
  rw [← h.orderOf_eq, orderOf_dvd_iff_pow_eq_one]

/-- `σ⁻¹` has the same fixed field `F`. -/
theorem IsCyclicFixed.inv_fixed_eq {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) (a : L) :
    σ⁻¹ a = a ↔ a ∈ Set.range (algebraMap F L) := by
  rw [← h.fixed_eq]
  constructor
  · intro ha
    have := congrArg σ ha
    simpa [AlgEquiv.aut_inv] using this.symm
  · intro ha
    have := congrArg σ.symm ha
    simpa [AlgEquiv.aut_inv] using this.symm

/-- The central embedding `F[X] →ₐ[F] L[x; σ]` sending `X ↦ x^m`. -/
def centralEmbed (σ : L ≃ₐ[F] L) (m : ℕ) : F[X] →ₐ[F] SkewRing σ :=
  Polynomial.aeval ((OreExtension.X : SkewRing σ) ^ m)

@[simp]
theorem centralEmbed_X (σ : L ≃ₐ[F] L) (m : ℕ) :
    centralEmbed σ m Polynomial.X = (OreExtension.X : SkewRing σ) ^ m := by
  simp [centralEmbed]

@[simp]
theorem centralEmbed_C (σ : L ≃ₐ[F] L) (m : ℕ) (c : F) :
    centralEmbed σ m (Polynomial.C c) = OreExtension.C (algebraMap F L c) := by
  simp [centralEmbed]

theorem centralEmbed_monomial (σ : L ≃ₐ[F] L) (m : ℕ) (k : ℕ) (c : F) :
    centralEmbed σ m (Polynomial.monomial k c) =
      OreExtension.C (algebraMap F L c) * (OreExtension.X : SkewRing σ) ^ (m * k) := by
  rw [centralEmbed, Polynomial.aeval_monomial, OreExtension.algebraMap_apply, ← pow_mul]

/-- Coefficients of `centralEmbed σ m p`: nonzero only at multiples of `m`. -/
theorem coeff_centralEmbed (σ : L ≃ₐ[F] L) {m : ℕ} (hm : 0 < m) (p : F[X]) (n : ℕ) :
    OreExtension.coeff (centralEmbed σ m p) n =
      if m ∣ n then algebraMap F L (p.coeff (n / m)) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, OreExtension.coeff_add, Polynomial.coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial k c =>
    rw [centralEmbed, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, ← pow_mul, OreExtension.X_pow_eq_monomial, OreExtension.smul_monomial,
      Algebra.smul_def, mul_one, OreExtension.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hdiv : m ∣ n
    · rcases hdiv with ⟨q, rfl⟩
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left q hm]
      by_cases hkq : k = q
      · subst hkq; simp
      · have hne : m * k ≠ m * q := fun h => hkq (Nat.eq_of_mul_eq_mul_left hm h)
        simp [hkq, hne]
    · simp only [hdiv, ↓reduceIte]
      have hne : m * k ≠ n := fun h => hdiv ⟨k, h.symm⟩
      simp [hne]

theorem centralEmbed_injective {σ : L ≃ₐ[F] L} {m : ℕ} (hm : 0 < m) :
    Function.Injective (centralEmbed σ m) := by
  intro p q hpq
  ext k
  have h := congrArg (fun r => OreExtension.coeff r (m * k)) hpq
  simp only [coeff_centralEmbed σ hm, dvd_mul_right, ↓reduceIte,
    Nat.mul_div_cancel_left k hm] at h
  exact (algebraMap F L).injective h

/-- Degree of `centralEmbed σ m p` in `x` is `m * deg(p)`. -/
theorem degX_centralEmbed {σ : L ≃ₐ[F] L} {m : ℕ} (hm : 0 < m) (p : F[X]) :
    degX (centralEmbed σ m p) = m * p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  apply le_antisymm
  · rw [degX_le_iff]
    intro i hi
    rw [coeff_centralEmbed σ hm]
    split_ifs with hd
    · rcases hd with ⟨q, rfl⟩
      rw [Nat.mul_div_cancel_left q hm]
      have hlt : p.natDegree < q := by nlinarith
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]
    · rfl
  · apply le_degX_of_coeff_ne_zero
    simp only [coeff_centralEmbed σ hm, dvd_mul_right, ↓reduceIte,
      Nat.mul_div_cancel_left _ hm]
    change algebraMap F L p.leadingCoeff ≠ 0
    exact (map_ne_zero_iff (algebraMap F L) (algebraMap F L).injective).mpr
      (Polynomial.leadingCoeff_ne_zero.mpr hp)

theorem lcX_centralEmbed {σ : L ≃ₐ[F] L} {m : ℕ} (hm : 0 < m) (p : F[X]) :
    lcX (centralEmbed σ m p) = algebraMap F L p.leadingCoeff := by
  simp only [lcX, degX_centralEmbed hm, coeff_centralEmbed σ hm, dvd_mul_right, ↓reduceIte,
    Nat.mul_div_cancel_left _ hm, Polynomial.leadingCoeff]

theorem isMonic_centralEmbed_iff {σ : L ≃ₐ[F] L} {m : ℕ} (hm : 0 < m) (p : F[X]) :
    IsMonic (centralEmbed σ m p) ↔ p.Monic := by
  rw [IsMonic, lcX_centralEmbed hm, Polynomial.Monic]
  constructor
  · intro h
    exact (algebraMap F L).injective (by simpa using h)
  · intro h
    rw [h, map_one]

/-- Every element in the image of `centralEmbed` lies in the center of `L[x; σ]`. -/
theorem centralEmbed_mem_center {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) (p : F[X]) :
    centralEmbed σ m p ∈ Subring.center (SkewRing σ) := by
  have hXm : (OreExtension.X : SkewRing σ) ^ m ∈ Subring.center (SkewRing σ) := by
    rw [Subring.mem_center_iff]
    intro r
    induction r using OreExtension.induction_on_mul with
    | C a =>
      rw [X_pow_mul_C, h.pow_eq_one, AlgEquiv.one_apply]
    | X => rw [← pow_succ, ← pow_succ']
    | add r₁ r₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
    | mul r₁ r₂ h₁ h₂ =>
      calc r₁ * r₂ * OreExtension.X ^ m = r₁ * (r₂ * OreExtension.X ^ m) := mul_assoc _ _ _
        _ = r₁ * (OreExtension.X ^ m * r₂) := by rw [h₂]
        _ = (r₁ * OreExtension.X ^ m) * r₂ := (mul_assoc _ _ _).symm
        _ = (OreExtension.X ^ m * r₁) * r₂ := by rw [h₁]
        _ = OreExtension.X ^ m * (r₁ * r₂) := mul_assoc _ _ _
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact Subring.add_mem _ hp hq
  | monomial k c =>
    rw [centralEmbed, Polynomial.aeval_monomial]
    refine Subring.mul_mem _ ?_ (Subring.pow_mem _ hXm k)
    rw [Subring.mem_center_iff]
    intro r
    exact (Algebra.commutes c r).symm

/-- Exact center characterization: `Z(L[x; σ]) = F[x^m]`. -/
theorem mem_center_iff {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) (r : SkewRing σ) :
    r ∈ Subring.center (SkewRing σ) ↔ r ∈ Set.range (centralEmbed σ m) := by
  constructor
  · intro hr
    rw [Subring.mem_center_iff] at hr
    have hcoeff_F : ∀ n, OreExtension.coeff r n ∈ Set.range (algebraMap F L) := by
      intro n
      have hX := congrArg (fun p => OreExtension.coeff p (n + 1)) (hr OreExtension.X)
      rw [OreExtension.coeff_X_mul_succ] at hX
      have hXr : ∀ q : SkewRing σ,
          OreExtension.coeff (q * OreExtension.X) (n + 1) = OreExtension.coeff q n := by
        intro q
        induction q using OreExtension.induction_on with
        | zero => simp
        | add k a p _ _ ih =>
          rw [add_mul, OreExtension.coeff_add, OreExtension.coeff_add, ih,
            ← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ,
            OreExtension.C_mul_X_pow_eq_monomial, OreExtension.C_mul_X_pow_eq_monomial,
            OreExtension.coeff_monomial, OreExtension.coeff_monomial]
          simp
      rw [hXr r, SigmaDerivation.coe_zero, Pi.zero_apply, add_zero] at hX
      exact (h.fixed_eq _).mp hX
    have hcoeff_div : ∀ n, OreExtension.coeff r n ≠ 0 → m ∣ n := by
      intro n hne
      rw [← h.pow_eq_one_iff]
      ext a
      have hCa := congrArg (fun p => OreExtension.coeff p n) (hr (OreExtension.C a))
      rw [OreExtension.coeff_C_mul] at hCa
      have hrCa : ∀ q : SkewRing σ,
          OreExtension.coeff (q * OreExtension.C a) n = OreExtension.coeff q n * (σ ^ n) a := by
        intro q
        induction q using OreExtension.induction_on with
        | zero => simp
        | add k b p _ _ ih =>
          rw [add_mul, OreExtension.coeff_add, OreExtension.coeff_add, add_mul, ih,
            ← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, X_pow_mul_C, ← mul_assoc,
            ← OreExtension.C_mul, OreExtension.C_mul_X_pow_eq_monomial,
            OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial,
            OreExtension.coeff_monomial]
          split_ifs with hkn
          · subst hkn; rfl
          · simp
      rw [hrCa r] at hCa
      have hcomm : a * OreExtension.coeff r n = OreExtension.coeff r n * a := mul_comm _ _
      rw [hcomm] at hCa
      exact mul_left_cancel₀ hne hCa.symm
    classical
    let c : ℕ → F := fun k => (hcoeff_F (m * k)).choose
    have hc : ∀ k, algebraMap F L (c k) = OreExtension.coeff r (m * k) :=
      fun k => (hcoeff_F (m * k)).choose_spec
    let p : F[X] := ∑ k ∈ Finset.range (degX r + 1), Polynomial.monomial k (c k)
    refine ⟨p, ?_⟩
    ext n
    rw [coeff_centralEmbed σ h.pos]
    split_ifs with hd
    · rcases hd with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left k h.pos]
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hk : k < degX r + 1
      · rw [Finset.sum_eq_single k]
        · simp [hc]
        · intro j _ hjk; simp [hjk]
        · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
      · rw [Finset.sum_eq_zero fun j hj => by
          rw [Finset.mem_range] at hj
          simp [show j ≠ k by omega], map_zero]
        have hlt : degX r < m * k := by
          have := h.pos
          nlinarith
        exact (coeff_eq_zero_of_degX_lt hlt).symm
    · by_contra hne
      exact hd (hcoeff_div n (Ne.symm hne))
  · rintro ⟨p, rfl⟩
    exact centralEmbed_mem_center h p

end CyclicCenter

end Papers.arxiv_2607_02751
