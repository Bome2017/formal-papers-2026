module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyu Lin, Xiaodong Wang, "Reconstruction
   of Torsion-Free Abelian Groups from Rational Group Fields", arXiv:2608.10381v1,
   https://arxiv.org/abs/2608.10381v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Papers.arxiv_2608_10381.Defs
public import Papers.arxiv_2608_10381.FreeAbelian

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# The One-Variable Puiseux Quotient (Section 3, Lemma 3.1)

This module formalizes Section 3 and Lemma 3.1 (`lem:puiseux-free`) of Jinyu Lin and Xiaodong Wang,
*Reconstruction of Torsion-Free Abelian Groups from Rational Group Fields* (`arXiv:2608.10381`),
using only standard Lean axioms:

* `puiseuxField`, `puiseuxMonomialSubgroup`, and `PuiseuxQuotient`: the one-variable Puiseux field
  `F(t^ℚ)`, its monomial subgroup `F^× t^ℚ`, and the quotient `P(F, t) = F(t^ℚ)^× / (F^× t^ℚ)`.
* `CanonicalPuiseuxField` and `CanonicalPuiseuxQuotient`: the canonical realization inside
  `AlgebraicClosure (RatFunc F)`.
* `rationalGroupFieldRatEquivPuiseux` and `monomialDefectRatEquivPuiseuxQuotient`: identification
  `P(F, t) ≃* Δ_F(ℚ)`.
* `monomialDefect_rat_free`, `puiseuxQuotient_free`, and `canonicalPuiseuxQuotient_free`:
  Lemma 3.1 (`P(F, t)` is free abelian in characteristic zero).
-/

public section

namespace Papers.arxiv_2608_10381

open Function
open scoped Polynomial

section PuiseuxDefs

variable (F : Type*) {Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

/-- The one-variable Puiseux field `F(t^ℚ) ⊆ Ω` generated over `F` by a homomorphism
`r : Multiplicative ℚ →* Ωˣ` of rational powers of `t = r(1)`. -/
noncomputable def puiseuxField (r : Multiplicative ℚ →* Ωˣ) : IntermediateField F Ω :=
  IntermediateField.adjoin F (Set.range (fun q : ℚ ↦ (r (Multiplicative.ofAdd q) : Ω)))

/-- Definitional expansion of `puiseuxField`. -/
theorem puiseuxField_def (r : Multiplicative ℚ →* Ωˣ) :
    puiseuxField F r =
      IntermediateField.adjoin F (Set.range (fun q : ℚ ↦ (r (Multiplicative.ofAdd q) : Ω))) := by
  rfl

/-- Every rational power `r(q)` belongs to `puiseuxField F r`. -/
theorem mem_puiseuxField_power (r : Multiplicative ℚ →* Ωˣ) (q : ℚ) :
    (r (Multiplicative.ofAdd q) : Ω) ∈ puiseuxField F r :=
  IntermediateField.subset_adjoin F _ ⟨q, rfl⟩

/-- The monomial subgroup `F^× t^ℚ ≤ F(t^ℚ)^×` consisting of nonzero scalar multiples of
rational powers `r(q)`. -/
noncomputable def puiseuxMonomialSubgroup (r : Multiplicative ℚ →* Ωˣ) :
    Subgroup (puiseuxField F r)ˣ where
  carrier :=
    {u | ∃ (c : Fˣ) (q : ℚ), (u : Ω) = algebraMap F Ω (c : F) * (r (Multiplicative.ofAdd q) : Ω)}
  one_mem' := ⟨1, 0, by simp⟩
  mul_mem' := by
    rintro u v ⟨c₁, q₁, h₁⟩ ⟨c₂, q₂, h₂⟩; refine ⟨c₁ * c₂, q₁ + q₂, ?_⟩
    have hmul : (((u * v : (puiseuxField F r)ˣ) : puiseuxField F r) : Ω) =
        ((u : puiseuxField F r) : Ω) * ((v : puiseuxField F r) : Ω) := rfl
    rw [hmul, h₁, h₂, Units.val_mul, map_mul, ofAdd_add, map_mul, Units.val_mul]; ring
  inv_mem' := by
    rintro u ⟨c, q, h⟩; refine ⟨c⁻¹, -q, ?_⟩
    have hinv : (((u⁻¹ : (puiseuxField F r)ˣ) : puiseuxField F r) : Ω) =
        (((u : puiseuxField F r) : Ω))⁻¹ :=
      eq_inv_of_mul_eq_one_right (by
        exact_mod_cast congrArg (fun x : puiseuxField F r ↦ (x : Ω)) u.mul_inv)
    rw [hinv, h, mul_inv, Units.val_inv_eq_inv_val, map_inv₀, ofAdd_neg, map_inv,
      Units.val_inv_eq_inv_val]

/-- Membership characterization for `puiseuxMonomialSubgroup`. -/
@[simp]
theorem mem_puiseuxMonomialSubgroup_iff {r : Multiplicative ℚ →* Ωˣ} {u : (puiseuxField F r)ˣ} :
    u ∈ puiseuxMonomialSubgroup F r ↔
      ∃ (c : Fˣ) (q : ℚ), (u : Ω) = algebraMap F Ω (c : F) * (r (Multiplicative.ofAdd q) : Ω) := by
  rfl

/-- The one-variable Puiseux quotient `P(F, t) = F(t^ℚ)^× / (F^× t^ℚ)`. -/
abbrev PuiseuxQuotient (r : Multiplicative ℚ →* Ωˣ) : Type _ :=
  (puiseuxField F r)ˣ ⧸ puiseuxMonomialSubgroup F r

end PuiseuxDefs

section CanonicalPuiseux

variable (F : Type*) [Field F]

private noncomputable def canonicalPuiseuxRootSeq : ℕ → AlgebraicClosure (RatFunc F)
  | 0 => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X
  | n + 1 =>
    Classical.choose (IsAlgClosed.exists_pow_nat_eq (canonicalPuiseuxRootSeq n) (Nat.succ_pos n))

private theorem canonicalPuiseuxRootSeq_pow_div {n m : ℕ} (hnm : n ≤ m) :
    (canonicalPuiseuxRootSeq F m) ^ (m.factorial / n.factorial) = canonicalPuiseuxRootSeq F n := by
  induction m, hnm using Nat.le_induction with
  | base => rw [Nat.div_self (Nat.factorial_pos n), pow_one]
  | succ k hnk ih =>
    have hstep : (canonicalPuiseuxRootSeq F (k + 1)) ^ (k + 1) = canonicalPuiseuxRootSeq F k :=
      Classical.choose_spec
        (IsAlgClosed.exists_pow_nat_eq (canonicalPuiseuxRootSeq F k) (Nat.succ_pos k))
    rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial hnk), pow_mul, hstep,
      ih]

private noncomputable def canonicalPuiseuxRootUnit (n : ℕ) : (AlgebraicClosure (RatFunc F))ˣ :=
  Units.mk0 (canonicalPuiseuxRootSeq F n) fun h0 ↦ by
    have h1 : (canonicalPuiseuxRootSeq F n) ^ n.factorial = canonicalPuiseuxRootSeq F 0 := by
      simpa using canonicalPuiseuxRootSeq_pow_div F (Nat.zero_le n)
    rw [h0, zero_pow (Nat.factorial_ne_zero n)] at h1
    exact ((map_ne_zero _).mpr RatFunc.X_ne_zero) h1.symm

private theorem canonicalPuiseuxRootUnit_zpow_eq {a b : ℤ} {n m : ℕ}
    (h : (a : ℚ) / (n.factorial : ℚ) = (b : ℚ) / (m.factorial : ℚ)) :
    (canonicalPuiseuxRootUnit F n) ^ a = (canonicalPuiseuxRootUnit F m) ^ b := by
  let k := max n m
  have hpow : ∀ {r : ℕ}, r ≤ k →
      (canonicalPuiseuxRootUnit F k) ^ (k.factorial / r.factorial) =
        canonicalPuiseuxRootUnit F r := fun hr ↦
    Units.ext (by simpa [canonicalPuiseuxRootUnit] using canonicalPuiseuxRootSeq_pow_div F hr)
  rw [← hpow (le_max_left n m), ← hpow (le_max_right n m),
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
  congr 1
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  refine Int.cast_injective (α := ℚ) ?_
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_natCast,
    Nat.cast_div (Nat.factorial_dvd_factorial (le_max_left n m)) hn0,
    Nat.cast_div (Nat.factorial_dvd_factorial (le_max_right n m)) hm0]
  calc (k.factorial : ℚ) / (n.factorial : ℚ) * (a : ℚ)
      = (k.factorial : ℚ) * ((a : ℚ) / (n.factorial : ℚ)) := by ring
    _ = (k.factorial : ℚ) * ((b : ℚ) / (m.factorial : ℚ)) := by rw [h]
    _ = (k.factorial : ℚ) / (m.factorial : ℚ) * (b : ℚ) := by ring

private theorem exists_factorial_denom (q : ℚ) :
    ∃ (a : ℤ) (n : ℕ), q = (a : ℚ) / (n.factorial : ℚ) := by
  refine ⟨q.num * ((q.den.factorial / q.den : ℕ) : ℤ), q.den, ?_⟩
  have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hf0 : (q.den.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (Nat.dvd_factorial q.den_pos le_rfl) hd0]
  calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    _ = (q.num : ℚ) * ((q.den.factorial : ℚ) / (q.den : ℚ)) / (q.den.factorial : ℚ) := by
        field_simp [hd0, hf0]

/-- Canonical compatible homomorphism `q ↦ t^q` from `Multiplicative ℚ` into
`(AlgebraicClosure (RatFunc F))ˣ` extending `1 ↦ RatFunc.X`. -/
noncomputable def canonicalPuiseuxPowers :
    Multiplicative ℚ →* (AlgebraicClosure (RatFunc F))ˣ where
  toFun q :=
    let h := exists_factorial_denom (Multiplicative.toAdd q)
    (canonicalPuiseuxRootUnit F (Classical.choose (Classical.choose_spec h))) ^ Classical.choose h
  map_one' := by
    let h := exists_factorial_denom (Multiplicative.toAdd (1 : Multiplicative ℚ))
    have hspec : (0 : ℚ) = ((Classical.choose h : ℤ) : ℚ) /
        ((Classical.choose (Classical.choose_spec h)).factorial : ℚ) :=
      Classical.choose_spec (Classical.choose_spec h)
    have h0 : (0 : ℚ) = (0 : ℤ) / ((0 : ℕ).factorial : ℚ) := by simp
    change (canonicalPuiseuxRootUnit F _) ^ _ = 1
    rw [canonicalPuiseuxRootUnit_zpow_eq F (hspec.symm.trans h0), zpow_zero]
  map_mul' x y := by
    let hx := exists_factorial_denom (Multiplicative.toAdd x)
    let hy := exists_factorial_denom (Multiplicative.toAdd y)
    let hxy := exists_factorial_denom (Multiplicative.toAdd (x * y))
    let ax := Classical.choose hx; let nx := Classical.choose (Classical.choose_spec hx)
    have hxs : Multiplicative.toAdd x = (ax : ℚ) / (nx.factorial : ℚ) :=
      Classical.choose_spec (Classical.choose_spec hx)
    let ay := Classical.choose hy; let ny := Classical.choose (Classical.choose_spec hy)
    have hys : Multiplicative.toAdd y = (ay : ℚ) / (ny.factorial : ℚ) :=
      Classical.choose_spec (Classical.choose_spec hy)
    let az := Classical.choose hxy; let nz := Classical.choose (Classical.choose_spec hxy)
    have hzs : Multiplicative.toAdd x + Multiplicative.toAdd y = (az : ℚ) / (nz.factorial : ℚ) :=
      Classical.choose_spec (Classical.choose_spec hxy)
    let k := max nx ny
    let ax' : ℤ := ax * ((k.factorial / nx.factorial : ℕ) : ℤ)
    let ay' : ℤ := ay * ((k.factorial / ny.factorial : ℕ) : ℤ)
    have hscale : ∀ (a : ℤ) (n : ℕ) (hn : n ≤ k),
        (a : ℚ) / (n.factorial : ℚ) =
          ((a * ((k.factorial / n.factorial : ℕ) : ℤ) : ℤ) : ℚ) / (k.factorial : ℚ) := by
      intro a n hn
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (Nat.factorial_dvd_factorial hn) hn0]
      field_simp [hn0, hk0]
    have h1 := hscale ax nx (le_max_left nx ny)
    have h2 := hscale ay ny (le_max_right nx ny)
    have h3 : (az : ℚ) / (nz.factorial : ℚ) = ((ax' + ay' : ℤ) : ℚ) / (k.factorial : ℚ) := by
      rw [← hzs, hxs, hys, h1, h2, ← add_div, Int.cast_add]
    change (canonicalPuiseuxRootUnit F nz) ^ az =
      (canonicalPuiseuxRootUnit F nx) ^ ax * (canonicalPuiseuxRootUnit F ny) ^ ay
    rw [canonicalPuiseuxRootUnit_zpow_eq F h3, canonicalPuiseuxRootUnit_zpow_eq F h1,
      canonicalPuiseuxRootUnit_zpow_eq F h2, zpow_add]

@[simp]
theorem canonicalPuiseuxPowers_one :
    ((canonicalPuiseuxPowers F (Multiplicative.ofAdd (1 : ℚ)) :
      (AlgebraicClosure (RatFunc F))ˣ) : AlgebraicClosure (RatFunc F)) =
      algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X := by
  let h := exists_factorial_denom (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℚ)))
  have hspec : (1 : ℚ) = ((Classical.choose h : ℤ) : ℚ) /
      ((Classical.choose (Classical.choose_spec h)).factorial : ℚ) :=
    Classical.choose_spec (Classical.choose_spec h)
  have h1 : (1 : ℚ) = (1 : ℤ) / ((0 : ℕ).factorial : ℚ) := by simp
  have hu : canonicalPuiseuxPowers F (Multiplicative.ofAdd (1 : ℚ)) =
      canonicalPuiseuxRootUnit F 0 := by
    dsimp only [canonicalPuiseuxPowers, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [canonicalPuiseuxRootUnit_zpow_eq F (hspec.symm.trans h1), zpow_one]
  rw [hu]
  rfl

/-- The canonical generator `t = algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X`
is transcendental over `F`. -/
theorem canonicalPuiseuxPowers_transcendental :
    Transcendental F
      ((canonicalPuiseuxPowers F (Multiplicative.ofAdd (1 : ℚ)) :
        (AlgebraicClosure (RatFunc F))ˣ) : AlgebraicClosure (RatFunc F)) := by
  rw [canonicalPuiseuxPowers_one, transcendental_iff]
  intro p hp
  have h2 : Polynomial.aeval (RatFunc.X : RatFunc F) p = 0 :=
    (map_eq_zero_iff _ (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F))).injective).mp
      (by simpa [Polynomial.aeval_algebraMap_apply] using hp)
  have hring : (Polynomial.aeval (RatFunc.X : RatFunc F)).toRingHom =
      algebraMap F[X] (RatFunc F) := by
    apply Polynomial.ringHom_ext'
    · ext c; simp [RatFunc.algebraMap_eq_C]
    · simp [RatFunc.algebraMap_X]
  have h3 : algebraMap F[X] (RatFunc F) p = 0 := by rw [← hring]; exact h2
  exact (map_eq_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mp h3

/-- The canonical Puiseux field `F(t^ℚ)` inside `AlgebraicClosure (RatFunc F)`. -/
noncomputable abbrev CanonicalPuiseuxField :
    IntermediateField F (AlgebraicClosure (RatFunc F)) :=
  puiseuxField F (canonicalPuiseuxPowers F)

/-- The canonical Puiseux quotient `P(F, t) = F(t^ℚ)^× / (F^× t^ℚ)` inside
`AlgebraicClosure (RatFunc F)`. -/
abbrev CanonicalPuiseuxQuotient : Type _ :=
  PuiseuxQuotient F (canonicalPuiseuxPowers F)

end CanonicalPuiseux

/-! ### Identification `PuiseuxQuotient F r ≃* MonomialDefect F ℚ` -/

section PuiseuxRationalGroupField

variable (F : Type*) {Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

private theorem transcendental_root_of_transcendental (r : Multiplicative ℚ →* Ωˣ)
    (ht : Transcendental F (r (Multiplicative.ofAdd (1 : ℚ)) : Ω)) {N : ℕ} (hN : 0 < N) :
    Transcendental F (r (Multiplicative.ofAdd (1 / (N : ℚ))) : Ω) := fun halg ↦ ht <| by
  have hpow : ((r (Multiplicative.ofAdd (1 / (N : ℚ))) : Ω)) ^ N =
      (r (Multiplicative.ofAdd (1 : ℚ)) : Ω) := by
    have h := congrArg Units.val (map_pow r (Multiplicative.ofAdd (1 / (N : ℚ))) N)
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne')] at h
    simpa using h.symm
  rw [← hpow]; exact halg.pow N

private noncomputable def puiseuxGroupAlgebraHom (r : Multiplicative ℚ →* Ωˣ) :
    AddMonoidAlgebra F ℚ →ₐ[F] Ω :=
  { toRingHom := AddMonoidAlgebra.liftNCRingHom (algebraMap F Ω) ((Units.coeHom Ω).comp r)
      (fun _ _ ↦ Commute.all _ _)
    commutes' := fun c ↦ by
      change AddMonoidAlgebra.liftNCRingHom (algebraMap F Ω) ((Units.coeHom Ω).comp r)
        (fun _ _ ↦ Commute.all _ _) (AddMonoidAlgebra.single 0 c) = algebraMap F Ω c; simp }

private theorem puiseuxGroupAlgebraHom_single (r : Multiplicative ℚ →* Ωˣ) (q : ℚ) (c : F) :
    puiseuxGroupAlgebraHom F r (AddMonoidAlgebra.single q c) =
      algebraMap F Ω c * (r (Multiplicative.ofAdd q) : Ω) := by
  change AddMonoidAlgebra.liftNCRingHom (algebraMap F Ω) ((Units.coeHom Ω).comp r)
    (fun _ _ ↦ Commute.all _ _) (AddMonoidAlgebra.single q c) = _; simp

private theorem addMonoidAlgebra_eq_sum_single {k G : Type*} [CommSemiring k]
    (a : AddMonoidAlgebra k G) :
    a = ∑ g ∈ a.coeff.support, AddMonoidAlgebra.single g (a.coeff g) := by
  classical
  apply AddMonoidAlgebra.ext; ext g
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases hg : g ∈ a.coeff.support
  · rw [Finset.sum_eq_single g]
    · simp
    · intro x _ hxg; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hxg.symm]
    · intro hnot; exact absurd hg hnot
  · rw [Finsupp.notMem_support_iff.mp hg]; symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by rintro rfl; exact hg hx)]

private theorem puiseuxGroupAlgebraHom_injective (r : Multiplicative ℚ →* Ωˣ)
    (ht : Transcendental F (r (Multiplicative.ofAdd (1 : ℚ)) : Ω)) :
    Injective (puiseuxGroupAlgebraHom F r) := by
  classical
  rw [injective_iff_map_eq_zero]; intro a ha; by_contra ha0
  have hsupp_ne : a.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h ↦ ha0 (AddMonoidAlgebra.ext h))
  let N : ℕ := ∏ q ∈ a.coeff.support, q.den
  have hN : 0 < N := Finset.prod_pos fun q _ ↦ q.den_pos
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let w : Ω := (r (Multiplicative.ofAdd (1 / (N : ℚ))) : Ω)
  have hw : Transcendental F w := transcendental_root_of_transcendental F r ht hN
  let idx : ℚ → ℤ := fun q ↦ q.num * ((N / q.den : ℕ) : ℤ)
  have hq_eq : ∀ q ∈ a.coeff.support, q = (idx q : ℚ) / (N : ℚ) := fun q hq ↦ by
    have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    dsimp only [idx]
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (Finset.dvd_prod_of_mem _ hq) hd0]
    calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      _ = (q.num : ℚ) * ((N : ℚ) / (q.den : ℚ)) / (N : ℚ) := by field_simp [hd0, hN_ne]
  let m₀ : ℤ := a.coeff.support.inf' hsupp_ne idx
  let expNat : ℚ → ℕ := fun q ↦ (idx q - m₀).toNat
  have hexpNat : ∀ q ∈ a.coeff.support, (expNat q : ℤ) = idx q - m₀ := fun q hq ↦
    Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.inf'_le idx hq))
  let P : F[X] := ∑ q ∈ a.coeff.support, Polynomial.C (a.coeff q) * Polynomial.X ^ expNat q
  have hP_eval : Polynomial.aeval w P = 0 := by
    have hshift : Polynomial.aeval w P =
        (r (Multiplicative.ofAdd (-(m₀ : ℚ) / (N : ℚ))) : Ω) * puiseuxGroupAlgebraHom F r a := by
      conv_rhs => rw [addMonoidAlgebra_eq_sum_single a, map_sum, Finset.mul_sum]
      rw [map_sum]; refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, puiseuxGroupAlgebraHom_single]
      have hpow_w : w ^ expNat q = (r (Multiplicative.ofAdd (-(m₀ : ℚ) / (N : ℚ))) : Ω) *
          (r (Multiplicative.ofAdd q) : Ω) := by
        have h1 := congrArg Units.val (map_pow r (Multiplicative.ofAdd (1 / (N : ℚ))) (expNat q))
        have hcast : ((expNat q : ℕ) : ℚ) = (idx q : ℚ) - (m₀ : ℚ) := by exact_mod_cast hexpNat q hq
        have hq1 : (expNat q) • (1 / (N : ℚ)) = -(m₀ : ℚ) / (N : ℚ) + q := by
          rw [nsmul_eq_mul, hcast]; conv_rhs => rw [hq_eq q hq]
          ring
        rw [← ofAdd_nsmul, hq1, ofAdd_add, map_mul, Units.val_mul] at h1
        simpa [w] using h1.symm
      rw [hpow_w]; ring
    rw [hshift, ha, mul_zero]
  have hP_zero : P = 0 := (transcendental_iff.mp hw) P hP_eval
  obtain ⟨q₀, hq₀⟩ := hsupp_ne
  have hcoeff : P.coeff (expNat q₀) = a.coeff q₀ := by
    change Polynomial.lcoeff F (expNat q₀) P = a.coeff q₀
    rw [map_sum, Finset.sum_eq_single q₀]
    · simp [Polynomial.coeff_C_mul]
    · intro q hq hqne
      change (Polynomial.C (a.coeff q) * Polynomial.X ^ expNat q).coeff (expNat q₀) = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : expNat q₀ ≠ expNat q := fun heq ↦ hqne <| by
        have h1 := hexpNat q₀ hq₀; have h2 := hexpNat q hq
        have hidx : idx q = idx q₀ := by omega
        rw [hq_eq q hq, hq_eq q₀ hq₀]; congr 1; exact_mod_cast hidx
      simp [hne]
    · intro hnot; exact absurd hq₀ hnot
  rw [hP_zero, Polynomial.coeff_zero] at hcoeff
  exact (Finsupp.mem_support_iff.mp hq₀) hcoeff.symm

/-- The `F`-algebra equivalence `RationalGroupField F ℚ ≃ₐ[F] puiseuxField F r` when `r(1)` is
transcendental over `F`. -/
noncomputable def rationalGroupFieldRatEquivPuiseux (r : Multiplicative ℚ →* Ωˣ)
    (ht : Transcendental F (r (Multiplicative.ofAdd (1 : ℚ)) : Ω)) :
    RationalGroupField F ℚ ≃ₐ[F] puiseuxField F r := by
  let ψ : RationalGroupField F ℚ →ₐ[F] Ω :=
    IsFractionRing.liftAlgHom (puiseuxGroupAlgebraHom_injective F r ht)
  have hrange : ψ.fieldRange = puiseuxField F r := by
    rw [puiseuxField_def]
    apply IsFractionRing.liftAlgHom_fieldRange_eq_of_range_eq
      (puiseuxGroupAlgebraHom_injective F r ht)
    refine le_antisymm ?_ ?_
    · rintro _ ⟨a, rfl⟩; change puiseuxGroupAlgebraHom F r a ∈ _
      rw [addMonoidAlgebra_eq_sum_single a, map_sum]
      refine Subalgebra.sum_mem _ fun q _ ↦ ?_
      rw [puiseuxGroupAlgebraHom_single]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨q, rfl⟩)
    · rw [Algebra.adjoin_le_iff]; rintro _ ⟨q, rfl⟩
      exact ⟨groupAlgebraMonomial F q, by
        change puiseuxGroupAlgebraHom F r (groupAlgebraMonomial F q) = _
        rw [groupAlgebraMonomial_def, puiseuxGroupAlgebraHom_single, map_one, one_mul]⟩
  exact ψ.equivFieldRange.trans (IntermediateField.equivOfEq hrange)

@[simp]
theorem val_rationalGroupFieldRatEquivPuiseux_monomial (r : Multiplicative ℚ →* Ωˣ)
    (ht : Transcendental F (r (Multiplicative.ofAdd (1 : ℚ)) : Ω)) (q : ℚ) :
    ((rationalGroupFieldRatEquivPuiseux F r ht (monomial F q) : puiseuxField F r) : Ω) =
      (r (Multiplicative.ofAdd q) : Ω) := by
  rw [monomial_def]
  change IsFractionRing.lift (puiseuxGroupAlgebraHom_injective F r ht)
      (algebraMap (AddMonoidAlgebra F ℚ) (RationalGroupField F ℚ) (groupAlgebraMonomial F q)) = _
  rw [IsFractionRing.lift_algebraMap, groupAlgebraMonomial_def]
  exact (puiseuxGroupAlgebraHom_single F r q 1).trans (by rw [map_one, one_mul])

theorem val_rationalGroupFieldRatEquivPuiseux_scalar (r : Multiplicative ℚ →* Ωˣ)
    (ht : Transcendental F (r (Multiplicative.ofAdd (1 : ℚ)) : Ω)) (c : F) :
    ((rationalGroupFieldRatEquivPuiseux F r ht
        (algebraMap F (RationalGroupField F ℚ) c) : puiseuxField F r) : Ω) =
      algebraMap F Ω c :=
  congrArg (fun x : puiseuxField F r ↦ (x : Ω))
    ((rationalGroupFieldRatEquivPuiseux F r ht).commutes c)

/-- The multiplicative isomorphism `MonomialDefect F ℚ ≃* PuiseuxQuotient F r` induced by
`rationalGroupFieldRatEquivPuiseux`. -/
noncomputable def monomialDefectRatEquivPuiseuxQuotient (r : Multiplicative ℚ →* Ωˣ)
    (ht : Transcendental F (r (Multiplicative.ofAdd (1 : ℚ)) : Ω)) :
    MonomialDefect F ℚ ≃* PuiseuxQuotient F r := by
  let eU := Units.mapEquiv (rationalGroupFieldRatEquivPuiseux F r ht).toMulEquiv
  have hval_mul : ∀ (c : Fˣ) (q : ℚ),
      ((eU (scalarUnit F ℚ c * monomialUnit F (Multiplicative.ofAdd q)) :
        puiseuxField F r) : Ω) =
        algebraMap F Ω (c : F) * (r (Multiplicative.ofAdd q) : Ω) := fun c q ↦ by
    change ((rationalGroupFieldRatEquivPuiseux F r ht
      ((scalarUnit F ℚ c * monomialUnit F (Multiplicative.ofAdd q) :
        (RationalGroupField F ℚ)ˣ) : RationalGroupField F ℚ) : puiseuxField F r) : Ω) = _
    rw [Units.val_mul, val_scalarUnit, val_monomialUnit_ofAdd, map_mul]
    change ((rationalGroupFieldRatEquivPuiseux F r ht
          (algebraMap F (RationalGroupField F ℚ) (c : F)) : puiseuxField F r) : Ω) *
        ((rationalGroupFieldRatEquivPuiseux F r ht (monomial F q) : puiseuxField F r) : Ω) = _
    rw [val_rationalGroupFieldRatEquivPuiseux_scalar,
      val_rationalGroupFieldRatEquivPuiseux_monomial]
  have hmap : (monomialSubgroup F ℚ).map eU.toMonoidHom = puiseuxMonomialSubgroup F r := by
    ext u; simp only [Subgroup.mem_map, mem_monomialSubgroup_iff, mem_puiseuxMonomialSubgroup_iff]
    exact ⟨fun ⟨_, ⟨c, q, rfl⟩, hu⟩ ↦ ⟨c, q, hu ▸ hval_mul c q⟩,
      fun ⟨c, q, hu⟩ ↦ ⟨scalarUnit F ℚ c * monomialUnit F (Multiplicative.ofAdd q), ⟨c, q, rfl⟩,
        Units.ext (Subtype.ext ((hval_mul c q).trans hu.symm))⟩⟩
  exact QuotientGroup.congr (monomialSubgroup F ℚ) (puiseuxMonomialSubgroup F r) eU hmap

end PuiseuxRationalGroupField

/-! ### Unique Factorization, the `X ↦ X^d` Transition Map, and Lemma 3.1 -/

section Lemma31

variable (F : Type*) [Field F]

private abbrev IrredNonX : Type _ := {p : F[X] // p.Monic ∧ Irreducible p ∧ p ≠ Polynomial.X}

private noncomputable def polyVal [DecidableEq F] (f : F[X]) : IrredNonX F →₀ ℤ := by
  classical
  exact
    { support := (UniqueFactorizationMonoid.normalizedFactors f).toFinset.subtype
        (fun p ↦ p.Monic ∧ Irreducible p ∧ p ≠ Polynomial.X)
      toFun := fun p ↦ ((UniqueFactorizationMonoid.normalizedFactors f).count p.1 : ℤ)
      mem_support_toFun := fun _ ↦ by
        simp only [Finset.mem_subtype, Multiset.mem_toFinset, Nat.cast_ne_zero,
          Multiset.count_ne_zero] }

private theorem polyVal_apply [DecidableEq F] (f : F[X]) (p : IrredNonX F) :
    polyVal F f p = ((UniqueFactorizationMonoid.normalizedFactors f).count p.1 : ℤ) := rfl

private theorem polyVal_mul [DecidableEq F] {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    polyVal F (f * g) = polyVal F f + polyVal F g := by
  ext p; simp [polyVal_apply, UniqueFactorizationMonoid.normalizedFactors_mul hf hg]

private theorem polyVal_C [DecidableEq F] (c : F) : polyVal F (Polynomial.C c) = 0 := by
  ext p
  by_cases hc : c = 0
  · subst hc; simp [polyVal_apply]
  · simp [polyVal_apply, UniqueFactorizationMonoid.normalizedFactors_of_isUnit
      (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))]

private theorem polyVal_X [DecidableEq F] : polyVal F Polynomial.X = 0 := by
  ext p
  have hnorm : normalize (Polynomial.X : F[X]) = Polynomial.X :=
    (Polynomial.normalize_eq_self_iff_monic Polynomial.X_ne_zero).mpr Polynomial.monic_X
  have hX : UniqueFactorizationMonoid.normalizedFactors (Polynomial.X : F[X]) = {Polynomial.X} := by
    simpa [hnorm] using
      UniqueFactorizationMonoid.normalizedFactors_irreducible (Polynomial.irreducible_X (R := F))
  simp [polyVal_apply, hX, p.2.2.2]

private theorem polyVal_irred [DecidableEq F] (p : IrredNonX F) :
    polyVal F p.1 = Finsupp.single p 1 := by
  ext q
  have hnorm : normalize p.1 = p.1 :=
    (Polynomial.normalize_eq_self_iff_monic p.2.2.1.ne_zero).mpr p.2.1
  have hnf : UniqueFactorizationMonoid.normalizedFactors p.1 = {p.1} := by
    simpa [hnorm] using UniqueFactorizationMonoid.normalizedFactors_irreducible p.2.2.1
  rw [polyVal_apply, hnf, Multiset.count_singleton, Finsupp.single_apply]
  by_cases h : p = q
  · subst h; simp
  · have hne : q.1 ≠ p.1 := fun h1 ↦ h (Subtype.ext h1.symm)
    simp [h, hne]

private theorem multiset_prod_eq_prod_toFinset_pow {α : Type*} [CommMonoid α] [DecidableEq α]
    (s : Multiset α) : s.prod = ∏ a ∈ s.toFinset, a ^ s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha, ← Finset.mul_prod_erase _ _ ha,
        ← Finset.mul_prod_erase _ _ ha, ← mul_assoc, ← pow_succ']
      congr 1
      · rw [Multiset.count_cons_self]
      · refine Finset.prod_congr rfl fun b hb ↦ ?_
        rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hb).1]
    · rw [Finset.prod_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr (by simpa using ha), pow_one]
      congr 1
      refine Finset.prod_congr rfl fun b hb ↦ ?_
      rw [Multiset.count_cons_of_ne (by rintro rfl; exact ha hb)]

private theorem poly_eq_C_mul_X_pow_mul_prod [DecidableEq F] {f : F[X]} (hf : f ≠ 0) :
    ∃ (c : Fˣ) (k : ℕ), f = Polynomial.C (c : F) * Polynomial.X ^ k *
      ∏ p ∈ (polyVal F f).support, p.1 ^ (polyVal F f p).toNat := by
  let nf := UniqueFactorizationMonoid.normalizedFactors f
  let cU : Fˣ := Units.mk0 f.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hf)
  refine ⟨cU, nf.count Polynomial.X, ?_⟩
  have hpart := Multiset.filter_add_not (fun p : F[X] ↦ p = Polynomial.X) nf
  have hX : (nf.filter (fun p ↦ p = Polynomial.X)).prod =
      Polynomial.X ^ (nf.count Polynomial.X) := by
    rw [Multiset.filter_eq', Multiset.prod_replicate]
  have hfilt : (nf.filter (fun p ↦ p ≠ Polynomial.X)).prod =
      ∏ p ∈ (polyVal F f).support, p.1 ^ (polyVal F f p).toNat := by
    rw [multiset_prod_eq_prod_toFinset_pow]
    symm
    refine Finset.prod_bij (fun (p : IrredNonX F) _ ↦ p.1) ?_ ?_ ?_ ?_
    · intro q hq
      have hcnt : 0 < nf.count q.1 := by
        have hne0 : (nf.count q.1 : ℤ) ≠ 0 := Finsupp.mem_support_iff.mp hq
        exact Nat.pos_of_ne_zero (Int.ofNat_ne_zero.mp hne0)
      exact Multiset.mem_toFinset.mpr
        (Multiset.mem_filter.mpr ⟨Multiset.count_pos.mp hcnt, q.2.2.2⟩)
    · intro p₁ _ p₂ _ h; exact Subtype.ext h
    · intro p hp
      have hp' := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp)
      have hi : Irreducible p := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp'.1
      have hmon : p.Monic := (Polynomial.normalize_eq_self_iff_monic hi.ne_zero).mp
        (UniqueFactorizationMonoid.normalize_normalized_factor p hp'.1)
      refine ⟨⟨p, hmon, hi, hp'.2⟩, ?_, rfl⟩
      rw [Finsupp.mem_support_iff, polyVal_apply]
      exact Nat.cast_ne_zero.mpr (Multiset.count_pos.mpr hp'.1).ne'
    · intro q _
      rw [polyVal_apply, Int.toNat_natCast,
        Multiset.count_filter_of_pos (p := fun r ↦ r ≠ Polynomial.X) q.2.2.2]
  have hnf : nf.prod = Polynomial.X ^ (nf.count Polynomial.X) *
      (nf.filter (fun p ↦ p ≠ Polynomial.X)).prod := by
    conv_lhs => rw [← hpart]
    rw [Multiset.prod_add, hX]
  calc f = Polynomial.C (cU : F) * nf.prod :=
        (Polynomial.leadingCoeff_mul_prod_normalizedFactors f).symm
    _ = _ := by rw [hnf, hfilt, mul_assoc]

private theorem aeval_X_pow_eq_comp (a : F[X]) (d : ℕ) :
    Polynomial.aeval (Polynomial.X ^ d : F[X]) a = a.comp (Polynomial.X ^ d) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  simp [Polynomial.comp, Polynomial.eval₂_eq_eval_map]

private theorem irredNonX_coeff_zero_ne_zero (p : IrredNonX F) : p.1.coeff 0 ≠ 0 := fun h0 ↦
  (p.2.2.1.dvd_iff.mp (Polynomial.X_dvd_iff.mpr h0)).elim Polynomial.not_isUnit_X
    (fun h ↦ p.2.2.2 (Polynomial.eq_of_monic_of_associated p.2.1 Polynomial.monic_X h))

private theorem comp_X_pow_monic (p : IrredNonX F) {d : ℕ} (hd : 0 < d) :
    (p.1.comp (Polynomial.X ^ d)).Monic := p.2.1.comp (Polynomial.monic_X_pow d) (by simp [hd.ne'])

private theorem comp_X_pow_squarefree [CharZero F] (p : IrredNonX F) {d : ℕ} (hd : 0 < d) :
    Squarefree (p.1.comp (Polynomial.X ^ d)) := by
  have hsep0 : IsCoprime p.1 (Polynomial.derivative p.1) := p.2.2.1.separable
  have hcop1 : IsCoprime (p.1.comp (Polynomial.X ^ d))
      ((Polynomial.derivative p.1).comp (Polynomial.X ^ d)) := by
    simpa [aeval_X_pow_eq_comp] using
      hsep0.map (Polynomial.aeval (Polynomial.X ^ d : F[X])).toRingHom
  have hcoeff0 : (p.1.comp (Polynomial.X ^ d)).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_pow,
      Polynomial.eval_X, zero_pow hd.ne', ← Polynomial.coeff_zero_eq_eval_zero]
    exact irredNonX_coeff_zero_ne_zero F p
  have hcopX0 : IsCoprime (p.1.comp (Polynomial.X ^ d)) Polynomial.X := by
    let f := p.1.comp (Polynomial.X ^ d)
    refine ⟨Polynomial.C (f.coeff 0)⁻¹, -Polynomial.C (f.coeff 0)⁻¹ * f.divX, ?_⟩
    calc Polynomial.C (f.coeff 0)⁻¹ * f + (-Polynomial.C (f.coeff 0)⁻¹ * f.divX) * Polynomial.X
        = Polynomial.C (f.coeff 0)⁻¹ * (f - Polynomial.X * f.divX) := by ring
      _ = Polynomial.C (f.coeff 0)⁻¹ * Polynomial.C (f.coeff 0) := by
          congr 1; exact sub_eq_of_eq_add' (Polynomial.X_mul_divX_add f).symm
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hcoeff0, map_one]
  have hcopd : IsCoprime (p.1.comp (Polynomial.X ^ d)) (Polynomial.C (d : F)) :=
    ⟨0, Polynomial.C (d : F)⁻¹, by
      rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), map_one]⟩
  have hsep : (p.1.comp (Polynomial.X ^ d)).Separable := by
    change IsCoprime _ _
    rw [Polynomial.derivative_comp, Polynomial.derivative_X_pow]
    exact (hcopd.mul_right hcopX0.pow_right).mul_right hcop1
  exact hsep.squarefree

private theorem comp_X_pow_coprime {p₁ p₂ : IrredNonX F} (hne : p₁ ≠ p₂) (d : ℕ) :
    IsCoprime (p₁.1.comp (Polynomial.X ^ d)) (p₂.1.comp (Polynomial.X ^ d)) := by
  have hcop : IsCoprime p₁.1 p₂.1 :=
    (p₁.2.2.1.isCoprime_or_dvd p₂.1).resolve_right fun hdvd ↦
      (p₂.2.2.1.dvd_iff.mp hdvd).elim p₁.2.2.1.not_isUnit
        (fun h ↦ hne (Subtype.ext (Polynomial.eq_of_monic_of_associated p₁.2.1 p₂.2.1 h.symm)))
  simpa [aeval_X_pow_eq_comp] using hcop.map (Polynomial.aeval (Polynomial.X ^ d : F[X])).toRingHom

private theorem existsUnique_source_of_irredNonX {d : ℕ} (q : IrredNonX F) :
    ∃! p : IrredNonX F, q.1 ∣ p.1.comp (Polynomial.X ^ d) := by
  have : Fact (Irreducible q.1) := ⟨q.2.2.1⟩
  let y : AdjoinRoot q.1 := AdjoinRoot.root q.1
  have hmk : ∀ f : F[X], Polynomial.aeval y f = 0 ↔ q.1 ∣ f := fun f ↦ by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  have hy_ne : y ≠ 0 := fun h0 ↦
    ((Polynomial.irreducible_X (R := F)).dvd_iff.mp
      ((hmk Polynomial.X).mp (by simpa using h0))).elim q.2.2.1.not_isUnit
      (fun h ↦ q.2.2.2 (Polynomial.eq_of_monic_of_associated q.2.1 Polynomial.monic_X h.symm))
  have : Module.Finite F (AdjoinRoot q.1) := (AdjoinRoot.powerBasis q.2.2.1.ne_zero).finite
  have hint : IsIntegral F (y ^ d) := (Algebra.IsIntegral.of_finite F (AdjoinRoot q.1)).isIntegral _
  let pPoly : F[X] := minpoly F (y ^ d)
  have hp_neX : pPoly ≠ Polynomial.X := fun hX ↦ by
    have h0 : Polynomial.aeval (y ^ d) pPoly = 0 := minpoly.aeval F (y ^ d)
    rw [hX, Polynomial.aeval_X] at h0; exact pow_ne_zero d hy_ne h0
  let p : IrredNonX F := ⟨pPoly, minpoly.monic hint, minpoly.irreducible hint, hp_neX⟩
  have hpdvd : q.1 ∣ p.1.comp (Polynomial.X ^ d) := (hmk _).mp (by
    rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]; exact minpoly.aeval F (y ^ d))
  exact ⟨p, hpdvd, fun p' hp' ↦ by
    by_contra hne; exact q.2.2.1.not_isUnit ((comp_X_pow_coprime F hne d).isUnit_of_dvd' hp' hpdvd)⟩

private theorem exists_target_of_irredNonX {d : ℕ} (hd : 0 < d) (p : IrredNonX F) :
    ∃ q : IrredNonX F, q.1 ∣ p.1.comp (Polynomial.X ^ d) := by
  classical
  have hdeg : 0 < (p.1.comp (Polynomial.X ^ d)).natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    exact Nat.mul_pos p.2.2.1.natDegree_pos hd
  obtain ⟨r, hr_irr, hr_dvd⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega)
    (comp_X_pow_monic F p hd).ne_zero
  let qPoly := normalize r
  have hq_irr : Irreducible qPoly := (normalize_associated r).symm.irreducible hr_irr
  have hq_monic : qPoly.Monic :=
    (Polynomial.normalize_eq_self_iff_monic hq_irr.ne_zero).mp (normalize_idem r)
  have hq_dvd : qPoly ∣ p.1.comp (Polynomial.X ^ d) :=
    (normalize_associated r).dvd_iff_dvd_left.mpr hr_dvd
  have hq_neX : qPoly ≠ Polynomial.X := fun hX ↦ by
    have h0 := Polynomial.X_dvd_iff.mp (hX ▸ hq_dvd)
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_pow,
      Polynomial.eval_X, zero_pow hd.ne', ← Polynomial.coeff_zero_eq_eval_zero] at h0
    exact irredNonX_coeff_zero_ne_zero F p h0
  exact ⟨⟨qPoly, hq_monic, hq_irr, hq_neX⟩, hq_dvd⟩

private noncomputable def transitionHom [DecidableEq F] (d : ℕ) :
    (IrredNonX F →₀ ℤ) →+ (IrredNonX F →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun p : IrredNonX F ↦
    polyVal F (p.1.comp (Polynomial.X ^ d))).toAddMonoidHom

private theorem polyVal_comp_X_pow_of_dvd [DecidableEq F] [CharZero F] {d : ℕ} (hd : 0 < d)
    (p q : IrredNonX F) (hdvd : q.1 ∣ p.1.comp (Polynomial.X ^ d)) :
    polyVal F (p.1.comp (Polynomial.X ^ d)) q = 1 := by
  let f := p.1.comp (Polynomial.X ^ d)
  rw [polyVal_apply]
  have hne : f ≠ 0 := (comp_X_pow_monic F p hd).ne_zero
  have hmem : q.1 ∈ UniqueFactorizationMonoid.normalizedFactors f :=
    (Polynomial.mem_normalizedFactors_iff hne).mpr ⟨q.2.2.1, q.2.1, hdvd⟩
  have hge1 : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors f).count q.1 :=
    Multiset.count_pos.mpr hmem
  have hlt2 : (UniqueFactorizationMonoid.normalizedFactors f).count q.1 < 2 := by
    by_contra hge2; push Not at hge2
    have hle : Multiset.replicate 2 q.1 ≤ UniqueFactorizationMonoid.normalizedFactors f :=
      Multiset.le_iff_count.mpr fun a ↦ by
        by_cases ha : a = q.1
        · subst ha; simpa using hge2
        · simp [ha]
    have hsq : q.1 * q.1 ∣ f := by
      simpa [pow_two] using dvd_trans (Multiset.prod_dvd_prod_of_le hle)
        (UniqueFactorizationMonoid.prod_normalizedFactors hne).dvd
    exact q.2.2.1.not_isUnit (comp_X_pow_squarefree F p hd q.1 hsq)
  have hcnt : (UniqueFactorizationMonoid.normalizedFactors f).count q.1 = 1 := by omega
  change ((UniqueFactorizationMonoid.normalizedFactors f).count q.1 : ℤ) = 1
  rw [hcnt]; rfl

private theorem polyVal_comp_X_pow_of_not_dvd [DecidableEq F] {d : ℕ}
    (p q : IrredNonX F) (hndvd : ¬ q.1 ∣ p.1.comp (Polynomial.X ^ d)) :
    polyVal F (p.1.comp (Polynomial.X ^ d)) q = 0 := by
  rw [polyVal_apply]
  simp [Multiset.count_eq_zero_of_notMem fun hmem ↦
    hndvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)]

private theorem moduleFree_cokernel_transitionHom [DecidableEq F] [CharZero F] {d : ℕ}
    (hd : 0 < d) :
    Module.Free ℤ ((IrredNonX F →₀ ℤ) ⧸ (transitionHom F d).range) := by
  classical
  let π : IrredNonX F → IrredNonX F := fun q ↦
    Classical.choose (existsUnique_source_of_irredNonX F (d := d) q)
  have hπ_iff : ∀ p q : IrredNonX F, q.1 ∣ p.1.comp (Polynomial.X ^ d) ↔ π q = p := fun p q ↦
    ⟨fun h ↦ ((Classical.choose_spec (existsUnique_source_of_irredNonX F (d := d) q)).2 p h).symm,
      fun h ↦ h ▸ (Classical.choose_spec (existsUnique_source_of_irredNonX F (d := d) q)).1⟩
  let s : IrredNonX F → IrredNonX F := fun p ↦ Classical.choose (exists_target_of_irredNonX F hd p)
  have hπs : ∀ p, π (s p) = p := fun p ↦
    (hπ_iff p (s p)).mp (Classical.choose_spec (exists_target_of_irredNonX F hd p))
  have hs_inj : Injective s := Function.LeftInverse.injective hπs
  have htrans_apply : ∀ (c : IrredNonX F →₀ ℤ) (q : IrredNonX F),
      transitionHom F d c q = c (π q) := fun c q ↦
    Finsupp.induction_linear c (by simp) (fun a b ha hb ↦ by simp [ha, hb]) (fun p n ↦ by
      have h1 : transitionHom F d (Finsupp.single p 1) q = Finsupp.single p (1 : ℤ) (π q) := by
        simp only [transitionHom, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single,
          one_zsmul]
        rw [Finsupp.single_apply]
        by_cases h : p = π q
        · subst h; simp [polyVal_comp_X_pow_of_dvd F hd (π q) q ((hπ_iff _ _).mpr rfl)]
        · simp [h, polyVal_comp_X_pow_of_not_dvd F p q (by rw [hπ_iff]; exact Ne.symm h)]
      rw [show Finsupp.single p n = n • Finsupp.single p (1 : ℤ) by ext r; simp,
        map_zsmul, Finsupp.smul_apply, h1, Finsupp.smul_apply])
  let J := {q : IrredNonX F // q ≠ s (π q)}
  let fiber (p : IrredNonX F) : Finset (IrredNonX F) :=
    (polyVal F (p.1.comp (Polynomial.X ^ d))).support
  let ΨFun (v : IrredNonX F →₀ ℤ) : J →₀ ℤ :=
    Finsupp.onFinset
      ((v.support ∪ (v.support.biUnion fun r ↦ fiber (π r))).subtype fun q ↦ q ≠ s (π q))
      (fun j ↦ v j.1 - v (s (π j.1)))
      (fun j hj ↦ by
        rw [Finset.mem_subtype, Finset.mem_union]
        by_cases h1 : v j.1 ≠ 0
        · exact Or.inl (Finsupp.mem_support_iff.mpr h1)
        · push Not at h1
          have h2 : v (s (π j.1)) ≠ 0 := fun h0 ↦ hj (by simp [h1, h0])
          refine Or.inr (Finset.mem_biUnion.mpr ⟨s (π j.1), Finsupp.mem_support_iff.mpr h2, ?_⟩)
          rw [hπs, Finsupp.mem_support_iff,
            polyVal_comp_X_pow_of_dvd F hd (π j.1) j.1 ((hπ_iff _ _).mpr rfl)]
          exact one_ne_zero)
  let Ψ : (IrredNonX F →₀ ℤ) →+ (J →₀ ℤ) :=
    { toFun := ΨFun, map_zero' := by ext j; simp [ΨFun]
      map_add' := fun _ _ ↦ by ext j; simp [ΨFun]; ring }
  have hΨ_surj : Surjective Ψ := fun w ↦ ⟨w.mapDomain Subtype.val, by
    ext j
    change (w.mapDomain Subtype.val) (Subtype.val j) - (w.mapDomain Subtype.val) (s (π j.1)) = w j
    have h1 : (w.mapDomain Subtype.val) (Subtype.val j) = w j :=
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective w j
    have h0 : (w.mapDomain Subtype.val) (s (π j.1)) = 0 :=
      Finsupp.mapDomain_of_notMem_range w _
        (fun ⟨k, hk⟩ ↦ k.2 (by rw [show π k.1 = π j.1 by rw [hk, hπs], hk]))
    rw [h1, h0, sub_zero]⟩
  have hΨ_ker : Ψ.ker = (transitionHom F d).range := by
    ext v; simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    refine ⟨fun hv ↦ ⟨v.comapDomain s hs_inj.injOn, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    · ext q; rw [htrans_apply, Finsupp.comapDomain_apply]
      by_cases hq : q = s (π q)
      · rw [hq, hπs]
      · exact (sub_eq_zero.mp (DFunLike.congr_fun hv ⟨q, hq⟩)).symm
    · subst hc; ext j
      change transitionHom F d c j.1 - transitionHom F d c (s (π j.1)) = 0
      rw [htrans_apply, htrans_apply, hπs, sub_self]
  let e := (QuotientAddGroup.quotientAddEquivOfEq hΨ_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective Ψ hΨ_surj)
  exact Module.Free.of_equiv' inferInstance e.symm.toIntLinearEquiv

private noncomputable def polyToGroupAlgebraInt : F[X] →ₐ[F] AddMonoidAlgebra F ℤ :=
  Polynomial.aeval (groupAlgebraMonomial F (1 : ℤ))

private theorem groupAlgebraMonomial_one_pow (i : ℕ) :
    (groupAlgebraMonomial F (1 : ℤ)) ^ i = groupAlgebraMonomial F (i : ℤ) := by
  induction i with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← groupAlgebraMonomial_add]; congr 1

private theorem polyToGroupAlgebraInt_C_mul_X_pow (c : F) (i : ℕ) :
    polyToGroupAlgebraInt F (Polynomial.C c * Polynomial.X ^ i) =
      AddMonoidAlgebra.single (i : ℤ) c := by
  rw [polyToGroupAlgebraInt, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    groupAlgebraMonomial_one_pow, groupAlgebraMonomial_def]
  change AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single (i : ℤ) 1 = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

private theorem polyToGroupAlgebraInt_injective : Injective (polyToGroupAlgebraInt F) := by
  classical
  rw [injective_iff_map_eq_zero]; intro p hp; ext n
  have hcoeff : (polyToGroupAlgebraInt F p).coeff (n : ℤ) = p.coeff n := by
    rw [Polynomial.as_sum_range_C_mul_X_pow p, map_sum, AddMonoidAlgebra.coeff_sum,
      Finset.sum_apply']
    have hterm : ∀ i : ℕ,
        (polyToGroupAlgebraInt F (Polynomial.C (p.coeff i) * Polynomial.X ^ i)).coeff (n : ℤ) =
          if i = n then p.coeff i else 0 := fun i ↦ by
      rw [polyToGroupAlgebraInt_C_mul_X_pow, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases h : i = n
      · subst h; simp
      · have h' : (i : ℤ) ≠ (n : ℤ) := by exact_mod_cast h
        simp [h, h']
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' (Finset.range (p.natDegree + 1)) n]
    by_cases hn : n < p.natDegree + 1
    · simp [Finset.mem_range.mpr hn]
    · simp [Finset.mem_range, hn]
  rw [← hcoeff, hp]; simp [AddMonoidAlgebra.coeff_zero]

private noncomputable def polyToRatGroupInt : F[X] →ₐ[F] RationalGroupField F ℤ :=
  (IsScalarTower.toAlgHom F (AddMonoidAlgebra F ℤ) (RationalGroupField F ℤ)).comp
    (polyToGroupAlgebraInt F)

private theorem polyToRatGroupInt_injective : Injective (polyToRatGroupInt F) :=
  (IsFractionRing.injective (AddMonoidAlgebra F ℤ) (RationalGroupField F ℤ)).comp
    (polyToGroupAlgebraInt_injective F)

private theorem exists_poly_div_of_ratGroupInt (x : RationalGroupField F ℤ) :
    ∃ (p q : F[X]), q ≠ 0 ∧ x = polyToRatGroupInt F p / polyToRatGroupInt F q := by
  classical
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra F ℤ) x
  have hshift : ∀ u : AddMonoidAlgebra F ℤ,
      ∃ (m : ℕ) (p : F[X]),
        polyToGroupAlgebraInt F p = groupAlgebraMonomial F (m : ℤ) * u := fun u ↦ by
    let m : ℕ := u.coeff.support.sup Int.natAbs
    refine ⟨m, ∑ k ∈ u.coeff.support,
      Polynomial.C (u.coeff k) * Polynomial.X ^ ((m : ℤ) + k).toNat, ?_⟩
    conv_rhs => rw [addMonoidAlgebra_eq_sum_single u, Finset.mul_sum]
    rw [map_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hnn : 0 ≤ (m : ℤ) + k := by have := Finset.le_sup (f := Int.natAbs) hk; omega
    rw [polyToGroupAlgebraInt_C_mul_X_pow, Int.toNat_of_nonneg hnn, groupAlgebraMonomial_def,
      AddMonoidAlgebra.single_mul_single, one_mul]
  obtain ⟨m₁, p₁, hp₁⟩ := hshift a; obtain ⟨m₂, p₂, hp₂⟩ := hshift b
  let m := max m₁ m₂
  have hXpow : ∀ r : ℕ,
      polyToGroupAlgebraInt F (Polynomial.X ^ r) = groupAlgebraMonomial F (r : ℤ) := fun r ↦ by
    simp [polyToGroupAlgebraInt, groupAlgebraMonomial_one_pow]
  have hq₁ : polyToGroupAlgebraInt F (Polynomial.X ^ (m - m₁) * p₁) =
      groupAlgebraMonomial F (m : ℤ) * a := by
    rw [map_mul, hXpow, hp₁, ← mul_assoc, ← groupAlgebraMonomial_add]
    have : m₁ ≤ m := le_max_left m₁ m₂; congr 2; omega
  have hq₂ : polyToGroupAlgebraInt F (Polynomial.X ^ (m - m₂) * p₂) =
      groupAlgebraMonomial F (m : ℤ) * b := by
    rw [map_mul, hXpow, hp₂, ← mul_assoc, ← groupAlgebraMonomial_add]
    have : m₂ ≤ m := le_max_right m₁ m₂; congr 2; omega
  have hq₂_ne : Polynomial.X ^ (m - m₂) * p₂ ≠ 0 := fun h0 ↦
    (mul_eq_zero.mp (by rw [← hq₂, h0, map_zero])).elim (groupAlgebraMonomial_ne_zero F (m : ℤ))
      (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  refine ⟨Polynomial.X ^ (m - m₁) * p₁, Polynomial.X ^ (m - m₂) * p₂, hq₂_ne, ?_⟩
  have hval : ∀ p : F[X], polyToRatGroupInt F p =
      algebraMap (AddMonoidAlgebra F ℤ) (RationalGroupField F ℤ) (polyToGroupAlgebraInt F p) :=
    fun _ ↦ rfl
  rw [hval, hval, hq₁, hq₂, map_mul, map_mul, ← monomial_def]
  exact (mul_div_mul_left _ _ (monomial_ne_zero (k := F) (m : ℤ))).symm

private theorem polyVal_sub_eq_of_div_eq [DecidableEq F] {p₁ q₁ p₂ q₂ : F[X]}
    (hp₁ : p₁ ≠ 0) (hq₁ : q₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hq₂ : q₂ ≠ 0)
    (h : polyToRatGroupInt F p₁ / polyToRatGroupInt F q₁ =
      polyToRatGroupInt F p₂ / polyToRatGroupInt F q₂) :
    polyVal F p₁ - polyVal F q₁ = polyVal F p₂ - polyVal F q₂ := by
  have hcross : p₁ * q₂ = p₂ * q₁ := polyToRatGroupInt_injective F (by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff ((map_ne_zero_iff _ (polyToRatGroupInt_injective F)).mpr hq₁)
      ((map_ne_zero_iff _ (polyToRatGroupInt_injective F)).mpr hq₂)).mp h)
  have hval := congrArg (polyVal F) hcross
  rw [polyVal_mul F hp₁ hq₂, polyVal_mul F hp₂ hq₁] at hval
  apply eq_of_sub_eq_zero; rw [← sub_eq_zero.mpr hval]; abel

private noncomputable def intDefectVal [DecidableEq F] :
    (RationalGroupField F ℤ)ˣ →* Multiplicative (IrredNonX F →₀ ℤ) where
  toFun u :=
    let p := Classical.choose (exists_poly_div_of_ratGroupInt F u.1)
    let q := Classical.choose (Classical.choose_spec (exists_poly_div_of_ratGroupInt F u.1))
    Multiplicative.ofAdd (polyVal F p - polyVal F q)
  map_one' := by
    let hex := exists_poly_div_of_ratGroupInt F (1 : RationalGroupField F ℤ)
    let p := Classical.choose hex; let q := Classical.choose (Classical.choose_spec hex)
    have hspec : q ≠ 0 ∧ (1 : RationalGroupField F ℤ) =
        polyToRatGroupInt F p / polyToRatGroupInt F q :=
      Classical.choose_spec (Classical.choose_spec hex)
    have hp : p ≠ 0 := fun h0 ↦ one_ne_zero (by rw [hspec.2, h0, map_zero, zero_div])
    change Multiplicative.ofAdd (polyVal F p - polyVal F q) = 1
    rw [polyVal_sub_eq_of_div_eq F hp hspec.1 one_ne_zero one_ne_zero
      (by rw [← hspec.2, map_one, div_one]), sub_self]; rfl
  map_mul' u v := by
    let heu := exists_poly_div_of_ratGroupInt F u.1
    let pu := Classical.choose heu; let qu := Classical.choose (Classical.choose_spec heu)
    have hu : qu ≠ 0 ∧ u.1 = polyToRatGroupInt F pu / polyToRatGroupInt F qu :=
      Classical.choose_spec (Classical.choose_spec heu)
    let hev := exists_poly_div_of_ratGroupInt F v.1
    let pv := Classical.choose hev; let qv := Classical.choose (Classical.choose_spec hev)
    have hv : qv ≠ 0 ∧ v.1 = polyToRatGroupInt F pv / polyToRatGroupInt F qv :=
      Classical.choose_spec (Classical.choose_spec hev)
    let heuv := exists_poly_div_of_ratGroupInt F (u * v).1
    let puv := Classical.choose heuv; let quv := Classical.choose (Classical.choose_spec heuv)
    have huv : quv ≠ 0 ∧ (u * v).1 = polyToRatGroupInt F puv / polyToRatGroupInt F quv :=
      Classical.choose_spec (Classical.choose_spec heuv)
    have hpu : pu ≠ 0 := fun h0 ↦ u.ne_zero (by rw [hu.2, h0, map_zero, zero_div])
    have hpv : pv ≠ 0 := fun h0 ↦ v.ne_zero (by rw [hv.2, h0, map_zero, zero_div])
    have hpuv : puv ≠ 0 := fun h0 ↦ (u * v).ne_zero (by rw [huv.2, h0, map_zero, zero_div])
    have heq := polyVal_sub_eq_of_div_eq F hpuv huv.1 (mul_ne_zero hpu hpv) (mul_ne_zero hu.1 hv.1)
      (by rw [← huv.2, Units.val_mul, hu.2, hv.2, map_mul, map_mul, div_mul_div_comm])
    rw [polyVal_mul F hpu hpv, polyVal_mul F hu.1 hv.1] at heq
    change Multiplicative.ofAdd (polyVal F puv - polyVal F quv) =
      Multiplicative.ofAdd (polyVal F pu - polyVal F qu) *
        Multiplicative.ofAdd (polyVal F pv - polyVal F qv)
    rw [← ofAdd_add, heq]; congr 1; abel

private theorem intDefectVal_poly [DecidableEq F] {f : F[X]} (hf : f ≠ 0) :
    Multiplicative.toAdd (intDefectVal F (Units.mk0 (polyToRatGroupInt F f)
      ((map_ne_zero_iff _ (polyToRatGroupInt_injective F)).mpr hf))) = polyVal F f := by
  let hex := exists_poly_div_of_ratGroupInt F (polyToRatGroupInt F f)
  let p := Classical.choose hex; let q := Classical.choose (Classical.choose_spec hex)
  have h : q ≠ 0 ∧ polyToRatGroupInt F f = polyToRatGroupInt F p / polyToRatGroupInt F q :=
    Classical.choose_spec (Classical.choose_spec hex)
  have hp : p ≠ 0 := fun h0 ↦ ((map_ne_zero_iff _ (polyToRatGroupInt_injective F)).mpr hf)
    (by rw [h.2, h0, map_zero, zero_div])
  have h10 : polyVal F (1 : F[X]) = 0 := by simpa using polyVal_C F (1 : F)
  change polyVal F p - polyVal F q = polyVal F f
  rw [polyVal_sub_eq_of_div_eq F hp h.1 hf one_ne_zero (by rw [← h.2, map_one, div_one]),
    h10, sub_zero]

private theorem intDefectVal_ker [DecidableEq F] :
    (intDefectVal F).ker = monomialSubgroup F ℤ := by
  ext u; simp only [MonoidHom.mem_ker, mem_monomialSubgroup_iff]
  constructor
  · intro hu
    let hex := exists_poly_div_of_ratGroupInt F u.1
    let p := Classical.choose hex; let q := Classical.choose (Classical.choose_spec hex)
    have h : q ≠ 0 ∧ u.1 = polyToRatGroupInt F p / polyToRatGroupInt F q :=
      Classical.choose_spec (Classical.choose_spec hex)
    have hp : p ≠ 0 := fun h0 ↦ u.ne_zero (by rw [h.2, h0, map_zero, zero_div])
    have hval : polyVal F p = polyVal F q := sub_eq_zero.mp (congrArg Multiplicative.toAdd hu)
    obtain ⟨c₁, k₁, hp_eq⟩ := poly_eq_C_mul_X_pow_mul_prod F hp
    obtain ⟨c₂, k₂, hq_eq⟩ := poly_eq_C_mul_X_pow_mul_prod F h.1
    let P := ∏ r ∈ (polyVal F p).support, r.1 ^ (polyVal F p r).toNat
    have hP_ne : polyToRatGroupInt F P ≠ 0 :=
      (map_ne_zero_iff _ (polyToRatGroupInt_injective F)).mpr
        (Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ r.2.2.1.ne_zero)
    have hC : ∀ c : F, polyToRatGroupInt F (Polynomial.C c) =
        algebraMap F (RationalGroupField F ℤ) c := fun c ↦ (polyToRatGroupInt F).commutes c
    have hX : polyToRatGroupInt F Polynomial.X = monomial F (1 : ℤ) := by
      change algebraMap (AddMonoidAlgebra F ℤ) (RationalGroupField F ℤ)
        (polyToGroupAlgebraInt F Polynomial.X) = _; rw [monomial_def]; simp [polyToGroupAlgebraInt]
    refine ⟨c₁ / c₂, (k₁ : ℤ) - (k₂ : ℤ), Units.ext ?_⟩
    rw [h.2, hp_eq, hq_eq, ← hval]
    simp only [map_mul, map_pow, hC, hX, Units.val_mul, val_scalarUnit, val_monomialUnit_ofAdd]
    rw [mul_div_mul_right _ _ hP_ne, Units.val_div_eq_div_val, map_div₀,
      ← monomial_nsmul, ← monomial_nsmul, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one,
      monomial_sub]; ring
  · rintro ⟨c, m, rfl⟩
    have hC : intDefectVal F (scalarUnit F ℤ c) = 1 := by
      have hc0 : Polynomial.C (c : F) ≠ 0 := by simp
      have hu : scalarUnit F ℤ c = Units.mk0 (polyToRatGroupInt F (Polynomial.C (c : F)))
          ((map_ne_zero_iff _ (polyToRatGroupInt_injective F)).mpr hc0) := by
        apply Units.ext; rw [val_scalarUnit]; exact ((polyToRatGroupInt F).commutes (c : F)).symm
      rw [hu]
      exact Multiplicative.toAdd.injective (by rw [intDefectVal_poly F hc0, polyVal_C]; rfl)
    have hX : intDefectVal F (monomialUnit F (Multiplicative.ofAdd (1 : ℤ))) = 1 := by
      have hu : monomialUnit F (Multiplicative.ofAdd (1 : ℤ)) =
          Units.mk0 (polyToRatGroupInt F Polynomial.X)
            ((map_ne_zero_iff _ (polyToRatGroupInt_injective F)).mpr Polynomial.X_ne_zero) := by
        apply Units.ext; rw [val_monomialUnit_ofAdd, monomial_def]
        change _ = algebraMap (AddMonoidAlgebra F ℤ) (RationalGroupField F ℤ)
          (polyToGroupAlgebraInt F Polynomial.X); simp [polyToGroupAlgebraInt]
      rw [hu]
      exact Multiplicative.toAdd.injective
        (by rw [intDefectVal_poly F Polynomial.X_ne_zero, polyVal_X]; rfl)
    have hm : monomialUnit F (Multiplicative.ofAdd m) =
        (monomialUnit F (Multiplicative.ofAdd (1 : ℤ))) ^ m := by
      rw [← map_zpow, ← ofAdd_zsmul, show m • (1 : ℤ) = m by simp]
    rw [map_mul, hm, map_zpow, hC, hX, one_zpow, mul_one]

private noncomputable def monomialDefectIntEquiv [DecidableEq F] :
    Additive (MonomialDefect F ℤ) ≃+ (IrredNonX F →₀ ℤ) := by
  let toF : Additive (MonomialDefect F ℤ) →+ (IrredNonX F →₀ ℤ) :=
    MonoidHom.toAdditive (QuotientGroup.lift (monomialSubgroup F ℤ) (intDefectVal F)
      (fun u hu ↦ intDefectVal_ker F ▸ hu))
  let invF : (IrredNonX F →₀ ℤ) →+ Additive (MonomialDefect F ℤ) :=
    (Finsupp.linearCombination ℤ fun p : IrredNonX F ↦
      Additive.ofMul (monomialDefectMk F ℤ (Units.mk0 (polyToRatGroupInt F p.1)
        ((map_ne_zero_iff _ (polyToRatGroupInt_injective F)).mpr p.2.2.1.ne_zero)))).toAddMonoidHom
  have hto_mk : ∀ u : (RationalGroupField F ℤ)ˣ,
      toF (Additive.ofMul (monomialDefectMk F ℤ u)) = Multiplicative.toAdd (intDefectVal F u) :=
    fun u ↦ by rw [monomialDefectMk_def]; rfl
  have hright : ∀ v : IrredNonX F →₀ ℤ, toF (invF v) = v := fun v ↦
    Finsupp.induction_linear v (by simp) (fun a b ha hb ↦ by simp [ha, hb]) (fun p n ↦ by
      have h1 : toF (invF (Finsupp.single p 1)) = Finsupp.single p 1 := by
        simp only [invF, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, one_zsmul]
        rw [hto_mk, intDefectVal_poly F p.2.2.1.ne_zero, polyVal_irred]
      rw [show Finsupp.single p n = n • Finsupp.single p (1 : ℤ) by ext r; simp,
        map_zsmul, map_zsmul, h1])
  have hto_inj : Injective toF := by
    rw [injective_iff_map_eq_zero]; intro x hx
    induction x using Additive.rec with | ofMul q =>
    obtain ⟨u, rfl⟩ := monomialDefectMk_surjective q
    rw [hto_mk] at hx
    have hmem : u ∈ monomialSubgroup F ℤ := by
      rw [← intDefectVal_ker F]; exact Multiplicative.toAdd.injective hx
    rw [monomialDefectMk_eq_one_iff.mpr hmem]; rfl
  exact { toFun := toF, invFun := invF, map_add' := toF.map_add
          left_inv := fun x ↦ hto_inj (hright (toF x)), right_inv := hright }

private theorem monomialDefectIntEquiv_mk [DecidableEq F] (u : (RationalGroupField F ℤ)ˣ) :
    monomialDefectIntEquiv F (Additive.ofMul (monomialDefectMk F ℤ u)) =
      Multiplicative.toAdd (intDefectVal F u) := by
  rw [monomialDefectMk_def]; rfl

private def mulIntHom (d : ℕ) : ℤ →+ ℤ := AddMonoidHom.mulLeft (d : ℤ)

private theorem mulIntHom_injective {d : ℕ} (hd : 0 < d) : Injective (mulIntHom d) :=
  fun _ _ h ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') h

private def scaleFactHom (n : ℕ) : ℤ →+ ℚ where
  toFun m := (m : ℚ) / ((n + 1).factorial : ℚ)
  map_zero' := by simp
  map_add' _ _ := by push_cast; ring

private theorem scaleFactHom_injective (n : ℕ) : Injective (scaleFactHom n) := fun _ _ h ↦
  Int.cast_injective (α := ℚ)
    ((div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mp h)

private theorem scaleFactHom_comp (n : ℕ) :
    scaleFactHom n = (scaleFactHom (n + 1)).comp (mulIntHom (n + 2)) := by
  apply AddMonoidHom.ext; intro m
  simp only [scaleFactHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.comp_apply,
    mulIntHom, AddMonoidHom.coe_mulLeft, Int.cast_mul, Int.cast_natCast]
  rw [Nat.factorial_succ (n + 1), Nat.cast_mul]
  have h1 : ((n + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have h2 : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h1, h2]

private theorem monomialDefectIntEquiv_transition [DecidableEq F] {d : ℕ} (hd : 0 < d)
    (v : IrredNonX F →₀ ℤ) :
    monomialDefectIntEquiv F
      (MonoidHom.toAdditive (monomialDefectMap F (mulIntHom_injective hd))
        ((monomialDefectIntEquiv F).symm v)) =
      transitionHom F d v := by
  let Φ : (IrredNonX F →₀ ℤ) →+ (IrredNonX F →₀ ℤ) :=
    (monomialDefectIntEquiv F).toAddMonoidHom.comp
      ((MonoidHom.toAdditive (monomialDefectMap F (mulIntHom_injective hd))).comp
        (monomialDefectIntEquiv F).symm.toAddMonoidHom)
  change Φ v = transitionHom F d v
  refine Finsupp.induction_linear v (by simp) (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
    fun p n ↦ ?_
  rw [show Finsupp.single p n = n • Finsupp.single p (1 : ℤ) by ext r; simp, map_zsmul, map_zsmul]
  congr 1
  have hinv : (monomialDefectIntEquiv F).symm (Finsupp.single p 1) =
      Additive.ofMul (monomialDefectMk F ℤ (Units.mk0 (polyToRatGroupInt F p.1)
        ((map_ne_zero_iff _ (polyToRatGroupInt_injective F)).mpr p.2.2.1.ne_zero))) := by
    apply (monomialDefectIntEquiv F).injective
    rw [AddEquiv.apply_symm_apply, monomialDefectIntEquiv_mk,
      intDefectVal_poly F p.2.2.1.ne_zero, polyVal_irred]
  have hmap_poly : rationalGroupFieldMap F (mulIntHom_injective hd) (polyToRatGroupInt F p.1) =
      polyToRatGroupInt F (p.1.comp (Polynomial.X ^ d)) := by
    change rationalGroupFieldMap F (mulIntHom_injective hd)
      (algebraMap (AddMonoidAlgebra F ℤ) (RationalGroupField F ℤ) (polyToGroupAlgebraInt F p.1)) =
      algebraMap (AddMonoidAlgebra F ℤ) (RationalGroupField F ℤ)
        (polyToGroupAlgebraInt F (p.1.comp (Polynomial.X ^ d)))
    rw [rationalGroupFieldMap_algebraMap]; congr 1
    let φ₁ : F[X] →ₐ[F] AddMonoidAlgebra F ℤ :=
      { toRingHom := (AddMonoidAlgebra.mapDomainRingHom F (mulIntHom d)).comp
          (polyToGroupAlgebraInt F).toRingHom
        commutes' := fun c ↦ by
          simp [polyToGroupAlgebraInt, AddMonoidAlgebra.mapDomainRingHom_apply,
            Algebra.algebraMap_eq_smul_one] }
    let φ₂ : F[X] →ₐ[F] AddMonoidAlgebra F ℤ :=
      (polyToGroupAlgebraInt F).comp (Polynomial.aeval (Polynomial.X ^ d : F[X]))
    have heq : φ₁ = φ₂ := by
      apply Polynomial.algHom_ext
      change AddMonoidAlgebra.mapDomainRingHom F (mulIntHom d)
          (polyToGroupAlgebraInt F Polynomial.X) =
        polyToGroupAlgebraInt F (Polynomial.aeval (Polynomial.X ^ d : F[X]) Polynomial.X)
      simp only [polyToGroupAlgebraInt, Polynomial.aeval_X, map_pow,
        AddMonoidAlgebra.mapDomainRingHom_apply]
      rw [groupAlgebraMonomial_one_pow, groupAlgebraMonomial_def, groupAlgebraMonomial_def,
        AddMonoidAlgebra.mapDomain_single]
      simp [mulIntHom]
    have happ := AlgHom.congr_fun heq p.1
    change AddMonoidAlgebra.mapDomainRingHom F (mulIntHom d) (polyToGroupAlgebraInt F p.1) =
      polyToGroupAlgebraInt F (Polynomial.aeval (Polynomial.X ^ d : F[X]) p.1) at happ
    rwa [aeval_X_pow_eq_comp] at happ
  change monomialDefectIntEquiv F (Additive.ofMul (monomialDefectMap F (mulIntHom_injective hd)
    (Additive.toMul ((monomialDefectIntEquiv F).symm (Finsupp.single p 1))))) = _
  rw [hinv]
  change monomialDefectIntEquiv F (Additive.ofMul (monomialDefectMap F (mulIntHom_injective hd)
    (monomialDefectMk F ℤ (Units.mk0 (polyToRatGroupInt F p.1) _)))) = _
  rw [monomialDefectMap_mk, monomialDefectIntEquiv_mk]
  have hu : Units.map (rationalGroupFieldMap F (mulIntHom_injective hd)).toMonoidHom
      (Units.mk0 (polyToRatGroupInt F p.1)
        ((map_ne_zero_iff _ (polyToRatGroupInt_injective F)).mpr p.2.2.1.ne_zero)) =
      Units.mk0 (polyToRatGroupInt F (p.1.comp (Polynomial.X ^ d)))
        ((map_ne_zero_iff _ (polyToRatGroupInt_injective F)).mpr
          (comp_X_pow_monic F p hd).ne_zero) := Units.ext hmap_poly
  rw [hu, intDefectVal_poly F (comp_X_pow_monic F p hd).ne_zero]; simp [transitionHom]

/-- **Monomial defect freeness for `ℚ`**: if `char F = 0`, then `Δ_F(ℚ)` is free abelian. -/
theorem monomialDefect_rat_free [CharZero F] : Module.Free ℤ (Additive (MonomialDefect F ℚ)) := by
  classical
  let ι : ℕ → MonomialDefect F ℤ →* MonomialDefect F ℚ := fun n ↦
    monomialDefectMap F (scaleFactHom_injective n)
  let D : ℕ → Subgroup (MonomialDefect F ℚ) := fun n ↦ (ι n).range
  have hstep_comp : ∀ n,
      ι n = (ι (n + 1)).comp
        (monomialDefectMap F (mulIntHom_injective (Nat.succ_pos (n + 1)))) := by
    intro n; apply MonoidHom.ext; intro x
    obtain ⟨u, rfl⟩ := monomialDefectMk_surjective x
    simp only [ι, MonoidHom.comp_apply, monomialDefectMap_mk]
    congr 1; apply Units.ext
    change rationalGroupFieldMap F (scaleFactHom_injective n) u.1 =
      rationalGroupFieldMap F (scaleFactHom_injective (n + 1))
        (rationalGroupFieldMap F (mulIntHom_injective (Nat.succ_pos (n + 1))) u.1)
    obtain ⟨a, b, _, huab⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra F ℤ) u.1
    rw [← huab]
    simp only [map_div₀, rationalGroupFieldMap_algebraMap]
    have hmap : ∀ c : AddMonoidAlgebra F ℤ,
        AddMonoidAlgebra.mapDomainRingHom F (scaleFactHom n) c =
          AddMonoidAlgebra.mapDomainRingHom F (scaleFactHom (n + 1))
            (AddMonoidAlgebra.mapDomainRingHom F (mulIntHom (n + 2)) c) := fun c ↦ by
      rw [← RingHom.comp_apply, ← AddMonoidAlgebra.mapDomainRingHom_comp, ← scaleFactHom_comp]
    rw [hmap a, hmap b]
  have hmono : Monotone D := monotone_nat_of_le_succ fun n _ ⟨x, hx⟩ ↦ by
    rw [← hx, hstep_comp n]; exact ⟨_, rfl⟩
  have hsup : ⨆ n, D n = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨u, rfl⟩ := monomialDefectMk_surjective x
    obtain ⟨a, b, hb, huab⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra F ℚ) u.1
    let supp := a.coeff.support ∪ b.coeff.support
    let M : ℕ := ∏ q ∈ supp, q.den
    have hM_pos : 0 < M := Finset.prod_pos fun q _ ↦ q.den_pos
    let n := M - 1; have hn1 : n + 1 = M := Nat.sub_add_cancel hM_pos
    have hlift : ∀ c : AddMonoidAlgebra F ℚ, c.coeff.support ⊆ supp →
        ∃ c' : AddMonoidAlgebra F ℤ,
          AddMonoidAlgebra.mapDomainRingHom F (scaleFactHom n) c' = c := fun c hc ↦ by
      let f : ℚ → ℤ := fun q ↦ q.num * ((M.factorial / q.den : ℕ) : ℤ)
      refine ⟨∑ q ∈ c.coeff.support, AddMonoidAlgebra.single (f q) (c.coeff q), ?_⟩
      rw [map_sum]; conv_rhs => rw [addMonoidAlgebra_eq_sum_single c]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]; congr 1
      have hdvd : q.den ∣ M.factorial :=
        dvd_trans (Finset.dvd_prod_of_mem _ (hc hq)) (Nat.dvd_factorial hM_pos le_rfl)
      have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
      have hM0 : (M.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [scaleFactHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hn1, f]
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hd0]
      calc (q.num : ℚ) * ((M.factorial : ℚ) / (q.den : ℚ)) / (M.factorial : ℚ)
          = (q.num : ℚ) / (q.den : ℚ) := by field_simp [hd0, hM0]
        _ = q := Rat.num_div_den q
    obtain ⟨a', ha'⟩ := hlift a Finset.subset_union_left
    obtain ⟨b', hb'⟩ := hlift b Finset.subset_union_right
    have hb'_ne : b' ≠ 0 := fun h0 ↦
      mem_nonZeroDivisors_iff_ne_zero.mp hb (by rw [← hb', h0, map_zero])
    have ha'_ne : a' ≠ 0 := fun h0 ↦
      u.ne_zero (by rw [← huab, ← ha', h0, map_zero, map_zero, zero_div])
    have hZ_inj := IsFractionRing.injective (AddMonoidAlgebra F ℤ) (RationalGroupField F ℤ)
    let u' : (RationalGroupField F ℤ)ˣ :=
      Units.mk0 (algebraMap (AddMonoidAlgebra F ℤ) (RationalGroupField F ℤ) a' /
        algebraMap (AddMonoidAlgebra F ℤ) (RationalGroupField F ℤ) b')
        (div_ne_zero ((map_ne_zero_iff _ hZ_inj).mpr ha'_ne)
          ((map_ne_zero_iff _ hZ_inj).mpr hb'_ne))
    refine Subgroup.mem_iSup_of_mem n ⟨monomialDefectMk F ℤ u', ?_⟩
    simp only [ι, monomialDefectMap_mk]; congr 1; apply Units.ext
    change rationalGroupFieldMap F (scaleFactHom_injective n) u'.1 = u.1
    rw [← huab]; simp [u', map_div₀, rationalGroupFieldMap_algebraMap, ha', hb']
  let hrangeEquiv : ∀ n, MonomialDefect F ℤ ≃* D n := fun n ↦
    MulEquiv.ofBijective (ι n).rangeRestrict
      ⟨fun _ _ h ↦ monomialDefectMap_injective F (scaleFactHom_injective n)
        (congrArg Subtype.val h), (ι n).rangeRestrict_surjective⟩
  have h0 : Module.Free ℤ (Additive (D 0)) :=
    Module.Free.of_equiv' inferInstance
      ((monomialDefectIntEquiv F).symm.trans (MulEquiv.toAdditive (hrangeEquiv 0))).toIntLinearEquiv
  have hstep : ∀ n, Module.Free ℤ (Additive (D (n + 1) ⧸ (D n).subgroupOf (D (n + 1)))) := by
    intro n; have hd : 0 < n + 2 := Nat.succ_pos (n + 1)
    let e1 : MonomialDefect F ℤ ≃* D (n + 1) := hrangeEquiv (n + 1)
    let e2 : (IrredNonX F →₀ ℤ) ≃+ Additive (D (n + 1)) :=
      (monomialDefectIntEquiv F).symm.trans (MulEquiv.toAdditive e1)
    have he1_val : ∀ x, (e1 x).1 = ι (n + 1) x := fun _ ↦ rfl
    have he2_trans : ∀ v, e2 (transitionHom F (n + 2) v) =
        Additive.ofMul (e1 (monomialDefectMap F (mulIntHom_injective hd)
          (Additive.toMul ((monomialDefectIntEquiv F).symm v)))) := fun v ↦ by
      rw [← monomialDefectIntEquiv_transition F hd v]; dsimp only [e2]
      rw [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]; rfl
    have hsub : ((transitionHom F (n + 2)).range).map e2.toAddMonoidHom =
        ((D n).subgroupOf (D (n + 1))).toAddSubgroup := by
      ext y; constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        change e2 (transitionHom F (n + 2) v) ∈ ((D n).subgroupOf (D (n + 1))).toAddSubgroup
        rw [he2_trans v]; change (e1 _).1 ∈ D n; rw [he1_val]
        refine ⟨Additive.toMul ((monomialDefectIntEquiv F).symm v), ?_⟩
        rw [hstep_comp n]; rfl
      · intro hy
        let x : MonomialDefect F ℤ := e1.symm (Additive.toMul y)
        have hx_in : ι (n + 1) x ∈ D n := by
          have h1 : (e1 x).1 = (Additive.toMul y).1 := congrArg Subtype.val (e1.apply_symm_apply _)
          rw [← he1_val, h1]; exact hy
        rcases hx_in with ⟨z, hz⟩; rw [hstep_comp n] at hz
        have hxz : monomialDefectMap F (mulIntHom_injective hd) z = x :=
          monomialDefectMap_injective F (scaleFactHom_injective (n + 1)) hz
        let v : IrredNonX F →₀ ℤ := monomialDefectIntEquiv F (Additive.ofMul z)
        refine ⟨transitionHom F (n + 2) v, ⟨v, rfl⟩, ?_⟩
        change e2 (transitionHom F (n + 2) v) = y; rw [he2_trans v]
        rw [show Additive.toMul ((monomialDefectIntEquiv F).symm v) = z by simp [v], hxz]
        change Additive.ofMul (e1 (e1.symm (Additive.toMul y))) = y
        rw [e1.apply_symm_apply]; rfl
    let eQ := (QuotientAddGroup.congr (transitionHom F (n + 2)).range
      ((D n).subgroupOf (D (n + 1))).toAddSubgroup e2 hsub).trans
      (additiveQuotientEquiv ((D n).subgroupOf (D (n + 1))))
    exact Module.Free.of_equiv' (moduleFree_cokernel_transitionHom F hd) eQ.toIntLinearEquiv
  exact moduleFree_additive_of_nat_chain D hmono hsup h0 hstep

/-- **Lemma 3.1 (`lem:puiseux-free`, Puiseux quotient)**:
If `char F = 0` and `r(1)` is transcendental over `F`, then the Puiseux quotient
`P(F, t) = F(t^ℚ)^× / (F^× t^ℚ)` is a free abelian group. -/
theorem puiseuxQuotient_free {Ω : Type*} [CharZero F] [Field Ω] [Algebra F Ω]
    (r : Multiplicative ℚ →* Ωˣ)
    (ht : Transcendental F (r (Multiplicative.ofAdd (1 : ℚ)) : Ω)) :
    Module.Free ℤ (Additive (PuiseuxQuotient F r)) :=
  Module.Free.of_equiv' (monomialDefect_rat_free F)
    (MulEquiv.toAdditive (monomialDefectRatEquivPuiseuxQuotient F r ht)).toIntLinearEquiv

/-- Specialization of Lemma 3.1 to the canonical Puiseux quotient inside
`AlgebraicClosure (RatFunc F)`. -/
theorem canonicalPuiseuxQuotient_free [CharZero F] :
    Module.Free ℤ (Additive (CanonicalPuiseuxQuotient F)) :=
  puiseuxQuotient_free F (canonicalPuiseuxPowers F) (canonicalPuiseuxPowers_transcendental F)

end Lemma31

end Papers.arxiv_2608_10381
