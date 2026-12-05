module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masaaki Homma and Seon Jeong Kim, "Rational points and inflexions on Hermitian-relative curves",
arXiv:2610.09672 (v1), https://arxiv.org/abs/2610.09672. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_09672.FrobeniusLinearEq

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.ComputeDegree
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Characteristic Cubic Polynomial `f_c` and Root-Triple Structure

Root-triple arithmetic of `f_c(λ) = λ^3 - c^{√q} λ^2 + c^{√q} λ - c^{√q - 1}` over a finite field
`F` of square cardinality `q` (Section 4, Part 2 of `arXiv:2610.09672v1`), under standard Lean
axioms.

## Formalization Notes

* **Lemma `\label{betgamconj}` (`Hom-Kim-arXiv.tex:941-946`, `arXiv:2610.09672v1`)**:
  The source statement omits `c ≠ 0` (`c ∈ Fˣ`), which fails at `c = 0` over `GaloisField 2 4`
  (`exists_counterexample_betgamconj_zero`, `not_forall_prod_eq_pow_sqrtCard_sub_one_of_conj`).
  Restoring `hc : c ≠ 0` recovers `prod_eq_pow_sqrtCard_sub_one_of_conj` and
  `isCharCubicRootTriple_of_conj`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2610_09672

/-! ### 1. Characteristic Cubic Polynomial `f_c`, Vieta Relations, and Helper Predicates -/

section Basic

variable {F : Type*} [Field F] [Fintype F]

/-- The characteristic cubic polynomial `f_c(X) = X^3 - c^{√q} X^2 + c^{√q} X - c^{√q - 1}`. -/
noncomputable def charCubic (hq : IsSquare (Fintype.card F)) (c : F) : F[X] :=
  Polynomial.X ^ 3 - Polynomial.C (halfFrobenius hq c) * Polynomial.X ^ 2 +
    Polynomial.C (halfFrobenius hq c) * Polynomial.X - Polynomial.C (c ^ (sqrtCard F - 1))

/-- Definitional unfolding of `charCubic`. -/
theorem charCubic_def (hq : IsSquare (Fintype.card F)) (c : F) :
    charCubic hq c = Polynomial.X ^ 3 - Polynomial.C (halfFrobenius hq c) * Polynomial.X ^ 2 +
      Polynomial.C (halfFrobenius hq c) * Polynomial.X - Polynomial.C (c ^ (sqrtCard F - 1)) := by
  rfl

/-- Explicit polynomial expression for `charCubic` in terms of `c ^ sqrtCard F`. -/
theorem charCubic_eq (hq : IsSquare (Fintype.card F)) (c : F) :
    charCubic hq c = Polynomial.X ^ 3 - Polynomial.C (c ^ sqrtCard F) * Polynomial.X ^ 2 +
      Polynomial.C (c ^ sqrtCard F) * Polynomial.X - Polynomial.C (c ^ (sqrtCard F - 1)) := by
  simp [charCubic_def]

/-- Evaluation of `charCubic hq c` at `x : F`. -/
@[simp, grind =]
theorem eval_charCubic (hq : IsSquare (Fintype.card F)) (c x : F) :
    (charCubic hq c).eval x =
      x ^ 3 - c ^ sqrtCard F * x ^ 2 + c ^ sqrtCard F * x - c ^ (sqrtCard F - 1) := by
  simp [charCubic_eq]

/-- The characteristic cubic `charCubic hq c` is monic. -/
theorem monic_charCubic (hq : IsSquare (Fintype.card F)) (c : F) : (charCubic hq c).Monic := by
  rw [charCubic_eq]; monicity!

/-- The characteristic cubic `charCubic hq c` has degree `3`. -/
@[simp]
theorem natDegree_charCubic (hq : IsSquare (Fintype.card F)) (c : F) :
    (charCubic hq c).natDegree = 3 := by rw [charCubic_eq]; compute_degree!

/-- Formal derivative of `charCubic hq c`. -/
theorem derivative_charCubic (hq : IsSquare (Fintype.card F)) (c : F) :
    Polynomial.derivative (charCubic hq c) = 3 * Polynomial.X ^ 2 -
      2 * Polynomial.C (c ^ sqrtCard F) * Polynomial.X + Polynomial.C (c ^ sqrtCard F) := by
  rw [charCubic_eq]
  simp only [map_sub, map_add, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
    Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C_mul_X, Polynomial.derivative_C,
    sub_zero, Nat.cast_ofNat, map_mul, Polynomial.C_ofNat]
  ring

/-- Predicate stating `f_c(X) = (X - α)(X - β)(X - γ)`. -/
def IsCharCubicRootTriple (hq : IsSquare (Fintype.card F)) (c α β γ : F) : Prop :=
  charCubic hq c = (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) *
    (Polynomial.X - Polynomial.C γ)

/-- Definitional unfolding of `IsCharCubicRootTriple`. -/
theorem isCharCubicRootTriple_def (hq : IsSquare (Fintype.card F)) (c α β γ : F) :
    IsCharCubicRootTriple hq c α β γ ↔ charCubic hq c =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) *
        (Polynomial.X - Polynomial.C γ) := by rfl

/-- Vieta characterization of `IsCharCubicRootTriple`. -/
@[simp, grind =]
theorem isCharCubicRootTriple_iff_vieta (hq : IsSquare (Fintype.card F)) {c α β γ : F} :
    IsCharCubicRootTriple hq c α β γ ↔ α + β + γ = c ^ sqrtCard F ∧
      α * β + β * γ + α * γ = c ^ sqrtCard F ∧ α * β * γ = c ^ (sqrtCard F - 1) := by
  have hexp : (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) *
      (Polynomial.X - Polynomial.C γ) = Polynomial.X ^ 3 - Polynomial.C (α + β + γ) *
        Polynomial.X ^ 2 + Polynomial.C (α * β + β * γ + α * γ) * Polynomial.X -
        Polynomial.C (α * β * γ) := by simp only [map_add, map_mul]; ring
  rw [isCharCubicRootTriple_def, charCubic_eq, hexp]
  refine ⟨fun h ↦ ?_, fun ⟨hs1, hs2, hs3⟩ ↦ by rw [hs1, hs2, hs3]⟩
  have h2 := congrArg (fun p : F[X] ↦ p.coeff 2) h
  have h1 := congrArg (fun p : F[X] ↦ p.coeff 1) h
  have h0 := congrArg (fun p : F[X] ↦ p.coeff 0) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at h2 h1 h0
  norm_num at h2 h1 h0
  exact ⟨by linear_combination h2, by linear_combination -h1, by linear_combination -h0⟩

/-- `(X - α)(X - β) ∣ charCubic hq c` iff `IsCharCubicRootTriple hq c α β γ` for some `γ`. -/
theorem mul_sub_C_dvd_charCubic_iff (hq : IsSquare (Fintype.card F)) {c α β : F} :
    (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) ∣ charCubic hq c ↔
      ∃ γ : F, IsCharCubicRootTriple hq c α β γ := by
  refine ⟨fun ⟨q, hq_eq⟩ ↦ ?_, fun ⟨γ, hγ⟩ ↦ ⟨Polynomial.X - Polynomial.C γ, hγ⟩⟩
  have hm_ab : ((Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β)).Monic := by
    monicity!
  have hmq : q.Monic := by
    have hlc := (hq_eq ▸ monic_charCubic hq c :
      ((Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) * q).Monic).leadingCoeff
    rwa [Polynomial.leadingCoeff_mul, hm_ab.leadingCoeff, one_mul] at hlc
  have hdeg_q : q.natDegree = 1 := by
    have hd := natDegree_charCubic hq c
    rw [hq_eq, hm_ab.natDegree_mul hmq,
      (Polynomial.monic_X_sub_C α).natDegree_mul (Polynomial.monic_X_sub_C β),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C] at hd
    omega
  have h1 : q.coeff 1 = 1 := hdeg_q ▸ hmq.leadingCoeff
  let γ : F := -q.coeff 0
  have hq_lin : q = Polynomial.X - Polynomial.C γ := by
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg_q.le, h1, map_one, one_mul]
    simp [γ, sub_eq_add_neg]
  exact ⟨γ, by rw [isCharCubicRootTriple_def, hq_eq, hq_lin]⟩

/-- `(X - α)^2 ∣ charCubic hq c` iff `IsCharCubicRootTriple hq c α α γ` for some `γ : F`. -/
theorem sq_sub_C_dvd_charCubic_iff (hq : IsSquare (Fintype.card F)) {c α : F} :
    (Polynomial.X - Polynomial.C α) ^ 2 ∣ charCubic hq c ↔
      ∃ γ : F, IsCharCubicRootTriple hq c α α γ := by rw [sq, mul_sub_C_dvd_charCubic_iff]

/-- Predicate for elements of unit relative norm over `halfSubfield hq`. -/
def IsUnitNormElem (hq : IsSquare (Fintype.card F)) (x : F) : Prop :=
  Algebra.norm (halfSubfield hq) x = 1

/-- Definitional unfolding of `IsUnitNormElem`. -/
theorem isUnitNormElem_def (hq : IsSquare (Fintype.card F)) (x : F) :
    IsUnitNormElem hq x ↔ Algebra.norm (halfSubfield hq) x = 1 := by rfl

/-- `IsUnitNormElem hq x` holds if and only if `x ^ (sqrtCard F + 1) = 1`. -/
@[simp, grind =]
theorem isUnitNormElem_iff (hq : IsSquare (Fintype.card F)) {x : F} :
    IsUnitNormElem hq x ↔ x ^ (sqrtCard F + 1) = 1 := norm_halfSubfield_eq_one_iff hq

/-- `IsUnitNormElem hq x` iff `x` is the coercion of a unit in `rootsOfUnity (sqrtCard F + 1) F`. -/
theorem isUnitNormElem_iff_mem_rootsOfUnity (hq : IsSquare (Fintype.card F)) {x : F} :
    IsUnitNormElem hq x ↔ ∃ u ∈ rootsOfUnity (sqrtCard F + 1) F, (u : F) = x := by
  rw [isUnitNormElem_iff]
  exact ⟨fun hx ↦ ⟨Units.mk0 x (ne_zero_of_pow_sqrtCard_add_one_eq_one hx),
      mem_rootsOfUnity_sqrtCard_add_one_iff.mpr hx, rfl⟩,
    fun ⟨u, hu, hu_eq⟩ ↦ hu_eq ▸ mem_rootsOfUnity_sqrtCard_add_one_iff.mp hu⟩

/-- Totalization-safe characterization of `γ = (β ^ √q)⁻¹`. -/
@[grind =]
theorem pow_sqrtCard_mul_eq_one_iff_eq_inv {β γ : F} :
    β ^ sqrtCard F * γ = 1 ↔ β ≠ 0 ∧ γ = (β ^ sqrtCard F)⁻¹ := by
  refine ⟨fun h ↦ ⟨fun h0 ↦ ?_, eq_inv_of_mul_eq_one_right h⟩,
    fun ⟨hβ, hγ⟩ ↦ hγ ▸ mul_inv_cancel₀ (pow_ne_zero _ hβ)⟩
  rcases Nat.eq_zero_or_pos (sqrtCard F) with hs | hs
  · have := Fintype.one_lt_card (α := F); rw [sqrtCard_def, Nat.sqrt_eq_zero] at hs; omega
  · exact left_ne_zero_of_mul_eq_one h (by rw [h0, zero_pow hs.ne'])

/-- Symmetric totalization-safe characterization: `β ^ √q * γ = 1 ↔ γ ≠ 0 ∧ β ^ √q = γ⁻¹`. -/
theorem pow_sqrtCard_mul_eq_one_iff_pow_eq_inv {β γ : F} :
    β ^ sqrtCard F * γ = 1 ↔ γ ≠ 0 ∧ β ^ sqrtCard F = γ⁻¹ :=
  ⟨fun h ↦ ⟨right_ne_zero_of_mul_eq_one h, eq_inv_of_mul_eq_one_left h⟩,
   fun ⟨hγ, hpow⟩ ↦ by rw [hpow, inv_mul_cancel₀ hγ]⟩

/-- Half-Frobenius symmetry of the conjugate-inverse relation. -/
theorem pow_sqrtCard_mul_eq_one_iff_mul_pow_eq_one (hq : IsSquare (Fintype.card F)) {β γ : F} :
    β ^ sqrtCard F * γ = 1 ↔ β * γ ^ sqrtCard F = 1 := by
  constructor <;> intro h <;>
    simpa only [map_mul, map_one, halfFrobenius_apply, pow_sqrtCard_pow_sqrtCard hq]
      using congrArg (halfFrobenius hq) h

end Basic

/-! ### 2. Root-Sum Criterion, Third-Root Determination, Double & Triple Roots -/

section RootsAndMultiplicity

private lemma add_div_same {F : Type*} [Field F] (a b : F) {d : F} (hd : d ≠ 0) :
    a + b / d = (a * d + b) / d :=
  (eq_div_iff hd).mpr (by rw [add_mul, div_mul_cancel₀ _ hd])

private lemma div_add_same {F : Type*} [Field F] (a b : F) {d : F} (hd : d ≠ 0) :
    a / d + b = (a + b * d) / d :=
  (eq_div_iff hd).mpr (by rw [add_mul, div_mul_cancel₀ _ hd])

variable {F : Type*} [Field F] [Fintype F]

private lemma pow_sqrtCard_eq_pow_sub_one_mul (hq : IsSquare (Fintype.card F)) (c : F) :
    c ^ sqrtCard F = c ^ (sqrtCard F - 1) * c := by
  have h1 : 1 ≤ sqrtCard F := le_trans (by decide : 1 ≤ 2) (two_le_sqrtCard hq)
  conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ]

private lemma three_ne_zero_of_ringChar_ne_three (hq : IsSquare (Fintype.card F))
    (hp : ringChar F ≠ 3) : (3 : F) ≠ 0 := fun h3 ↦ by
  obtain ⟨_, _, hprime, _, _⟩ := exists_prime_pow_sqrtCard hq
  exact hp ((Nat.Prime.dvd_iff_eq Nat.prime_three hprime.ne_one).mp (ringChar.dvd h3)).symm

private lemma ofNat_pow_sqrtCard (hq : IsSquare (Fintype.card F)) (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : F) ^ sqrtCard F = OfNat.ofNat n := by
  simpa only [halfFrobenius_apply] using map_ofNat (halfFrobenius hq) n

private lemma prod_eq_pow_sqrtCard_sub_one_of_inv (hq : IsSquare (Fintype.card F)) {c α β γ : F}
    (hα0 : α ≠ 0) (hβ0 : β ≠ 0) (hγ0 : γ ≠ 0)
    (hinv : α ^ sqrtCard F + β ^ sqrtCard F + γ ^ sqrtCard F = α⁻¹ + β⁻¹ + γ⁻¹)
    (hc : c ≠ 0) (hs1 : α + β + γ = c ^ sqrtCard F) (hs2 : α * β + β * γ + γ * α = c ^ sqrtCard F) :
    α * β * γ = c ^ (sqrtCard F - 1) := by
  have hc_eq : α⁻¹ + β⁻¹ + γ⁻¹ = c := by
    rw [← hinv, ← add_pow_sqrtCard hq, ← add_pow_sqrtCard hq, hs1, pow_sqrtCard_pow_sqrtCard hq]
  exact mul_right_cancel₀ hc
    (by rw [← pow_sqrtCard_eq_pow_sub_one_mul hq c, ← hs2, ← hc_eq]; field_simp; ring)

/-- For `α, β, γ ∈ μ_{√q + 1}` and `c ≠ 0`, `α + β + γ = c ^ √q = αβ + βγ + αγ` gives
`αβγ = c ^ (√q - 1)`. -/
theorem prod_eq_pow_sqrtCard_sub_one_of_sum_eq (hq : IsSquare (Fintype.card F)) {c α β γ : F}
    (hα : α ^ (sqrtCard F + 1) = 1) (hβ : β ^ (sqrtCard F + 1) = 1)
    (hγ : γ ^ (sqrtCard F + 1) = 1) (hc : c ≠ 0)
    (hsum1 : α + β + γ = c ^ sqrtCard F) (hsum2 : α * β + β * γ + α * γ = c ^ sqrtCard F) :
    α * β * γ = c ^ (sqrtCard F - 1) :=
  prod_eq_pow_sqrtCard_sub_one_of_inv hq (ne_zero_of_pow_sqrtCard_add_one_eq_one hα)
    (ne_zero_of_pow_sqrtCard_add_one_eq_one hβ) (ne_zero_of_pow_sqrtCard_add_one_eq_one hγ)
    (by rw [pow_sqrtCard_eq_inv_of_pow_sqrtCard_add_one_eq_one hα,
      pow_sqrtCard_eq_inv_of_pow_sqrtCard_add_one_eq_one hβ,
      pow_sqrtCard_eq_inv_of_pow_sqrtCard_add_one_eq_one hγ]) hc hsum1 (by linear_combination hsum2)

/-- Root-triple criterion for `α, β, γ ∈ μ_{√q + 1}` when `c ≠ 0`. -/
theorem isCharCubicRootTriple_of_sum_eq (hq : IsSquare (Fintype.card F)) {c α β γ : F}
    (hα : α ^ (sqrtCard F + 1) = 1) (hβ : β ^ (sqrtCard F + 1) = 1)
    (hγ : γ ^ (sqrtCard F + 1) = 1) (hc : c ≠ 0)
    (hsum1 : α + β + γ = c ^ sqrtCard F) (hsum2 : α * β + β * γ + α * γ = c ^ sqrtCard F) :
    IsCharCubicRootTriple hq c α β γ :=
  (isCharCubicRootTriple_iff_vieta hq).mpr
    ⟨hsum1, hsum2, prod_eq_pow_sqrtCard_sub_one_of_sum_eq hq hα hβ hγ hc hsum1 hsum2⟩

private lemma div_sub_mul_pow_sqrtCard_add_one (hq : IsSquare (Fintype.card F)) {u v : F}
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hadd : u ^ sqrtCard F + v ^ sqrtCard F = u⁻¹ + v⁻¹)
    (hmul : u ^ sqrtCard F * v ^ sqrtCard F = (u * v)⁻¹) (hsum1 : u + v ≠ 1) :
    ((u + v - u * v) / (u + v - 1)) ^ (sqrtCard F + 1) = 1 := by
  have hd : u + v - 1 ≠ 0 := sub_ne_zero.mpr hsum1
  have hd_inv : u⁻¹ + v⁻¹ - 1 ≠ 0 := by
    rw [← hadd, ← one_pow (sqrtCard F), ← add_pow_sqrtCard hq, ← sub_pow_sqrtCard hq]
    exact pow_ne_zero _ hd
  have hnum_ne : u + v - u * v ≠ 0 := fun h0 ↦ hd_inv (by
    have hp : (u⁻¹ + v⁻¹ - 1) * (u * v) = u + v - u * v := by field_simp [hu0, hv0]; ring
    rw [h0] at hp; exact (mul_eq_zero.mp hp).resolve_right (mul_ne_zero hu0 hv0))
  rw [pow_succ, div_pow, sub_pow_sqrtCard hq, add_pow_sqrtCard hq, mul_pow,
    sub_pow_sqrtCard hq, add_pow_sqrtCard hq, one_pow, hadd, hmul]
  have hlhs : (u⁻¹ + v⁻¹ - (u * v)⁻¹) / (u⁻¹ + v⁻¹ - 1) = (u + v - 1) / (u + v - u * v) := by
    rw [div_eq_div_iff hd_inv hnum_ne]; field_simp [hu0, hv0]; ring
  rw [hlhs, div_mul_div_cancel₀ hnum_ne, div_self hd]

/-- Generic existence for two `μ_{√q + 1}` roots when `α + β ≠ 1` and `α^2 + αβ + β^2 ≠ 0`. -/
theorem isCharCubicRootTriple_of_unitNorm_pair_ne_one (hq : IsSquare (Fintype.card F)) {α β : F}
    (hα : α ^ (sqrtCard F + 1) = 1) (hβ : β ^ (sqrtCard F + 1) = 1)
    (hsum1 : α + β ≠ 1) (hquad : α ^ 2 + α * β + β ^ 2 ≠ 0) :
    ((α ^ 2 + α * β + β ^ 2) / (α + β - 1)) ^ sqrtCard F ≠ 0 ∧
      ((α + β - α * β) / (α + β - 1)) ^ (sqrtCard F + 1) = 1 ∧
      IsCharCubicRootTriple hq (((α ^ 2 + α * β + β ^ 2) / (α + β - 1)) ^ sqrtCard F) α β
        ((α + β - α * β) / (α + β - 1)) := by
  have hd : α + β - 1 ≠ 0 := sub_ne_zero.mpr hsum1
  have hαs := pow_sqrtCard_eq_inv_of_pow_sqrtCard_add_one_eq_one hα
  have hβs := pow_sqrtCard_eq_inv_of_pow_sqrtCard_add_one_eq_one hβ
  have hc0 := pow_ne_zero (sqrtCard F) (div_ne_zero hquad hd)
  have hγ_pow := div_sub_mul_pow_sqrtCard_add_one hq
    (ne_zero_of_pow_sqrtCard_add_one_eq_one hα) (ne_zero_of_pow_sqrtCard_add_one_eq_one hβ)
    (by rw [hαs, hβs]) (by rw [hαs, hβs, mul_inv]) hsum1
  have hc_pow := pow_sqrtCard_pow_sqrtCard hq ((α ^ 2 + α * β + β ^ 2) / (α + β - 1))
  refine ⟨hc0, hγ_pow, isCharCubicRootTriple_of_sum_eq hq hα hβ hγ_pow hc0 ?_ ?_⟩
  · rw [hc_pow, add_div_same _ _ hd]; congr 1; ring
  · rw [hc_pow, add_assoc, ← add_mul, ← mul_div_assoc, add_div_same _ _ hd]; congr 1; ring

/-- Generic uniqueness for two `μ_{√q + 1}` roots when `α + β ≠ 1`. -/
theorem eq_of_isCharCubicRootTriple_of_unitNorm_pair_ne_one (hq : IsSquare (Fintype.card F))
    {c α β γ : F} (hα : α ^ (sqrtCard F + 1) = 1) (hβ : β ^ (sqrtCard F + 1) = 1) (hc : c ≠ 0)
    (htriple : IsCharCubicRootTriple hq c α β γ) (hsum1 : α + β ≠ 1) :
    α ^ 2 + α * β + β ^ 2 ≠ 0 ∧ γ ^ (sqrtCard F + 1) = 1 ∧
      γ = (α + β - α * β) / (α + β - 1) ∧
      c = ((α ^ 2 + α * β + β ^ 2) / (α + β - 1)) ^ sqrtCard F := by
  have hd : α + β - 1 ≠ 0 := sub_ne_zero.mpr hsum1
  obtain ⟨hs1, hs2, _⟩ := (isCharCubicRootTriple_iff_vieta hq).mp htriple
  have hγ_eq : γ = (α + β - α * β) / (α + β - 1) :=
    (eq_div_iff hd).mpr (by linear_combination hs2 - hs1)
  have hcs_eq : c ^ sqrtCard F = (α ^ 2 + α * β + β ^ 2) / (α + β - 1) := by
    rw [← hs1, hγ_eq, add_div_same _ _ hd]; congr 1; ring
  have hquad : α ^ 2 + α * β + β ^ 2 ≠ 0 := fun h0 ↦
    pow_ne_zero _ hc (by rw [hcs_eq, h0, zero_div])
  obtain ⟨_, hγ_pow, _⟩ := isCharCubicRootTriple_of_unitNorm_pair_ne_one hq hα hβ hsum1 hquad
  exact ⟨hquad, hγ_eq ▸ hγ_pow, hγ_eq, by rw [← pow_sqrtCard_pow_sqrtCard hq c, hcs_eq]⟩

/-- When `ringChar F ≠ 3` and `α ^ (sqrtCard F + 1) = 1`, `2 * α - 1 ≠ 0` and `2 - α ≠ 0`. -/
theorem two_mul_sub_one_ne_zero_of_pow_sqrtCard_add_one (hq : IsSquare (Fintype.card F))
    (hp : ringChar F ≠ 3) {α : F} (hα : α ^ (sqrtCard F + 1) = 1) :
    2 * α - 1 ≠ 0 ∧ 2 - α ≠ 0 := by
  have h3 := three_ne_zero_of_ringChar_ne_three hq hp
  have h2pow : (2 : F) ^ (sqrtCard F + 1) = 4 := by rw [pow_succ, ofNat_pow_sqrtCard hq 2]; norm_num
  refine ⟨fun h ↦ h3 ?_,
    fun h ↦ h3 (by rw [(sub_eq_zero.mp h).symm, h2pow] at hα; linear_combination hα)⟩
  have h4 : (4 : F) = 1 := by
    calc (4 : F) = 2 ^ (sqrtCard F + 1) * α ^ (sqrtCard F + 1) := by rw [h2pow, hα, mul_one]
      _ = (2 * α) ^ (sqrtCard F + 1) := (mul_pow 2 α _).symm
      _ = 1 := by rw [sub_eq_zero.mp h, one_pow]
  linear_combination h4

/-- Companion root `α * (2 - α) / (2 * α - 1)` lies in `μ_{√q + 1}` when `ringChar F ≠ 3`. -/
theorem double_root_companion_pow_sqrtCard_add_one (hq : IsSquare (Fintype.card F))
    (hp : ringChar F ≠ 3) {α : F} (hα : α ^ (sqrtCard F + 1) = 1) :
    (α * (2 - α) / (2 * α - 1)) ^ (sqrtCard F + 1) = 1 := by
  have hsum : α + α ≠ 1 := fun h ↦
    (two_mul_sub_one_ne_zero_of_pow_sqrtCard_add_one hq hp hα).1 (by linear_combination h)
  have hquad : α ^ 2 + α * α + α ^ 2 ≠ 0 := by
    rw [show α ^ 2 + α * α + α ^ 2 = 3 * α ^ 2 by ring]
    exact mul_ne_zero (three_ne_zero_of_ringChar_ne_three hq hp)
      (pow_ne_zero 2 (ne_zero_of_pow_sqrtCard_add_one_eq_one hα))
  convert (isCharCubicRootTriple_of_unitNorm_pair_ne_one hq hα hα hsum hquad).2.1 using 2; ring

/-- The companion root equals `α` iff `α = 1` when `ringChar F ≠ 3`. -/
theorem double_root_companion_eq_self_iff (hq : IsSquare (Fintype.card F))
    (hp : ringChar F ≠ 3) {α : F} (hα : α ^ (sqrtCard F + 1) = 1) :
    α * (2 - α) / (2 * α - 1) = α ↔ α = 1 := by
  rw [div_eq_iff (two_mul_sub_one_ne_zero_of_pow_sqrtCard_add_one hq hp hα).1]
  exact ⟨fun h ↦ sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination -h : 3 * α * (α - 1) = 0)).resolve_left
        (mul_ne_zero (three_ne_zero_of_ringChar_ne_three hq hp)
          (ne_zero_of_pow_sqrtCard_add_one_eq_one hα))), fun h ↦ by rw [h]; ring⟩

/-- Unique `c ≠ 0` making `α ∈ μ_{√q + 1}` a double root of `charCubic hq c` (`ringChar F ≠ 3`). -/
theorem existsUnique_double_root_charCubic_of_ringChar_ne_three (hq : IsSquare (Fintype.card F))
    (hp : ringChar F ≠ 3) {α : F} (hα : α ^ (sqrtCard F + 1) = 1) :
    (∃! c : F, c ≠ 0 ∧ (Polynomial.X - Polynomial.C α) ^ 2 ∣ charCubic hq c) ∧
      IsCharCubicRootTriple hq ((3 * α ^ 2 / (2 * α - 1)) ^ sqrtCard F) α α
        (α * (2 - α) / (2 * α - 1)) := by
  have hsum : α + α ≠ 1 := fun h ↦
    (two_mul_sub_one_ne_zero_of_pow_sqrtCard_add_one hq hp hα).1 (by linear_combination h)
  have hquad : α ^ 2 + α * α + α ^ 2 ≠ 0 := by
    rw [show α ^ 2 + α * α + α ^ 2 = 3 * α ^ 2 by ring]
    exact mul_ne_zero (three_ne_zero_of_ringChar_ne_three hq hp)
      (pow_ne_zero 2 (ne_zero_of_pow_sqrtCard_add_one_eq_one hα))
  obtain ⟨hc0, _, htr⟩ := isCharCubicRootTriple_of_unitNorm_pair_ne_one hq hα hα hsum hquad
  have hc_eq : (α ^ 2 + α * α + α ^ 2) / (α + α - 1) = 3 * α ^ 2 / (2 * α - 1) := by ring
  have hγ_eq : (α + α - α * α) / (α + α - 1) = α * (2 - α) / (2 * α - 1) := by ring
  rw [hc_eq, hγ_eq] at htr; rw [hc_eq] at hc0
  refine ⟨⟨_, ⟨hc0, (sq_sub_C_dvd_charCubic_iff hq).mpr ⟨_, htr⟩⟩, fun c' ⟨hc', hdvd⟩ ↦ ?_⟩, htr⟩
  obtain ⟨β, hβ⟩ := (sq_sub_C_dvd_charCubic_iff hq).mp hdvd
  rw [(eq_of_isCharCubicRootTriple_of_unitNorm_pair_ne_one hq hα hα hc' hβ hsum).2.2.2, hc_eq]

/-- Double roots of `charCubic hq c` (`c ≠ 0`) in characteristic `3` occur only at `α = 2`. -/
theorem double_root_charCubic_of_ringChar_eq_three (hq : IsSquare (Fintype.card F))
    (hp : ringChar F = 3) {c α : F} (hc : c ≠ 0)
    (hdvd : (Polynomial.X - Polynomial.C α) ^ 2 ∣ charCubic hq c) :
    α = 2 ∧ ∃ β : F, β ^ (sqrtCard F + 1) = 1 ∧ β ≠ 2 ∧ c = (1 + β) ^ sqrtCard F ∧
      IsCharCubicRootTriple hq c 2 2 β := by
  have hchar : CharP F 3 := ringChar.of_eq hp
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  obtain ⟨β, htriple⟩ := (sq_sub_C_dvd_charCubic_iff hq).mp hdvd
  obtain ⟨hs1, hs2, hs3⟩ := (isCharCubicRootTriple_iff_vieta hq).mp htriple
  have hcs_ne : c ^ sqrtCard F ≠ 0 := pow_ne_zero _ hc
  have h1 : (2 * α - 1) * c ^ sqrtCard F = 0 := by
    linear_combination -(2 * α * hs1 - hs2) + α ^ 2 * h3
  have hα2 : α = 2 := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination 2 * h1 - α * c ^ sqrtCard F * h3 :
      (α - 2) * c ^ sqrtCard F = 0)).resolve_right hcs_ne)
  subst hα2
  have hcs_eq : c ^ sqrtCard F = 1 + β := by linear_combination -hs1 + h3
  have hβ_pow : β ^ (sqrtCard F + 1) = 1 := by
    rw [show β = c ^ (sqrtCard F - 1) by linear_combination hs3 - β * h3, ← pow_mul,
      ← card_sub_one_eq hq]
    exact FiniteField.pow_card_sub_one_eq_one c hc
  exact ⟨rfl, β, hβ_pow, fun h ↦ hcs_ne (by rw [hcs_eq, h]; linear_combination h3),
    by rw [← pow_sqrtCard_pow_sqrtCard hq c, hcs_eq], htriple⟩

/-- Converse in characteristic `3` for `β ∈ μ_{√q + 1} \ {2}` and `c := (1 + β) ^ √q`. -/
theorem isCharCubicRootTriple_two_of_ringChar_eq_three (hq : IsSquare (Fintype.card F))
    (hp : ringChar F = 3) {β : F} (hβ : β ^ (sqrtCard F + 1) = 1) (hβ2 : β ≠ 2) :
    (1 + β) ^ sqrtCard F ≠ 0 ∧ (1 + β) ^ sqrtCard F = 1 + β ^ sqrtCard F ∧
      IsCharCubicRootTriple hq ((1 + β) ^ sqrtCard F) 2 2 β := by
  have hchar : CharP F 3 := ringChar.of_eq hp
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have hc_ne : (1 + β) ^ sqrtCard F ≠ 0 :=
    pow_ne_zero (sqrtCard F) fun h0 : 1 + β = 0 ↦ hβ2 (by linear_combination h0 - h3)
  have h2_pow : (2 : F) ^ (sqrtCard F + 1) = 1 := by
    rw [show (2 : F) = -1 by linear_combination h3, neg_one_pow_sqrtCard_add_one hq]
  have hc_pow := pow_sqrtCard_pow_sqrtCard hq (1 + β)
  exact ⟨hc_ne, by rw [add_pow_sqrtCard hq, one_pow], isCharCubicRootTriple_of_sum_eq hq
    h2_pow h2_pow hβ hc_ne (by rw [hc_pow]; linear_combination h3)
    (by rw [hc_pow]; linear_combination (1 + β) * h3)⟩

/-- Triple-root characterization: for `c ≠ 0`, `(X - α)^3 = charCubic hq c` iff
`ringChar F ≠ 3 ∧ α = 1 ∧ c = 3`. -/
theorem exists_triple_root_charCubic_iff (hq : IsSquare (Fintype.card F)) {c α : F} (hc : c ≠ 0) :
    (Polynomial.X - Polynomial.C α) ^ 3 = charCubic hq c ↔
      ringChar F ≠ 3 ∧ α = 1 ∧ c = 3 := by
  rw [show (Polynomial.X - Polynomial.C α) ^ 3 = (Polynomial.X - Polynomial.C α) *
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C α) by ring,
    eq_comm, ← isCharCubicRootTriple_def, isCharCubicRootTriple_iff_vieta]
  constructor
  · rintro ⟨hs1, hs2, _⟩
    have h3α : (3 : F) * α = c ^ sqrtCard F := by linear_combination hs1
    have h3α_ne : (3 : F) * α ≠ 0 := h3α.symm ▸ pow_ne_zero _ hc
    have hp : ringChar F ≠ 3 := fun hp3 ↦ by
      have : CharP F 3 := ringChar.of_eq hp3
      have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
      exact h3α_ne (by rw [h3, zero_mul])
    have hα1 : α = 1 := mul_left_cancel₀ h3α_ne
      (by linear_combination hs2 - hs1 : (3 : F) * α * α = (3 : F) * α * 1)
    exact ⟨hp, hα1, by rw [← pow_sqrtCard_pow_sqrtCard hq c, ← h3α, hα1, mul_one,
      ofNat_pow_sqrtCard hq 3]⟩
  · rintro ⟨hp, rfl, rfl⟩
    have h3s : (3 : F) ^ sqrtCard F = 3 := ofNat_pow_sqrtCard hq 3
    rw [h3s, mul_right_cancel₀ (three_ne_zero_of_ringChar_ne_three hq hp)
      (by rw [← pow_sqrtCard_eq_pow_sub_one_mul hq 3, h3s, one_mul] :
        (3 : F) ^ (sqrtCard F - 1) * 3 = 1 * 3)]
    exact ⟨by ring, by ring, by ring⟩

end RootsAndMultiplicity

/-! ### 3. Generators of `Fˣ`, Third Roots of Unity `μ_3`, and `α₁ α₂ = 1 ∧ α₁ + α₂ = 1` -/

section ThirdRootsAndProdSumOne

/-- Every finite field `F` possesses a primitive element `ω : Fˣ` generating `Fˣ`. -/
theorem exists_generator_units {F : Type*} [Field F] [Finite F] :
    ∃ ω : Fˣ, ∀ u : Fˣ, u ∈ Subgroup.zpowers ω := by
  obtain ⟨ω, hω⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Fˣ)
  exact ⟨ω, fun u ↦ hω ▸ Subgroup.mem_top u⟩

/-- The multiplicative order of any generator `ω : Fˣ` of `Fˣ` equals `Fintype.card F - 1`. -/
theorem orderOf_generator_units {F : Type*} [Field F] [Fintype F] {ω : Fˣ}
    (hω : ∀ u : Fˣ, u ∈ Subgroup.zpowers ω) : orderOf ω = Fintype.card F - 1 := by
  classical
  rw [orderOf_eq_card_of_forall_mem_zpowers hω, Nat.card_eq_fintype_card, Fintype.card_units]

private lemma coe_omega_pow_eq_one_iff {F : Type*} [Field F] [Fintype F] {ω : Fˣ}
    (hω : ∀ u : Fˣ, u ∈ Subgroup.zpowers ω) (n : ℕ) :
    (ω : F) ^ n = 1 ↔ Fintype.card F - 1 ∣ n := by
  rw [← Units.val_pow_eq_pow_val ω n, ← Units.val_one, Units.val_inj,
    ← orderOf_dvd_iff_pow_eq_one, orderOf_generator_units hω]

private lemma sqrtCard_mod_three_eq_zero_iff {F : Type*} [Field F] [Fintype F]
    (hq : IsSquare (Fintype.card F)) : sqrtCard F % 3 = 0 ↔ ringChar F = 3 := by
  obtain ⟨m, hm, hprime, hsqrt, _⟩ := exists_prime_pow_sqrtCard hq
  exact ⟨fun h0 ↦ (Nat.Prime.dvd_iff_eq hprime (by decide : 3 ≠ 1)).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_three (hsqrt ▸ Nat.dvd_of_mod_eq_zero h0)),
    fun hp3 ↦ by rw [hsqrt, hp3, Nat.pow_mod, Nat.mod_self, zero_pow hm.ne', Nat.zero_mod]⟩

private lemma three_dvd_card_sub_one_of_not_dvd {F : Type*} [Field F] [Fintype F]
    (hq : IsSquare (Fintype.card F)) (hmod : sqrtCard F % 3 ≠ 0) :
    3 ∣ Fintype.card F - 1 := by
  have h2 := two_le_sqrtCard hq
  rw [card_sub_one_eq hq]
  rcases (by omega : 3 ∣ sqrtCard F - 1 ∨ 3 ∣ sqrtCard F + 1) with h1 | h3
  exacts [dvd_mul_of_dvd_left h1 _, dvd_mul_of_dvd_right h3 _]

variable {F : Type*} [Field F] [Fintype F]

/-- Characterization of `μ_3` when `sqrtCard F % 3 = 0` (`ringChar F = 3`). -/
theorem thirdRoots_eq_singleton_of_sqrtCard_mod_three (hq : IsSquare (Fintype.card F))
    (hmod : sqrtCard F % 3 = 0) :
    {ζ : F | ζ ^ 3 = 1} = {1} ∧ rootsOfUnity 3 F = ⊥ := by
  have hchar : CharP F 3 := ringChar.of_eq ((sqrtCard_mod_three_eq_zero_iff hq).mp hmod)
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have hset : {ζ : F | ζ ^ 3 = 1} = {1} := by
    ext ζ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hζ ↦ sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp ?_),
      fun h ↦ by rw [h, one_pow]⟩
    calc (ζ - 1) ^ 3 = ζ ^ 3 - 3 * ζ ^ 2 + 3 * ζ - 1 := by ring
      _ = ζ ^ 3 - 1 := by rw [h3]; ring
      _ = 0 := sub_eq_zero.mpr hζ
  exact ⟨hset, (Subgroup.eq_bot_iff_forall _).mpr fun u hu ↦
    Units.ext (Set.mem_singleton_iff.mp (hset ▸ (mem_rootsOfUnity' 3 u).mp hu))⟩

/-- Characterization of `μ_3` when `sqrtCard F % 3 ≠ 0`. -/
theorem thirdRoots_eq_set_of_sqrtCard_mod_three_ne_zero (hq : IsSquare (Fintype.card F))
    (hmod : sqrtCard F % 3 ≠ 0) {ω : Fˣ} (hω : ∀ u : Fˣ, u ∈ Subgroup.zpowers ω) :
    3 ∣ Fintype.card F - 1 ∧ Nat.card (rootsOfUnity 3 F) = 3 ∧
      ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F) ≠ 1 ∧
      ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F) ≠ 1 ∧
      ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F) ≠
        ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F) ∧
      {ζ : F | ζ ^ 3 = 1} =
        {1, ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F),
          ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F)} ∧
      {ζ : F | ζ ^ 3 = 1}.ncard = 3 := by
  have hdvd := three_dvd_card_sub_one_of_not_dvd hq hmod
  have hEnough : HasEnoughRootsOfUnity F 3 :=
    TauCeti.hasEnoughRootsOfUnity_of_dvd_natCard_sub_one (by rwa [Nat.card_eq_fintype_card])
  have hnat3 : Nat.card (rootsOfUnity 3 F) = 3 := HasEnoughRootsOfUnity.natCard_rootsOfUnity F 3
  have himg : ((↑) : Fˣ → F) '' (rootsOfUnity 3 F : Set Fˣ) = {ζ : F | ζ ^ 3 = 1} :=
    Units.val_set_image_rootsOfUnity
  have hncard3 : {ζ : F | ζ ^ 3 = 1}.ncard = 3 := by
    rw [← himg, Set.ncard_image_of_injective _ Units.val_injective, ← Nat.card_coe_set_eq,
      SetLike.coe_sort_coe, hnat3]
  let k := (Fintype.card F - 1) / 3
  have hk_mul : 3 * k = Fintype.card F - 1 := Nat.mul_div_cancel' hdvd
  have hk_pos : 0 < k := by have h4 := four_le_card hq; omega
  let ζ₁ : F := ((ω ^ k : Fˣ) : F)
  let ζ₂ : F := ((ω ^ (2 * k) : Fˣ) : F)
  have hζ₁_val : ζ₁ = (ω : F) ^ k := Units.val_pow_eq_pow_val ω k
  have hζ₂_val : ζ₂ = (ω : F) ^ (2 * k) := Units.val_pow_eq_pow_val ω (2 * k)
  have hζ₁_cube : ζ₁ ^ 3 = 1 := by
    rw [hζ₁_val, ← pow_mul, mul_comm, hk_mul, coe_omega_pow_eq_one_iff hω]
  have hζ₂_cube : ζ₂ ^ 3 = 1 := by
    rw [hζ₂_val, ← pow_mul, show 2 * k * 3 = 2 * (3 * k) by omega, hk_mul,
      coe_omega_pow_eq_one_iff hω]
    exact dvd_mul_left _ _
  have hζ₁_ne1 : ζ₁ ≠ 1 := fun h ↦ by
    rw [hζ₁_val, coe_omega_pow_eq_one_iff hω] at h; have := Nat.le_of_dvd hk_pos h; omega
  have hζ₂_ne1 : ζ₂ ≠ 1 := fun h ↦ by
    rw [hζ₂_val, coe_omega_pow_eq_one_iff hω] at h; have := Nat.le_of_dvd (by omega) h; omega
  have hζ_ne : ζ₁ ≠ ζ₂ := fun heq ↦ hζ₁_ne1 (mul_left_cancel₀ (pow_ne_zero k ω.ne_zero)
    (by calc (ω : F) ^ k * ((ω : F) ^ k) = (ω : F) ^ (2 * k) := by rw [two_mul, pow_add]
          _ = (ω : F) ^ k * 1 := by rw [← hζ₂_val, ← heq, hζ₁_val, mul_one]))
  have hsub : ({1, ζ₁, ζ₂} : Set F) ⊆ {ζ : F | ζ ^ 3 = 1} := by
    rintro x (rfl | rfl | rfl); exacts [one_pow 3, hζ₁_cube, hζ₂_cube]
  have hsub_card : ({1, ζ₁, ζ₂} : Set F).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hζ₁_ne1.symm, hζ₂_ne1.symm]), Set.ncard_pair hζ_ne]
  exact ⟨hdvd, hnat3, hζ₁_ne1, hζ₂_ne1, hζ_ne,
    (Set.eq_of_subset_of_ncard_le hsub (by rw [hncard3, hsub_card])).symm, hncard3⟩

private lemma coe_pow_div_three_eq_one_iff (hq : IsSquare (Fintype.card F)) {ω : Fˣ}
    (hω : ∀ u : Fˣ, u ∈ Subgroup.zpowers ω) (hdvd : 3 ∣ Fintype.card F - 1) (m : ℕ) :
    ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F) ^ m = 1 ↔ 3 ∣ m := by
  set k := (Fintype.card F - 1) / 3
  have hk_mul : 3 * k = Fintype.card F - 1 := Nat.mul_div_cancel' hdvd
  have hk_pos : 0 < k := by have h4 := four_le_card hq; omega
  rw [Units.val_pow_eq_pow_val ω k, ← pow_mul, coe_omega_pow_eq_one_iff hω, ← hk_mul]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, Nat.eq_of_mul_eq_mul_left hk_pos
      (by calc k * m = k * m := rfl
            _ = 3 * k * u := hu
            _ = k * (3 * u) := by ring)⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, by rw [hu]; ring⟩⟩

/-- Subgroup inclusions for `μ_3` when `sqrtCard F % 3 ≠ 0`. -/
theorem thirdRoots_subset_iff_sqrtCard_mod_three (hq : IsSquare (Fintype.card F))
    (hmod : sqrtCard F % 3 ≠ 0) :
    ({ζ : F | ζ ^ 3 = 1} ⊆ {x : F | x ^ (sqrtCard F + 1) = 1} ↔ sqrtCard F % 3 = 2) ∧
    ({ζ : F | ζ ^ 3 = 1} ⊆ ((halfSubfield hq : Set F) \ {0}) ↔ sqrtCard F % 3 = 1) ∧
    ({ζ : F | ζ ^ 3 = 1} ⊆ (halfSubfield hq : Set F) ↔ sqrtCard F % 3 = 1) := by
  obtain ⟨ω, hω⟩ := exists_generator_units (F := F)
  obtain ⟨hdvd, _, _, _, _, hset, _⟩ := thirdRoots_eq_set_of_sqrtCard_mod_three_ne_zero hq hmod hω
  let ζ₁ : F := ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F)
  have hζ₁_mem : ζ₁ ∈ {ζ : F | ζ ^ 3 = 1} := by rw [hset]; simp [ζ₁]
  have h2 := two_le_sqrtCard hq
  have h1le : 1 ≤ sqrtCard F := by omega
  have hpow_self : ∀ {x : F}, x ≠ 0 → (x ^ sqrtCard F = x ↔ x ^ (sqrtCard F - 1) = 1) :=
    fun {x} hx ↦ ⟨fun h ↦ mul_right_cancel₀ hx (by rw [← pow_succ, Nat.sub_add_cancel h1le, h,
      one_mul]), fun h ↦ by rw [← Nat.sub_add_cancel h1le, pow_succ, h, one_mul]⟩
  have hsub1 : {ζ : F | ζ ^ 3 = 1} ⊆ {x : F | x ^ (sqrtCard F + 1) = 1} ↔ sqrtCard F % 3 = 2 :=
    ⟨fun hsub ↦ by
      have hpow : ζ₁ ^ (sqrtCard F + 1) = 1 := hsub hζ₁_mem
      rw [coe_pow_div_three_eq_one_iff hq hω hdvd] at hpow; omega,
     fun _ ζ hζ ↦ by
      obtain ⟨t, ht⟩ : 3 ∣ sqrtCard F + 1 := by omega
      rw [Set.mem_ofPred_eq] at hζ ⊢; rw [ht, pow_mul, hζ, one_pow]⟩
  have hsub2 : {ζ : F | ζ ^ 3 = 1} ⊆ ((halfSubfield hq : Set F) \ {0}) ↔ sqrtCard F % 3 = 1 :=
    ⟨fun hsub ↦ by
      obtain ⟨hmem, h0⟩ := hsub hζ₁_mem
      rw [SetLike.mem_coe, mem_halfSubfield_iff hq, hpow_self h0,
        coe_pow_div_three_eq_one_iff hq hω hdvd] at hmem; omega,
     fun _ ζ hζ ↦ by
      rw [Set.mem_ofPred_eq] at hζ
      have hζ0 : ζ ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hζ, h0, zero_pow (by decide)])
      obtain ⟨t, ht⟩ : 3 ∣ sqrtCard F - 1 := by omega
      exact ⟨(mem_halfSubfield_iff hq).mpr ((hpow_self hζ0).mpr (by rw [ht, pow_mul, hζ, one_pow])),
        hζ0⟩⟩
  refine ⟨hsub1, hsub2, ?_⟩
  rw [← hsub2]
  refine ⟨fun h ζ hζ ↦ ⟨h hζ, fun h0 ↦ ?_⟩, fun h ζ hζ ↦ (h hζ).1⟩
  have hζ_eq : ζ ^ 3 = 1 := hζ
  rw [Set.mem_singleton_iff.mp h0, zero_pow (by decide)] at hζ_eq; exact zero_ne_one hζ_eq

omit [Fintype F] in
private lemma prod_and_sum_eq_one_iff_of_roots {r₁ r₂ : F}
    (hprod : r₁ * r₂ = 1) (hsum : r₁ + r₂ = 1) (α₁ α₂ : F) :
    (α₁ * α₂ = 1 ∧ α₁ + α₂ = 1) ↔ (α₁ = r₁ ∧ α₂ = r₂) ∨ (α₁ = r₂ ∧ α₂ = r₁) := by
  refine ⟨fun ⟨hp, hs⟩ ↦ ?_, ?_⟩
  · rcases mul_eq_zero.mp (by linear_combination -hp + α₁ * hs - α₁ * hsum + hprod :
        (α₁ - r₁) * (α₁ - r₂) = 0) with h1 | h2
    · have heq := sub_eq_zero.mp h1; exact Or.inl ⟨heq, by linear_combination hs - hsum - heq⟩
    · have heq := sub_eq_zero.mp h2; exact Or.inr ⟨heq, by linear_combination hs - hsum - heq⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> subst h1 h2
    exacts [⟨hprod, hsum⟩, ⟨by rw [mul_comm]; exact hprod, by rw [add_comm]; exact hsum⟩]

/-- Characterization of `α₁ * α₂ = 1 ∧ α₁ + α₂ = 1` in characteristic `2`. -/
theorem prod_and_sum_eq_one_char_two (hq : IsSquare (Fintype.card F)) (hp : ringChar F = 2)
    {ω : Fˣ} (hω : ∀ u : Fˣ, u ∈ Subgroup.zpowers ω) (α₁ α₂ : F) :
    3 ∣ Fintype.card F - 1 ∧
      ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F) ≠
        ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F) ∧
      ((α₁ * α₂ = 1 ∧ α₁ + α₂ = 1) ↔
        (α₁ = ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F) ∧
            α₂ = ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F)) ∨
          (α₁ = ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F) ∧
            α₂ = ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F))) := by
  have hchar : CharP F 2 := ringChar.of_eq hp
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  obtain ⟨hdvd, _, hζ₁_ne1, _, hζ_ne, hset, _⟩ := thirdRoots_eq_set_of_sqrtCard_mod_three_ne_zero hq
    (mt (sqrtCard_mod_three_eq_zero_iff hq).mp (by omega)) hω
  set ζ₁ : F := ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F)
  set ζ₂ : F := ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F)
  have hζ₂_sq : ζ₂ = ζ₁ ^ 2 := by
    change ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F) =
      ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F) ^ 2
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]
  have hζ₁_cube : ζ₁ ^ 3 = 1 := by
    change ζ₁ ∈ {x : F | x ^ 3 = 1}; rw [hset]; simp
  have hfac : (ζ₁ - 1) * (ζ₁ ^ 2 + ζ₁ + 1) = 0 := by linear_combination hζ₁_cube
  have hquad := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ₁_ne1)
  exact ⟨hdvd, hζ_ne, prod_and_sum_eq_one_iff_of_roots (by rw [hζ₂_sq, ← pow_succ', hζ₁_cube])
    (by rw [hζ₂_sq]; linear_combination hquad - h2) α₁ α₂⟩

omit [Fintype F] in
/-- Characterization of `α₁ * α₂ = 1 ∧ α₁ + α₂ = 1` in characteristic `3`. -/
theorem prod_and_sum_eq_one_char_three (hp : ringChar F = 3) (α₁ α₂ : F) :
    ((α₁ * α₂ = 1 ∧ α₁ + α₂ = 1) ↔ α₁ = -1 ∧ α₂ = -1) ∧ (-1 : F) = 2 := by
  have hchar : CharP F 3 := ringChar.of_eq hp
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have hiff := prod_and_sum_eq_one_iff_of_roots (by ring : (-1 : F) * (-1) = 1)
    (by linear_combination -h3 : (-1 : F) + (-1 : F) = 1) α₁ α₂
  exact ⟨by simpa using hiff, by linear_combination -h3⟩

/-- Characterization of `α₁ * α₂ = 1 ∧ α₁ + α₂ = 1` when `ringChar F ≠ 2` and `ringChar F ≠ 3`. -/
theorem prod_and_sum_eq_one_char_ne_two_three (hq : IsSquare (Fintype.card F))
    (hp2 : ringChar F ≠ 2) (hp3 : ringChar F ≠ 3) {ω : Fˣ}
    (hω : ∀ u : Fˣ, u ∈ Subgroup.zpowers ω) (α₁ α₂ : F) :
    6 ∣ Fintype.card F - 1 ∧
      ((ω ^ ((Fintype.card F - 1) / 6) : Fˣ) : F) ≠
        ((ω ^ (5 * ((Fintype.card F - 1) / 6)) : Fˣ) : F) ∧
      ((α₁ * α₂ = 1 ∧ α₁ + α₂ = 1) ↔
        (α₁ = ((ω ^ ((Fintype.card F - 1) / 6) : Fˣ) : F) ∧
            α₂ = ((ω ^ (5 * ((Fintype.card F - 1) / 6)) : Fˣ) : F)) ∨
          (α₁ = ((ω ^ (5 * ((Fintype.card F - 1) / 6)) : Fˣ) : F) ∧
            α₂ = ((ω ^ ((Fintype.card F - 1) / 6) : Fˣ) : F))) := by
  obtain ⟨m, _, hprime, hsqrt, _⟩ := exists_prime_pow_sqrtCard hq
  have hdvd : 6 ∣ Fintype.card F - 1 := by
    have hd2 : 2 ∣ Fintype.card F - 1 := by
      rw [card_sub_one_eq hq]
      rcases (hsqrt ▸ (hprime.odd_of_ne_two hp2).pow : Odd (sqrtCard F)) with ⟨t, ht⟩
      exact dvd_mul_of_dvd_right ⟨t + 1, by omega⟩ _
    exact Nat.lcm_dvd hd2 (three_dvd_card_sub_one_of_not_dvd hq
      (mt (sqrtCard_mod_three_eq_zero_iff hq).mp hp3))
  let k := (Fintype.card F - 1) / 6
  have hk_mul : 6 * k = Fintype.card F - 1 := Nat.mul_div_cancel' hdvd
  have hk_pos : 0 < k := by have h4 := four_le_card hq; omega
  let η₁ : F := ((ω ^ k : Fˣ) : F)
  let η₂ : F := ((ω ^ (5 * k) : Fˣ) : F)
  have hη₁_val : η₁ = (ω : F) ^ k := Units.val_pow_eq_pow_val ω k
  have hη₂_val : η₂ = (ω : F) ^ (5 * k) := Units.val_pow_eq_pow_val ω (5 * k)
  have hη_prod : η₁ * η₂ = 1 := by
    rw [hη₁_val, hη₂_val, ← pow_add, show k + 5 * k = 6 * k by omega, hk_mul,
      coe_omega_pow_eq_one_iff hω]
  have hη₁_six : η₁ ^ 6 = 1 := by
    rw [hη₁_val, ← pow_mul, mul_comm, hk_mul, coe_omega_pow_eq_one_iff hω]
  have hη₁_three_ne : η₁ ^ 3 ≠ 1 := fun h ↦ by
    rw [hη₁_val, ← pow_mul, coe_omega_pow_eq_one_iff hω] at h
    have := Nat.le_of_dvd (by omega) h; omega
  have hη₁_sq_ne : η₁ ^ 2 ≠ 1 := fun h ↦ by
    rw [hη₁_val, ← pow_mul, coe_omega_pow_eq_one_iff hω] at h
    have := Nat.le_of_dvd (by omega) h; omega
  have hη₁_three := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
    (by linear_combination hη₁_six : (η₁ ^ 3 - 1) * (η₁ ^ 3 + 1) = 0)).resolve_left
      (sub_ne_zero.mpr hη₁_three_ne))
  have hquad := (mul_eq_zero.mp
    (by linear_combination hη₁_three : (η₁ + 1) * (η₁ ^ 2 - η₁ + 1) = 0)).resolve_left
      (fun h0 ↦ hη₁_sq_ne (by rw [eq_neg_of_add_eq_zero_left h0]; ring))
  have hη_sum : η₁ + η₂ = 1 := mul_left_cancel₀ (ω ^ k).ne_zero
    (by change η₁ * (η₁ + η₂) = η₁ * 1; linear_combination hη_prod + hquad)
  have hη_ne : η₁ ≠ η₂ := fun heq ↦ by
    rw [← heq] at hη_prod hη_sum
    exact three_ne_zero_of_ringChar_ne_three hq hp3
      (by linear_combination (η₁ + η₁ + 1) * hη_sum - 4 * hη_prod)
  exact ⟨hdvd, hη_ne, prod_and_sum_eq_one_iff_of_roots hη_prod hη_sum α₁ α₂⟩

/-- Set-equality form of the characterization of `α₁ * α₂ = 1 ∧ α₁ + α₂ = 1`. -/
theorem pair_set_of_prod_and_sum_eq_one (hq : IsSquare (Fintype.card F)) {ω : Fˣ}
    (hω : ∀ u : Fˣ, u ∈ Subgroup.zpowers ω) {α₁ α₂ : F} (hprod : α₁ * α₂ = 1) (hsum : α₁ + α₂ = 1) :
    (ringChar F = 2 → ({α₁, α₂} : Set F) =
      {((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F),
        ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F)}) ∧
    (ringChar F = 3 → ({α₁, α₂} : Set F) = {-1}) ∧
    (ringChar F ≠ 2 ∧ ringChar F ≠ 3 → ({α₁, α₂} : Set F) =
      {((ω ^ ((Fintype.card F - 1) / 6) : Fˣ) : F),
        ((ω ^ (5 * ((Fintype.card F - 1) / 6)) : Fˣ) : F)}) := by
  refine ⟨fun hp2 ↦ ?_, fun hp3 ↦ ?_, fun ⟨hp2, hp3⟩ ↦ ?_⟩
  · rcases (prod_and_sum_eq_one_char_two hq hp2 hω α₁ α₂).2.2.mp ⟨hprod, hsum⟩ with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, Set.pair_comm _ _]
  · rcases (prod_and_sum_eq_one_char_three hp3 α₁ α₂).1.mp ⟨hprod, hsum⟩ with ⟨rfl, rfl⟩; simp
  · rcases (prod_and_sum_eq_one_char_ne_two_three hq hp2 hp3 hω α₁ α₂).2.2.mp ⟨hprod, hsum⟩ with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, Set.pair_comm _ _]

/-- If `α₁, α₂ ≠ 0` satisfy `{α₁ ^ √q, α₂ ^ √q} = {α₁⁻¹, α₂⁻¹}` and `α₁ + α₂ = 1`, then
`α₁ * α₂ = 1`. -/
theorem mul_eq_one_of_pair_pow_sqrtCard_eq_inv (hq : IsSquare (Fintype.card F)) {α₁ α₂ : F}
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hset : ({α₁ ^ sqrtCard F, α₂ ^ sqrtCard F} : Set F) = {α₁⁻¹, α₂⁻¹})
    (hsum : α₁ + α₂ = 1) : α₁ * α₂ = 1 := by
  have hp_sum : α₁ ^ sqrtCard F + α₂ ^ sqrtCard F = α₁⁻¹ + α₂⁻¹ := by
    by_cases heq : α₁ ^ sqrtCard F = α₂ ^ sqrtCard F
    · rw [heq, Set.pair_eq_singleton] at hset
      have hc : α₁⁻¹ = α₂ ^ sqrtCard F :=
        (Set.mem_singleton_iff.mp (hset.symm ▸ Set.mem_insert _ _))
      have hd : α₂⁻¹ = α₂ ^ sqrtCard F :=
        (Set.mem_singleton_iff.mp (hset.symm ▸ Set.mem_insert_of_mem _ rfl))
      rw [heq, hc, hd]
    · rcases (hset ▸ Set.mem_insert _ _ : α₁ ^ sqrtCard F ∈ ({α₁⁻¹, α₂⁻¹} : Set F)) with h1 | h1 <;>
        rcases (hset ▸ Set.mem_insert_of_mem _ rfl :
          α₂ ^ sqrtCard F ∈ ({α₁⁻¹, α₂⁻¹} : Set F)) with h2 | h2
      · exact absurd (h1.trans (Set.mem_singleton_iff.mp h2).symm) heq
      · rw [h1, Set.mem_singleton_iff.mp h2]
      · rw [Set.mem_singleton_iff.mp h1, h2, add_comm]
      · exact absurd ((Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm) heq
  have h1 : (1 : F) = (α₁ + α₂) / (α₁ * α₂) := by
    rw [← one_pow (sqrtCard F), ← hsum, add_pow_sqrtCard hq, hp_sum]; field_simp; ring
  rw [hsum, eq_div_iff (mul_ne_zero hα₁ hα₂), one_mul] at h1; exact h1

/-- If `α₁ ^ √q * α₂ = 1` and `α₁ + α₂ = 1`, then `α₁ * α₂ = 1` and `α₁, α₂ ∈ halfSubfield hq`. -/
theorem mem_halfSubfield_of_pow_sqrtCard_mul_eq_one_of_add_eq_one
    (hq : IsSquare (Fintype.card F)) {α₁ α₂ : F} (hconj : α₁ ^ sqrtCard F * α₂ = 1)
    (hsum : α₁ + α₂ = 1) : α₁ * α₂ = 1 ∧ α₁ ∈ halfSubfield hq ∧ α₂ ∈ halfSubfield hq := by
  obtain ⟨hα₂0, hα₁s⟩ := pow_sqrtCard_mul_eq_one_iff_pow_eq_inv.mp hconj
  obtain ⟨hα₁0, hα₂s⟩ := pow_sqrtCard_mul_eq_one_iff_pow_eq_inv.mp
    (mul_comm α₁ _ ▸ (pow_sqrtCard_mul_eq_one_iff_mul_pow_eq_one hq).mp hconj)
  have hprod := mul_eq_one_of_pair_pow_sqrtCard_eq_inv hq hα₁0 hα₂0
    (by rw [hα₁s, hα₂s, Set.pair_comm]) hsum
  exact ⟨hprod, (mem_halfSubfield_iff hq).mpr (hα₁s.trans (eq_inv_of_mul_eq_one_left hprod).symm),
    (mem_halfSubfield_iff hq).mpr (hα₂s.trans (eq_inv_of_mul_eq_one_right hprod).symm)⟩

/-- For any `α, β ∈ μ_{√q + 1}` with `α + β = 1`, `α * β = 1` and `α ^ 2 + α * β + β ^ 2 = 0`. -/
theorem mul_eq_one_and_quad_eq_zero_of_add_eq_one (hq : IsSquare (Fintype.card F)) {α β : F}
    (hα : α ^ (sqrtCard F + 1) = 1) (hβ : β ^ (sqrtCard F + 1) = 1) (hsum : α + β = 1) :
    α * β = 1 ∧ α ^ 2 + α * β + β ^ 2 = 0 := by
  have hprod := mul_eq_one_of_pair_pow_sqrtCard_eq_inv hq
    (ne_zero_of_pow_sqrtCard_add_one_eq_one hα) (ne_zero_of_pow_sqrtCard_add_one_eq_one hβ)
    (by rw [pow_sqrtCard_eq_inv_of_pow_sqrtCard_add_one_eq_one hα,
      pow_sqrtCard_eq_inv_of_pow_sqrtCard_add_one_eq_one hβ]) hsum
  exact ⟨hprod, by linear_combination (α + β + 1) * hsum - hprod⟩

end ThirdRootsAndProdSumOne

/-! ### 4. Sum-One Unit-Norm Triples, Conjugate-Inverse Pairs, and `𝔽_{16}` Counterexample -/

section ConjugatePairs

variable {F : Type*} [Field F] [Fintype F]

/-- Degenerate `α + β = 1` case for `α, β ∈ μ_{√q + 1}`. -/
theorem isCharCubicRootTriple_of_unitNorm_pair_add_eq_one (hq : IsSquare (Fintype.card F))
    {α β : F} (hα : α ^ (sqrtCard F + 1) = 1) (hβ : β ^ (sqrtCard F + 1) = 1)
    (hsum : α + β = 1) :
    (∀ {γ : F}, γ ^ (sqrtCard F + 1) = 1 → γ ≠ -1 →
      (1 + γ) ^ sqrtCard F = 1 + γ ^ sqrtCard F ∧ (1 + γ) ^ sqrtCard F ≠ 0 ∧
        IsCharCubicRootTriple hq ((1 + γ) ^ sqrtCard F) α β γ) ∧
    (∀ {c γ : F}, c ≠ 0 → IsCharCubicRootTriple hq c α β γ →
      γ ^ (sqrtCard F + 1) = 1 ∧ γ ≠ -1 ∧ c = (1 + γ) ^ sqrtCard F) := by
  obtain ⟨hprod, _⟩ := mul_eq_one_and_quad_eq_zero_of_add_eq_one hq hα hβ hsum
  refine ⟨fun {γ} hγ hγ_ne ↦ ?_, fun {c γ} hc htriple ↦ ?_⟩
  · have hc_ne := pow_ne_zero (sqrtCard F) (fun h0 ↦ hγ_ne (eq_neg_of_add_eq_zero_right h0))
    have hc_pow := pow_sqrtCard_pow_sqrtCard hq (1 + γ)
    exact ⟨by rw [add_pow_sqrtCard hq, one_pow], hc_ne,
      isCharCubicRootTriple_of_sum_eq hq hα hβ hγ hc_ne (by rw [hc_pow, ← hsum, add_assoc])
        (by rw [hc_pow]; linear_combination hprod + γ * hsum)⟩
  · obtain ⟨hs1, _, hs3⟩ := (isCharCubicRootTriple_iff_vieta hq).mp htriple
    rw [hsum] at hs1; rw [hprod, one_mul] at hs3
    have hγp : γ ^ (sqrtCard F + 1) = 1 := by
      rw [hs3, ← pow_mul, ← card_sub_one_eq hq]; exact FiniteField.pow_card_sub_one_eq_one c hc
    exact ⟨hγp, fun h0 ↦ pow_ne_zero _ hc (by rw [← hs1, h0, add_neg_cancel]),
      by rw [← pow_sqrtCard_pow_sqrtCard hq c, ← hs1]⟩

/-- There are exactly `√q` elements `γ ∈ μ_{√q + 1}` with `γ ≠ -1`. -/
theorem ncard_pow_sqrtCard_add_one_eq_one_ne_neg_one (hq : IsSquare (Fintype.card F)) :
    {γ : F | γ ^ (sqrtCard F + 1) = 1 ∧ γ ≠ -1}.ncard = sqrtCard F := by
  rw [show {γ : F | γ ^ (sqrtCard F + 1) = 1 ∧ γ ≠ -1} =
      {γ : F | γ ^ (sqrtCard F + 1) = 1} \ {-1} by ext; simp,
    Set.ncard_sdiff_singleton_of_mem (neg_one_pow_sqrtCard_add_one hq),
    ncard_pow_sqrtCard_add_one_eq_one hq, Nat.add_sub_cancel]

/-- Conjugate-pair root-sum theorem (requiring `c ≠ 0`). -/
theorem prod_eq_pow_sqrtCard_sub_one_of_conj (hq : IsSquare (Fintype.card F)) {c α β γ : F}
    (hα : α ^ (sqrtCard F + 1) = 1) (hβγ : β ^ sqrtCard F * γ = 1) (hc : c ≠ 0)
    (hsum1 : α + β + γ = c ^ sqrtCard F) (hsum2 : α * β + β * γ + γ * α = c ^ sqrtCard F) :
    α * β * γ = c ^ (sqrtCard F - 1) := by
  obtain ⟨hγ0, hβs⟩ := pow_sqrtCard_mul_eq_one_iff_pow_eq_inv.mp hβγ
  obtain ⟨hβ0, hγs⟩ := pow_sqrtCard_mul_eq_one_iff_pow_eq_inv.mp
    (mul_comm β _ ▸ (pow_sqrtCard_mul_eq_one_iff_mul_pow_eq_one hq).mp hβγ)
  exact prod_eq_pow_sqrtCard_sub_one_of_inv hq (ne_zero_of_pow_sqrtCard_add_one_eq_one hα) hβ0 hγ0
    (by rw [pow_sqrtCard_eq_inv_of_pow_sqrtCard_add_one_eq_one hα, hβs, hγs]; ring) hc hsum1 hsum2

/-- Root-triple conclusion for conjugate-inverse pairs when `c ≠ 0`. -/
theorem isCharCubicRootTriple_of_conj (hq : IsSquare (Fintype.card F)) {c α β γ : F}
    (hα : α ^ (sqrtCard F + 1) = 1) (hβγ : β ^ sqrtCard F * γ = 1) (hc : c ≠ 0)
    (hsum1 : α + β + γ = c ^ sqrtCard F) (hsum2 : α * β + β * γ + γ * α = c ^ sqrtCard F) :
    IsCharCubicRootTriple hq c α β γ :=
  (isCharCubicRootTriple_iff_vieta hq).mpr
    ⟨hsum1, by linear_combination hsum2,
      prod_eq_pow_sqrtCard_sub_one_of_conj hq hα hβγ hc hsum1 hsum2⟩

/-- Counterexample showing `c ≠ 0` cannot be omitted in `prod_eq_pow_sqrtCard_sub_one_of_conj`
over `GaloisField 2 4`. -/
theorem exists_counterexample_betgamconj_zero :
    let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
    let hq : IsSquare (Fintype.card (GaloisField 2 4)) :=
      isSquare_card_galoisField_even 2 2 (by omega)
    ∃ α β γ c : GaloisField 2 4,
      α ^ (sqrtCard (GaloisField 2 4) + 1) = 1 ∧
        β ≠ 0 ∧ γ ≠ 0 ∧ γ = (β ^ sqrtCard (GaloisField 2 4))⁻¹ ∧ c = 0 ∧
        α + β + γ = c ^ sqrtCard (GaloisField 2 4) ∧
        α * β + β * γ + γ * α = c ^ sqrtCard (GaloisField 2 4) ∧
        α * β * γ ≠ c ^ (sqrtCard (GaloisField 2 4) - 1) ∧
        ¬ IsCharCubicRootTriple hq c α β γ := by
  let _inst : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  let hq := isSquare_card_galoisField_even 2 2 (by omega)
  have hsqrt : sqrtCard (GaloisField 2 4) = 4 := sqrtCard_galoisField_even 2 2 (by omega)
  have hex_sub : ∃ ζ₀ : halfSubfield hq, ζ₀ ≠ 0 ∧ ζ₀ ≠ 1 := by
    by_contra! hall
    classical
    have hsub : (Set.univ : Set (halfSubfield hq)) ⊆ {0, 1} := fun x _ ↦
      if hx0 : x = 0 then Or.inl hx0 else Or.inr (hall x hx0)
    have hcard2 : ({0, 1} : Set (halfSubfield hq)).ncard ≤ 2 := by
      have h1 := Set.ncard_insert_le (0 : halfSubfield hq) {(1 : halfSubfield hq)}
      rw [Set.ncard_singleton] at h1; exact h1
    have hle := (Set.ncard_le_ncard hsub).trans hcard2
    rw [Set.ncard_univ, natCard_halfSubfield hq, hsqrt] at hle; omega
  obtain ⟨ζ₀, hζ₀_0, hζ₀_1⟩ := hex_sub
  let ζ : GaloisField 2 4 := ζ₀
  have hζ0 : ζ ≠ 0 := fun h ↦ hζ₀_0 (Subtype.ext h)
  have hζ4 : ζ ^ 4 = ζ := by simpa only [hsqrt] using (mem_halfSubfield_iff hq).mp ζ₀.2
  have hζ3 : ζ ^ 3 = 1 := mul_right_cancel₀ hζ0 (by rw [← pow_succ, hζ4, one_mul])
  have hsum_ζ := (mul_eq_zero.mp
    (by linear_combination hζ3 : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0)).resolve_left
      (sub_ne_zero.mpr (fun h ↦ hζ₀_1 (Subtype.ext h)))
  have hz4 : (0 : GaloisField 2 4) ^ sqrtCard (GaloisField 2 4) = 0 := zero_pow (by omega)
  have hz3 : (0 : GaloisField 2 4) ^ (sqrtCard (GaloisField 2 4) - 1) = 0 := zero_pow (by omega)
  have hp1 : (1 : GaloisField 2 4) * ζ * ζ ^ 2 = 1 := by linear_combination hζ3
  refine ⟨1, ζ, ζ ^ 2, 0, one_pow _, hζ0, pow_ne_zero 2 hζ0, ?_, rfl, hsum_ζ.trans hz4.symm,
    by rw [hz4]; linear_combination hsum_ζ + hζ3, by rw [hz3, hp1]; exact one_ne_zero,
    fun ht ↦ one_ne_zero (α := GaloisField 2 4) ?_⟩
  · rw [hsqrt, hζ4]; exact eq_inv_of_mul_eq_one_right (by linear_combination hζ3)
  · have hs3 := ((isCharCubicRootTriple_iff_vieta hq).mp ht).2.2; rwa [hz3, hp1] at hs3

/-- Universal negation of the unguarded claim in Lemma `\label{betgamconj}` when `c ≠ 0` is
omitted (`Hom-Kim-arXiv.tex`, `arXiv:2610.09672v1`): over `F = GaloisField 2 4`, there exist
`α, β, γ, c : F` with `α ^ (√q + 1) = 1`, `β ^ √q * γ = 1`, `α + β + γ = c ^ √q`, and
`α * β + β * γ + γ * α = c ^ √q`, yet `α * β * γ ≠ c ^ (√q - 1)`. -/
theorem not_forall_prod_eq_pow_sqrtCard_sub_one_of_conj :
    ¬ ∀ (F : Type) [Field F] [Fintype F], IsSquare (Fintype.card F) →
      ∀ (c α β γ : F),
      α ^ (sqrtCard F + 1) = 1 →
      β ^ sqrtCard F * γ = 1 →
      α + β + γ = c ^ sqrtCard F →
      α * β + β * γ + γ * α = c ^ sqrtCard F →
      α * β * γ = c ^ (sqrtCard F - 1) := by
  intro hall
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  obtain ⟨α, β, γ, c, hα, hβ, -, hβγ, -, h1, h2, hne, -⟩ :=
    exists_counterexample_betgamconj_zero
  have hmul : β ^ sqrtCard (GaloisField 2 4) * γ = 1 :=
    hβγ ▸ mul_inv_cancel₀ (pow_ne_zero _ hβ)
  exact hne (hall (GaloisField 2 4)
    (isSquare_card_galoisField_even 2 2 (by omega)) c α β γ hα hmul h1 h2)

/-- Generic conjugate-inverse pair construction and uniqueness when `β + γ ≠ 1`. -/
theorem isCharCubicRootTriple_of_conj_ne_one (hq : IsSquare (Fintype.card F)) {β γ : F}
    (hβγ : β ^ sqrtCard F * γ = 1) (hsum1 : β + γ ≠ 1) :
    (β ^ 2 + β * γ + γ ^ 2 ≠ 0 →
      ((β ^ 2 + β * γ + γ ^ 2) / (β + γ - 1)) ^ sqrtCard F ≠ 0 ∧
        ((β + γ - β * γ) / (β + γ - 1)) ^ (sqrtCard F + 1) = 1 ∧
        IsCharCubicRootTriple hq (((β ^ 2 + β * γ + γ ^ 2) / (β + γ - 1)) ^ sqrtCard F)
          ((β + γ - β * γ) / (β + γ - 1)) β γ) ∧
    (∀ {c' α' : F}, c' ≠ 0 → IsCharCubicRootTriple hq c' α' β γ →
      β ^ 2 + β * γ + γ ^ 2 ≠ 0 ∧ α' = (β + γ - β * γ) / (β + γ - 1) ∧
        c' = ((β ^ 2 + β * γ + γ ^ 2) / (β + γ - 1)) ^ sqrtCard F) := by
  obtain ⟨hγ0, hβs⟩ := pow_sqrtCard_mul_eq_one_iff_pow_eq_inv.mp hβγ
  obtain ⟨hβ0, hγs⟩ := pow_sqrtCard_mul_eq_one_iff_pow_eq_inv.mp
    (mul_comm β _ ▸ (pow_sqrtCard_mul_eq_one_iff_mul_pow_eq_one hq).mp hβγ)
  have hd : β + γ - 1 ≠ 0 := sub_ne_zero.mpr hsum1
  refine ⟨fun hquad ↦ ?_, fun {c' α'} hc' htriple ↦ ?_⟩
  · have hc0 := pow_ne_zero (sqrtCard F) (div_ne_zero hquad hd)
    have hα_pow := div_sub_mul_pow_sqrtCard_add_one hq hβ0 hγ0
      (by rw [hβs, hγs, add_comm]) (by rw [hβs, hγs, ← mul_inv, mul_comm]) hsum1
    have hc_pow := pow_sqrtCard_pow_sqrtCard hq ((β ^ 2 + β * γ + γ ^ 2) / (β + γ - 1))
    refine ⟨hc0, hα_pow, isCharCubicRootTriple_of_conj hq hα_pow hβγ hc0 ?_ ?_⟩
    · rw [hc_pow, add_assoc, div_add_same _ _ hd]; congr 1; ring
    · rw [hc_pow, show ((β + γ - β * γ) / (β + γ - 1)) * β + β * γ +
          γ * ((β + γ - β * γ) / (β + γ - 1)) =
          β * γ + (β + γ) * ((β + γ - β * γ) / (β + γ - 1)) by ring,
        ← mul_div_assoc, add_div_same _ _ hd]
      congr 1; ring
  · obtain ⟨hs1, hs2, _⟩ := (isCharCubicRootTriple_iff_vieta hq).mp htriple
    have hα'_eq : α' = (β + γ - β * γ) / (β + γ - 1) :=
      (eq_div_iff hd).mpr (by linear_combination hs2 - hs1)
    have hc's_eq : c' ^ sqrtCard F = (β ^ 2 + β * γ + γ ^ 2) / (β + γ - 1) := by
      rw [← hs1, hα'_eq, add_assoc, div_add_same _ _ hd]; congr 1; ring
    exact ⟨fun h0 ↦ pow_ne_zero _ hc' (by rw [hc's_eq, h0, zero_div]), hα'_eq,
      by rw [← pow_sqrtCard_pow_sqrtCard hq c', hc's_eq]⟩

/-- Degenerate `β + γ = 1` case for conjugate-inverse pairs `β ^ √q * γ = 1`. -/
theorem isCharCubicRootTriple_of_conj_add_eq_one (hq : IsSquare (Fintype.card F)) {β γ : F}
    (hβγ : β ^ sqrtCard F * γ = 1) (hsum : β + γ = 1) :
    β * γ = 1 ∧ β ∈ halfSubfield hq ∧ γ ∈ halfSubfield hq ∧
    (∀ {c : F}, c ^ sqrtCard F - c ^ (sqrtCard F - 1) - 1 = 0 →
      c ≠ 0 ∧ (c ^ (sqrtCard F - 1)) ^ (sqrtCard F + 1) = 1 ∧
        IsCharCubicRootTriple hq c (c ^ (sqrtCard F - 1)) β γ) ∧
    (∀ {c α : F}, c ≠ 0 → IsCharCubicRootTriple hq c α β γ →
      c ^ sqrtCard F - c ^ (sqrtCard F - 1) - 1 = 0 ∧ α = c ^ (sqrtCard F - 1)) := by
  obtain ⟨hprod, hβ_mem, hγ_mem⟩ :=
    mem_halfSubfield_of_pow_sqrtCard_mul_eq_one_of_add_eq_one hq hβγ hsum
  refine ⟨hprod, hβ_mem, hγ_mem, fun {c} hc_eq ↦ ?_, fun {c α} _ htriple ↦ ?_⟩
  · have h2 := two_le_sqrtCard hq
    have hc0 : c ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by omega), zero_pow (by omega)] at hc_eq; simp at hc_eq
    have hcp : (c ^ (sqrtCard F - 1)) ^ (sqrtCard F + 1) = 1 := by
      rw [← pow_mul, ← card_sub_one_eq hq]; exact FiniteField.pow_card_sub_one_eq_one c hc0
    exact ⟨hc0, hcp, (isCharCubicRootTriple_iff_vieta hq).mpr
      ⟨by linear_combination hsum - hc_eq,
       by linear_combination c ^ (sqrtCard F - 1) * hsum + hprod - hc_eq,
       by linear_combination c ^ (sqrtCard F - 1) * hprod⟩⟩
  · obtain ⟨hs1, _, hs3⟩ := (isCharCubicRootTriple_iff_vieta hq).mp htriple
    have hα_eq : α = c ^ (sqrtCard F - 1) := by linear_combination hs3 - α * hprod
    exact ⟨by linear_combination -hs1 + hα_eq + hsum, hα_eq⟩

/-- The equation `c ^ √q - c ^ (√q - 1) - 1 = 0` has exactly `√q` solutions in `F`. -/
theorem ncard_pow_sqrtCard_sub_pow_sub_one_sub_one_eq_zero (hq : IsSquare (Fintype.card F)) :
    {c : F | c ^ sqrtCard F - c ^ (sqrtCard F - 1) - 1 = 0}.ncard = sqrtCard F := by
  have h2 := two_le_sqrtCard hq
  have himg : Inv.inv '' {c : F | c ^ sqrtCard F - c ^ (sqrtCard F - 1) - 1 = 0} =
      {u : F | u ^ sqrtCard F + (1 : F) * u + (-1 : F) = 0} := by
    ext u; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨c, hc_eq, rfl⟩
      have hc0 : c ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (by omega), zero_pow (by omega)] at hc_eq; simp at hc_eq
      rw [show (c⁻¹) ^ sqrtCard F + 1 * c⁻¹ + -1 =
          -(c ^ sqrtCard F - c ^ (sqrtCard F - 1) - 1) / c ^ sqrtCard F by
        rw [inv_pow, pow_sqrtCard_eq_pow_sub_one_mul hq c]
        field_simp [hc0, pow_ne_zero (sqrtCard F - 1) hc0]; ring, hc_eq, neg_zero, zero_div]
    · intro hu
      have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at hu; simp at hu
      refine ⟨u⁻¹, ?_, inv_inv u⟩
      rw [show (u⁻¹) ^ sqrtCard F - (u⁻¹) ^ (sqrtCard F - 1) - 1 =
          -(u ^ sqrtCard F + 1 * u + -1) / u ^ sqrtCard F by
        rw [inv_pow, inv_pow, pow_sqrtCard_eq_pow_sub_one_mul hq u]
        field_simp [hu0, pow_ne_zero (sqrtCard F - 1) hu0]; ring, hu, neg_zero, zero_div]
  rw [← Set.ncard_image_of_injective _ inv_injective, himg]
  exact ncard_root_pow_sqrtCard_add_mul_eq_sqrtCard hq one_ne_zero (map_one _)
    (Or.inr ⟨neg_ne_zero.mpr one_ne_zero,
      by rw [neg_one_pow_sqrtCard hq, div_self (neg_ne_zero.mpr one_ne_zero)]⟩)

end ConjugatePairs

/-! ### 5. Pair Enumerations and Partition `S₁ = S₂ ⊔ S₃` -/

section PairEnumerationsAndPartition

variable {F : Type*} [Field F] [Fintype F]

private lemma mem_thirdRoots_of_mem_set (hq : IsSquare (Fintype.card F))
    (hmod : sqrtCard F % 3 ≠ 0) {ζ : F} (hζ3 : ζ ^ 3 = 1) (hζ1 : ζ ≠ 1) {P : F → Prop}
    (h1 : P 1) (hζ : P ζ) (hζ2 : P (ζ ^ 2)) : ∀ x ∈ ({x : F | x ^ 3 = 1} : Set F), P x := by
  have hζ0 : ζ ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hζ3, h0, zero_pow (by decide)])
  have hζ2_ne1 : ζ ^ 2 ≠ 1 := fun h0 ↦ hζ1 (by linear_combination hζ3 - ζ * h0)
  have hζ_ne_sq : ζ ≠ ζ ^ 2 := fun h0 ↦
    hζ1 (mul_left_cancel₀ hζ0 (by linear_combination -h0 : ζ * ζ = ζ * 1))
  have hsub : ({1, ζ, ζ ^ 2} : Set F) ⊆ {x : F | x ^ 3 = 1} := by
    rintro x (rfl | rfl | rfl)
    exacts [one_pow 3, hζ3, by change (ζ ^ 2) ^ 3 = 1; rw [pow_right_comm, hζ3, one_pow]]
  obtain ⟨ω, hω⟩ := exists_generator_units (F := F)
  obtain ⟨_, _, _, _, _, _, hcard3⟩ := thirdRoots_eq_set_of_sqrtCard_mod_three_ne_zero hq hmod hω
  have hcard_sub : ({1, ζ, ζ ^ 2} : Set F).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hζ1.symm, hζ2_ne1.symm]), Set.ncard_pair hζ_ne_sq]
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [hcard3, hcard_sub])
  intro x hx; rw [← heq] at hx; rcases hx with rfl | rfl | rfl <;> assumption

private lemma neg_cube_eq_one_of_prod_sum_one (hq : IsSquare (Fintype.card F))
    (hp3 : ringChar F ≠ 3) {α β : F} (hprod : α * β = 1) (hsum : α + β = 1) :
    (-α) ^ 3 = 1 ∧ -α ≠ 1 ∧ (-β) ^ 3 = 1 ∧ -β ≠ 1 := by
  have h3 := three_ne_zero_of_ringChar_ne_three hq hp3
  have hcube : ∀ {x y : F}, x * y = 1 → x + y = 1 → (-x) ^ 3 = 1 ∧ -x ≠ 1 := fun {x y} hp hs ↦ by
    have hq0 : x ^ 2 - x + 1 = 0 := by linear_combination x * hs - hp
    refine ⟨by linear_combination -(x + 1) * hq0, fun h1 ↦ h3 ?_⟩
    rw [show x = -1 by linear_combination -h1] at hq0; linear_combination hq0
  exact ⟨(hcube hprod hsum).1, (hcube hprod hsum).2,
    (hcube (mul_comm α β ▸ hprod) (add_comm α β ▸ hsum)).1,
    (hcube (mul_comm α β ▸ hprod) (add_comm α β ▸ hsum)).2⟩

private lemma prod_sum_one_set_ncard_eq_two (hq : IsSquare (Fintype.card F))
    (hp3 : ringChar F ≠ 3) : {p : F × F | p.1 * p.2 = 1 ∧ p.1 + p.2 = 1}.ncard = 2 := by
  obtain ⟨ω, hω⟩ := exists_generator_units (F := F)
  by_cases hp2 : ringChar F = 2
  · obtain ⟨_, hne, _⟩ := prod_and_sum_eq_one_char_two hq hp2 hω 0 0
    have hset : {p : F × F | p.1 * p.2 = 1 ∧ p.1 + p.2 = 1} =
        {(((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F),
          ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F)),
         (((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F),
          ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F))} := by
      ext ⟨α, β⟩; simp [(prod_and_sum_eq_one_char_two hq hp2 hω α β).2.2]
    rw [hset, Set.ncard_pair (fun h ↦ hne (Prod.mk.inj h).1)]
  · obtain ⟨_, hne, _⟩ := prod_and_sum_eq_one_char_ne_two_three hq hp2 hp3 hω 0 0
    have hset : {p : F × F | p.1 * p.2 = 1 ∧ p.1 + p.2 = 1} =
        {(((ω ^ ((Fintype.card F - 1) / 6) : Fˣ) : F),
          ((ω ^ (5 * ((Fintype.card F - 1) / 6)) : Fˣ) : F)),
         (((ω ^ (5 * ((Fintype.card F - 1) / 6)) : Fˣ) : F),
          ((ω ^ ((Fintype.card F - 1) / 6) : Fˣ) : F))} := by
      ext ⟨α, β⟩; simp [(prod_and_sum_eq_one_char_ne_two_three hq hp2 hp3 hω α β).2.2]
    rw [hset, Set.ncard_pair (fun h ↦ hne (Prod.mk.inj h).1)]

/-- Pair characterization and exact counts for `α, β ∈ μ_{√q + 1}` with `α + β = 1`. -/
theorem pair_unitNorm_add_eq_one_ncard (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 →
      {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧ p.1 + p.2 = 1} =
        {(2, 2)} ∧
      {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧
        p.1 + p.2 = 1}.ncard = 1) ∧
    (sqrtCard F % 3 = 1 →
      {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧ p.1 + p.2 = 1} = ∅ ∧
      {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧
        p.1 + p.2 = 1}.ncard = 0) ∧
    (sqrtCard F % 3 = 2 →
      {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧ p.1 + p.2 = 1} =
        {p : F × F | p.1 * p.2 = 1 ∧ p.1 + p.2 = 1} ∧
      {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧
        p.1 + p.2 = 1}.ncard = 2) := by
  have hneg_pow : ∀ x : F, (-x) ^ (sqrtCard F + 1) = x ^ (sqrtCard F + 1) := fun x ↦ by
    rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_sqrtCard_add_one hq, one_mul]
  refine ⟨fun hmod0 ↦ ?_, fun hmod1 ↦ ?_, fun hmod2 ↦ ?_⟩
  · have hp3 := (sqrtCard_mod_three_eq_zero_iff hq).mp hmod0
    have h2eq : (2 : F) = -1 := (prod_and_sum_eq_one_char_three hp3 0 0).2.symm
    have h2pow : (2 : F) ^ (sqrtCard F + 1) = 1 := h2eq ▸ neg_one_pow_sqrtCard_add_one hq
    have h2sum : (2 : F) + 2 = 1 := by
      rw [h2eq]; exact ((prod_and_sum_eq_one_char_three hp3 (-1) (-1)).1.mpr ⟨rfl, rfl⟩).2
    have hset : {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧
        p.1 + p.2 = 1} = {(2, 2)} := by
      ext ⟨α, β⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
      refine ⟨fun ⟨hα, hβ, hs⟩ ↦ ?_, fun ⟨hα2, hβ2⟩ ↦ ?_⟩
      · obtain ⟨hp, _⟩ := mul_eq_one_and_quad_eq_zero_of_add_eq_one hq hα hβ hs
        obtain ⟨ha, hb⟩ := (prod_and_sum_eq_one_char_three hp3 α β).1.mp ⟨hp, hs⟩
        exact ⟨ha.trans h2eq.symm, hb.trans h2eq.symm⟩
      · subst hα2 hβ2; exact ⟨h2pow, h2pow, h2sum⟩
    exact ⟨hset, by rw [hset, Set.ncard_singleton]⟩
  · have hp3 : ringChar F ≠ 3 := mt (sqrtCard_mod_three_eq_zero_iff hq).mpr (by omega)
    have hμ3 : ¬ ({ζ : F | ζ ^ 3 = 1} ⊆ {x : F | x ^ (sqrtCard F + 1) = 1}) := by
      rw [(thirdRoots_subset_iff_sqrtCard_mod_three hq (by omega)).1]; omega
    have hset : {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧
        p.1 + p.2 = 1} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨α, β⟩ ⟨hα, hβ, hs⟩
      obtain ⟨hp, _⟩ := mul_eq_one_and_quad_eq_zero_of_add_eq_one hq hα hβ hs
      obtain ⟨hc1, hne1, _, _⟩ := neg_cube_eq_one_of_prod_sum_one hq hp3 hp hs
      have hn : (-α) ^ (sqrtCard F + 1) = 1 := (hneg_pow α).trans hα
      exact hμ3 (mem_thirdRoots_of_mem_set hq (by omega) hc1 hne1 (one_pow _) hn
        (show ((-α) ^ 2) ^ (sqrtCard F + 1) = 1 by rw [pow_right_comm, hn, one_pow]))
    exact ⟨hset, by rw [hset, Set.ncard_empty]⟩
  · have hp3 : ringChar F ≠ 3 := mt (sqrtCard_mod_three_eq_zero_iff hq).mpr (by omega)
    have hμ3 := (thirdRoots_subset_iff_sqrtCard_mod_three hq (by omega)).1.mpr hmod2
    have hset : {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧
        p.1 + p.2 = 1} = {p : F × F | p.1 * p.2 = 1 ∧ p.1 + p.2 = 1} := by
      ext ⟨α, β⟩; simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨hα, hβ, hs⟩ ↦ ⟨(mul_eq_one_and_quad_eq_zero_of_add_eq_one hq hα hβ hs).1, hs⟩,
        fun ⟨hp, hs⟩ ↦ ?_⟩
      obtain ⟨hc1, _, hc2, _⟩ := neg_cube_eq_one_of_prod_sum_one hq hp3 hp hs
      exact ⟨(hneg_pow α).symm.trans (hμ3 hc1), (hneg_pow β).symm.trans (hμ3 hc2), hs⟩
    exact ⟨hset, by rw [hset, prod_sum_one_set_ncard_eq_two hq hp3]⟩

/-- Pair characterization and exact counts for `α ^ √q * β = 1` with `α + β = 1`. -/
theorem pair_conj_add_eq_one_ncard (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 →
      {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 + p.2 = 1} = {(2, 2)} ∧
      (2 : F) ^ (sqrtCard F + 1) = 1 ∧
      {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 + p.2 = 1}.ncard = 1) ∧
    (sqrtCard F % 3 = 1 →
      {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 + p.2 = 1} =
        {p : F × F | p.1 * p.2 = 1 ∧ p.1 + p.2 = 1} ∧
      {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 + p.2 = 1}.ncard = 2) ∧
    (sqrtCard F % 3 = 2 →
      {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 + p.2 = 1} = ∅ ∧
      {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 + p.2 = 1}.ncard = 0) := by
  refine ⟨fun hmod0 ↦ ?_, fun hmod1 ↦ ?_, fun hmod2 ↦ ?_⟩
  · have hp3 := (sqrtCard_mod_three_eq_zero_iff hq).mp hmod0
    have h2eq : (2 : F) = -1 := (prod_and_sum_eq_one_char_three hp3 0 0).2.symm
    have h2pow : (2 : F) ^ (sqrtCard F + 1) = 1 := h2eq ▸ neg_one_pow_sqrtCard_add_one hq
    have h2sum : (2 : F) + 2 = 1 := by
      rw [h2eq]; exact ((prod_and_sum_eq_one_char_three hp3 (-1) (-1)).1.mpr ⟨rfl, rfl⟩).2
    have hset : {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 + p.2 = 1} = {(2, 2)} := by
      ext ⟨α, β⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
      refine ⟨fun ⟨hc, hs⟩ ↦ ?_, fun ⟨hα2, hβ2⟩ ↦ ?_⟩
      · obtain ⟨hp, _, _⟩ := mem_halfSubfield_of_pow_sqrtCard_mul_eq_one_of_add_eq_one hq hc hs
        obtain ⟨ha, hb⟩ := (prod_and_sum_eq_one_char_three hp3 α β).1.mp ⟨hp, hs⟩
        exact ⟨ha.trans h2eq.symm, hb.trans h2eq.symm⟩
      · subst hα2 hβ2; exact ⟨by rw [← pow_succ]; exact h2pow, h2sum⟩
    exact ⟨hset, h2pow, by rw [hset, Set.ncard_singleton]⟩
  · have hp3 : ringChar F ≠ 3 := mt (sqrtCard_mod_three_eq_zero_iff hq).mpr (by omega)
    have hμ3 := (thirdRoots_subset_iff_sqrtCard_mod_three hq (by omega)).2.2.mpr hmod1
    have hset : {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 + p.2 = 1} =
        {p : F × F | p.1 * p.2 = 1 ∧ p.1 + p.2 = 1} := by
      ext ⟨α, β⟩; simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨hc, hs⟩ ↦
        ⟨(mem_halfSubfield_of_pow_sqrtCard_mul_eq_one_of_add_eq_one hq hc hs).1, hs⟩,
        fun ⟨hp, hs⟩ ↦ ?_⟩
      obtain ⟨hc1, _, _, _⟩ := neg_cube_eq_one_of_prod_sum_one hq hp3 hp hs
      have hα_mem : α ∈ halfSubfield hq := by simpa using Subfield.neg_mem _ (hμ3 hc1)
      exact ⟨by rwa [(mem_halfSubfield_iff hq).mp hα_mem], hs⟩
    exact ⟨hset, by rw [hset, prod_sum_one_set_ncard_eq_two hq hp3]⟩
  · have hp3 : ringChar F ≠ 3 := mt (sqrtCard_mod_three_eq_zero_iff hq).mpr (by omega)
    have hμ3 : ¬ ({ζ : F | ζ ^ 3 = 1} ⊆ (halfSubfield hq : Set F)) := by
      rw [(thirdRoots_subset_iff_sqrtCard_mod_three hq (by omega)).2.2]; omega
    have hset : {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 + p.2 = 1} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨α, β⟩ ⟨hc, hs⟩
      obtain ⟨hp, hα, _⟩ := mem_halfSubfield_of_pow_sqrtCard_mul_eq_one_of_add_eq_one hq hc hs
      obtain ⟨hc1, hne1, _, _⟩ := neg_cube_eq_one_of_prod_sum_one hq hp3 hp hs
      have hn : -α ∈ halfSubfield hq := Subfield.neg_mem _ hα
      exact hμ3 (mem_thirdRoots_of_mem_set hq (by omega) hc1 hne1 (Subfield.one_mem _) hn
        (Subfield.pow_mem _ hn 2))
    exact ⟨hset, by rw [hset, Set.ncard_empty]⟩

private lemma quad_eq_zero_iff_div_thirdRoot (hq : IsSquare (Fintype.card F)) {α β : F}
    (hα : α ≠ 0) : α ^ 2 + α * β + β ^ 2 = 0 ↔ (sqrtCard F % 3 = 0 ∧ β = α) ∨
      (sqrtCard F % 3 ≠ 0 ∧ ∃ ζ : F, ζ ^ 3 = 1 ∧ ζ ≠ 1 ∧ β = α * ζ) := by
  by_cases hmod : sqrtCard F % 3 = 0
  · have hchar : CharP F 3 := ringChar.of_eq ((sqrtCard_mod_three_eq_zero_iff hq).mp hmod)
    have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
    have hid : α ^ 2 + α * β + β ^ 2 = (α - β) ^ 2 := by linear_combination α * β * h3
    simp only [hmod, true_and, ne_eq, not_true_eq_false, false_and, or_false, hid,
      pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero, eq_comm]
  · have h3 := three_ne_zero_of_ringChar_ne_three hq
      (mt (sqrtCard_mod_three_eq_zero_iff hq).mpr hmod)
    simp only [hmod, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    refine ⟨fun h ↦ ⟨β / α, ?_, fun h1 ↦ ?_, (mul_div_cancel₀ β hα).symm⟩, ?_⟩
    · have hquad : (β / α) ^ 2 + (β / α) + 1 = 0 := by
        rw [show (β / α) ^ 2 + (β / α) + 1 = (α ^ 2 + α * β + β ^ 2) / α ^ 2 by
          field_simp [hα]; ring, h, zero_div]
      linear_combination (β / α - 1) * hquad
    · rw [(div_eq_one_iff_eq hα).mp h1] at h
      exact h3 (mul_right_cancel₀ (pow_ne_zero 2 hα) (by linear_combination h))
    · rintro ⟨ζ, hζ3, hζ1, rfl⟩
      rw [show α ^ 2 + α * (α * ζ) + (α * ζ) ^ 2 = α ^ 2 * (ζ ^ 2 + ζ + 1) by ring,
        (mul_eq_zero.mp (by linear_combination hζ3 : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0)).resolve_left
          (sub_ne_zero.mpr hζ1), mul_zero]

omit [Fintype F] in
private lemma ncard_fiber_mul {A : Set F} (ζ : F) :
    {p : F × F | p.1 ∈ A ∧ p.2 = p.1 * ζ}.ncard = A.ncard :=
  Set.ncard_congr (fun p _ ↦ p.1) (fun _ hp ↦ hp.1)
    (fun a b ha hb heq ↦ Prod.ext heq (by rw [ha.2, hb.2, heq]))
    (fun α hα ↦ ⟨(α, α * ζ), ⟨hα, rfl⟩, rfl⟩)

omit [Fintype F] in
private lemma ncard_union_mul_pair [Finite F] {A₁ A₂ : Set F} {ζ₁ ζ₂ : F} (hne : ζ₁ ≠ ζ₂)
    (h0 : (0 : F) ∉ A₁) :
    {p : F × F | (p.1 ∈ A₁ ∧ p.2 = p.1 * ζ₁) ∨ (p.1 ∈ A₂ ∧ p.2 = p.1 * ζ₂)}.ncard =
      A₁.ncard + A₂.ncard := by
  have heq : {p : F × F | (p.1 ∈ A₁ ∧ p.2 = p.1 * ζ₁) ∨ (p.1 ∈ A₂ ∧ p.2 = p.1 * ζ₂)} =
      {p : F × F | p.1 ∈ A₁ ∧ p.2 = p.1 * ζ₁} ∪ {p : F × F | p.1 ∈ A₂ ∧ p.2 = p.1 * ζ₂} := rfl
  have hdisj : Disjoint {p : F × F | p.1 ∈ A₁ ∧ p.2 = p.1 * ζ₁}
      {p : F × F | p.1 ∈ A₂ ∧ p.2 = p.1 * ζ₂} :=
    Set.disjoint_left.mpr fun ⟨α, β⟩ ⟨hα, hβ1⟩ ⟨_, hβ2⟩ ↦
      hne (mul_left_cancel₀ (fun hz ↦ h0 (hz ▸ hα)) (hβ1.symm.trans hβ2))
  rw [heq, Set.ncard_union_eq hdisj, ncard_fiber_mul, ncard_fiber_mul]

/-- Pair characterization and exact counts for `α, β ∈ μ_{√q + 1}` with `α² + αβ + β² = 0`. -/
theorem pair_unitNorm_quad_eq_zero_ncard (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 →
      (∀ α β : F, α ^ (sqrtCard F + 1) = 1 → β ^ (sqrtCard F + 1) = 1 →
        (α ^ 2 + α * β + β ^ 2 = 0 ↔ α = β)) ∧
      {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧
        p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0}.ncard = sqrtCard F + 1) ∧
    (sqrtCard F % 3 = 1 →
      {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧
        p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0} = ∅ ∧
      {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧
        p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0}.ncard = 0) ∧
    (sqrtCard F % 3 = 2 →
      (∀ {ω : Fˣ}, (∀ u : Fˣ, u ∈ Subgroup.zpowers ω) → ∀ α β : F,
        (α ^ (sqrtCard F + 1) = 1 ∧ β ^ (sqrtCard F + 1) = 1 ∧ α ^ 2 + α * β + β ^ 2 = 0) ↔
          α ^ (sqrtCard F + 1) = 1 ∧
            (β = α * ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F) ∨
              β = α * ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F))) ∧
      {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧
        p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0}.ncard = 2 * (sqrtCard F + 1)) := by
  refine ⟨fun hmod0 ↦ ?_, fun hmod1 ↦ ?_, fun hmod2 ↦ ?_⟩
  · have hiff : ∀ α β : F, α ^ (sqrtCard F + 1) = 1 → β ^ (sqrtCard F + 1) = 1 →
        (α ^ 2 + α * β + β ^ 2 = 0 ↔ α = β) := fun α β hα _ ↦ by
      rw [quad_eq_zero_iff_div_thirdRoot hq (ne_zero_of_pow_sqrtCard_add_one_eq_one hα)]
      simp [hmod0, eq_comm]
    have hset : {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧
        p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0} =
        {p : F × F | p.1 ∈ {x : F | x ^ (sqrtCard F + 1) = 1} ∧ p.2 = p.1 * 1} := by
      ext ⟨α, β⟩; simp only [Set.mem_ofPred_eq, mul_one]
      exact ⟨fun ⟨hα, hβ, hq0⟩ ↦ ⟨hα, ((hiff α β hα hβ).mp hq0).symm⟩,
        fun ⟨hα, hβ⟩ ↦ ⟨hα, hβ ▸ hα, (hiff α β hα (hβ ▸ hα)).mpr hβ.symm⟩⟩
    exact ⟨hiff, by rw [hset, ncard_fiber_mul, ncard_pow_sqrtCard_add_one_eq_one hq]⟩
  · have hμ3 : ¬ ({ζ : F | ζ ^ 3 = 1} ⊆ {x : F | x ^ (sqrtCard F + 1) = 1}) := by
      rw [(thirdRoots_subset_iff_sqrtCard_mod_three hq (by omega)).1]; omega
    have hset : {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧
        p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨α, β⟩ ⟨hα, hβ, hq0⟩
      rcases (quad_eq_zero_iff_div_thirdRoot hq
          (ne_zero_of_pow_sqrtCard_add_one_eq_one hα)).mp hq0 with ⟨_, _⟩ | ⟨_, ζ, hζ3, hζ1, hβα⟩
      · omega
      · have hζ_pow : ζ ^ (sqrtCard F + 1) = 1 := by
          dsimp at hα hβ hβα; rw [hβα, mul_pow, hα, one_mul] at hβ; exact hβ
        exact hμ3 (mem_thirdRoots_of_mem_set hq (by omega) hζ3 hζ1 (one_pow _) hζ_pow
          (show (ζ ^ 2) ^ (sqrtCard F + 1) = 1 by rw [pow_right_comm, hζ_pow, one_pow]))
    exact ⟨hset, by rw [hset, Set.ncard_empty]⟩
  · have hμ3 := (thirdRoots_subset_iff_sqrtCard_mod_three hq (by omega)).1.mpr hmod2
    have hgen : ∀ {ω : Fˣ}, (∀ u : Fˣ, u ∈ Subgroup.zpowers ω) → ∀ α β : F,
        (α ^ (sqrtCard F + 1) = 1 ∧ β ^ (sqrtCard F + 1) = 1 ∧ α ^ 2 + α * β + β ^ 2 = 0) ↔
          α ^ (sqrtCard F + 1) = 1 ∧
            (β = α * ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F) ∨
              β = α * ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F)) := fun {ω} hω α β ↦ by
      obtain ⟨_, _, hζ₁_ne1, hζ₂_ne1, _, hset3, _⟩ :=
        thirdRoots_eq_set_of_sqrtCard_mod_three_ne_zero hq (by omega) hω
      let ζ₁ : F := ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F)
      let ζ₂ : F := ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F)
      have hζ₁3 : ζ₁ ^ 3 = 1 := by
        rw [← Set.mem_ofPred_eq (p := fun x : F ↦ x ^ 3 = 1), hset3]; simp [ζ₁]
      have hζ₂3 : ζ₂ ^ 3 = 1 := by
        rw [← Set.mem_ofPred_eq (p := fun x : F ↦ x ^ 3 = 1), hset3]; simp [ζ₂]
      refine ⟨fun ⟨hα, _, hq0⟩ ↦ ?_, ?_⟩
      · rcases (quad_eq_zero_iff_div_thirdRoot hq
            (ne_zero_of_pow_sqrtCard_add_one_eq_one hα)).mp hq0 with ⟨_, _⟩ | ⟨_, ζ, hζ3, hζ1, rfl⟩
        · omega
        · rcases (hset3 ▸ hζ3 : ζ ∈ ({1, ζ₁, ζ₂} : Set F)) with rfl | rfl | rfl
          exacts [absurd rfl hζ1, ⟨hα, Or.inl rfl⟩, ⟨hα, Or.inr rfl⟩]
      · rintro ⟨hα, rfl | rfl⟩
        · exact ⟨hα, by rw [mul_pow, hα, hμ3 hζ₁3, mul_one],
            (quad_eq_zero_iff_div_thirdRoot hq (ne_zero_of_pow_sqrtCard_add_one_eq_one hα)).mpr
              (Or.inr ⟨by omega, ζ₁, hζ₁3, hζ₁_ne1, rfl⟩)⟩
        · exact ⟨hα, by rw [mul_pow, hα, hμ3 hζ₂3, mul_one],
            (quad_eq_zero_iff_div_thirdRoot hq (ne_zero_of_pow_sqrtCard_add_one_eq_one hα)).mpr
              (Or.inr ⟨by omega, ζ₂, hζ₂3, hζ₂_ne1, rfl⟩)⟩
    obtain ⟨ω, hω⟩ := exists_generator_units (F := F)
    obtain ⟨_, _, _, _, hζ_ne, _, _⟩ :=
      thirdRoots_eq_set_of_sqrtCard_mod_three_ne_zero hq (by omega) hω
    have hset : {p : F × F | p.1 ^ (sqrtCard F + 1) = 1 ∧ p.2 ^ (sqrtCard F + 1) = 1 ∧
        p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0} =
        {p : F × F | (p.1 ∈ {x : F | x ^ (sqrtCard F + 1) = 1} ∧
            p.2 = p.1 * ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F)) ∨
          (p.1 ∈ {x : F | x ^ (sqrtCard F + 1) = 1} ∧
            p.2 = p.1 * ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F))} := by
      ext ⟨α, β⟩; simp only [Set.mem_ofPred_eq]; rw [hgen hω, and_or_left]
    refine ⟨hgen, ?_⟩
    rw [hset, ncard_union_mul_pair hζ_ne (fun h0 ↦ ne_zero_of_pow_sqrtCard_add_one_eq_one h0 rfl),
      ncard_pow_sqrtCard_add_one_eq_one hq, two_mul]

private lemma ncard_pow_sqrtCard_add_one_eq_of_mem_halfSubfield (hq : IsSquare (Fintype.card F))
    {ζ : F} (hζ : ζ ∈ halfSubfield hq) (hζ0 : ζ ≠ 0) :
    {α : F | α ^ (sqrtCard F + 1) = ζ}.ncard = sqrtCard F + 1 := by
  obtain ⟨α₀, hα₀⟩ := exists_pow_sqrtCard_add_one_eq_of_mem_halfSubfield hq hζ
  have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ hζ0 (by rw [← hα₀, h0, zero_pow (by omega)])
  rw [show {α : F | α ^ (sqrtCard F + 1) = ζ}.ncard = {u : F | u ^ (sqrtCard F + 1) = 1}.ncard from
    Set.ncard_congr (fun α _ ↦ α / α₀)
      (fun α hα ↦ by simp only [Set.mem_ofPred_eq] at hα ⊢; rw [div_pow, hα, hα₀, div_self hζ0])
      (fun _ _ _ _ heq ↦ (div_left_inj₀ hα₀_ne).mp heq)
      (fun u hu ↦ ⟨u * α₀, by simp only [Set.mem_ofPred_eq] at hu ⊢; rw [mul_pow, hu, hα₀, one_mul],
        mul_div_cancel_right₀ u hα₀_ne⟩), ncard_pow_sqrtCard_add_one_eq_one hq]

/-- Pair characterization and exact counts for `α ^ √q * β = 1` with `α² + αβ + β² = 0`. -/
theorem pair_conj_quad_eq_zero_ncard (hq : IsSquare (Fintype.card F)) :
    (sqrtCard F % 3 = 0 →
      (∀ α β : F, α ^ sqrtCard F * β = 1 →
        (α ^ 2 + α * β + β ^ 2 = 0 ↔ α = β ∧ α ^ (sqrtCard F + 1) = 1)) ∧
      {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧
        p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0}.ncard = sqrtCard F + 1) ∧
    (sqrtCard F % 3 = 2 →
      {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0} = ∅ ∧
      {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0}.ncard = 0) ∧
    (sqrtCard F % 3 = 1 →
      (∀ {ω : Fˣ}, (∀ u : Fˣ, u ∈ Subgroup.zpowers ω) → ∀ α β : F,
        (α ^ sqrtCard F * β = 1 ∧ α ^ 2 + α * β + β ^ 2 = 0) ↔
          (α ^ (sqrtCard F + 1) = (((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F))⁻¹ ∧
              β = α * ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F)) ∨
            (α ^ (sqrtCard F + 1) = (((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F))⁻¹ ∧
              β = α * ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F))) ∧
      {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧
        p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0}.ncard = 2 * (sqrtCard F + 1)) := by
  refine ⟨fun hmod0 ↦ ?_, fun hmod2 ↦ ?_, fun hmod1 ↦ ?_⟩
  · have hiff : ∀ α β : F, α ^ sqrtCard F * β = 1 →
        (α ^ 2 + α * β + β ^ 2 = 0 ↔ α = β ∧ α ^ (sqrtCard F + 1) = 1) := fun α β hconj ↦ by
      rw [quad_eq_zero_iff_div_thirdRoot hq (pow_sqrtCard_mul_eq_one_iff_eq_inv.mp hconj).1]
      simp only [hmod0, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      exact ⟨fun h ↦ ⟨h.symm, by rw [pow_succ, ← h]; exact h ▸ hconj⟩, fun ⟨h, _⟩ ↦ h.symm⟩
    have hset : {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0} =
        {p : F × F | p.1 ∈ {x : F | x ^ (sqrtCard F + 1) = 1} ∧ p.2 = p.1 * 1} := by
      ext ⟨α, β⟩; simp only [Set.mem_ofPred_eq, mul_one]
      refine ⟨fun ⟨hc, hq0⟩ ↦ ⟨((hiff α β hc).mp hq0).2, ((hiff α β hc).mp hq0).1.symm⟩, ?_⟩
      rintro ⟨hβ, rfl⟩
      exact ⟨by rw [← pow_succ]; exact hβ, (hiff β β (by rw [← pow_succ]; exact hβ)).mpr ⟨rfl, hβ⟩⟩
    exact ⟨hiff, by rw [hset, ncard_fiber_mul, ncard_pow_sqrtCard_add_one_eq_one hq]⟩
  · have hμ3 : ¬ ({ζ : F | ζ ^ 3 = 1} ⊆ (halfSubfield hq : Set F)) := by
      rw [(thirdRoots_subset_iff_sqrtCard_mod_three hq (by omega)).2.2]; omega
    have hset :
        {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨α, β⟩ ⟨hconj, hq0⟩
      have hα0 := (pow_sqrtCard_mul_eq_one_iff_eq_inv.mp hconj).1
      rcases (quad_eq_zero_iff_div_thirdRoot hq hα0).mp hq0 with ⟨_, _⟩ | ⟨_, ζ, hζ3, hζ1, hβα⟩
      · omega
      · dsimp at hconj hβα
        have hpow1 : α ^ (sqrtCard F + 1) * ζ = 1 := by
          rw [pow_succ, mul_assoc, ← hβα]; exact hconj
        have hζ_mem : ζ ∈ halfSubfield hq := by
          rw [eq_inv_of_mul_eq_one_right hpow1]
          exact Subfield.inv_mem _ (pow_sqrtCard_add_one_mem_halfSubfield hq α)
        exact hμ3 (mem_thirdRoots_of_mem_set hq (by omega) hζ3 hζ1
          (Subfield.one_mem _) hζ_mem (Subfield.pow_mem _ hζ_mem 2))
    exact ⟨hset, by rw [hset, Set.ncard_empty]⟩
  · have hμ3 := (thirdRoots_subset_iff_sqrtCard_mod_three hq (by omega)).2.1.mpr hmod1
    have hgen : ∀ {ω : Fˣ}, (∀ u : Fˣ, u ∈ Subgroup.zpowers ω) → ∀ α β : F,
        (α ^ sqrtCard F * β = 1 ∧ α ^ 2 + α * β + β ^ 2 = 0) ↔
          (α ^ (sqrtCard F + 1) = (((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F))⁻¹ ∧
              β = α * ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F)) ∨
            (α ^ (sqrtCard F + 1) = (((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F))⁻¹ ∧
              β = α * ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F)) := fun {ω} hω α β ↦ by
      obtain ⟨_, _, hζ₁_ne1, hζ₂_ne1, _, hset3, _⟩ :=
        thirdRoots_eq_set_of_sqrtCard_mod_three_ne_zero hq (by omega) hω
      let ζ₁ : F := ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F)
      let ζ₂ : F := ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F)
      have hζ₁3 : ζ₁ ^ 3 = 1 := by
        rw [← Set.mem_ofPred_eq (p := fun x : F ↦ x ^ 3 = 1), hset3]; simp [ζ₁]
      have hζ₂3 : ζ₂ ^ 3 = 1 := by
        rw [← Set.mem_ofPred_eq (p := fun x : F ↦ x ^ 3 = 1), hset3]; simp [ζ₂]
      refine ⟨fun ⟨hconj, hq0⟩ ↦ ?_, ?_⟩
      · have hα0 := (pow_sqrtCard_mul_eq_one_iff_eq_inv.mp hconj).1
        rcases (quad_eq_zero_iff_div_thirdRoot hq hα0).mp hq0 with ⟨_, _⟩ | ⟨_, ζ, hζ3, hζ1, rfl⟩
        · omega
        · have hinv : α ^ (sqrtCard F + 1) = ζ⁻¹ :=
            eq_inv_of_mul_eq_one_left (by rw [pow_succ, mul_assoc]; exact hconj)
          rcases (hset3 ▸ hζ3 : ζ ∈ ({1, ζ₁, ζ₂} : Set F)) with rfl | rfl | rfl
          exacts [absurd rfl hζ1, Or.inl ⟨hinv, rfl⟩, Or.inr ⟨hinv, rfl⟩]
      · rintro (⟨hpow, rfl⟩ | ⟨hpow, rfl⟩)
        · have hζ₁0 := (hμ3 hζ₁3).2
          exact ⟨by rw [← mul_assoc, ← pow_succ, hpow, inv_mul_cancel₀ hζ₁0],
            (quad_eq_zero_iff_div_thirdRoot hq (fun h0 ↦ inv_ne_zero hζ₁0
              (by rw [h0, zero_pow (by omega)] at hpow; exact hpow.symm))).mpr
                (Or.inr ⟨by omega, ζ₁, hζ₁3, hζ₁_ne1, rfl⟩)⟩
        · have hζ₂0 := (hμ3 hζ₂3).2
          exact ⟨by rw [← mul_assoc, ← pow_succ, hpow, inv_mul_cancel₀ hζ₂0],
            (quad_eq_zero_iff_div_thirdRoot hq (fun h0 ↦ inv_ne_zero hζ₂0
              (by rw [h0, zero_pow (by omega)] at hpow; exact hpow.symm))).mpr
                (Or.inr ⟨by omega, ζ₂, hζ₂3, hζ₂_ne1, rfl⟩)⟩
    obtain ⟨ω, hω⟩ := exists_generator_units (F := F)
    obtain ⟨_, _, _, _, hζ_ne, hset3, _⟩ :=
      thirdRoots_eq_set_of_sqrtCard_mod_three_ne_zero hq (by omega) hω
    let ζ₁ : F := ((ω ^ ((Fintype.card F - 1) / 3) : Fˣ) : F)
    let ζ₂ : F := ((ω ^ (2 * ((Fintype.card F - 1) / 3)) : Fˣ) : F)
    have hζ₁3 : ζ₁ ∈ {x : F | x ^ 3 = 1} := by rw [hset3]; simp [ζ₁]
    have hζ₂3 : ζ₂ ∈ {x : F | x ^ 3 = 1} := by rw [hset3]; simp [ζ₂]
    obtain ⟨hζ₁_mem, hζ₁0⟩ := hμ3 hζ₁3
    obtain ⟨hζ₂_mem, hζ₂0⟩ := hμ3 hζ₂3
    refine ⟨hgen, ?_⟩
    have hset : {p : F × F | p.1 ^ sqrtCard F * p.2 = 1 ∧ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0} =
        {p : F × F | (p.1 ∈ {α : F | α ^ (sqrtCard F + 1) = ζ₁⁻¹} ∧ p.2 = p.1 * ζ₁) ∨
          (p.1 ∈ {α : F | α ^ (sqrtCard F + 1) = ζ₂⁻¹} ∧ p.2 = p.1 * ζ₂)} := by
      ext ⟨α, β⟩; exact hgen hω α β
    rw [hset, ncard_union_mul_pair hζ_ne (fun h0 ↦ inv_ne_zero hζ₁0
        (by rw [Set.mem_ofPred_eq, zero_pow (by omega)] at h0; exact h0.symm)),
      ncard_pow_sqrtCard_add_one_eq_of_mem_halfSubfield hq (Subfield.inv_mem _ hζ₁_mem)
        (inv_ne_zero hζ₁0),
      ncard_pow_sqrtCard_add_one_eq_of_mem_halfSubfield hq (Subfield.inv_mem _ hζ₂_mem)
        (inv_ne_zero hζ₂0), two_mul]

/-- Set `S₁` of root triples `(α, β, γ) ∈ μ_{√q + 1}³` of `charCubic hq c` for some `c ≠ 0`. -/
def rootTripleSetS1 (hq : IsSquare (Fintype.card F)) : Set (F × F × F) :=
  {t | t.1 ^ (sqrtCard F + 1) = 1 ∧ t.2.1 ^ (sqrtCard F + 1) = 1 ∧
    t.2.2 ^ (sqrtCard F + 1) = 1 ∧ ∃ c : F, c ≠ 0 ∧ IsCharCubicRootTriple hq c t.1 t.2.1 t.2.2}

/-- Definitional unfolding of `rootTripleSetS1`. -/
theorem rootTripleSetS1_def (hq : IsSquare (Fintype.card F)) :
    rootTripleSetS1 hq = {t : F × F × F | t.1 ^ (sqrtCard F + 1) = 1 ∧
      t.2.1 ^ (sqrtCard F + 1) = 1 ∧ t.2.2 ^ (sqrtCard F + 1) = 1 ∧
      ∃ c : F, c ≠ 0 ∧ IsCharCubicRootTriple hq c t.1 t.2.1 t.2.2} := by rfl

/-- Membership characterization for `rootTripleSetS1`. -/
@[simp, grind =]
theorem mem_rootTripleSetS1 (hq : IsSquare (Fintype.card F)) {t : F × F × F} :
    t ∈ rootTripleSetS1 hq ↔ t.1 ^ (sqrtCard F + 1) = 1 ∧ t.2.1 ^ (sqrtCard F + 1) = 1 ∧
      t.2.2 ^ (sqrtCard F + 1) = 1 ∧
      ∃ c : F, c ≠ 0 ∧ IsCharCubicRootTriple hq c t.1 t.2.1 t.2.2 := by rfl

/-- Generic subset `S₂` of root triples `(α, β, γ) ∈ μ_{√q + 1}³`. -/
def rootTripleSetS2 (_hq : IsSquare (Fintype.card F)) : Set (F × F × F) :=
  {t | t.1 ^ (sqrtCard F + 1) = 1 ∧ t.2.1 ^ (sqrtCard F + 1) = 1 ∧
    t.2.2 ^ (sqrtCard F + 1) = 1 ∧ t.1 + t.2.1 ≠ 1 ∧ t.1 ^ 2 + t.1 * t.2.1 + t.2.1 ^ 2 ≠ 0 ∧
    t.2.2 = (t.1 + t.2.1 - t.1 * t.2.1) / (t.1 + t.2.1 - 1)}

/-- Definitional unfolding of `rootTripleSetS2`. -/
theorem rootTripleSetS2_def (hq : IsSquare (Fintype.card F)) :
    rootTripleSetS2 hq = {t : F × F × F | t.1 ^ (sqrtCard F + 1) = 1 ∧
      t.2.1 ^ (sqrtCard F + 1) = 1 ∧ t.2.2 ^ (sqrtCard F + 1) = 1 ∧ t.1 + t.2.1 ≠ 1 ∧
      t.1 ^ 2 + t.1 * t.2.1 + t.2.1 ^ 2 ≠ 0 ∧
      t.2.2 = (t.1 + t.2.1 - t.1 * t.2.1) / (t.1 + t.2.1 - 1)} := by rfl

/-- Membership characterization for `rootTripleSetS2`. -/
@[simp, grind =]
theorem mem_rootTripleSetS2 (hq : IsSquare (Fintype.card F)) {t : F × F × F} :
    t ∈ rootTripleSetS2 hq ↔ t.1 ^ (sqrtCard F + 1) = 1 ∧ t.2.1 ^ (sqrtCard F + 1) = 1 ∧
      t.2.2 ^ (sqrtCard F + 1) = 1 ∧ t.1 + t.2.1 ≠ 1 ∧ t.1 ^ 2 + t.1 * t.2.1 + t.2.1 ^ 2 ≠ 0 ∧
      t.2.2 = (t.1 + t.2.1 - t.1 * t.2.1) / (t.1 + t.2.1 - 1) := by rfl

/-- Degenerate subset `S₃` of root triples `(α, β, γ) ∈ μ_{√q + 1}³` with `α + β = 1, γ ≠ -1`. -/
def rootTripleSetS3 (_hq : IsSquare (Fintype.card F)) : Set (F × F × F) :=
  {t | t.1 ^ (sqrtCard F + 1) = 1 ∧ t.2.1 ^ (sqrtCard F + 1) = 1 ∧
    t.2.2 ^ (sqrtCard F + 1) = 1 ∧ t.1 + t.2.1 = 1 ∧ t.2.2 ≠ -1}

/-- Definitional unfolding of `rootTripleSetS3`. -/
theorem rootTripleSetS3_def (hq : IsSquare (Fintype.card F)) :
    rootTripleSetS3 hq = {t : F × F × F | t.1 ^ (sqrtCard F + 1) = 1 ∧
      t.2.1 ^ (sqrtCard F + 1) = 1 ∧ t.2.2 ^ (sqrtCard F + 1) = 1 ∧
      t.1 + t.2.1 = 1 ∧ t.2.2 ≠ -1} := by rfl

/-- Membership characterization for `rootTripleSetS3`. -/
@[simp, grind =]
theorem mem_rootTripleSetS3 (hq : IsSquare (Fintype.card F)) {t : F × F × F} :
    t ∈ rootTripleSetS3 hq ↔ t.1 ^ (sqrtCard F + 1) = 1 ∧ t.2.1 ^ (sqrtCard F + 1) = 1 ∧
      t.2.2 ^ (sqrtCard F + 1) = 1 ∧ t.1 + t.2.1 = 1 ∧ t.2.2 ≠ -1 := by rfl

/-- The subsets `rootTripleSetS2 hq` and `rootTripleSetS3 hq` are disjoint. -/
theorem disjoint_rootTripleSetS2_rootTripleSetS3 (hq : IsSquare (Fintype.card F)) :
    Disjoint (rootTripleSetS2 hq) (rootTripleSetS3 hq) :=
  Set.disjoint_left.mpr fun _ ht2 ht3 ↦ ht2.2.2.2.1 ht3.2.2.2.1

/-- Partition of `rootTripleSetS1 hq`: `S₁ = S₂ ∪ S₃`. -/
theorem rootTripleSetS1_eq_union (hq : IsSquare (Fintype.card F)) :
    rootTripleSetS1 hq = rootTripleSetS2 hq ∪ rootTripleSetS3 hq := by
  ext ⟨α, β, γ⟩
  simp only [Set.mem_union, mem_rootTripleSetS1, mem_rootTripleSetS2, mem_rootTripleSetS3]
  refine ⟨fun ⟨hα, hβ, hγ, c, hc, htr⟩ ↦ ?_, ?_⟩
  · by_cases hsum : α + β = 1
    · exact Or.inr ⟨hα, hβ, hγ, hsum,
        ((isCharCubicRootTriple_of_unitNorm_pair_add_eq_one hq hα hβ hsum).2 hc htr).2.1⟩
    · obtain ⟨hquad, _, hγ_eq, _⟩ :=
        eq_of_isCharCubicRootTriple_of_unitNorm_pair_ne_one hq hα hβ hc htr hsum
      exact Or.inl ⟨hα, hβ, hγ, hsum, hquad, hγ_eq⟩
  · rintro (⟨hα, hβ, hγ, hsum, hquad, rfl⟩ | ⟨hα, hβ, hγ, hsum, hγ_ne⟩)
    · obtain ⟨hc0, _, htr⟩ := isCharCubicRootTriple_of_unitNorm_pair_ne_one hq hα hβ hsum hquad
      exact ⟨hα, hβ, hγ, _, hc0, htr⟩
    · obtain ⟨_, hc0, htr⟩ :=
        (isCharCubicRootTriple_of_unitNorm_pair_add_eq_one hq hα hβ hsum).1 hγ hγ_ne
      exact ⟨hα, hβ, hγ, _, hc0, htr⟩

end PairEnumerationsAndPartition

end Papers.arxiv_2610_09672
