module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olle Torstensson, "Weighted Alternating
   Tree Automata", arXiv:2608.24262, https://arxiv.org/abs/2608.24262, DOI:
   https://doi.org/10.4204/EPTCS.451.20. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24262.Defs
public import Papers.arxiv_2608_24262.NormalForms
public import Papers.arxiv_2608_24262.Closure
public import Papers.arxiv_2608_24262.LocallyFiniteAux

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Localization and Idempotent Pumping for Theorem 4.1

This module proves Step 2A of the non-locally-finite direction of Theorem 4.1
(`thm:eq-iff-loc-fin`, Kostolányi–Mišún 2018, Theorem 7.1):

## Main definitions

- `LocPow`: the localization `K[a⁻¹]` of a commutative semiring `K` at the multiplicative
  submonoid `{a^n | n : ℕ}`, together with `locHom : K →+* LocPow K a` and `locInv`.
- `IdemSub`: the additively idempotent quotient semiring `e₀ * K` associated with an additive
  and multiplicative idempotent `e₀ : K` (`e₀ + e₀ = e₀`, `e₀ * e₀ = e₀`).

## Main results

- `not_pow_inj_of_idempotent_rec`: in an additively idempotent commutative semiring `I`, if
  `γ^n α ↦ x^(2^n)` and `u^i # v^j α ↦ x^(i * j)` are both WTA-recognizable, then `n ↦ x^n`
  is not injective (proved via idempotent walk-skeleton pumping, the pigeonhole monomial lemma,
  and the main-diagonal swap argument).
-/

public section

namespace Papers.arxiv_2608_24262

universe u v q

/-! ### Localization `K[a⁻¹]` -/

/-- Equivalence relation defining the localization `K[a⁻¹]`. -/
private def locSetoid (K : Type v) [CommSemiring K] (a : K) : Setoid (K × ℕ) where
  r p q := ∃ k : ℕ, a ^ (k + q.2) * p.1 = a ^ (k + p.2) * q.1
  iseqv :=
    { refl := fun _ ↦ ⟨0, rfl⟩
      symm := fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩
      trans := fun {p q r} ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦ by
        refine ⟨k₁ + k₂ + q.2, ?_⟩
        calc a ^ (k₁ + k₂ + q.2 + r.2) * p.1
            = a ^ (k₂ + r.2) * (a ^ (k₁ + q.2) * p.1) := by
                rw [← mul_assoc, ← pow_add]
                congr 2; omega
          _ = a ^ (k₂ + r.2) * (a ^ (k₁ + p.2) * q.1) := by rw [h₁]
          _ = a ^ (k₁ + p.2) * (a ^ (k₂ + r.2) * q.1) := by ac_rfl
          _ = a ^ (k₁ + p.2) * (a ^ (k₂ + q.2) * r.1) := by rw [h₂]
          _ = a ^ (k₁ + k₂ + q.2 + p.2) * r.1 := by
                rw [← mul_assoc, ← pow_add]
                congr 2; omega }

/-- The localization `K[a⁻¹]` of a commutative semiring `K` at the powers of `a : K`. -/
def LocPow (K : Type v) [CommSemiring K] (a : K) : Type v :=
  Quotient (locSetoid K a)

/-- Constructor `x / a^n` in `LocPow K a`. -/
def LocPow.mk {K : Type v} [CommSemiring K] {a : K} (x : K) (n : ℕ) : LocPow K a :=
  Quotient.mk (locSetoid K a) (x, n)

private lemma locPow_eq_iff {K : Type v} [CommSemiring K] {a : K} {x y : K} {n m : ℕ} :
    LocPow.mk (a := a) x n = LocPow.mk (a := a) y m ↔
      ∃ k : ℕ, a ^ (k + m) * x = a ^ (k + n) * y :=
  Quotient.eq (r := locSetoid K a)

/-- Addition on `LocPow K a`. -/
def LocPow.add {K : Type v} [CommSemiring K] {a : K} :
    LocPow K a → LocPow K a → LocPow K a :=
  @Quotient.lift₂ (K × ℕ) (K × ℕ) (LocPow K a) (locSetoid K a) (locSetoid K a)
    (fun p q ↦ LocPow.mk (a := a) (a ^ q.2 * p.1 + a ^ p.2 * q.1) (p.2 + q.2))
    (fun p₁ q₁ p₂ q₂ h₁ h₂ ↦ by
      rcases h₁ with ⟨k₁, h₁⟩
      rcases h₂ with ⟨k₂, h₂⟩
      apply Quotient.sound (s := locSetoid K a)
      refine ⟨k₁ + k₂, ?_⟩
      change a ^ (k₁ + k₂ + (p₂.2 + q₂.2)) * (a ^ q₁.2 * p₁.1 + a ^ p₁.2 * q₁.1) =
        a ^ (k₁ + k₂ + (p₁.2 + q₁.2)) * (a ^ q₂.2 * p₂.1 + a ^ p₂.2 * q₂.1)
      rw [mul_add, mul_add]
      congr 1
      · calc a ^ (k₁ + k₂ + (p₂.2 + q₂.2)) * (a ^ q₁.2 * p₁.1)
            = a ^ (k₂ + q₁.2 + q₂.2) * (a ^ (k₁ + p₂.2) * p₁.1) := by
                rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
                congr 2; omega
          _ = a ^ (k₂ + q₁.2 + q₂.2) * (a ^ (k₁ + p₁.2) * p₂.1) := by rw [h₁]
          _ = a ^ (k₁ + k₂ + (p₁.2 + q₁.2)) * (a ^ q₂.2 * p₂.1) := by
                rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
                congr 2; omega
      · calc a ^ (k₁ + k₂ + (p₂.2 + q₂.2)) * (a ^ p₁.2 * q₁.1)
            = a ^ (k₁ + p₁.2 + p₂.2) * (a ^ (k₂ + q₂.2) * q₁.1) := by
                rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
                congr 2; omega
          _ = a ^ (k₁ + p₁.2 + p₂.2) * (a ^ (k₂ + q₁.2) * q₂.1) := by rw [h₂]
          _ = a ^ (k₁ + k₂ + (p₁.2 + q₁.2)) * (a ^ p₂.2 * q₂.1) := by
                rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
                congr 2; omega)

/-- Multiplication on `LocPow K a`. -/
def LocPow.mul {K : Type v} [CommSemiring K] {a : K} :
    LocPow K a → LocPow K a → LocPow K a :=
  @Quotient.lift₂ (K × ℕ) (K × ℕ) (LocPow K a) (locSetoid K a) (locSetoid K a)
    (fun p q ↦ LocPow.mk (a := a) (p.1 * q.1) (p.2 + q.2))
    (fun p₁ q₁ p₂ q₂ h₁ h₂ ↦ by
      rcases h₁ with ⟨k₁, h₁⟩
      rcases h₂ with ⟨k₂, h₂⟩
      apply Quotient.sound (s := locSetoid K a)
      refine ⟨k₁ + k₂, ?_⟩
      change a ^ (k₁ + k₂ + (p₂.2 + q₂.2)) * (p₁.1 * q₁.1) =
        a ^ (k₁ + k₂ + (p₁.2 + q₁.2)) * (p₂.1 * q₂.1)
      calc a ^ (k₁ + k₂ + (p₂.2 + q₂.2)) * (p₁.1 * q₁.1)
          = (a ^ (k₁ + p₂.2) * p₁.1) * (a ^ (k₂ + q₂.2) * q₁.1) := by
              have hexp : k₁ + k₂ + (p₂.2 + q₂.2) = (k₁ + p₂.2) + (k₂ + q₂.2) := by omega
              rw [hexp, pow_add]; ring
        _ = (a ^ (k₁ + p₁.2) * p₂.1) * (a ^ (k₂ + q₁.2) * q₂.1) := by rw [h₁, h₂]
        _ = a ^ (k₁ + k₂ + (p₁.2 + q₁.2)) * (p₂.1 * q₂.1) := by
              have hexp : k₁ + k₂ + (p₁.2 + q₁.2) = (k₁ + p₁.2) + (k₂ + q₁.2) := by omega
              rw [hexp, pow_add]; ring)

/-- Commutative semiring structure on `LocPow K a`. -/
instance instCommSemiringLocPow (K : Type v) [CommSemiring K] (a : K) :
    CommSemiring (LocPow K a) where
  zero := LocPow.mk 0 0
  one := LocPow.mk 1 0
  add := LocPow.add
  mul := LocPow.mul
  add_assoc := by
    intro x y z
    refine Quotient.inductionOn₃ x y z fun p q r ↦ ?_
    apply Quotient.sound (s := locSetoid K a)
    refine ⟨0, ?_⟩
    change a ^ (0 + (p.2 + (q.2 + r.2))) *
        (a ^ r.2 * (a ^ q.2 * p.1 + a ^ p.2 * q.1) + a ^ (p.2 + q.2) * r.1) =
      a ^ (0 + (p.2 + q.2 + r.2)) *
        (a ^ (q.2 + r.2) * p.1 + a ^ p.2 * (a ^ r.2 * q.1 + a ^ q.2 * r.1))
    have h1 : 0 + (p.2 + (q.2 + r.2)) = 0 + (p.2 + q.2 + r.2) := by omega
    rw [h1]
    congr 1
    simp only [mul_add, ← mul_assoc, ← pow_add, add_assoc]
    congr 1
    · congr 2; omega
    · congr 1
      · congr 2; omega
  zero_add x := by
    exact Quotient.inductionOn x fun _ ↦ Quotient.sound (s := locSetoid K a) ⟨0, by simp⟩
  add_zero x := by
    exact Quotient.inductionOn x fun _ ↦ Quotient.sound (s := locSetoid K a) ⟨0, by simp⟩
  nsmul := @nsmulRec (LocPow K a) ⟨LocPow.mk 0 0⟩ ⟨LocPow.add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm := by
    intro x y
    refine Quotient.inductionOn₂ x y fun p q ↦ ?_
    apply Quotient.sound (s := locSetoid K a)
    refine ⟨0, ?_⟩
    change a ^ (0 + (q.2 + p.2)) * (a ^ q.2 * p.1 + a ^ p.2 * q.1) =
      a ^ (0 + (p.2 + q.2)) * (a ^ p.2 * q.1 + a ^ q.2 * p.1)
    rw [Nat.add_comm q.2 p.2, add_comm (a ^ q.2 * p.1)]
  mul_assoc := by
    intro x y z
    refine Quotient.inductionOn₃ x y z fun p q r ↦ ?_
    apply Quotient.sound (s := locSetoid K a)
    refine ⟨0, ?_⟩
    change a ^ (0 + (p.2 + (q.2 + r.2))) * (p.1 * q.1 * r.1) =
      a ^ (0 + (p.2 + q.2 + r.2)) * (p.1 * (q.1 * r.1))
    rw [Nat.add_assoc p.2 q.2 r.2, mul_assoc]
  zero_mul x := by
    exact Quotient.inductionOn x fun _ ↦ Quotient.sound (s := locSetoid K a) ⟨0, by simp⟩
  mul_zero x := by
    exact Quotient.inductionOn x fun _ ↦ Quotient.sound (s := locSetoid K a) ⟨0, by simp⟩
  one_mul x := by
    exact Quotient.inductionOn x fun _ ↦ Quotient.sound (s := locSetoid K a) ⟨0, by simp⟩
  mul_one x := by
    exact Quotient.inductionOn x fun _ ↦ Quotient.sound (s := locSetoid K a) ⟨0, by simp⟩
  left_distrib := by
    intro x y z
    refine Quotient.inductionOn₃ x y z fun p q r ↦ ?_
    apply Quotient.sound (s := locSetoid K a)
    refine ⟨0, ?_⟩
    change a ^ (0 + (p.2 + q.2 + (p.2 + r.2))) * (p.1 * (a ^ r.2 * q.1 + a ^ q.2 * r.1)) =
      a ^ (0 + (p.2 + (q.2 + r.2))) *
        (a ^ (p.2 + r.2) * (p.1 * q.1) + a ^ (p.2 + q.2) * (p.1 * r.1))
    simp only [mul_add]
    congr 1
    · have hp : a ^ (0 + (p.2 + q.2 + (p.2 + r.2))) * a ^ r.2 =
          a ^ (0 + (p.2 + (q.2 + r.2))) * a ^ (p.2 + r.2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc a ^ (0 + (p.2 + q.2 + (p.2 + r.2))) * (p.1 * (a ^ r.2 * q.1))
          = (a ^ (0 + (p.2 + q.2 + (p.2 + r.2))) * a ^ r.2) * (p.1 * q.1) := by ring
        _ = (a ^ (0 + (p.2 + (q.2 + r.2))) * a ^ (p.2 + r.2)) * (p.1 * q.1) := by rw [hp]
        _ = a ^ (0 + (p.2 + (q.2 + r.2))) * (a ^ (p.2 + r.2) * (p.1 * q.1)) := by ring
    · have hp : a ^ (0 + (p.2 + q.2 + (p.2 + r.2))) * a ^ q.2 =
          a ^ (0 + (p.2 + (q.2 + r.2))) * a ^ (p.2 + q.2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc a ^ (0 + (p.2 + q.2 + (p.2 + r.2))) * (p.1 * (a ^ q.2 * r.1))
          = (a ^ (0 + (p.2 + q.2 + (p.2 + r.2))) * a ^ q.2) * (p.1 * r.1) := by ring
        _ = (a ^ (0 + (p.2 + (q.2 + r.2))) * a ^ (p.2 + q.2)) * (p.1 * r.1) := by rw [hp]
        _ = a ^ (0 + (p.2 + (q.2 + r.2))) * (a ^ (p.2 + q.2) * (p.1 * r.1)) := by ring
  right_distrib := by
    intro x y z
    refine Quotient.inductionOn₃ x y z fun p q r ↦ ?_
    apply Quotient.sound (s := locSetoid K a)
    refine ⟨0, ?_⟩
    change a ^ (0 + (p.2 + r.2 + (q.2 + r.2))) * ((a ^ q.2 * p.1 + a ^ p.2 * q.1) * r.1) =
      a ^ (0 + (p.2 + q.2 + r.2)) * (a ^ (q.2 + r.2) * (p.1 * r.1) + a ^ (p.2 + r.2) * (q.1 * r.1))
    simp only [add_mul, mul_add]
    congr 1
    · have hp : a ^ (0 + (p.2 + r.2 + (q.2 + r.2))) * a ^ q.2 =
          a ^ (0 + (p.2 + q.2 + r.2)) * a ^ (q.2 + r.2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc a ^ (0 + (p.2 + r.2 + (q.2 + r.2))) * (a ^ q.2 * p.1 * r.1)
          = (a ^ (0 + (p.2 + r.2 + (q.2 + r.2))) * a ^ q.2) * (p.1 * r.1) := by ring
        _ = (a ^ (0 + (p.2 + q.2 + r.2)) * a ^ (q.2 + r.2)) * (p.1 * r.1) := by rw [hp]
        _ = a ^ (0 + (p.2 + q.2 + r.2)) * (a ^ (q.2 + r.2) * (p.1 * r.1)) := by ring
    · have hp : a ^ (0 + (p.2 + r.2 + (q.2 + r.2))) * a ^ p.2 =
          a ^ (0 + (p.2 + q.2 + r.2)) * a ^ (p.2 + r.2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc a ^ (0 + (p.2 + r.2 + (q.2 + r.2))) * (a ^ p.2 * q.1 * r.1)
          = (a ^ (0 + (p.2 + r.2 + (q.2 + r.2))) * a ^ p.2) * (q.1 * r.1) := by ring
        _ = (a ^ (0 + (p.2 + q.2 + r.2)) * a ^ (p.2 + r.2)) * (q.1 * r.1) := by rw [hp]
        _ = a ^ (0 + (p.2 + q.2 + r.2)) * (a ^ (p.2 + r.2) * (q.1 * r.1)) := by ring
  mul_comm := by
    intro x y
    refine Quotient.inductionOn₂ x y fun p q ↦ ?_
    apply Quotient.sound (s := locSetoid K a)
    refine ⟨0, ?_⟩
    change a ^ (0 + (q.2 + p.2)) * (p.1 * q.1) = a ^ (0 + (p.2 + q.2)) * (q.1 * p.1)
    rw [Nat.add_comm q.2 p.2, mul_comm p.1 q.1]

/-- Canonical semiring homomorphism `K →+* LocPow K a`. -/
def locHom {K : Type v} [CommSemiring K] (a : K) : K →+* LocPow K a where
  toFun x := LocPow.mk x 0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' x y := by
    apply Quotient.sound (s := locSetoid K a)
    refine ⟨0, ?_⟩
    simp

/-- The multiplicative inverse `a⁻¹` in `LocPow K a`. -/
def locInv {K : Type v} [CommSemiring K] (a : K) : LocPow K a :=
  LocPow.mk 1 1

/-- `locHom a * locInv a = 1`. -/
theorem locHom_mul_locInv {K : Type v} [CommSemiring K] (a : K) :
    locHom a a * locInv a = 1 := by
  apply Quotient.sound (s := locSetoid K a)
  refine ⟨0, ?_⟩
  simp

/-- If `n ↦ a ^ n` is injective in `K`, then `n ↦ (locHom a a) ^ n` is injective in `LocPow K a`. -/
theorem locHom_pow_injective {K : Type v} [CommSemiring K] {a : K}
    (hinj : Function.Injective (fun n : ℕ ↦ a ^ n)) :
    Function.Injective (fun n : ℕ ↦ (locHom a a) ^ n) := by
  intro m n h
  change (locHom a a) ^ m = (locHom a a) ^ n at h
  rw [← map_pow, ← map_pow] at h
  change LocPow.mk (a ^ m) 0 = LocPow.mk (a ^ n) 0 at h
  rcases locPow_eq_iff.mp h with ⟨k, hk⟩
  simp only [Nat.add_zero, ← pow_add] at hk
  have hkm := hinj hk
  omega

/-! ### Additively idempotent quotient `e₀ * K` -/

/-- The additively idempotent semiring `e₀ * K` determined by an element `e₀` with
`e₀ + e₀ = e₀` and `e₀ * e₀ = e₀`. -/
@[ext]
structure IdemSub {K : Type v} [CommSemiring K] (e₀ : K) where
  /-- Underlying element of `K`. -/
  val : K
  /-- Absorption by `e₀`. -/
  mul_eq : e₀ * val = val

/-- Commutative semiring structure on `IdemSub e₀` with `1 = e₀`. -/
@[instance_reducible]
def instCommSemiringIdemSub {K : Type v} [CommSemiring K] {e₀ : K}
    (he_mul : e₀ * e₀ = e₀) : CommSemiring (IdemSub e₀) where
  zero := ⟨0, mul_zero e₀⟩
  one := ⟨e₀, he_mul⟩
  add x y := ⟨x.val + y.val, by rw [mul_add, x.mul_eq, y.mul_eq]⟩
  mul x y := ⟨x.val * y.val, by rw [← mul_assoc, x.mul_eq]⟩
  add_assoc x y z := IdemSub.ext (add_assoc x.val y.val z.val)
  zero_add x := IdemSub.ext (zero_add x.val)
  add_zero x := IdemSub.ext (add_zero x.val)
  nsmul := @nsmulRec (IdemSub e₀) ⟨⟨0, mul_zero e₀⟩⟩
    ⟨fun x y ↦ ⟨x.val + y.val, by rw [mul_add, x.mul_eq, y.mul_eq]⟩⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm x y := IdemSub.ext (add_comm x.val y.val)
  mul_assoc x y z := IdemSub.ext (mul_assoc x.val y.val z.val)
  zero_mul x := IdemSub.ext (zero_mul x.val)
  mul_zero x := IdemSub.ext (mul_zero x.val)
  one_mul x := IdemSub.ext x.mul_eq
  mul_one x := IdemSub.ext (by change x.val * e₀ = x.val; rw [mul_comm, x.mul_eq])
  left_distrib x y z := IdemSub.ext (mul_add x.val y.val z.val)
  right_distrib x y z := IdemSub.ext (add_mul x.val y.val z.val)
  mul_comm x y := IdemSub.ext (mul_comm x.val y.val)

/-- Canonical projection `K →+* IdemSub e₀`, `x ↦ e₀ * x`. -/
def idemProj {K : Type v} [CommSemiring K] {e₀ : K} (he_mul : e₀ * e₀ = e₀) :
    let _ := instCommSemiringIdemSub he_mul
    K →+* IdemSub e₀ :=
  let _ := instCommSemiringIdemSub he_mul
  { toFun := fun x ↦ ⟨e₀ * x, by rw [← mul_assoc, he_mul]⟩
    map_one' := IdemSub.ext (mul_one e₀)
    map_mul' := fun x y ↦ IdemSub.ext (by
      change e₀ * (x * y) = (e₀ * x) * (e₀ * y)
      calc e₀ * (x * y) = (e₀ * e₀) * (x * y) := by rw [he_mul]
        _ = (e₀ * x) * (e₀ * y) := by ring)
    map_zero' := IdemSub.ext (mul_zero e₀)
    map_add' := fun x y ↦ IdemSub.ext (mul_add e₀ x y) }

/-- Underlying element of `idemProj he_mul x`. -/
theorem idemProj_val {K : Type v} [CommSemiring K] {e₀ : K} (he_mul : e₀ * e₀ = e₀) (x : K) :
    (idemProj he_mul x).val = e₀ * x := by rfl

/-- Underlying element of a sum in `IdemSub e₀`. -/
theorem idemSub_add_val {K : Type v} [CommSemiring K] {e₀ : K} (he_mul : e₀ * e₀ = e₀)
    (x y : IdemSub e₀) :
    (@HAdd.hAdd _ _ _ (@instHAdd _ (instCommSemiringIdemSub he_mul).toAdd) x y).val =
      x.val + y.val := by rfl

/-- Underlying element of a product in `IdemSub e₀`. -/
theorem idemSub_mul_val {K : Type v} [CommSemiring K] {e₀ : K} (he_mul : e₀ * e₀ = e₀)
    (x y : IdemSub e₀) :
    (@HMul.hMul _ _ _ (@instHMul _ (instCommSemiringIdemSub he_mul).toMul) x y).val =
      x.val * y.val := by rfl

/-- Underlying element of a natural cast in `IdemSub e₀`. -/
theorem idemSub_natCast_val {K : Type v} [CommSemiring K] {e₀ : K} (he_mul : e₀ * e₀ = e₀)
    (n : ℕ) :
    (@Nat.cast (IdemSub e₀) (instCommSemiringIdemSub he_mul).toNatCast n).val = e₀ * (n : K) := by
  let _ := instCommSemiringIdemSub he_mul
  induction n with
  | zero => change (0 : K) = e₀ * (0 : ℕ); simp
  | succ n ih =>
    change (n : IdemSub e₀).val + e₀ = e₀ * ((n + 1 : ℕ) : K)
    rw [ih, Nat.cast_succ, mul_add, mul_one]

/-- If `e₀ + e₀ = e₀`, then `IdemSub e₀` is additively idempotent. -/
theorem idemSub_add_self {K : Type v} [CommSemiring K] {e₀ : K}
    (he_add : e₀ + e₀ = e₀) (he_mul : e₀ * e₀ = e₀) (x : IdemSub e₀) :
    let _ := instCommSemiringIdemSub he_mul
    x + x = x := by
  let _ := instCommSemiringIdemSub he_mul
  apply IdemSub.ext; change x.val + x.val = x.val
  calc x.val + x.val = e₀ * x.val + e₀ * x.val := by rw [x.mul_eq]
    _ = (e₀ + e₀) * x.val := (add_mul e₀ e₀ x.val).symm
    _ = e₀ * x.val := by rw [he_add]
    _ = x.val := x.mul_eq

/-! ### Order properties of additively idempotent semirings -/

private lemma idem_le_trans {I : Type v} [CommSemiring I] {x y z : I}
    (h1 : x + y = y) (h2 : y + z = z) : x + z = z := by rw [← h2, ← add_assoc, h1]

private lemma idem_le_antisymm {I : Type v} [CommSemiring I] {x y : I}
    (h1 : x + y = y) (h2 : y + x = x) : x = y := by rw [← h2, add_comm, h1]

private lemma idem_add_le {I : Type v} [CommSemiring I] {x₁ x₂ y : I}
    (h1 : x₁ + y = y) (h2 : x₂ + y = y) : (x₁ + x₂) + y = y := by rw [add_assoc, h2, h1]

private lemma idem_mul_le_mul {I : Type v} [CommSemiring I] {x₁ x₂ y₁ y₂ : I}
    (h1 : x₁ + y₁ = y₁) (h2 : x₂ + y₂ = y₂) : x₁ * x₂ + y₁ * y₂ = y₁ * y₂ := by
  have hstep1 : x₁ * x₂ + x₁ * y₂ = x₁ * y₂ := by rw [← mul_add, h2]
  have hstep2 : x₁ * y₂ + y₁ * y₂ = y₁ * y₂ := by rw [← add_mul, h1]
  exact idem_le_trans hstep1 hstep2

private lemma idem_sum_le {I : Type v} [CommSemiring I] {ι : Type*} (s : Finset ι)
    (f : ι → I) (y : I) (hf : ∀ i ∈ s, f i + y = y) :
    (∑ i ∈ s, f i) + y = y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact idem_add_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma idem_single_le_sum {I : Type v} [CommSemiring I] (hidem : ∀ x : I, x + x = x)
    {ι : Type*} (s : Finset ι) (f : ι → I) {a : ι} (ha : a ∈ s) :
    f a + ∑ i ∈ s, f i = ∑ i ∈ s, f i := by
  classical
  rw [← Finset.add_sum_erase s f ha, ← add_assoc, hidem]

private lemma idem_prod_le_prod {I : Type v} [CommSemiring I] (hidem : ∀ x : I, x + x = x)
    {ι : Type*} (s : Finset ι) (f g : ι → I) (hfg : ∀ i ∈ s, f i + g i = g i) :
    (∏ i ∈ s, f i) + (∏ i ∈ s, g i) = ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hidem 1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact idem_mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))

/-! ### Idempotent walk-skeleton pumping -/

/-- Edge weight of a vertex-list walk `v₀ :: v₁ :: … :: v_n` in a matrix `M`. -/
private def walkWt {I : Type v} [CommSemiring I] {k : ℕ} (M : Matrix (Fin k) (Fin k) I) :
    List (Fin k) → I
  | [] => 1
  | [_] => 1
  | a :: b :: rest => M a b * walkWt M (b :: rest)

private lemma list_head_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : l₁.head h₁ = l₂.head h₂ := by
  subst h; rfl

private lemma list_getLast_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : l₁.getLast h₁ = l₂.getLast h₂ := by
  subst h; rfl

private lemma walkWt_append_cons {I : Type v} [CommSemiring I] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) I) (l₁ l₂ : List (Fin k)) (v : Fin k) :
    walkWt M (l₁ ++ v :: l₂) = walkWt M (l₁ ++ [v]) * walkWt M (v :: l₂) := by
  have hstep : ∀ x y zs, walkWt M (x :: y :: zs) = M x y * walkWt M (y :: zs) :=
    fun _ _ _ ↦ rfl
  induction l₁ with
  | nil => simp [walkWt]
  | cons a rest ih =>
    cases rest with
    | nil => simp [walkWt]
    | cons b rest' =>
      have h1 : (a :: b :: rest') ++ v :: l₂ = a :: b :: (rest' ++ v :: l₂) := rfl
      have h2 : (a :: b :: rest') ++ [v] = a :: b :: (rest' ++ [v]) := rfl
      have h3 : b :: (rest' ++ v :: l₂) = (b :: rest') ++ v :: l₂ := rfl
      have h4 : b :: (rest' ++ [v]) = (b :: rest') ++ [v] := rfl
      rw [h1, h2, hstep, hstep, h3, h4, ih, mul_assoc]

private lemma walkWt_splice_closed {I : Type v} [CommSemiring I] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) I) (l₁ mid l₂ : List (Fin k)) (v : Fin k) :
    walkWt M (l₁ ++ v :: mid ++ v :: l₂) =
      walkWt M (l₁ ++ v :: l₂) * walkWt M (v :: mid ++ [v]) := by
  rw [walkWt_append_cons M (l₁ ++ v :: mid) l₂ v, walkWt_append_cons M l₁ l₂ v,
    List.append_assoc, List.cons_append, walkWt_append_cons M l₁ (mid ++ [v]) v]
  ac_rfl

/-- A closed walk of length `1 ≤ L ≤ k` in `Fin k`, represented by its starting vertex `v`
and nonempty tail `mid` (the walk is `v :: mid`, ending at `v`, of edge-length `mid.length`). -/
private structure ShortCycle (k : ℕ) where
  lenPred : Fin k
  verts : Fin (lenPred.1 + 1) → Fin k
  deriving DecidableEq

private instance instFintypeShortCycle (k : ℕ) : Fintype (ShortCycle k) :=
  Fintype.ofEquiv ((lenPred : Fin k) × (Fin (lenPred.1 + 1) → Fin k))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun c ↦ ⟨c.lenPred, c.verts⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- The vertex list `v₀ :: v₁ :: … :: v_{L-1} :: [v₀]` of a `ShortCycle k`
(edge-length `L = lenPred + 1`). -/
private def ShortCycle.toList {k : ℕ} (c : ShortCycle k) : List (Fin k) :=
  (List.ofFn c.verts) ++ [c.verts 0]

private lemma ShortCycle.toList_length {k : ℕ} (c : ShortCycle k) :
    c.toList.length = c.lenPred.1 + 2 := by
  simp [ShortCycle.toList]

private def ShortCycle.edgeLen {k : ℕ} (c : ShortCycle k) : ℕ :=
  c.lenPred.1 + 1

private def ShortCycle.inSet {k : ℕ} (c : ShortCycle k) (V : Finset (Fin k)) : Prop :=
  ∀ i : Fin (c.lenPred.1 + 1), c.verts i ∈ V

private def ShortCycle.wt {I : Type v} [CommSemiring I] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) I) (c : ShortCycle k) : I :=
  walkWt M c.toList

/-- Splitting a list at index `i < l.length` into `l.take i ++ l[i] :: l.drop (i + 1)`. -/
private lemma list_split_at {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  have h1 : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
  have h2 : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [h2] at h1
  exact h1

/-- Splicing `c : ShortCycle k` into a walk `w` that visits `c.verts 0` increases length by
`c.edgeLen`, preserves start/end, keeps vertices inside `V`, and multiplies `walkWt` by `c.wt`. -/
private lemma splice_cycle_into_walk {I : Type v} [CommSemiring I] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) I) {V : Finset (Fin k)} {p q : Fin k}
    (w : List (Fin k)) (hw_ne : w ≠ []) (hw_head : w.head hw_ne = p)
    (hw_last : w.getLast hw_ne = q) (hw_V : w.toFinset = V)
    (c : ShortCycle k) (hcV : c.inSet V) :
    ∃ (w' : List (Fin k)) (hw'_ne : w' ≠ []),
      w'.length = w.length + c.edgeLen ∧
      w'.head hw'_ne = p ∧
      w'.getLast hw'_ne = q ∧
      w'.toFinset = V ∧
      walkWt M w' = walkWt M w * c.wt M := by
  classical
  have hv_mem : c.verts 0 ∈ w := by
    have h1 : c.verts 0 ∈ V := hcV 0
    rw [← hw_V, List.mem_toFinset] at h1
    exact h1
  rcases List.append_of_mem hv_mem with ⟨l₁, l₂, hw_eq⟩
  let mid : List (Fin k) := (List.ofFn c.verts).tail
  have hc_list : c.toList = c.verts 0 :: mid ++ [c.verts 0] := by
    dsimp only [ShortCycle.toList, mid]
    have hofFn : List.ofFn c.verts = c.verts 0 :: (List.ofFn c.verts).tail := by
      rw [List.ofFn_succ]
      rfl
    conv_lhs => rw [hofFn]
  let w' : List (Fin k) := l₁ ++ c.verts 0 :: mid ++ c.verts 0 :: l₂
  have hw'_ne : w' ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp [w'] at hlen
  refine ⟨w', hw'_ne, ?_, ?_, ?_, ?_, ?_⟩
  · have hlen_w : w.length = l₁.length + l₂.length + 1 := by
      rw [hw_eq]; simp; omega
    have hlen_mid : mid.length = c.lenPred.1 := by
      simp [mid]
    simp only [w', List.length_append, List.length_cons, hlen_mid, ShortCycle.edgeLen]
    omega
  · have h1 : w'.head hw'_ne = w.head hw_ne := by
      cases l₁ with
      | nil =>
        have hw1 : w = c.verts 0 :: l₂ := by simpa using hw_eq
        simp [w', hw1]
      | cons a l₁' =>
        have hw1 : w = a :: (l₁' ++ c.verts 0 :: l₂) := by simpa using hw_eq
        simp [w', hw1]
    exact h1.trans hw_head
  · have h1 : w'.getLast hw'_ne = w.getLast hw_ne := by
      have hne2 : (c.verts 0 :: l₂) ≠ [] := List.cons_ne_nil _ _
      have hA : w'.getLast hw'_ne = (c.verts 0 :: l₂).getLast hne2 :=
        List.getLast_append_of_ne_nil _ hne2
      have hB : w.getLast hw_ne = (c.verts 0 :: l₂).getLast hne2 :=
        (list_getLast_eq_of_eq hw_eq hw_ne (List.append_ne_nil_of_right_ne_nil l₁ hne2)).trans
          (List.getLast_append_of_ne_nil _ hne2)
      exact hA.trans hB.symm
    exact h1.trans hw_last
  · ext x
    rw [List.mem_toFinset, ← hw_V, List.mem_toFinset]
    constructor
    · intro hx
      simp only [w', List.mem_append, List.mem_cons] at hx
      rcases hx with (h1 | rfl | hmid) | (rfl | h2)
      · rw [hw_eq]; simp [h1]
      · exact hv_mem
      · have hx_ofFn : x ∈ List.ofFn c.verts := List.mem_of_mem_tail hmid
        rw [List.mem_ofFn] at hx_ofFn
        rcases hx_ofFn with ⟨i, rfl⟩
        have hV : c.verts i ∈ V := hcV i
        rw [← hw_V, List.mem_toFinset] at hV
        exact hV
      · exact hv_mem
      · rw [hw_eq]; simp [h2]
    · intro hx
      rw [hw_eq] at hx
      simp only [List.mem_append, List.mem_cons] at hx
      simp only [w', List.mem_append, List.mem_cons]
      rcases hx with h1 | rfl | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h2)
  · have hwt : walkWt M w' =
        walkWt M (l₁ ++ c.verts 0 :: l₂) * walkWt M (c.verts 0 :: mid ++ [c.verts 0]) :=
      walkWt_splice_closed M l₁ mid l₂ (c.verts 0)
    rw [hwt, ← hw_eq, ← hc_list]
    rfl

/-- Splicing a multiset of short cycles into a walk `w` visiting `V`. -/
private lemma splice_multiset_into_walk {I : Type v} [CommSemiring I] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) I) {V : Finset (Fin k)} {p q : Fin k}
    (cs : Multiset (ShortCycle k)) (hcs : ∀ c ∈ cs, c.inSet V)
    (w : List (Fin k)) (hw_ne : w ≠ []) (hw_head : w.head hw_ne = p)
    (hw_last : w.getLast hw_ne = q) (hw_V : w.toFinset = V) :
    ∃ (w' : List (Fin k)) (hw'_ne : w' ≠ []),
      w'.length = w.length + (cs.map ShortCycle.edgeLen).sum ∧
      w'.head hw'_ne = p ∧
      w'.getLast hw'_ne = q ∧
      w'.toFinset = V ∧
      walkWt M w' = walkWt M w * (cs.map (ShortCycle.wt M)).prod := by
  induction cs using Multiset.induction_on generalizing w with
  | empty =>
    exact ⟨w, hw_ne, by simp, hw_head, hw_last, hw_V, by simp⟩
  | cons c cs ih =>
    have hcV : c.inSet V := hcs c (Multiset.mem_cons_self c cs)
    have hcs' : ∀ c' ∈ cs, c'.inSet V := fun c' hc' ↦ hcs c' (Multiset.mem_cons_of_mem hc')
    rcases splice_cycle_into_walk M w hw_ne hw_head hw_last hw_V c hcV with
      ⟨w₁, hw₁_ne, hlen₁, hhead₁, hlast₁, hV₁, hwt₁⟩
    rcases ih hcs' w₁ hw₁_ne hhead₁ hlast₁ hV₁ with
      ⟨w₂, hw₂_ne, hlen₂, hhead₂, hlast₂, hV₂, hwt₂⟩
    refine ⟨w₂, hw₂_ne, ?_, hhead₂, hlast₂, hV₂, ?_⟩
    · simp only [Multiset.map_cons, Multiset.sum_cons]
      omega
    · simp only [Multiset.map_cons, Multiset.prod_cons, hwt₂, hwt₁, mul_assoc]

/-- Walk skeleton decomposition: every walk `w` with visited set `V` decomposes into a skeleton
walk `skel` of length `< (k + 3) * (k + 1)` with the same endpoints and visited set `V`, plus a
multiset of short cycles `cs` in `V`. -/
private lemma walk_skeleton_decomp {I : Type v} [CommSemiring I] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) I) {V : Finset (Fin k)} {p q : Fin k} :
    ∀ (L : ℕ) (w : List (Fin k)) (hw_ne : w ≠ []),
      w.length = L →
      w.head hw_ne = p →
      w.getLast hw_ne = q →
      w.toFinset = V →
      ∃ (skel : List (Fin k)) (hskel_ne : skel ≠ []) (cs : Multiset (ShortCycle k)),
        skel.length < (k + 3) * (k + 1) ∧
        skel.head hskel_ne = p ∧
        skel.getLast hskel_ne = q ∧
        skel.toFinset = V ∧
        (∀ c ∈ cs, c.inSet V) ∧
        w.length = skel.length + (cs.map ShortCycle.edgeLen).sum ∧
        walkWt M w = walkWt M skel * (cs.map (ShortCycle.wt M)).prod := by
  classical
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro w hw_ne hL hw_head hw_last hw_V
    by_cases hshort : w.length < (k + 3) * (k + 1)
    · exact ⟨w, hw_ne, 0, hshort, hw_head, hw_last, hw_V, by simp, by simp, by simp⟩
    · have hlong : (k + 3) * (k + 1) ≤ w.length := Nat.le_of_not_lt hshort
      -- Choose one index in `w` for each `v ∈ V`, plus endpoints `0` and `w.length - 1`.
      have hidx : ∀ v : {v : Fin k // v ∈ V}, ∃ idx : ℕ, ∃ h : idx < w.length, w[idx] = v.1 := by
        intro ⟨v, hv⟩
        rw [← hw_V, List.mem_toFinset] at hv
        exact List.mem_iff_getElem.mp hv
      choose idx hidx_lt hidx_eq using hidx
      let F : Finset ℕ :=
        insert 0 (insert (w.length - 1) (Finset.univ.image idx))
      have hF_card : F.card ≤ k + 2 := by
        have h1 : (Finset.univ.image idx).card ≤ Fintype.card {v : Fin k // v ∈ V} :=
          le_trans Finset.card_image_le (by simp)
        have h2 : Fintype.card {v : Fin k // v ∈ V} ≤ k := by
          simpa using Fintype.card_subtype_le (fun v : Fin k ↦ v ∈ V)
        have h3 : F.card ≤ (Finset.univ.image idx).card + 2 := by
          calc F.card ≤ (insert (w.length - 1) (Finset.univ.image idx)).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ ((Finset.univ.image idx).card + 1) + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = (Finset.univ.image idx).card + 2 := by omega
        omega
      -- Among the `k + 3` disjoint blocks `[b*(k+1), (b+1)*(k+1))`, one avoids `F`.
      have hblock : ∃ b : Fin (k + 3), ∀ r : Fin (k + 1), b.1 * (k + 1) + r.1 ∉ F := by
        by_contra hall
        push Not at hall
        choose r hr using hall
        have hinj : Function.Injective (fun b : Fin (k + 3) ↦ b.1 * (k + 1) + (r b).1) := by
          intro b₁ b₂ heq
          have hdiv := congrArg (fun n ↦ n / (k + 1)) heq
          have h1 : (b₁.1 * (k + 1) + (r b₁).1) / (k + 1) = b₁.1 := by
            rw [mul_comm _ (k + 1), Nat.mul_add_div (Nat.succ_pos k),
              Nat.div_eq_of_lt (r b₁).2, add_zero]
          have h2 : (b₂.1 * (k + 1) + (r b₂).1) / (k + 1) = b₂.1 := by
            rw [mul_comm _ (k + 1), Nat.mul_add_div (Nat.succ_pos k),
              Nat.div_eq_of_lt (r b₂).2, add_zero]
          exact Fin.ext (by rw [← h1, ← h2, hdiv])
        have hle : k + 3 ≤ F.card := by
          calc k + 3 = (Finset.univ : Finset (Fin (k + 3))).card := by simp
            _ = ((Finset.univ : Finset (Fin (k + 3))).image
                  (fun b ↦ b.1 * (k + 1) + (r b).1)).card :=
                (Finset.card_image_of_injective _ hinj).symm
            _ ≤ F.card := Finset.card_le_card fun n hn ↦ by
                rcases Finset.mem_image.mp hn with ⟨b, _, rfl⟩
                exact hr b
        omega
      rcases hblock with ⟨b, hb⟩
      have hblt : ∀ r : Fin (k + 1), b.1 * (k + 1) + r.1 < w.length := by
        intro r
        have h1 : b.1 * (k + 1) + r.1 < (b.1 + 1) * (k + 1) := by
          rw [Nat.add_mul, one_mul]; omega
        have h2 : (b.1 + 1) * (k + 1) ≤ (k + 3) * (k + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        exact lt_of_lt_of_le h1 (le_trans h2 hlong)
      -- By pigeonhole, two indices in block `b` carry the same vertex of `Fin k`.
      have hcard_lt : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
      rcases Fintype.exists_ne_map_eq_of_card_lt
        (fun r : Fin (k + 1) ↦ w[b.1 * (k + 1) + r.1]'(hblt r)) hcard_lt with
        ⟨r₁, r₂, hrne, hreq⟩
      have hord : ∃ r_a r_b : Fin (k + 1), r_a.1 < r_b.1 ∧
          w[b.1 * (k + 1) + r_a.1]'(hblt r_a) = w[b.1 * (k + 1) + r_b.1]'(hblt r_b) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrne) with hlt | hgt
        · exact ⟨r₁, r₂, hlt, hreq⟩
        · exact ⟨r₂, r₁, hgt, hreq.symm⟩
      rcases hord with ⟨r_a, r_b, hrab, hveq⟩
      let i : ℕ := b.1 * (k + 1) + r_a.1
      let j : ℕ := b.1 * (k + 1) + r_b.1
      have hi_lt : i < w.length := hblt r_a
      have hj_lt : j < w.length := hblt r_b
      have hij : i < j := by dsimp only [i, j]; omega
      have hji_le : j - i ≤ k := by dsimp only [i, j]; omega
      have hji_pos : 0 < j - i := by omega
      have hi_pos : 0 < i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        exact hb r_a (by change i ∈ F; rw [hi0]; exact Finset.mem_insert_self 0 _)
      have hj_lt_last : j < w.length - 1 := by
        by_contra hge
        have hjlast : j = w.length - 1 := by omega
        exact hb r_b (by
          change j ∈ F
          rw [hjlast]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      -- Decompose `w = l₁ ++ [v] ++ mid ++ [v] ++ l₂`.
      let v : Fin k := w[i]'hi_lt
      let l₁ : List (Fin k) := w.take i
      let mid : List (Fin k) := (w.drop (i + 1)).take (j - i - 1)
      let l₂ : List (Fin k) := w.drop (j + 1)
      have hw_split : w = l₁ ++ v :: mid ++ v :: l₂ := by
        have h1 := list_split_at w hi_lt
        have hdrop_len : j - i - 1 < (w.drop (i + 1)).length := by simp; omega
        have h2 := list_split_at (w.drop (i + 1)) hdrop_len
        have hget : (w.drop (i + 1))[j - i - 1]'hdrop_len = v := by
          rw [List.getElem_drop]
          have hidx_eq' : i + 1 + (j - i - 1) = j := by omega
          simp only [hidx_eq']
          exact hveq.symm
        have hdrop2 : (w.drop (i + 1)).drop (j - i - 1 + 1) = l₂ := by
          rw [List.drop_drop]
          dsimp only [l₂]
          congr 1; omega
        rw [hget, hdrop2] at h2
        rw [h2] at h1
        simpa [l₁, mid, List.append_assoc] using h1
      -- Build the peeled `ShortCycle k` of edge-length `j - i ∈ [1, k]`.
      let c : ShortCycle k :=
        { lenPred := ⟨j - i - 1, by omega⟩
          verts := fun t ↦ w[i + t.1]'(by have ht := t.2; dsimp only at ht; omega) }
      have hc_edge : c.edgeLen = j - i := by
        dsimp only [ShortCycle.edgeLen, c]; omega
      have hc_list : c.toList = v :: mid ++ [v] := by
        dsimp only [ShortCycle.toList]
        have hfirst : c.verts 0 = v := by
          dsimp only [c, v]; simp
        rw [hfirst]
        congr 1
        apply List.ext_getElem
        · simp [c, mid]; omega
        · intro t ht1 ht2
          cases t with
          | zero => simp [c, v]
          | succ t' =>
            simp only [List.getElem_ofFn, List.getElem_cons_succ, mid, List.getElem_take,
              List.getElem_drop, c]
            congr 1; omega
      have hc_inV : c.inSet V := by
        intro t
        rw [← hw_V, List.mem_toFinset]
        exact List.getElem_mem _
      -- Shortened walk `w' = l₁ ++ v :: l₂`.
      let w' : List (Fin k) := l₁ ++ v :: l₂
      have hw'_ne : w' ≠ [] := by
        intro h; have := congrArg List.length h; simp [w'] at this
      have hl₁_len : l₁.length = i := by simp [l₁]; omega
      have hl₂_len : l₂.length = w.length - (j + 1) := by simp [l₂]
      have hw'_len : w'.length = w.length - (j - i) := by
        simp only [w', List.length_append, List.length_cons, hl₁_len, hl₂_len]
        omega
      have hw'_head : w'.head hw'_ne = p := by
        rw [← hw_head]
        have hl₁_ne : l₁ ≠ [] := by
          intro h; have := congrArg List.length h; simp [hl₁_len] at this; omega
        have h1 : w'.head hw'_ne = l₁.head hl₁_ne := List.head_append_of_ne_nil hl₁_ne
        have h2 : w.head hw_ne = l₁.head hl₁_ne := by
          have hw_eq' : w = l₁ ++ (v :: mid ++ v :: l₂) := by
            rw [hw_split, List.append_assoc]
          exact (list_head_eq_of_eq hw_eq' hw_ne (List.append_ne_nil_of_left_ne_nil hl₁_ne _)).trans
            (List.head_append_of_ne_nil hl₁_ne)
        rw [h1, h2]
      have hw'_last : w'.getLast hw'_ne = q := by
        rw [← hw_last]
        have hl₂_ne : l₂ ≠ [] := by
          intro h; have := congrArg List.length h; simp [hl₂_len] at this; omega
        have h1 : w'.getLast hw'_ne = l₂.getLast hl₂_ne := by
          have hw'_eq' : w' = (l₁ ++ [v]) ++ l₂ := by simp [w']
          exact (list_getLast_eq_of_eq hw'_eq' hw'_ne
            (List.append_ne_nil_of_right_ne_nil _ hl₂_ne)).trans
            (List.getLast_append_of_ne_nil _ hl₂_ne)
        have h2 : w.getLast hw_ne = l₂.getLast hl₂_ne := by
          have hw_eq' : w = (l₁ ++ v :: mid ++ [v]) ++ l₂ := by
            rw [hw_split]; simp [List.append_assoc]
          exact (list_getLast_eq_of_eq hw_eq' hw_ne
            (List.append_ne_nil_of_right_ne_nil _ hl₂_ne)).trans
            (List.getLast_append_of_ne_nil _ hl₂_ne)
        rw [h1, h2]
      have hw'_V : w'.toFinset = V := by
        ext x
        rw [List.mem_toFinset]
        constructor
        · intro hx
          rw [← hw_V, List.mem_toFinset, hw_split]
          simp only [w', List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with h1 | rfl | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h2)
        · intro hx
          let t := idx ⟨x, hx⟩
          have ht_lt : t < w.length := hidx_lt ⟨x, hx⟩
          have ht_eq : w[t]'ht_lt = x := hidx_eq ⟨x, hx⟩
          have ht_not_in : ¬ (i ≤ t ∧ t ≤ j) := by
            rintro ⟨h1, h2⟩
            have hmemF : t ∈ F :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem idx (Finset.mem_univ _)))
            have hr_lt : t - b.1 * (k + 1) < k + 1 := by dsimp only [i, j] at h1 h2; omega
            have hteq : b.1 * (k + 1) + (t - b.1 * (k + 1)) = t := by dsimp only [i] at h1; omega
            exact hb ⟨t - b.1 * (k + 1), hr_lt⟩ (by simpa [hteq] using hmemF)
          by_cases hti : t < i
          · have hmem : w[t]'ht_lt ∈ l₁ := by
              rw [List.mem_iff_getElem]
              exact ⟨t, by rw [hl₁_len]; exact hti, by simp [l₁]⟩
            rw [ht_eq] at hmem
            simp [w', hmem]
          · have htj : j < t := by omega
            have hmem : w[t]'ht_lt ∈ l₂ := by
              rw [List.mem_iff_getElem]
              refine ⟨t - (j + 1), by rw [hl₂_len]; omega, ?_⟩
              simp only [l₂, List.getElem_drop]
              congr 1; omega
            rw [ht_eq] at hmem
            simp [w', hmem]
      have hwt_split : walkWt M w = walkWt M w' * c.wt M := by
        dsimp only [ShortCycle.wt]
        rw [hc_list]
        conv_lhs => rw [hw_split]
        exact walkWt_splice_closed M l₁ mid l₂ v
      have hw'_lt : w'.length < L := by rw [hw'_len, ← hL]; omega
      rcases ih w'.length hw'_lt w' hw'_ne rfl hw'_head hw'_last hw'_V with
        ⟨skel, hskel_ne, cs, hskel_short, hskel_head, hskel_last, hskel_V, hcs_V, hlen', hwt'⟩
      refine ⟨skel, hskel_ne, c ::ₘ cs, hskel_short, hskel_head, hskel_last, hskel_V, ?_, ?_, ?_⟩
      · intro c' hc'
        rcases Multiset.mem_cons.mp hc' with rfl | hmem
        · exact hc_inV
        · exact hcs_V c' hmem
      · simp only [Multiset.map_cons, Multiset.sum_cons, hc_edge]
        omega
      · simp only [Multiset.map_cons, Multiset.prod_cons, hwt_split, hwt']
        ac_rfl

/-- Matrix power entry `(M ^ n) p q` expressed as the sum of walk weights of length `n + 1`
from `p` to `q`. -/
private lemma matrix_pow_eq_sum_walks {I : Type v} [CommSemiring I] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) I) (n : ℕ) (p q : Fin k) :
    (M ^ n) p q =
      ∑ f ∈ (Finset.univ : Finset (Fin (n + 1) → Fin k)).filter
          (fun f ↦ f 0 = p ∧ f (Fin.last n) = q),
        walkWt M (List.ofFn f) := by
  classical
  induction n generalizing p with
  | zero =>
    rw [pow_zero]
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.one_apply_eq]
      rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ p)]
      · simp [walkWt]
      · intro f hf hne
        exfalso
        apply hne
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        exact (Finset.mem_filter.mp hf).2.1
      · intro h
        exfalso
        exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩)
    · rw [Matrix.one_apply_ne hpq]
      refine (Finset.sum_eq_zero fun f hf ↦ ?_).symm
      exfalso
      have h1 := (Finset.mem_filter.mp hf).2.1
      have h2 := (Finset.mem_filter.mp hf).2.2
      exact hpq (h1.symm.trans h2)
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    have hsplit : ∀ r : Fin k,
        M p r *
          (∑ g ∈ (Finset.univ : Finset (Fin (n + 1) → Fin k)).filter
              (fun g ↦ g 0 = r ∧ g (Fin.last n) = q), walkWt M (List.ofFn g)) =
        ∑ f ∈ (Finset.univ : Finset (Fin (n + 2) → Fin k)).filter
            (fun f ↦ f 0 = p ∧ f 1 = r ∧ f (Fin.last (n + 1)) = q),
          walkWt M (List.ofFn f) := by
      intro r
      rw [Finset.mul_sum]
      let emb : (Fin (n + 1) → Fin k) ↪ (Fin (n + 2) → Fin k) :=
        ⟨fun g ↦ Fin.cons p g, fun g₁ g₂ h ↦ by
          funext i
          have := congrFun h i.succ
          simpa using this⟩
      refine Finset.sum_nbij emb ?_ ?_ ?_ ?_
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        refine ⟨rfl, ?_, ?_⟩
        · dsimp only [emb]
          change (Fin.cons p g : Fin (n + 2) → Fin k) (0 : Fin (n + 1)).succ = r
          rw [Fin.cons_succ]
          exact hg.1
        · dsimp only [emb]
          change (Fin.cons p g : Fin (n + 2) → Fin k) (Fin.last n).succ = q
          rw [Fin.cons_succ]
          exact hg.2
      · intro g₁ _ g₂ _ h
        exact emb.injective h
      · intro f hf
        have hf' := (Finset.mem_filter.mp hf).2
        refine ⟨fun i ↦ f i.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'.2.1, ?_⟩, ?_⟩
        · simpa [Fin.last] using hf'.2.2
        · funext i
          refine Fin.cases ?_ (fun j ↦ rfl) i
          exact hf'.1.symm
      · intro g hg
        have hg0 : g 0 = r := (Finset.mem_filter.mp hg).2.1
        have hlist : List.ofFn (emb g) = p :: List.ofFn g := by
          dsimp only [emb]; rw [List.ofFn_succ]; rfl
        have hlist2 : List.ofFn g = r :: (List.ofFn g).tail := by
          rw [List.ofFn_succ, hg0]; rfl
        rw [hlist, hlist2, walkWt]
    simp_rw [hsplit]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)))
        (fun r : Fin k ↦ (Finset.univ : Finset (Fin (n + 2) → Fin k)).filter
          (fun f ↦ f 0 = p ∧ f 1 = r ∧ f (Fin.last (n + 1)) = q)) := by
      intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f h1 h2
      have e1 := (Finset.mem_filter.mp h1).2.2.1
      have e2 := (Finset.mem_filter.mp h2).2.2.1
      exact hne (e1.symm.trans e2)
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨r, hp, _, hq⟩; exact ⟨hp, hq⟩
    · rintro ⟨hp, hq⟩; exact ⟨f 1, hp, rfl, hq⟩

/-- Idempotent pumping for matrix powers: for `k ≥ 1`, `M : Matrix (Fin k) (Fin k) I` over an
additively idempotent semiring `I`, and vectors `u, v : Fin k → I`, along an arithmetic
progression `N₀ + t * P` (`P = k! ≥ 1`), the sequence `t ↦ ∑ p q, u p * (M^(N₀ + t*P)) p q * v q`
is a finite sum of exponentials `∑ i : Fin M_cnt, c i * w i ^ t` (`M_cnt ≥ 1`). -/
private theorem idempotent_matrix_pumping {I : Type v} [CommSemiring I]
    (hidem : ∀ x : I, x + x = x) {k : ℕ} (hk : 0 < k)
    (M : Matrix (Fin k) (Fin k) I) (u v : Fin k → I) :
    ∃ (N₀ P M_cnt : ℕ), 1 ≤ P ∧ 1 ≤ M_cnt ∧ ∃ (c w : Fin M_cnt → I),
      ∀ t : ℕ, (∑ p : Fin k, ∑ q : Fin k, u p * (M ^ (N₀ + t * P)) p q * v q) =
        ∑ i : Fin M_cnt, c i * w i ^ t := by
  classical
  let P : ℕ := k.factorial
  have hP_pos : 1 ≤ P := Nat.factorial_pos k
  let C_all : ℕ := Fintype.card (ShortCycle k)
  let N₀ : ℕ := (k + 3) * (k + 1) + C_all * P
  -- Define `S(V, p, q, n)` as the sum of weights of walks of length `n` from `p` to `q`
  -- visiting exactly `V`.
  let walkSet (V : Finset (Fin k)) (p q : Fin k) (n : ℕ) : Finset (Fin (n + 1) → Fin k) :=
    Finset.univ.filter (fun f ↦ f 0 = p ∧ f (Fin.last n) = q ∧ (List.ofFn f).toFinset = V)
  let S (V : Finset (Fin k)) (p q : Fin k) (n : ℕ) : I :=
    ∑ f ∈ walkSet V p q n, walkWt M (List.ofFn f)
  -- `C_V` sums `(c.wt M) ^ (P / c.edgeLen)` over all short cycles `c` in `V`.
  let CV (V : Finset (Fin k)) : I :=
    ∑ c ∈ (Finset.univ : Finset (ShortCycle k)).filter (fun c ↦ c.inSet V),
      (c.wt M) ^ (P / c.edgeLen)
  have hdivP : ∀ c : ShortCycle k, c.edgeLen ∣ P := by
    intro c
    exact Nat.dvd_factorial (Nat.succ_pos _) (by dsimp only [ShortCycle.edgeLen]; omega)
  have hS_step : ∀ (V : Finset (Fin k)) (p q : Fin k) (n : ℕ), N₀ ≤ n →
      S V p q (n + P) = S V p q n * CV V := by
    intro V p q n hn
    apply idem_le_antisymm
    · -- Direction 1: `S V p q (n + P) ≤ S V p q n * CV V`.
      refine idem_sum_le _ _ _ fun f hf ↦ ?_
      have hfm := (Finset.mem_filter.mp hf).2
      let w : List (Fin k) := List.ofFn f
      have hw_ne : w ≠ [] := by
        intro h; have := congrArg List.length h; simp [w] at this
      have hw_head : w.head hw_ne = p := by
        rw [List.head_eq_getElem_zero]; simp [w, hfm.1]
      have hw_last : w.getLast hw_ne = q := by
        rw [List.getLast_eq_getElem]
        have hget : w[w.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hw_ne) Nat.one_pos) =
            f (Fin.last (n + P)) := by
          dsimp only [w]
          rw [List.getElem_ofFn]
          congr 1
          apply Fin.ext
          simp [Fin.last]
        exact hget.trans hfm.2.1
      rcases walk_skeleton_decomp M w.length w hw_ne rfl hw_head hw_last hfm.2.2 with
        ⟨skel, hskel_ne, cs, hskel_short, hskel_head, hskel_last, hskel_V, hcs_V, hlen_eq, hwt_eq⟩
      have hw_len : w.length = n + P + 1 := by simp [w]
      have hsum_ge : C_all * P + 1 ≤ (cs.map ShortCycle.edgeLen).sum := by omega
      -- Express `(cs.map ShortCycle.edgeLen).sum` as a sum over `ShortCycle k`.
      have hsum_count : (cs.map ShortCycle.edgeLen).sum =
          ∑ c : ShortCycle k, cs.count c * c.edgeLen := by
        clear hsum_ge hlen_eq hwt_eq hcs_V
        induction cs using Multiset.induction_on with
        | empty => simp
        | cons c cs ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, ih]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
          conv_rhs =>
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c),
              Multiset.count_cons_self, Nat.add_mul, one_mul,
              Nat.add_comm (cs.count c * c.edgeLen) c.edgeLen, Nat.add_assoc]
          congr 1
          congr 1
          refine Finset.sum_congr rfl fun c' hc' ↦ ?_
          rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hc')]
      -- By pigeonhole, some `c₀` has `cs.count c₀ * c₀.edgeLen ≥ P`.
      have hex_c : ∃ c₀ : ShortCycle k, P ≤ cs.count c₀ * c₀.edgeLen := by
        by_contra hall
        push Not at hall
        have hlt_all : ∀ c : ShortCycle k, cs.count c * c.edgeLen ≤ P := fun c ↦ le_of_lt (hall c)
        have hsum_le : (∑ c : ShortCycle k, cs.count c * c.edgeLen) ≤ C_all * P := by
          calc ∑ c : ShortCycle k, cs.count c * c.edgeLen
              ≤ ∑ _c : ShortCycle k, P := Finset.sum_le_sum fun c _ ↦ hlt_all c
            _ = C_all * P := by simp [C_all]
        omega
      rcases hex_c with ⟨c₀, hc₀_ge⟩
      let mult : ℕ := P / c₀.edgeLen
      have hmult_mul : mult * c₀.edgeLen = P := Nat.div_mul_cancel (hdivP c₀)
      have hmult_le : mult ≤ cs.count c₀ := by
        have h1 : mult * c₀.edgeLen ≤ cs.count c₀ * c₀.edgeLen := by rw [hmult_mul]; exact hc₀_ge
        exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos _)
      have hmult_pos : 0 < mult := by
        by_contra h0
        have hm0 : mult = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0, zero_mul] at hmult_mul
        omega
      have hc₀_mem : c₀ ∈ cs := Multiset.count_pos.mp (by omega)
      have hc₀_V : c₀.inSet V := hcs_V c₀ hc₀_mem
      have hrep_le : Multiset.replicate mult c₀ ≤ cs :=
        Multiset.le_iff_count.mpr fun c ↦ by
          by_cases hcc : c = c₀
          · subst hcc; simp [hmult_le]
          · simp only [Multiset.count_replicate, Ne.symm hcc, ↓reduceIte, Nat.zero_le]
      let cs' : Multiset (ShortCycle k) := cs - Multiset.replicate mult c₀
      have hcs_eq : cs = Multiset.replicate mult c₀ + cs' := by
        ext c
        rw [Multiset.count_add, Multiset.count_sub]
        have hle := Multiset.le_iff_count.mp hrep_le c
        omega
      have hcs'_V : ∀ c ∈ cs', c.inSet V := fun c hc ↦
        hcs_V c (Multiset.mem_of_le (Multiset.sub_le_self _ _) hc)
      rcases splice_multiset_into_walk M cs' hcs'_V skel hskel_ne hskel_head hskel_last hskel_V with
        ⟨w', hw'_ne, hlen', hhead', hlast', hV', hwt'⟩
      have hlen_w' : w'.length = n + 1 := by
        have hsum_split : (cs.map ShortCycle.edgeLen).sum =
            P + (cs'.map ShortCycle.edgeLen).sum := by
          rw [hcs_eq, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
            Multiset.sum_replicate, smul_eq_mul, hmult_mul]
        omega
      let f' : Fin (n + 1) → Fin k := fun i ↦ w'[i.1]'(by rw [hlen_w']; exact i.2)
      have hofFn_f' : List.ofFn f' = w' := by
        apply List.ext_getElem
        · simp [hlen_w']
        · intro t ht1 ht2; rw [List.getElem_ofFn]
      have hf'_mem : f' ∈ walkSet V p q n := by
        simp only [walkSet, Finset.mem_filter, Finset.mem_univ, true_and, hofFn_f']
        refine ⟨?_, ?_, hV'⟩
        · change w'[0]'(by rw [hlen_w']; exact Nat.succ_pos _) = p
          rw [← List.head_eq_getElem_zero hw'_ne]
          exact hhead'
        · dsimp only [f', Fin.last]
          have hlast_eq := List.getLast_eq_getElem hw'_ne
          have hidx' : w'.length - 1 = n := by omega
          simpa [hidx'] using hlast_eq.symm.trans hlast'
      have hwt_f : walkWt M (List.ofFn f) = walkWt M (List.ofFn f') * (c₀.wt M) ^ mult := by
        rw [hofFn_f', hwt']
        change walkWt M w = _
        rw [hwt_eq, hcs_eq, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
          Multiset.prod_replicate]
        ac_rfl
      rw [hwt_f]
      exact idem_mul_le_mul
        (idem_single_le_sum hidem (walkSet V p q n) (fun g ↦ walkWt M (List.ofFn g)) hf'_mem)
        (idem_single_le_sum hidem
          ((Finset.univ : Finset (ShortCycle k)).filter (fun c ↦ c.inSet V))
          (fun c ↦ (c.wt M) ^ (P / c.edgeLen))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀_V⟩))
    · -- Direction 2: `S V p q n * CV V ≤ S V p q (n + P)`.
      dsimp only [S, CV]
      rw [Finset.sum_mul]
      refine idem_sum_le _ _ _ fun f hf ↦ ?_
      rw [Finset.mul_sum]
      refine idem_sum_le _ _ _ fun c hc ↦ ?_
      have hfm := (Finset.mem_filter.mp hf).2
      have hcV : c.inSet V := (Finset.mem_filter.mp hc).2
      let w : List (Fin k) := List.ofFn f
      have hw_ne : w ≠ [] := by
        intro h; have := congrArg List.length h; simp [w] at this
      have hw_head : w.head hw_ne = p := by
        rw [List.head_eq_getElem_zero]; simp [w, hfm.1]
      have hw_last : w.getLast hw_ne = q := by
        rw [List.getLast_eq_getElem]
        have hget : w[w.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hw_ne) Nat.one_pos) =
            f (Fin.last n) := by
          dsimp only [w]
          rw [List.getElem_ofFn]
          congr 1
          apply Fin.ext
          simp [Fin.last]
        exact hget.trans hfm.2.1
      let mult : ℕ := P / c.edgeLen
      have hmult_mul : mult * c.edgeLen = P := Nat.div_mul_cancel (hdivP c)
      rcases splice_multiset_into_walk M (Multiset.replicate mult c)
        (fun c' hc' ↦ by rw [Multiset.eq_of_mem_replicate hc']; exact hcV)
        w hw_ne hw_head hw_last hfm.2.2 with
        ⟨w', hw'_ne, hlen', hhead', hlast', hV', hwt'⟩
      have hlen_w' : w'.length = n + P + 1 := by
        have hlen_w : w.length = n + 1 := by simp [w]
        rw [hlen', hlen_w, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, hmult_mul]
        omega
      let f' : Fin (n + P + 1) → Fin k := fun i ↦ w'[i.1]'(by rw [hlen_w']; exact i.2)
      have hofFn_f' : List.ofFn f' = w' := by
        apply List.ext_getElem
        · simp [hlen_w']
        · intro t ht1 ht2; rw [List.getElem_ofFn]
      have hf'_mem : f' ∈ walkSet V p q (n + P) := by
        simp only [walkSet, Finset.mem_filter, Finset.mem_univ, true_and, hofFn_f']
        refine ⟨?_, ?_, hV'⟩
        · change w'[0]'(by rw [hlen_w']; exact Nat.succ_pos _) = p
          rw [← List.head_eq_getElem_zero hw'_ne]
          exact hhead'
        · dsimp only [f', Fin.last]
          have hlast_eq := List.getLast_eq_getElem hw'_ne
          have hidx' : w'.length - 1 = n + P := by omega
          simpa [hidx'] using hlast_eq.symm.trans hlast'
      have hwt_eq : walkWt M (List.ofFn f) * (c.wt M) ^ mult = walkWt M (List.ofFn f') := by
        rw [hofFn_f', hwt', Multiset.map_replicate, Multiset.prod_replicate]
      rw [hwt_eq]
      exact idem_single_le_sum hidem (walkSet V p q (n + P))
        (fun g ↦ walkWt M (List.ofFn g)) hf'_mem
  have hS_pow : ∀ (V : Finset (Fin k)) (p q : Fin k) (t : ℕ),
      S V p q (N₀ + t * P) = S V p q N₀ * (CV V) ^ t := by
    intro V p q t
    induction t with
    | zero => simp
    | succ t ih =>
      have hidx : N₀ + (t + 1) * P = (N₀ + t * P) + P := by
        rw [Nat.add_mul, one_mul]; omega
      rw [hidx, hS_step V p q (N₀ + t * P) (Nat.le_add_right _ _), ih, pow_succ, mul_assoc]
  have hpow_decomp : ∀ (n : ℕ) (p q : Fin k), (M ^ n) p q = ∑ V : Finset (Fin k), S V p q n := by
    intro n p q
    rw [matrix_pow_eq_sum_walks]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin (n + 1) → Fin k)).filter
        (fun f ↦ f 0 = p ∧ f (Fin.last n) = q))
      (t := (Finset.univ : Finset (Finset (Fin k))))
      (g := fun f ↦ (List.ofFn f).toFinset)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun f ↦ walkWt M (List.ofFn f))
    rw [← hfib]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext f
    simp only [walkSet, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  let Idx := Finset (Fin k) × Fin k × Fin k
  let M_cnt : ℕ := Fintype.card Idx
  have hM_pos : 1 ≤ M_cnt := by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    exact Fintype.card_pos
  let eIdx : Fin M_cnt ≃ Idx := (Fintype.equivFin Idx).symm
  refine ⟨N₀, P, M_cnt, hP_pos, hM_pos,
    fun i ↦ u (eIdx i).2.1 * S (eIdx i).1 (eIdx i).2.1 (eIdx i).2.2 N₀ * v (eIdx i).2.2,
    fun i ↦ CV (eIdx i).1,
    fun t ↦ ?_⟩
  have hsum_idx :
      (∑ i : Fin M_cnt,
        (u (eIdx i).2.1 * S (eIdx i).1 (eIdx i).2.1 (eIdx i).2.2 N₀ * v (eIdx i).2.2) *
          (CV (eIdx i).1) ^ t) =
      ∑ x : Idx, (u x.2.1 * S x.1 x.2.1 x.2.2 N₀ * v x.2.2) * (CV x.1) ^ t :=
    Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl
  rw [hsum_idx]
  simp only [Idx, Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext p; arg 2; ext q
    rw [hpow_decomp (N₀ + t * P) p q, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2; ext p
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun V _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hS_pow V p q t]
  ac_rfl

/-! ### Pigeonhole monomial lemma and Step 2A (`not_pow_inj_of_idempotent_rec`) -/

/-- Pigeonhole monomial lemma in an additively idempotent semiring:
for `f t = ∑ i : Fin M, c i * w i ^ t` (`M ≥ 1`), `f 1 ^ (M + 1) ≤ f 0 * f 1 ^ (M - 1) * f 2`. -/
private lemma idempotent_pigeonhole_monomial {I : Type v} [CommSemiring I]
    (hidem : ∀ x : I, x + x = x) {M : ℕ} (hM : 1 ≤ M) (c w : Fin M → I) :
    let f : ℕ → I := fun t ↦ ∑ i : Fin M, c i * w i ^ t
    f 1 ^ (M + 1) + f 0 * f 1 ^ (M - 1) * f 2 = f 0 * f 1 ^ (M - 1) * f 2 := by
  classical
  intro f
  have hexpand : f 1 ^ (M + 1) =
      ∑ g : Fin (M + 1) → Fin M, ∏ j : Fin (M + 1), (c (g j) * w (g j) ^ 1) := by
    dsimp only [f]
    have hpow : (∑ i : Fin M, c i * w i ^ 1) ^ (M + 1) =
        ∏ _j : Fin (M + 1), ∑ i : Fin M, c i * w i ^ 1 := by
      simp [Finset.prod_const]
    rw [hpow]
    exact Fintype.prod_sum (fun (_ : Fin (M + 1)) (i : Fin M) ↦ c i * w i ^ 1)
  rw [hexpand]
  refine idem_sum_le _ _ _ fun g _ ↦ ?_
  have hcard_lt : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt g hcard_lt with ⟨j₁, j₂, hjne, hgeq⟩
  let i₀ : Fin M := g j₁
  let rest : Finset (Fin (M + 1)) := (Finset.univ.erase j₁).erase j₂
  have hj₂_mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ j₂⟩
  have hprod_split :
      (∏ j : Fin (M + 1), (c (g j) * w (g j) ^ 1)) =
      (c i₀ * w i₀ ^ 0) * (∏ j ∈ rest, (c (g j) * w (g j) ^ 1)) * (c i₀ * w i₀ ^ 2) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁),
      ← Finset.mul_prod_erase _ _ hj₂_mem]
    have hg₂ : g j₂ = i₀ := hgeq.symm
    rw [hg₂]
    change (c i₀ * w i₀ ^ 1) * ((c i₀ * w i₀ ^ 1) * ∏ j ∈ rest, (c (g j) * w (g j) ^ 1)) = _
    simp only [pow_zero, pow_one, sq]
    ac_rfl
  rw [hprod_split]
  have hrest_card : rest.card = M - 1 := by
    rw [Finset.card_erase_of_mem hj₂_mem, Finset.card_erase_of_mem (Finset.mem_univ j₁),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hrest_le : (∏ j ∈ rest, (c (g j) * w (g j) ^ 1)) + f 1 ^ (M - 1) = f 1 ^ (M - 1) := by
    have hpow : f 1 ^ (M - 1) = ∏ _j ∈ rest, f 1 := by
      rw [Finset.prod_const, hrest_card]
    rw [hpow]
    exact idem_prod_le_prod hidem rest _ _ fun j _ ↦
      idem_single_le_sum hidem Finset.univ (fun i ↦ c i * w i ^ 1) (Finset.mem_univ (g j))
  have h0_le : c i₀ * w i₀ ^ 0 + f 0 = f 0 :=
    idem_single_le_sum hidem Finset.univ (fun i ↦ c i * w i ^ 0) (Finset.mem_univ i₀)
  have h2_le : c i₀ * w i₀ ^ 2 + f 2 = f 2 :=
    idem_single_le_sum hidem Finset.univ (fun i ↦ c i * w i ^ 2) (Finset.mem_univ i₀)
  exact idem_mul_le_mul (idem_mul_le_mul h0_le hrest_le) h2_le

/-- Step 2A: in an additively idempotent commutative semiring `I`, if both `γ^n α ↦ x^(2^n)` and
`u^i # v^j α ↦ x^(i * j)` are WTA-recognizable, then `n ↦ x ^ n` is not injective. -/
theorem not_pow_inj_of_idempotent_rec {I : Type v} [CommSemiring I]
    (hidem : ∀ y : I, y + y = y) {x : I}
    (hsq : IsRec monadicAlphabet.{u} (sqWATA.{u} x).lang)
    (hmul : IsRec mulAlphabet.{u} (mulWATA.{u} x).lang) :
    ¬ Function.Injective (fun n : ℕ ↦ x ^ n) := by
  classical
  intro hinj
  rw [isRec_iff] at hsq hmul
  rcases hsq with ⟨Q₁, hF₁, hN₁, B₁, hB₁⟩
  rcases hmul with ⟨Q₂, hF₂, hN₂, B₂, hB₂⟩
  -- Step 1: Apply idempotent pumping to `B₁` on `monadicAlphabet`.
  let k₁ : ℕ := Fintype.card Q₁
  have hk₁ : 0 < k₁ := Fintype.card_pos
  let e₁ : Q₁ ≃ Fin k₁ := Fintype.equivFin Q₁
  let M₁ : Matrix (Fin k₁) (Fin k₁) I :=
    fun p q ↦ wtaUnaryMatrix B₁ monadicGamma rfl (e₁.symm p) (e₁.symm q)
  let u₁ : Fin k₁ → I := fun p ↦ if e₁.symm p ∈ B₁.designated then 1 else 0
  let v₁ : Fin k₁ → I := fun q ↦ B₁.evalState (e₁.symm q) (monadicTree 0)
  have hM₁_pow : ∀ (n : ℕ) (p q : Fin k₁),
      (M₁ ^ n) p q = ((wtaUnaryMatrix B₁ monadicGamma rfl) ^ n) (e₁.symm p) (e₁.symm q) := by
    intro n
    induction n with
    | zero =>
      intro p q
      by_cases h : p = q
      · subst h; simp
      · have h' : e₁.symm p ≠ e₁.symm q := fun heq ↦ h (e₁.symm.injective heq)
        simp [Matrix.one_apply_ne h, Matrix.one_apply_ne h']
    | succ n ih =>
      intro p q
      rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      refine (Fintype.sum_equiv e₁.symm _ _ fun r ↦ ?_).trans rfl
      rw [ih r q]
  have hB₁_mat : ∀ n : ℕ,
      (∑ p : Fin k₁, ∑ q : Fin k₁, u₁ p * (M₁ ^ n) p q * v₁ q) = x ^ (2 ^ n) := by
    intro n
    have hiter : Nat.iterate (fun t : Tree monadicAlphabet.{u} ↦ .node monadicGamma (fun _ ↦ t))
        n (monadicTree 0) = monadicTree n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, monadicTree_succ]
    rw [← sqWATA_lang.{u} x n, ← hB₁, WTA.lang_eq]
    have hsum_p : (∑ p : Fin k₁, ∑ q : Fin k₁, u₁ p * (M₁ ^ n) p q * v₁ q) =
        ∑ p ∈ B₁.designated, ∑ q : Q₁,
          ((wtaUnaryMatrix B₁ monadicGamma rfl) ^ n) p q * B₁.evalState q (monadicTree 0) := by
      rw [Fintype.sum_equiv e₁.symm _ (fun p : Q₁ ↦
        (if p ∈ B₁.designated then (1 : I) else 0) *
          ∑ q : Q₁, ((wtaUnaryMatrix B₁ monadicGamma rfl) ^ n) p q *
            B₁.evalState q (monadicTree 0))]
      · simp [Finset.sum_ite_mem]
      · intro p
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv e₁.symm _ _ fun q ↦ ?_
        rw [hM₁_pow n p q, mul_assoc]
    rw [hsum_p]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← hiter]
    exact (wta_evalState_unary_iter B₁ monadicGamma rfl (monadicTree 0) n p).symm
  rcases idempotent_matrix_pumping hidem hk₁ M₁ u₁ v₁ with
    ⟨N₀, P, M_cnt, hP_pos, hM_pos, c, w, hfit⟩
  have hmono_ineq := idempotent_pigeonhole_monomial hidem hM_pos c w
  have hf_val : ∀ t : ℕ, (∑ i : Fin M_cnt, c i * w i ^ t) = x ^ (2 ^ (N₀ + t * P)) := fun t ↦
    (hfit t).symm.trans (hB₁_mat (N₀ + t * P))
  simp only [hf_val] at hmono_ineq
  let r : ℕ := (M_cnt + 1) * 2 ^ (N₀ + P)
  let d₀ : ℕ := 2 ^ N₀ * (2 ^ P - 1) ^ 2
  have hd₀_pos : 1 ≤ d₀ := by
    have h2P : 2 ≤ 2 ^ P := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ P := Nat.pow_le_pow_right (by decide : 0 < 2) hP_pos
    exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2))
      (Nat.pow_pos (by omega : 0 < 2 ^ P - 1))
  have hlhs_exp : (x ^ (2 ^ (N₀ + 1 * P))) ^ (M_cnt + 1) = x ^ r := by
    rw [← pow_mul, one_mul, mul_comm]
  have hrhs_exp :
      x ^ (2 ^ (N₀ + 0 * P)) * (x ^ (2 ^ (N₀ + 1 * P))) ^ (M_cnt - 1) *
        x ^ (2 ^ (N₀ + 2 * P)) = x ^ (r + d₀) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    simp only [zero_mul, add_zero, one_mul]
    have h2P_ge : 1 ≤ 2 ^ P := Nat.one_le_pow P 2 (by decide)
    have hsq : (2 ^ P - 1) ^ 2 + 2 * 2 ^ P = (2 ^ P) ^ 2 + 1 := by
      rw [sq, sq]
      have h1 : (2 ^ P - 1) * (2 ^ P - 1) + 2 ^ P = 2 ^ P * (2 ^ P - 1) + 1 := by
        zify [h2P_ge]; ring
      have h2 : 2 ^ P * (2 ^ P - 1) + 2 ^ P = 2 ^ P * 2 ^ P := by
        zify [h2P_ge]; ring
      omega
    have hpow1 : 2 ^ (N₀ + P) = 2 ^ N₀ * 2 ^ P := pow_add 2 N₀ P
    have hpow2 : 2 ^ (N₀ + 2 * P) = 2 ^ N₀ * (2 ^ P) ^ 2 := by
      rw [pow_add, mul_comm 2 P, pow_mul]
    dsimp only [r, d₀]
    rw [hpow1, hpow2]
    have hM1 : (M_cnt - 1) + 2 = M_cnt + 1 := by omega
    zify [hM_pos, h2P_ge]
    ring
  rw [hlhs_exp, hrhs_exp] at hmono_ineq
  -- Hence `t₁ ≤ t₂ → x ^ (r + d₀ * t₁) ≤ x ^ (r + d₀ * t₂)`.
  have hstep_le : ∀ t : ℕ, x ^ (r + d₀ * t) + x ^ (r + d₀ * (t + 1)) = x ^ (r + d₀ * (t + 1)) := by
    intro t
    have h1 : x ^ (r + d₀ * t) = x ^ r * x ^ (d₀ * t) := pow_add x r (d₀ * t)
    have h2 : x ^ (r + d₀ * (t + 1)) = x ^ (r + d₀) * x ^ (d₀ * t) := by
      rw [← pow_add]; congr 1; rw [Nat.mul_add, mul_one]; omega
    rw [h1, h2, ← add_mul, hmono_ineq]
  have hmono_t : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
      x ^ (r + d₀ * t₁) + x ^ (r + d₀ * t₂) = x ^ (r + d₀ * t₂) := by
    intro t₁ t₂ hle
    induction hle with
    | refl => exact hidem _
    | step _ ih => exact idem_le_trans ih (hstep_le _)
  -- Step 2: Main diagonal argument on `B₂` recognizing `mulWATA x`.
  let k : ℕ := Fintype.card Q₂
  have hk_pos : 1 ≤ k := Fintype.card_pos
  let e₂ : Q₂ ≃ Fin k := Fintype.equivFin Q₂
  let M₂ : Matrix Q₂ Q₂ I := wtaUnaryMatrix B₂ mulU rfl
  let α : Fin k → ℕ → I := fun q i ↦ ∑ p ∈ B₂.designated, (M₂ ^ i) p (e₂.symm q)
  let β : Fin k → ℕ → I := fun q j ↦ B₂.evalState (e₂.symm q) (mulTree 0 j)
  have hB₂_fact : ∀ i j : ℕ, (∑ q : Fin k, α q i * β q j) = x ^ (i * j) := by
    intro i j
    have hiter : Nat.iterate (fun t : Tree mulAlphabet.{u} ↦ .node mulU (fun _ ↦ t))
        i (mulTree 0 j) = mulTree i j := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, mulTree_succ]
    rw [← mulWATA_lang.{u} x i j, ← hB₂, WTA.lang_eq]
    have hsum : (∑ q : Fin k, α q i * β q j) =
        ∑ p ∈ B₂.designated, ∑ q : Q₂, (M₂ ^ i) p q * B₂.evalState q (mulTree 0 j) := by
      rw [Fintype.sum_equiv e₂.symm _ (fun q : Q₂ ↦
        (∑ p ∈ B₂.designated, (M₂ ^ i) p q) * B₂.evalState q (mulTree 0 j)) (fun _ ↦ rfl)]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hsum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← hiter]
    exact (wta_evalState_unary_iter B₂ mulU rfl (mulTree 0 j) i p).symm
  let E : ℕ := ∑ s : Fin (k + 1), s.1 * s.1
  have hE_pos : 1 ≤ E := by
    let s₁ : Fin (k + 1) := ⟨1, by omega⟩
    have h1 : 1 ≤ s₁.1 * s₁.1 := by dsimp only [s₁]; omega
    exact le_trans h1 (Finset.single_le_sum (f := fun s : Fin (k + 1) ↦ s.1 * s.1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s₁))
  have hdiag_le :
      x ^ (r + d₀ * E) + x ^ (r + d₀ * (E - 1)) = x ^ (r + d₀ * (E - 1)) := by
    have hexpand : x ^ (d₀ * E) =
        ∑ φ : Fin (k + 1) → Fin k, ∏ s : Fin (k + 1), (α (φ s) (d₀ * s.1) * β (φ s) s.1) := by
      have hprod : x ^ (d₀ * E) = ∏ s : Fin (k + 1), x ^ ((d₀ * s.1) * s.1) := by
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        dsimp only [E]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ (mul_assoc d₀ s.1 s.1).symm
      rw [hprod]
      simp_rw [← hB₂_fact]
      exact Fintype.prod_sum (fun (s : Fin (k + 1)) (q : Fin k) ↦ α q (d₀ * s.1) * β q s.1)
    rw [pow_add, hexpand, Finset.mul_sum]
    refine idem_sum_le _ _ _ fun φ _ ↦ ?_
    have hcard_lt : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
    rcases Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt with ⟨s₁, s₂, hsne, hφeq⟩
    let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap s₁ s₂
    have hφτ : ∀ s : Fin (k + 1), φ (τ s) = φ s := by
      intro s
      by_cases h1 : s = s₁
      · subst h1; simp [τ, hφeq]
      · by_cases h2 : s = s₂
        · subst h2; simp [τ, hφeq]
        · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hterm_swap :
        (∏ s : Fin (k + 1), (α (φ s) (d₀ * s.1) * β (φ s) s.1)) =
        ∏ s : Fin (k + 1), (α (φ s) (d₀ * s.1) * β (φ s) (τ s).1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1
      have hperm : (∏ s : Fin (k + 1), β (φ (τ s)) (τ s).1) =
          ∏ s : Fin (k + 1), β (φ s) s.1 :=
        Equiv.prod_comp τ (fun s ↦ β (φ s) s.1)
      rw [← hperm]
      refine Finset.prod_congr rfl fun s _ ↦ by rw [hφτ s]
    let Eτ : ℕ := ∑ s : Fin (k + 1), s.1 * (τ s).1
    have hterm_le_Eτ :
        (∏ s : Fin (k + 1), (α (φ s) (d₀ * s.1) * β (φ s) (τ s).1)) + x ^ (d₀ * Eτ) =
        x ^ (d₀ * Eτ) := by
      have hprod_Eτ :
          x ^ (d₀ * Eτ) = ∏ s : Fin (k + 1), ∑ q : Fin k, α q (d₀ * s.1) * β q (τ s).1 := by
        simp_rw [hB₂_fact, Finset.prod_pow_eq_pow_sum]; congr 1; dsimp only [Eτ]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ (mul_assoc d₀ s.1 (τ s).1).symm
      rw [hprod_Eτ]
      exact idem_prod_le_prod hidem Finset.univ _ _ fun s _ ↦
        idem_single_le_sum hidem Finset.univ (fun q ↦ α q (d₀ * s.1) * β q (τ s).1)
          (Finset.mem_univ (φ s))
    have hEτ_lt : Eτ ≤ E - 1 := by
      have hdiff : (E : ℤ) - (Eτ : ℤ) = ((s₁.1 : ℤ) - (s₂.1 : ℤ)) ^ 2 := by
        dsimp only [E, Eτ]; push_cast
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ s₁)]
        have hs₂_mem : s₂ ∈ Finset.univ.erase s₁ :=
          Finset.mem_erase.mpr ⟨hsne.symm, Finset.mem_univ s₂⟩
        rw [← Finset.add_sum_erase _ _ hs₂_mem]
        have hrest0 : (∑ s ∈ (Finset.univ.erase s₁).erase s₂,
            ((s.1 : ℤ) * s.1 - (s.1 : ℤ) * (τ s).1)) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          simp [τ, Equiv.swap_apply_of_ne_of_ne
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs)) (Finset.ne_of_mem_erase hs)]
        rw [hrest0, add_zero]; simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
      have hsq_pos : (1 : ℤ) ≤ ((s₁.1 : ℤ) - (s₂.1 : ℤ)) ^ 2 :=
        sq_pos_of_ne_zero fun h ↦ hsne (Fin.ext (Int.ofNat.inj (sub_eq_zero.mp h)))
      omega
    rw [hterm_swap]
    have h1 : x ^ r * (∏ s : Fin (k + 1), (α (φ s) (d₀ * s.1) * β (φ s) (τ s).1)) +
        x ^ (r + d₀ * Eτ) = x ^ (r + d₀ * Eτ) := by
      rw [pow_add]; exact idem_mul_le_mul (hidem _) hterm_le_Eτ
    exact idem_le_trans h1 (hmono_t hEτ_lt)
  have hdiag_ge : x ^ (r + d₀ * (E - 1)) + x ^ (r + d₀ * E) = x ^ (r + d₀ * E) :=
    hmono_t (by omega)
  have hexp_eq := hinj (idem_le_antisymm hdiag_ge hdiag_le)
  have : d₀ * (E - 1) + d₀ = d₀ * E := by
    calc d₀ * (E - 1) + d₀ = d₀ * ((E - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = d₀ * E := by congr 1; omega
  omega

end Papers.arxiv_2608_24262
