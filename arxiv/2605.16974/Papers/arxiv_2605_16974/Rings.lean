module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Pirashvili, "n-ary elliptic groups,
   rings, and primes in arithmetic progressions", arXiv:2605.16974,
   https://arxiv.org/abs/2605.16974. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16974.Groups

/-!
# General `n`-ary Elliptic Rings, Ideals, Quotients, and Arithmetic

This module formalizes Section 3 ("\(n\)-ary elliptic rings") of Ilia Pirashvili's preprint
`arXiv:2605.16974`:

- `NaryEllipticRing n A`: commutative monoid `(A, circ, one)` endowed with an `n`-ary elliptic group
  structure `(A, op)` satisfying `n`-ary distributivity `(op a) ∘ b = op (fun i ↦ a i ∘ b)`,
  together with `NaryEllipticRingHom` and `NaryEllipticRingEquiv`.
- `NaryEllipticIdeal n A`: ideals closed under `op` `(I1)` and `∘` `(I2)`, including `⊥` (empty),
  `⊤`, `principal n a`, and ideal multiplication `I * J`.
- `IdealCongruenceRel I`: congruence `x ~_I y` witnessed by `n - 1` elements of `I`, forming a
  quotient `NaryEllipticRing n (QuotientRing I)` with quotient surjection `quotientHom I`.
- `IsNaryCancellative`, `IsNaryIrreducible`, `IsNaryPrimeIdeal`, `IsNaryPrime`,
  `IsNaryMaximalIdeal`, `IsNaryField`: multiplicative monoid properties and hierarchy results
  (`sec:rings`, Subsections 3.3–3.4).

## Source correspondence & errata notes

- **Section 3 (ring descent)**: Fixing `o : A` yields an `(n - 1)`-ary elliptic group
  `descendNaryEllipticGroup o hn`, which satisfies `(n - 1)`-ary distributivity over `∘` iff
  `o` is absorbing (`descendNaryEllipticRing_distrib_iff`, `descendNaryEllipticRing`).
- **Ideals & quotients (`sec:rings`)**: Empty prime ideal `NaryEllipticIdeal.isNaryPrimeIdeal_bot`,
  principal ideal equality vs associates (`IsNaryCancellative.principal_eq_iff_isCircAssociate`),
  sharp divisibility antisymmetry (`IsNaryCancellative.antisymm_of_sharp`), quotient ring
  `QuotientRing I`, and quotient morphism `quotientHom I`.
- **Factorization into irreducibles (`pro:factorisation_irred`)**: Factorization into
  irreducibles requires an ascending chain condition on principal ideals (`SatisfiesACCP`),
  cancellativity, and no absorbing elements (and holds up to a unit for general elements, or
  directly as a nonempty product of irreducibles for non-units).
- **Prime implies irreducible**: In a `∘`-cancellative `n`-ary elliptic ring, a `∘`-prime
  element `p` is `∘`-irreducible provided `p` is not absorbing (`¬ IsAbsorbing n p`).
- **Elliptic fields (`th:field_is_cancellative`)**: Every `n`-ary elliptic field is
  `∘`-cancellative (`IsNaryField.isNaryCancellative`).
-/

@[expose] public section

namespace Papers.arxiv_2605_16974

open NaryEllipticGroup

/-! ### `n`-ary Elliptic Rings and Morphisms -/

/-- An `n`-ary elliptic ring (`n ≥ 2`) is a commutative monoid `(A, circ, one)` equipped with an
`n`-ary elliptic group structure `op` satisfying `n`-ary distributivity:
`circ (op a) b = op (fun i ↦ circ (a i) b)`. -/
class NaryEllipticRing (n : ℕ) (A : Type*) extends NaryEllipticGroup n A where
  /-- The binary commutative multiplication `∘_n`. -/
  circ : A → A → A
  /-- The multiplicative identity `e` (`0` in standard `n`-ary elliptic rings). -/
  one : A
  /-- Associativity of `∘_n`. -/
  circ_assoc : ∀ a b c : A, circ (circ a b) c = circ a (circ b c)
  /-- Left identity law `e ∘_n a = a`. -/
  one_circ : ∀ a : A, circ one a = a
  /-- Commutativity of `∘_n`. -/
  circ_comm : ∀ a b : A, circ a b = circ b a
  /-- `n`-ary distributivity `(op a) ∘_n b = op (fun i ↦ a i ∘_n b)`. -/
  distrib_right : ∀ (a : Fin n → A) (b : A), circ (op a) b = op (fun i ↦ circ (a i) b)

namespace NaryEllipticRing

/-- The `CommMonoid` structure on `A` given by `∘_n` and `e`. Defined as a `def` rather than a
global `instance` to avoid typeclass diamonds on concrete rings `R`. -/
@[instance_reducible]
def toCommMonoid (n : ℕ) (A : Type*) [NaryEllipticRing n A] : CommMonoid A where
  mul := circ n
  mul_assoc := circ_assoc
  one := one n
  one_mul := one_circ
  mul_one a := by change circ n a (one n) = a; rw [circ_comm, one_circ]
  mul_comm := circ_comm

theorem circ_one (n : ℕ) {A : Type*} [NaryEllipticRing n A] (a : A) :
    circ n a (one n) = a := by
  rw [circ_comm, one_circ]

/-- Left distributivity of `∘_n` over `op`: `b ∘_n (op a) = op (fun i ↦ b ∘_n a i)`. -/
theorem distrib_left (n : ℕ) {A : Type*} [NaryEllipticRing n A] (b : A) (a : Fin n → A) :
    circ n b (op a) = op (fun i ↦ circ n b (a i)) := by
  rw [circ_comm, distrib_right]
  congr 1; ext i; exact circ_comm (a i) b

/-- An element `u : A` is a `∘_n`-unit if there exists `v : A` with `circ n u v = one n`. -/
def IsCircUnit (n : ℕ) {A : Type*} [NaryEllipticRing n A] (u : A) : Prop :=
  ∃ v : A, circ n u v = one n

theorem isCircUnit_one (n : ℕ) {A : Type*} [NaryEllipticRing n A] :
    IsCircUnit n (one n : A) :=
  ⟨one n, one_circ (one n)⟩

theorem IsCircUnit.mul {n : ℕ} {A : Type*} [NaryEllipticRing n A] {u v : A}
    (hu : IsCircUnit n u) (hv : IsCircUnit n v) : IsCircUnit n (circ n u v) := by
  rcases hu with ⟨u', hu'⟩
  rcases hv with ⟨v', hv'⟩
  refine ⟨circ n u' v', ?_⟩
  calc
    circ n (circ n u v) (circ n u' v') = circ n (circ n u u') (circ n v v') := by
      rw [circ_assoc, circ_assoc, ← circ_assoc v u' v', circ_comm v u', circ_assoc u' v v',
        ← circ_assoc u u']
    _ = circ n (one n) (one n) := by rw [hu', hv']
    _ = one n := one_circ (one n)

/-- An element `z : A` is absorbing (`∘_n`-zero) if `circ n z a = z` for all `a : A`. -/
def IsAbsorbing (n : ℕ) {A : Type*} [NaryEllipticRing n A] (z : A) : Prop :=
  ∀ a : A, circ n z a = z

theorem IsAbsorbing.right {n : ℕ} {A : Type*} [NaryEllipticRing n A] {z : A}
    (hz : IsAbsorbing n z) (a : A) : circ n a z = z := by
  rw [circ_comm, hz a]

theorem IsAbsorbing.unique {n : ℕ} {A : Type*} [NaryEllipticRing n A] {z₁ z₂ : A}
    (h₁ : IsAbsorbing n z₁) (h₂ : IsAbsorbing n z₂) : z₁ = z₂ := by
  have := h₁ z₂
  rw [h₂.right z₁] at this
  exact this.symm

/-- `a ∣ₙ b` (`a` `∘_n`-divides `b`): there exists `r : A` with `b = circ n a r`. -/
def CircDvd (n : ℕ) {A : Type*} [NaryEllipticRing n A] (a b : A) : Prop :=
  ∃ r : A, b = circ n a r

theorem circDvd_refl (n : ℕ) {A : Type*} [NaryEllipticRing n A] (a : A) : CircDvd n a a :=
  ⟨one n, (circ_one n a).symm⟩

theorem circDvd_trans {n : ℕ} {A : Type*} [NaryEllipticRing n A] {a b c : A}
    (hab : CircDvd n a b) (hbc : CircDvd n b c) : CircDvd n a c := by
  rcases hab with ⟨r, rfl⟩
  rcases hbc with ⟨s, rfl⟩
  exact ⟨circ n r s, circ_assoc a r s⟩

theorem one_circDvd (n : ℕ) {A : Type*} [NaryEllipticRing n A] (a : A) :
    CircDvd n (one n) a :=
  ⟨a, (one_circ a).symm⟩

theorem circDvd_one_iff (n : ℕ) {A : Type*} [NaryEllipticRing n A] (u : A) :
    CircDvd n u (one n) ↔ IsCircUnit n u :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩, fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩⟩

theorem circDvd_mul_left (n : ℕ) {A : Type*} [NaryEllipticRing n A] (a b : A) :
    CircDvd n a (circ n a b) :=
  ⟨b, rfl⟩

theorem circDvd_mul_right (n : ℕ) {A : Type*} [NaryEllipticRing n A] (a b : A) :
    CircDvd n b (circ n a b) :=
  ⟨a, circ_comm a b⟩

/-- Two elements are `∘_n`-associates if `a = circ n b u` for a `∘_n`-unit `u`. -/
def IsCircAssociate (n : ℕ) {A : Type*} [NaryEllipticRing n A] (a b : A) : Prop :=
  ∃ u : A, IsCircUnit n u ∧ a = circ n b u

theorem isCircAssociate_refl (n : ℕ) {A : Type*} [NaryEllipticRing n A] (a : A) :
    IsCircAssociate n a a :=
  ⟨one n, isCircUnit_one n, (circ_one n a).symm⟩

theorem isCircAssociate_symm {n : ℕ} {A : Type*} [NaryEllipticRing n A] {a b : A}
    (h : IsCircAssociate n a b) : IsCircAssociate n b a := by
  rcases h with ⟨u, ⟨v, huv⟩, rfl⟩
  refine ⟨v, ⟨u, by rw [circ_comm, huv]⟩, ?_⟩
  rw [circ_assoc, huv, circ_one]

theorem isCircAssociate_trans {n : ℕ} {A : Type*} [NaryEllipticRing n A] {a b c : A}
    (hab : IsCircAssociate n a b) (hbc : IsCircAssociate n b c) : IsCircAssociate n a c := by
  rcases hab with ⟨u, hu, rfl⟩
  rcases hbc with ⟨v, hv, rfl⟩
  exact ⟨circ n v u, hv.mul hu, circ_assoc c v u⟩

theorem IsCircAssociate.circDvd {n : ℕ} {A : Type*} [NaryEllipticRing n A] {a b : A}
    (h : IsCircAssociate n a b) : CircDvd n b a := by
  rcases h with ⟨u, _, rfl⟩
  exact ⟨u, rfl⟩

/-- An element `a : A` is `∘_n`-idempotent if `circ n a a = a`. -/
def IsCircIdempotent (n : ℕ) {A : Type*} [NaryEllipticRing n A] (a : A) : Prop :=
  circ n a a = a

/-- Product of a list of elements in `(A, circ n, one n)`. -/
def circProd (n : ℕ) {A : Type*} [NaryEllipticRing n A] : List A → A
  | [] => one n
  | a :: as => circ n a (circProd n as)

@[simp]
theorem circProd_nil (n : ℕ) {A : Type*} [NaryEllipticRing n A] :
    circProd n ([] : List A) = one n := rfl

@[simp]
theorem circProd_cons (n : ℕ) {A : Type*} [NaryEllipticRing n A] (a : A) (as : List A) :
    circProd n (a :: as) = circ n a (circProd n as) := rfl

theorem circProd_append (n : ℕ) {A : Type*} [NaryEllipticRing n A] (as bs : List A) :
    circProd n (as ++ bs) = circ n (circProd n as) (circProd n bs) := by
  induction as with
  | nil => simp [one_circ]
  | cons a as ih => simp [ih, circ_assoc]

end NaryEllipticRing

/-! ### Morphisms and Equivalences of `n`-ary Elliptic Rings -/

/-- A morphism of `n`-ary elliptic rings preserves `op`, `circ`, and `one`. -/
structure NaryEllipticRingHom (n : ℕ) (A B : Type*)
    [NaryEllipticRing n A] [NaryEllipticRing n B]
    extends NaryEllipticGroupHom n A B where
  /-- Preservation of `one`. -/
  map_one' : toFun (NaryEllipticRing.one n) = NaryEllipticRing.one n
  /-- Preservation of `circ`. -/
  map_circ' : ∀ x y : A, toFun (NaryEllipticRing.circ n x y) =
    NaryEllipticRing.circ n (toFun x) (toFun y)

namespace NaryEllipticRingHom

/-- The identity morphism on an `n`-ary elliptic ring. -/
def id (A : Type*) {n : ℕ} [NaryEllipticRing n A] : NaryEllipticRingHom n A A where
  toFun := _root_.id
  map_op' _ := rfl
  map_one' := rfl
  map_circ' _ _ := rfl

section
variable {n : ℕ} {A B C : Type*}
  [NaryEllipticRing n A] [NaryEllipticRing n B] [NaryEllipticRing n C]

instance instFunLike : FunLike (NaryEllipticRingHom n A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk hf _ _ =>
    cases g with | mk hg _ _ =>
    congr; exact DFunLike.coe_injective h

@[ext]
theorem ext {f g : NaryEllipticRingHom n A B} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem map_op (f : NaryEllipticRingHom n A B) (a : Fin n → A) :
    f (op a) = op (f ∘ a) :=
  f.map_op' a

@[simp]
theorem map_one (f : NaryEllipticRingHom n A B) :
    f (NaryEllipticRing.one n) = NaryEllipticRing.one n :=
  f.map_one'

@[simp]
theorem map_circ (f : NaryEllipticRingHom n A B) (x y : A) :
    f (NaryEllipticRing.circ n x y) = NaryEllipticRing.circ n (f x) (f y) :=
  f.map_circ' x y

/-- Composition of morphisms of `n`-ary elliptic rings. -/
def comp (g : NaryEllipticRingHom n B C) (f : NaryEllipticRingHom n A B) :
    NaryEllipticRingHom n A C where
  toFun := g ∘ f
  map_op' a := by
    change g (f (op a)) = op ((g ∘ f) ∘ a)
    rw [f.map_op, g.map_op]; rfl
  map_one' := by
    change g (f (NaryEllipticRing.one n)) = NaryEllipticRing.one n
    rw [f.map_one, g.map_one]
  map_circ' x y := by
    change g (f (NaryEllipticRing.circ n x y)) = NaryEllipticRing.circ n (g (f x)) (g (f y))
    rw [f.map_circ, g.map_circ]

@[simp]
theorem comp_apply (g : NaryEllipticRingHom n B C) (f : NaryEllipticRingHom n A B) (x : A) :
    g.comp f x = g (f x) := rfl

end

end NaryEllipticRingHom

/-- An equivalence (isomorphism) of `n`-ary elliptic rings. -/
structure NaryEllipticRingEquiv (n : ℕ) (A B : Type*)
    [NaryEllipticRing n A] [NaryEllipticRing n B] extends A ≃ B where
  /-- Preservation of `op`. -/
  map_op' : ∀ a : Fin n → A, toFun (op a) = op (toFun ∘ a)
  /-- Preservation of `one`. -/
  map_one' : toFun (NaryEllipticRing.one n) = NaryEllipticRing.one n
  /-- Preservation of `circ`. -/
  map_circ' : ∀ x y : A, toFun (NaryEllipticRing.circ n x y) =
    NaryEllipticRing.circ n (toFun x) (toFun y)

namespace NaryEllipticRingEquiv

/-- The identity equivalence on an `n`-ary elliptic ring. -/
def refl (A : Type*) {n : ℕ} [NaryEllipticRing n A] : NaryEllipticRingEquiv n A A where
  toEquiv := Equiv.refl A
  map_op' _ := rfl
  map_one' := rfl
  map_circ' _ _ := rfl

section
variable {n : ℕ} {A B C : Type*}
  [NaryEllipticRing n A] [NaryEllipticRing n B] [NaryEllipticRing n C]

instance instEquivLike : EquivLike (NaryEllipticRingEquiv n A B) A B where
  coe f := f.toEquiv
  inv f := f.toEquiv.symm
  left_inv f := f.toEquiv.left_inv
  right_inv f := f.toEquiv.right_inv
  coe_injective' f g h₁ _ := by
    cases f; cases g; congr; exact Equiv.coe_fn_injective h₁

@[ext]
theorem ext {f g : NaryEllipticRingEquiv n A B} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem map_op (f : NaryEllipticRingEquiv n A B) (a : Fin n → A) :
    f (op a) = op (f ∘ a) :=
  f.map_op' a

@[simp]
theorem map_one (f : NaryEllipticRingEquiv n A B) :
    f (NaryEllipticRing.one n) = NaryEllipticRing.one n :=
  f.map_one'

@[simp]
theorem map_circ (f : NaryEllipticRingEquiv n A B) (x y : A) :
    f (NaryEllipticRing.circ n x y) = NaryEllipticRing.circ n (f x) (f y) :=
  f.map_circ' x y

/-- Forgetfulness to a morphism of `n`-ary elliptic rings. -/
def toNaryEllipticRingHom (f : NaryEllipticRingEquiv n A B) : NaryEllipticRingHom n A B where
  toFun := f
  map_op' := f.map_op'
  map_one' := f.map_one'
  map_circ' := f.map_circ'

/-- Inverse equivalence of an `n`-ary elliptic ring isomorphism. -/
def symm (f : NaryEllipticRingEquiv n A B) : NaryEllipticRingEquiv n B A where
  toEquiv := f.toEquiv.symm
  map_op' a := by
    apply f.toEquiv.injective
    have hcomp : f ∘ (f.toEquiv.symm ∘ a) = a := by
      ext i; exact f.toEquiv.apply_symm_apply (a i)
    calc
      f (f.toEquiv.symm (op a)) = op a := f.toEquiv.apply_symm_apply _
      _ = op (f ∘ (f.toEquiv.symm ∘ a)) := by rw [hcomp]
      _ = f (op (f.toEquiv.symm ∘ a)) := (f.map_op _).symm
  map_one' := by
    apply f.toEquiv.injective
    change f.toEquiv (f.toEquiv.symm (NaryEllipticRing.one n)) = f (NaryEllipticRing.one n)
    rw [f.toEquiv.apply_symm_apply, f.map_one]
  map_circ' x y := by
    apply f.toEquiv.injective
    change f.toEquiv (f.toEquiv.symm (NaryEllipticRing.circ n x y)) =
      f (NaryEllipticRing.circ n (f.toEquiv.symm x) (f.toEquiv.symm y))
    rw [f.toEquiv.apply_symm_apply, f.map_circ]
    change NaryEllipticRing.circ n x y =
      NaryEllipticRing.circ n (f.toEquiv (f.toEquiv.symm x)) (f.toEquiv (f.toEquiv.symm y))
    rw [f.toEquiv.apply_symm_apply, f.toEquiv.apply_symm_apply]

/-- Composition of `n`-ary elliptic ring isomorphisms. -/
def trans (f : NaryEllipticRingEquiv n A B) (g : NaryEllipticRingEquiv n B C) :
    NaryEllipticRingEquiv n A C where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_op' a := by
    change g (f (op a)) = op ((g ∘ f) ∘ a)
    rw [f.map_op, g.map_op]; rfl
  map_one' := by
    change g (f (NaryEllipticRing.one n)) = NaryEllipticRing.one n
    rw [f.map_one, g.map_one]
  map_circ' x y := by
    change g (f (NaryEllipticRing.circ n x y)) = NaryEllipticRing.circ n (g (f x)) (g (f y))
    rw [f.map_circ, g.map_circ]

end

end NaryEllipticRingEquiv

/-! ### Conditional Ring Descent Along an Absorbing Basepoint -/

/-- When `3 ≤ n` and `o : A` is an absorbing element (`∀ b, circ n o b = o`), one-step descent
at `o` satisfies `(n - 1)`-ary distributivity and produces an `(n - 1)`-ary elliptic ring
structure on `A`. -/
@[instance_reducible]
def descendNaryEllipticRing {n : ℕ} {A : Type*} [NaryEllipticRing n A]
    (o : A) (ho : NaryEllipticRing.IsAbsorbing n o) (hn : 3 ≤ n) :
    NaryEllipticRing (n - 1) A :=
  let _ := descendNaryEllipticGroup o hn
  { op := descendOp o
    two_le := by omega
    eg1 := (descendNaryEllipticGroup o hn).eg1
    eg2 := (descendNaryEllipticGroup o hn).eg2
    eg3 := (descendNaryEllipticGroup o hn).eg3
    circ := NaryEllipticRing.circ n
    one := NaryEllipticRing.one n
    circ_assoc := NaryEllipticRing.circ_assoc
    one_circ := NaryEllipticRing.one_circ
    circ_comm := NaryEllipticRing.circ_comm
    distrib_right := fun a b ↦ by
      change NaryEllipticRing.circ n (op (snocN (one_le A) a o)) b =
        op (snocN (one_le A) (fun i ↦ NaryEllipticRing.circ n (a i) b) o)
      rw [NaryEllipticRing.distrib_right]
      congr 1
      ext ⟨k, hk⟩
      by_cases hkn : k < n - 1
      · simp [snocN_apply, hkn]
      · have hk_eq : k = n - 1 := by omega
        subst hk_eq
        simp [snocN_apply, ho b] }

/-- One-step descent along `o : A` satisfies `(n - 1)`-ary distributivity over `∘_n` iff `o`
is an absorbing element (`∀ b, circ n o b = o`). -/
theorem descendNaryEllipticRing_distrib_iff {n : ℕ} {A : Type*} [NaryEllipticRing n A] (o : A) :
    (∀ (a : Fin (n - 1) → A) (b : A),
      NaryEllipticRing.circ n (descendOp o a) b =
        descendOp o (fun i ↦ NaryEllipticRing.circ n (a i) b)) ↔
      NaryEllipticRing.IsAbsorbing n o := by
  constructor
  · intro hdistrib b
    let a : Fin (n - 1) → A := fun _ ↦ NaryEllipticRing.one n
    have h := hdistrib a b
    rw [descendOp_def, descendOp_def] at h
    rw [NaryEllipticRing.distrib_right] at h
    have hcomp :
        (fun i : Fin n ↦ NaryEllipticRing.circ n (snocN (one_le A) a o i) b) =
          snocN (one_le A) (fun i ↦ NaryEllipticRing.circ n (a i) b)
            (NaryEllipticRing.circ n o b) :=
      comp_snocN (fun x ↦ NaryEllipticRing.circ n x b) (one_le A) a o
    rw [hcomp] at h
    exact (op_snocN_right_inj (one_le A)).mp h
  · intro ho a b
    rw [descendOp_def, descendOp_def, NaryEllipticRing.distrib_right]
    congr 1
    ext ⟨k, hk⟩
    by_cases hkn : k < n - 1
    · simp [snocN_apply, hkn]
    · have hk_eq : k = n - 1 := by omega
      subst hk_eq
      simp [snocN_apply, ho b]

/-! ### `n`-ary Elliptic Ideals -/

/-- An `n`-ary ideal `I` of an `n`-ary elliptic ring `A` is a subset (possibly empty) closed under
the `n`-ary operation `(I1)` and multiplicative absorption `(I2)`. -/
@[ext]
structure NaryEllipticIdeal (n : ℕ) (A : Type*) [NaryEllipticRing n A] where
  /-- Underlying carrier subset of `A`. -/
  carrier : Set A
  /-- `(I1)`: closed under `op`. -/
  op_mem' : ∀ a : Fin n → A, (∀ i, a i ∈ carrier) → op a ∈ carrier
  /-- `(I2)`: closed under left multiplication by any element of `A`. -/
  circ_mem' : ∀ a r : A, r ∈ carrier → NaryEllipticRing.circ n a r ∈ carrier

namespace NaryEllipticIdeal

section

variable {n : ℕ} {A : Type*} [NaryEllipticRing n A]

instance instSetLike : SetLike (NaryEllipticIdeal n A) A where
  coe := carrier
  coe_injective I J h := by cases I; cases J; congr

instance instPartialOrder : PartialOrder (NaryEllipticIdeal n A) :=
  PartialOrder.ofSetLike (NaryEllipticIdeal n A)

@[simp]
theorem mem_carrier {I : NaryEllipticIdeal n A} {x : A} : x ∈ I.carrier ↔ x ∈ I := Iff.rfl

theorem op_mem (I : NaryEllipticIdeal n A) {a : Fin n → A} (ha : ∀ i, a i ∈ I) :
    op a ∈ I :=
  I.op_mem' a ha

theorem circ_mem_left (I : NaryEllipticIdeal n A) (a : A) {r : A} (hr : r ∈ I) :
    NaryEllipticRing.circ n a r ∈ I :=
  I.circ_mem' a r hr

theorem circ_mem_right (I : NaryEllipticIdeal n A) {r : A} (hr : r ∈ I) (a : A) :
    NaryEllipticRing.circ n r a ∈ I := by
  rw [NaryEllipticRing.circ_comm]; exact I.circ_mem' a r hr

/-- The empty `n`-ary elliptic ideal `∅`. -/
instance instBot : Bot (NaryEllipticIdeal n A) where
  bot :=
    { carrier := ∅
      op_mem' := fun _ h ↦ h ⟨0, Nat.zero_lt_of_lt (two_le (n := n) A)⟩
      circ_mem' := fun _ _ hr ↦ hr }

/-- The whole ring `A` as an `n`-ary elliptic ideal. -/
instance instTop : Top (NaryEllipticIdeal n A) where
  top :=
    { carrier := Set.univ
      op_mem' := fun _ _ ↦ Set.mem_univ _
      circ_mem' := fun _ _ _ ↦ Set.mem_univ _ }

@[simp]
theorem mem_bot {x : A} : x ∉ (⊥ : NaryEllipticIdeal n A) :=
  id

@[simp]
theorem mem_top {x : A} : x ∈ (⊤ : NaryEllipticIdeal n A) :=
  trivial

/-- Any ideal containing a `∘_n`-unit equals `⊤`. -/
theorem eq_top_of_unit {I : NaryEllipticIdeal n A} {u : A}
    (hu : NaryEllipticRing.IsCircUnit n u) (huI : u ∈ I) : I = ⊤ := by
  rcases hu with ⟨v, huv⟩
  ext x
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have h1 : NaryEllipticRing.one n ∈ I := by
    rw [← huv]; exact I.circ_mem_right huI v
  have hx : NaryEllipticRing.circ n x (NaryEllipticRing.one n) = x :=
    NaryEllipticRing.circ_one n x
  rw [← hx]
  exact I.circ_mem_left x h1

theorem eq_top_iff_one_mem (I : NaryEllipticIdeal n A) :
    I = ⊤ ↔ NaryEllipticRing.one n ∈ I := by
  refine ⟨fun h ↦ by subst h; trivial, fun h1 ↦ ?_⟩
  exact eq_top_of_unit (NaryEllipticRing.isCircUnit_one n) h1

end

/-- The principal `n`-ary ideal `(a) := { a ∘_n r | r ∈ A }`. -/
def principal (n : ℕ) {A : Type*} [NaryEllipticRing n A] (a : A) : NaryEllipticIdeal n A where
  carrier := { x | ∃ r : A, x = NaryEllipticRing.circ n a r }
  op_mem' x hx := by
    choose r hr using hx
    refine ⟨op r, ?_⟩
    rw [NaryEllipticRing.distrib_left]
    congr 1; ext i; exact hr i
  circ_mem' b x hx := by
    rcases hx with ⟨r, rfl⟩
    exact ⟨NaryEllipticRing.circ n b r, by
      rw [NaryEllipticRing.circ_comm b (NaryEllipticRing.circ n a r),
        NaryEllipticRing.circ_assoc, NaryEllipticRing.circ_comm r b]⟩

section
variable {n : ℕ} {A : Type*} [NaryEllipticRing n A]

@[simp]
theorem mem_principal {a x : A} :
    x ∈ principal n a ↔ NaryEllipticRing.CircDvd n a x :=
  Iff.rfl

theorem self_mem_principal (a : A) : a ∈ principal n a :=
  ⟨NaryEllipticRing.one n, (NaryEllipticRing.circ_one n a).symm⟩

theorem principal_nonempty (a : A) : (principal n a : Set A).Nonempty :=
  ⟨a, self_mem_principal a⟩

theorem principal_le_iff {a b : A} :
    principal n a ≤ principal n b ↔ NaryEllipticRing.CircDvd n b a := by
  refine ⟨fun h ↦ h (self_mem_principal a), fun hab x hx ↦ ?_⟩
  exact NaryEllipticRing.circDvd_trans hab hx

theorem principal_eq_top_iff {u : A} :
    principal n u = ⊤ ↔ NaryEllipticRing.IsCircUnit n u := by
  rw [eq_top_iff_one_mem, mem_principal, NaryEllipticRing.circDvd_one_iff]

theorem principal_eq_principal_iff_dvd {a b : A} :
    principal n a = principal n b ↔
      NaryEllipticRing.CircDvd n b a ∧ NaryEllipticRing.CircDvd n a b := by
  refine ⟨fun h ↦ ⟨principal_le_iff.mp h.le, principal_le_iff.mp h.ge⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  exact le_antisymm (principal_le_iff.mpr h1) (principal_le_iff.mpr h2)

theorem isCircAssociate_imp_principal_eq {a b : A}
    (h : NaryEllipticRing.IsCircAssociate n a b) :
    principal n a = principal n b :=
  principal_eq_principal_iff_dvd.mpr ⟨h.circDvd, (NaryEllipticRing.isCircAssociate_symm h).circDvd⟩

/-- Inductive closure under `op` used to define products of `n`-ary ideals. -/
inductive opClosure (S : Set A) : A → Prop
  | base {x : A} : x ∈ S → opClosure S x
  | op {a : Fin n → A} : (∀ i, opClosure S (a i)) → opClosure S (op a)

/-- The `n`-ary ideal generated by `{ x ∘_n y | x ∈ I, y ∈ J }`. -/
def mul (I J : NaryEllipticIdeal n A) : NaryEllipticIdeal n A where
  carrier := { z | opClosure (n := n) { w | ∃ x ∈ I, ∃ y ∈ J, w = NaryEllipticRing.circ n x y } z }
  op_mem' _ ha := opClosure.op ha
  circ_mem' a r hr := by
    induction hr with
    | base h =>
      rcases h with ⟨x, hx, y, hy, rfl⟩
      refine opClosure.base ⟨NaryEllipticRing.circ n a x, I.circ_mem_left a hx, y, hy, ?_⟩
      exact (NaryEllipticRing.circ_assoc a x y).symm
    | op ha ih =>
      rw [NaryEllipticRing.distrib_left]
      exact opClosure.op ih

instance instCommMonoid : CommMonoid (NaryEllipticIdeal n A) where
  mul := mul
  one := ⊤
  mul_assoc I J K := by
    have hcomm : ∀ X Y : NaryEllipticIdeal n A, mul X Y = mul Y X := by
      have hle : ∀ X Y : NaryEllipticIdeal n A, mul X Y ≤ mul Y X := by
        intro X Y z hz
        induction hz with
        | base h =>
          rcases h with ⟨x, hx, y, hy, rfl⟩
          exact opClosure.base ⟨y, hy, x, hx, NaryEllipticRing.circ_comm x y⟩
        | op _ ih => exact (mul Y X).op_mem ih
      exact fun X Y ↦ le_antisymm (hle X Y) (hle Y X)
    have hassoc_le : ∀ X Y Z : NaryEllipticIdeal n A,
        mul (mul X Y) Z ≤ mul X (mul Y Z) := by
      intro X Y Z z hz
      induction hz with
      | base h =>
        rcases h with ⟨u, hu, z', hz', rfl⟩
        induction hu with
        | base hu' =>
          rcases hu' with ⟨x, hx, y, hy, rfl⟩
          exact opClosure.base ⟨x, hx, NaryEllipticRing.circ n y z',
            opClosure.base ⟨y, hy, z', hz', rfl⟩, NaryEllipticRing.circ_assoc x y z'⟩
        | op _ ih =>
          rw [NaryEllipticRing.distrib_right]
          exact (mul X (mul Y Z)).op_mem ih
      | op _ ih => exact (mul X (mul Y Z)).op_mem ih
    refine le_antisymm (hassoc_le I J K) ?_
    calc
      mul I (mul J K) = mul (mul K J) I := by rw [hcomm I, hcomm J K]
      _ ≤ mul K (mul J I) := hassoc_le K J I
      _ = mul (mul I J) K := by rw [hcomm K, hcomm J I]
  one_mul I := by
    apply le_antisymm
    · intro z hz
      induction hz with
      | base h =>
        rcases h with ⟨x, _, y, hy, rfl⟩
        exact I.circ_mem_left x hy
      | op _ ih => exact I.op_mem ih
    · intro y hy
      exact opClosure.base ⟨NaryEllipticRing.one n, trivial, y, hy,
        (NaryEllipticRing.one_circ y).symm⟩
  mul_one I := by
    change mul I ⊤ = I
    have hcomm : mul I ⊤ = mul ⊤ I := by
      have hle : ∀ X Y : NaryEllipticIdeal n A, mul X Y ≤ mul Y X := by
        intro X Y z hz
        induction hz with
        | base h =>
          rcases h with ⟨x, hx, y, hy, rfl⟩
          exact opClosure.base ⟨y, hy, x, hx, NaryEllipticRing.circ_comm x y⟩
        | op _ ih => exact (mul Y X).op_mem ih
      exact le_antisymm (hle I ⊤) (hle ⊤ I)
    rw [hcomm]
    apply le_antisymm
    · intro z hz
      induction hz with
      | base h =>
        rcases h with ⟨x, _, y, hy, rfl⟩
        exact I.circ_mem_left x hy
      | op _ ih => exact I.op_mem ih
    · intro y hy
      exact opClosure.base ⟨NaryEllipticRing.one n, trivial, y, hy,
        (NaryEllipticRing.one_circ y).symm⟩
  mul_comm I J := by
    have hle : ∀ X Y : NaryEllipticIdeal n A, mul X Y ≤ mul Y X := by
      intro X Y z hz
      induction hz with
      | base h =>
        rcases h with ⟨x, hx, y, hy, rfl⟩
        exact opClosure.base ⟨y, hy, x, hx, NaryEllipticRing.circ_comm x y⟩
      | op _ ih => exact (mul Y X).op_mem ih
    exact le_antisymm (hle I J) (hle J I)

theorem one_eq_top : (1 : NaryEllipticIdeal n A) = ⊤ := rfl

@[simp]
theorem top_mul (I : NaryEllipticIdeal n A) : (⊤ : NaryEllipticIdeal n A) * I = I :=
  one_mul I

@[simp]
theorem mul_top (I : NaryEllipticIdeal n A) : I * (⊤ : NaryEllipticIdeal n A) = I := by
  rw [mul_comm, top_mul]

theorem mul_mem_of_mem {I J : NaryEllipticIdeal n A} {x y : A} (hx : x ∈ I) (hy : y ∈ J) :
    NaryEllipticRing.circ n x y ∈ I * J :=
  opClosure.base ⟨x, hx, y, hy, rfl⟩

@[simp]
theorem principal_mul_principal (a b : A) :
    principal n a * principal n b = principal n (NaryEllipticRing.circ n a b) := by
  apply le_antisymm
  · intro z hz
    induction hz with
    | base h =>
      rcases h with ⟨x, ⟨r, rfl⟩, y, ⟨s, rfl⟩, rfl⟩
      exact ⟨NaryEllipticRing.circ n r s, by
        rw [NaryEllipticRing.circ_assoc, NaryEllipticRing.circ_assoc,
          ← NaryEllipticRing.circ_assoc r b s, NaryEllipticRing.circ_comm r b,
          NaryEllipticRing.circ_assoc b r s]⟩
    | op ha ih =>
      exact (principal n (NaryEllipticRing.circ n a b)).op_mem ih
  · rintro z ⟨r, rfl⟩
    rw [NaryEllipticRing.circ_assoc]
    exact mul_mem_of_mem (self_mem_principal a)
      ⟨r, rfl⟩

/-- Preimage of an `n`-ary ideal along a morphism of `n`-ary elliptic rings. -/
def comap {B : Type*} [NaryEllipticRing n B] (f : NaryEllipticRingHom n A B)
    (J : NaryEllipticIdeal n B) : NaryEllipticIdeal n A where
  carrier := f ⁻¹' (J : Set B)
  op_mem' a ha := by
    change f (op a) ∈ J
    rw [f.map_op]
    exact J.op_mem ha
  circ_mem' a r hr := by
    change f (NaryEllipticRing.circ n a r) ∈ J
    rw [f.map_circ]
    exact J.circ_mem_left (f a) hr

end

end NaryEllipticIdeal

/-! ### Congruences from Ideals and Quotient `n`-ary Elliptic Rings -/

section Quotient

variable {n : ℕ} {A : Type*} [NaryEllipticRing n A]

/-- Congruence relation `~_I` on `A` determined by an ideal `I`. For `I` nonempty, `x ~_I y`
holds iff there exist `a, b : Fin (n - 1) → I` such that `op (consN hn x a) = op (consN hn y b)`.
For `I` empty, `~_I` is equality. -/
def IdealCongruenceRel (I : NaryEllipticIdeal n A) (x y : A) : Prop :=
  ((I : Set A).Nonempty ∧
    ∃ a b : Fin (n - 1) → A, (∀ i, a i ∈ I) ∧ (∀ i, b i ∈ I) ∧
      op (consN (one_le A) x a) = op (consN (one_le A) y b)) ∨
  (¬ (I : Set A).Nonempty ∧ x = y)

theorem idealCongruenceRel_nonempty {I : NaryEllipticIdeal n A}
    (hI : (I : Set A).Nonempty) (x y : A) :
    IdealCongruenceRel I x y ↔
      ∃ a b : Fin (n - 1) → A, (∀ i, a i ∈ I) ∧ (∀ i, b i ∈ I) ∧
        op (consN (one_le A) x a) = op (consN (one_le A) y b) := by
  simp [IdealCongruenceRel, hI]

theorem idealCongruenceRel_empty {I : NaryEllipticIdeal n A}
    (hI : ¬ (I : Set A).Nonempty) (x y : A) :
    IdealCongruenceRel I x y ↔ x = y := by
  simp [IdealCongruenceRel, hI]

/-- Explicit characterization of the congruence `~_I`: `x ~_I y` iff there exist
`a, b : Fin (n - 1) → I` such that `x = op (consN (one_le A) (op (consN (one_le A) y b)) a)`. -/
theorem idealCongruenceRel_iff_explicit {I : NaryEllipticIdeal n A}
    (hI : (I : Set A).Nonempty) (x y : A) :
    IdealCongruenceRel I x y ↔
      ∃ a b : Fin (n - 1) → A, (∀ i, a i ∈ I) ∧ (∀ i, b i ∈ I) ∧
        x = op (consN (one_le A) (op (consN (one_le A) y b)) a) := by
  rw [idealCongruenceRel_nonempty hI]
  constructor
  · rintro ⟨a, b, ha, hb, heq⟩
    refine ⟨a, b, ha, hb, ?_⟩
    have := congrArg (fun t ↦ op (consN (one_le A) t a)) heq
    rwa [op_consN_op_consN] at this
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨a, b, ha, hb, ?_⟩
    rw [op_consN_op_consN]

theorem idealCongruenceRel_refl (I : NaryEllipticIdeal n A) (x : A) :
    IdealCongruenceRel I x x := by
  by_cases hI : (I : Set A).Nonempty
  · obtain ⟨c, hc⟩ := hI
    rw [idealCongruenceRel_nonempty ⟨c, hc⟩]
    exact ⟨fun _ ↦ c, fun _ ↦ c, fun _ ↦ hc, fun _ ↦ hc, rfl⟩
  · rw [idealCongruenceRel_empty hI]

theorem idealCongruenceRel_symm (I : NaryEllipticIdeal n A) {x y : A}
    (h : IdealCongruenceRel I x y) : IdealCongruenceRel I y x := by
  by_cases hI : (I : Set A).Nonempty
  · rw [idealCongruenceRel_nonempty hI] at h ⊢
    rcases h with ⟨a, b, ha, hb, heq⟩
    exact ⟨b, a, hb, ha, heq.symm⟩
  · rw [idealCongruenceRel_empty hI] at h ⊢
    exact h.symm

/-- Transitivity of `~_I`, proved cleanly for arbitrary `n ≥ 2`
by replacing `z` via `(EG2)` and shuffling via `(EG3)` (`op_consN_consN_consN`). -/
theorem idealCongruenceRel_trans (I : NaryEllipticIdeal n A) {x y z : A}
    (hxy : IdealCongruenceRel I x y) (hyz : IdealCongruenceRel I y z) :
    IdealCongruenceRel I x z := by
  by_cases hI : (I : Set A).Nonempty
  · rw [idealCongruenceRel_nonempty hI] at hxy hyz ⊢
    rcases hxy with ⟨a, b, ha, hb, h1⟩
    rcases hyz with ⟨c, d, hc, hd, h2⟩
    have hy : y = op (consN (one_le A) (op (consN (one_le A) z d)) c) := by
      have := congrArg (fun t ↦ op (consN (one_le A) t c)) h2
      rwa [op_consN_op_consN] at this
    have h2n : 2 ≤ n := two_le A
    let last : Fin (n - 1) := ⟨n - 2, by omega⟩
    let d' : Fin (n - 1) → A := Function.update d last z
    have hdd' : op (consN (one_le A) z d) = op (consN (one_le A) (d last) d') := by
      rw [← op_swap ⟨0, one_le A⟩ ⟨n - 1, by omega⟩ (consN (one_le A) z d)]
      congr 1
      ext ⟨k, hk⟩
      simp only [Function.comp_apply, Equiv.swap_apply_def, consN_apply]
      by_cases hk0 : k = 0
      · subst hk0
        rw [ite_eq_left rfl]; dsimp only
        rw [dite_eq_right (show ¬ n - 1 = 0 by omega), dite_eq_left rfl]; rfl
      · by_cases hkn : k = n - 1
        · subst hkn
          have hne : (⟨n - 1, hk⟩ : Fin n) ≠ ⟨0, one_le A⟩ := fun h ↦ hk0 (congrArg Fin.val h)
          rw [ite_eq_right hne, ite_eq_left rfl]; dsimp only
          rw [dite_eq_left rfl, dite_eq_right hk0]
          have hlast' : (⟨n - 1 - 1, by omega⟩ : Fin (n - 1)) = last := rfl
          rw [hlast']
          simp [d', last]
        · have hne1 : (⟨k, hk⟩ : Fin n) ≠ ⟨0, one_le A⟩ := fun h ↦ hk0 (congrArg Fin.val h)
          have hne2 : (⟨k, hk⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
            fun h ↦ hkn (congrArg Fin.val h)
          rw [ite_eq_right hne1, ite_eq_right hne2]; dsimp only
          rw [dite_eq_right hk0, dite_eq_right hk0]
          have hnel : (⟨k - 1, by omega⟩ : Fin (n - 1)) ≠ last := by
            intro h; exact hkn (by have := congrArg Fin.val h; dsimp [last] at this; omega)
          simp [d', hnel]
    let w : A := op (consN (one_le A) (op (consN (one_le A) (d last) b)) c)
    let e : Fin (n - 1) → A := Function.update d last w
    have hw : w ∈ I := by
      refine I.op_mem (fun i ↦ ?_)
      by_cases hi : i.1 = 0
      · have : i = ⟨0, one_le A⟩ := Fin.ext hi
        subst this; simp only [consN_zero]
        refine I.op_mem (fun j ↦ ?_)
        by_cases hj : j.1 = 0
        · have : j = ⟨0, one_le A⟩ := Fin.ext hj
          subst this; simp [consN_zero, hd last]
        · simp [consN_apply, hj, hb]
      · simp [consN_apply, hi, hc]
    have hfinal : op (consN (one_le A) x a) = op (consN (one_le A) z e) := by
      rw [h1, hy, hdd', op_consN_consN_consN (one_le A) b c d' (d last)]
      change op (consN (one_le A) w d') = op (consN (one_le A) z e)
      rw [← op_swap ⟨0, one_le A⟩ ⟨n - 1, by omega⟩ (consN (one_le A) w d')]
      congr 1
      ext ⟨k, hk⟩
      simp only [Function.comp_apply, Equiv.swap_apply_def, consN_apply]
      by_cases hk0 : k = 0
      · subst hk0
        rw [ite_eq_left rfl]; dsimp only
        rw [dite_eq_right (show ¬ n - 1 = 0 by omega), dite_eq_left rfl]
        have hlast' : (⟨n - 1 - 1, by omega⟩ : Fin (n - 1)) = last := rfl
        rw [hlast']
        simp [d', last]
      · by_cases hkn : k = n - 1
        · subst hkn
          have hne : (⟨n - 1, hk⟩ : Fin n) ≠ ⟨0, one_le A⟩ := fun h ↦ hk0 (congrArg Fin.val h)
          rw [ite_eq_right hne, ite_eq_left rfl]; dsimp only
          rw [dite_eq_left rfl, dite_eq_right hk0]
          have hlast' : (⟨n - 1 - 1, by omega⟩ : Fin (n - 1)) = last := rfl
          rw [hlast']
          simp [e, last]
        · have hne1 : (⟨k, hk⟩ : Fin n) ≠ ⟨0, one_le A⟩ := fun h ↦ hk0 (congrArg Fin.val h)
          have hne2 : (⟨k, hk⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
            fun h ↦ hkn (congrArg Fin.val h)
          rw [ite_eq_right hne1, ite_eq_right hne2]; dsimp only
          rw [dite_eq_right hk0, dite_eq_right hk0]
          have hnel : (⟨k - 1, by omega⟩ : Fin (n - 1)) ≠ last := by
            intro h; exact hkn (by have := congrArg Fin.val h; dsimp [last] at this; omega)
          simp [d', e, hnel]
    refine ⟨a, e, ha, fun i ↦ ?_, hfinal⟩
    by_cases hi : i = last
    · subst hi; simp [e, hw]
    · simp [e, hi, hd i]
  · rw [idealCongruenceRel_empty hI] at hxy hyz ⊢
    exact hxy.trans hyz

theorem idealCongruenceRel_equivalence (I : NaryEllipticIdeal n A) :
    Equivalence (IdealCongruenceRel I) where
  refl := idealCongruenceRel_refl I
  symm := idealCongruenceRel_symm I
  trans := idealCongruenceRel_trans I

/-- Congruence of `~_I` under `∘_n`, proved for arbitrary `n ≥ 2`. -/
theorem idealCongruenceRel_circ (I : NaryEllipticIdeal n A) {x x' y y' : A}
    (hx : IdealCongruenceRel I x x') (hy : IdealCongruenceRel I y y') :
    IdealCongruenceRel I (NaryEllipticRing.circ n x y) (NaryEllipticRing.circ n x' y') := by
  suffices hleft : ∀ u v₁ v₂ : A, IdealCongruenceRel I v₁ v₂ →
      IdealCongruenceRel I (NaryEllipticRing.circ n u v₁) (NaryEllipticRing.circ n u v₂) by
    refine idealCongruenceRel_trans I (hleft x y y' hy) ?_
    rw [NaryEllipticRing.circ_comm x y', NaryEllipticRing.circ_comm x' y']
    exact hleft y' x x' hx
  intro u v₁ v₂ hv
  by_cases hI : (I : Set A).Nonempty
  · rw [idealCongruenceRel_nonempty hI] at hv ⊢
    rcases hv with ⟨a, b, ha, hb, heq⟩
    refine ⟨fun i ↦ NaryEllipticRing.circ n u (a i), fun i ↦ NaryEllipticRing.circ n u (b i),
      fun i ↦ I.circ_mem_left u (ha i), fun i ↦ I.circ_mem_left u (hb i), ?_⟩
    have hcomp (t : A) (c : Fin (n - 1) → A) :
        (fun i : Fin n ↦ NaryEllipticRing.circ n u (consN (one_le A) t c i)) =
          consN (one_le A) (NaryEllipticRing.circ n u t)
            (fun i ↦ NaryEllipticRing.circ n u (c i)) :=
      comp_consN (NaryEllipticRing.circ n u) (one_le A) t c
    rw [← hcomp v₁ a, ← hcomp v₂ b, ← NaryEllipticRing.distrib_left,
      ← NaryEllipticRing.distrib_left, heq]
  · rw [idealCongruenceRel_empty hI] at hv ⊢
    rw [hv]

/-- Congruence of `~_I` under the `n`-ary elliptic group operation `op`, proved for arbitrary
`n ≥ 2` by induction over coordinates. -/
theorem idealCongruenceRel_op (I : NaryEllipticIdeal n A) {x y : Fin n → A}
    (hxy : ∀ i, IdealCongruenceRel I (x i) (y i)) :
    IdealCongruenceRel I (op x) (op y) := by
  have hcons : ∀ (x₀ y₀ : A) (rest : Fin (n - 1) → A),
      IdealCongruenceRel I x₀ y₀ →
      IdealCongruenceRel I (op (consN (one_le A) x₀ rest))
        (op (consN (one_le A) y₀ rest)) := by
    intro x₀ y₀ rest h0
    by_cases hI : (I : Set A).Nonempty
    · rw [idealCongruenceRel_nonempty hI] at h0 ⊢
      rcases h0 with ⟨a, b, ha, hb, heq⟩
      have hx₀ : x₀ = op (consN (one_le A) (op (consN (one_le A) y₀ b)) a) := by
        have := congrArg (fun t ↦ op (consN (one_le A) t a)) heq
        rwa [op_consN_op_consN] at this
      refine ⟨b, a, hb, ha, ?_⟩
      rw [hx₀, op_consN_consN_consN (one_le A) rest a b y₀, op_consN_op_consN]
    · rw [idealCongruenceRel_empty hI] at h0 ⊢
      rw [h0]
  have step (k : ℕ) (hk : k ≤ n) :
      IdealCongruenceRel I (op x)
        (op (fun i : Fin n ↦ if i.1 < k then y i else x i)) := by
    induction k with
    | zero => simpa using idealCongruenceRel_refl I (op x)
    | succ k ih =>
      have hk' : k < n := hk
      refine idealCongruenceRel_trans I (ih (Nat.le_of_lt hk')) ?_
      let f : Fin n → A := fun i ↦ if i.1 < k then y i else x i
      let rest : Fin (n - 1) → A :=
        fun j ↦ f ((Equiv.swap ⟨0, one_le A⟩ ⟨k, hk'⟩) ⟨j.1 + 1, by omega⟩)
      have hf : op f = op (consN (one_le A) (x ⟨k, hk'⟩) rest) := by
        rw [← op_swap ⟨0, one_le A⟩ ⟨k, hk'⟩ f]
        congr 1; ext ⟨j, hj⟩
        rcases j with _ | j
        · simp [consN_zero, f]
        · simp [consN_apply, rest]
      have hg : op (fun i : Fin n ↦ if i.1 < k + 1 then y i else x i) =
          op (consN (one_le A) (y ⟨k, hk'⟩) rest) := by
        rw [← op_swap ⟨0, one_le A⟩ ⟨k, hk'⟩ (fun i : Fin n ↦ if i.1 < k + 1 then y i else x i)]
        congr 1; ext ⟨j, hj⟩
        rcases j with _ | j
        · simp [consN_zero]
        · simp only [Function.comp_apply, consN_apply, show j + 1 ≠ 0 by omega, dite_false,
            Nat.add_sub_cancel, rest, f]
          have hne : (Equiv.swap (⟨0, one_le A⟩ : Fin n) ⟨k, hk'⟩ ⟨j + 1, hj⟩).1 ≠ k := by
            intro hv
            have hswap : Equiv.swap (⟨0, one_le A⟩ : Fin n) ⟨k, hk'⟩ ⟨j + 1, hj⟩ =
                Equiv.swap (⟨0, one_le A⟩ : Fin n) ⟨k, hk'⟩ ⟨0, one_le A⟩ := by
              rw [Equiv.swap_apply_left]; exact Fin.ext hv
            have hinj := (Equiv.swap (⟨0, one_le A⟩ : Fin n) ⟨k, hk'⟩).injective hswap
            exact absurd (congrArg Fin.val hinj) (by dsimp only; omega)
          have hiff : (Equiv.swap (⟨0, one_le A⟩ : Fin n) ⟨k, hk'⟩ ⟨j + 1, hj⟩).1 < k + 1 ↔
              (Equiv.swap (⟨0, one_le A⟩ : Fin n) ⟨k, hk'⟩ ⟨j + 1, hj⟩).1 < k :=
            ⟨fun h ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne, Nat.lt_succ_of_lt⟩
          have hif :
              (if (Equiv.swap (⟨0, one_le A⟩ : Fin n) ⟨k, hk'⟩ ⟨j + 1, hj⟩).1 < k + 1 then
                  y (Equiv.swap (⟨0, one_le A⟩ : Fin n) ⟨k, hk'⟩ ⟨j + 1, hj⟩)
                else x (Equiv.swap (⟨0, one_le A⟩ : Fin n) ⟨k, hk'⟩ ⟨j + 1, hj⟩)) =
                if (Equiv.swap (⟨0, one_le A⟩ : Fin n) ⟨k, hk'⟩ ⟨j + 1, hj⟩).1 < k then
                  y (Equiv.swap (⟨0, one_le A⟩ : Fin n) ⟨k, hk'⟩ ⟨j + 1, hj⟩)
                else x (Equiv.swap (⟨0, one_le A⟩ : Fin n) ⟨k, hk'⟩ ⟨j + 1, hj⟩) := by
            simp only [hiff]
          exact hif
      rw [hf, hg]
      exact hcons (x ⟨k, hk'⟩) (y ⟨k, hk'⟩) rest (hxy ⟨k, hk'⟩)
  simpa using step n (le_refl n)

/-- The setoid on `A` defined by `IdealCongruenceRel I`. -/
def idealSetoid (I : NaryEllipticIdeal n A) : Setoid A where
  r := IdealCongruenceRel I
  iseqv := idealCongruenceRel_equivalence I

/-- The quotient `n`-ary elliptic ring `A / I`. -/
def QuotientRing (I : NaryEllipticIdeal n A) : Type _ :=
  Quotient (idealSetoid I)

namespace QuotientRing

/-- Canonical quotient projection `π : A → QuotientRing I`. -/
def mk (I : NaryEllipticIdeal n A) (x : A) : QuotientRing I :=
  Quotient.mk (idealSetoid I) x

theorem sound {I : NaryEllipticIdeal n A} {x y : A} (h : IdealCongruenceRel I x y) :
    mk I x = mk I y :=
  Quotient.sound h

theorem exact {I : NaryEllipticIdeal n A} {x y : A} (h : mk I x = mk I y) :
    IdealCongruenceRel I x y :=
  Quotient.exact h

theorem mk_surjective (I : NaryEllipticIdeal n A) : Function.Surjective (mk I) :=
  Quotient.mk_surjective

@[elab_as_elim]
theorem ind {I : NaryEllipticIdeal n A} {P : QuotientRing I → Prop}
    (h : ∀ x, P (mk I x)) (q : QuotientRing I) : P q :=
  Quotient.ind h q

/-- The `n`-ary operation on `QuotientRing I`. -/
noncomputable def qOp (I : NaryEllipticIdeal n A) (a : Fin n → QuotientRing I) :
    QuotientRing I :=
  Quotient.liftOn (Quotient.choice (S := fun _ ↦ idealSetoid I) a)
    (fun f ↦ mk I (op f))
    (fun _ _ h ↦ sound (idealCongruenceRel_op I h))

@[simp]
theorem qOp_comp_mk (I : NaryEllipticIdeal n A) (a : Fin n → A) :
    qOp I (mk I ∘ a) = mk I (op a) := by
  have harg : (mk I ∘ a : Fin n → QuotientRing I) =
      (fun i ↦ Quotient.mk (idealSetoid I) (a i)) := rfl
  unfold qOp
  rw [harg, Quotient.choice_eq]
  rfl

/-- The binary multiplication `∘_n` on `QuotientRing I`. -/
def qCirc (I : NaryEllipticIdeal n A) (x y : QuotientRing I) : QuotientRing I :=
  Quotient.liftOn₂ x y (fun a b ↦ mk I (NaryEllipticRing.circ n a b))
    (fun _ _ _ _ ha hb ↦ sound (idealCongruenceRel_circ I ha hb))

@[simp]
theorem qCirc_mk (I : NaryEllipticIdeal n A) (a b : A) :
    qCirc I (mk I a) (mk I b) = mk I (NaryEllipticRing.circ n a b) :=
  rfl

/-- Quotient `n`-ary elliptic ring structure on `QuotientRing I`. -/
noncomputable instance instNaryEllipticRing (I : NaryEllipticIdeal n A) :
    NaryEllipticRing n (QuotientRing I) where
  op := qOp I
  two_le := two_le A
  eg1 σ a := by
    let f : Fin n → A := fun i ↦ Quotient.out (a i)
    have hf : a = mk I ∘ f := funext fun i ↦ (Quotient.out_eq (a i)).symm
    rw [hf]
    change qOp I (mk I ∘ (f ∘ σ)) = qOp I (mk I ∘ f)
    rw [qOp_comp_mk, qOp_comp_mk, eg1]
  eg2 a s := by
    let f : Fin (n - 1) → A := fun i ↦ Quotient.out (a i)
    have hf : a = mk I ∘ f := funext fun i ↦ (Quotient.out_eq (a i)).symm
    rw [hf]
    induction s using QuotientRing.ind with | _ s =>
    have h1 : consN (one_le A) (mk I s) (mk I ∘ f) = mk I ∘ consN (one_le A) s f :=
      (comp_consN (mk I) (one_le A) s f).symm
    change qOp I (consN (one_le A) (qOp I (consN (one_le A) (mk I s) (mk I ∘ f))) (mk I ∘ f)) =
      mk I s
    rw [h1, qOp_comp_mk]
    have h2 : consN (one_le A) (mk I (op (consN (one_le A) s f))) (mk I ∘ f) =
        mk I ∘ consN (one_le A) (op (consN (one_le A) s f)) f :=
      (comp_consN (mk I) (one_le A) (op (consN (one_le A) s f)) f).symm
    rw [h2, qOp_comp_mk, op_consN_op_consN]
  eg3 x y w z := by
    let fx : Fin (n - 1) → A := fun i ↦ Quotient.out (x i)
    let fy : Fin (n - 1) → A := fun i ↦ Quotient.out (y i)
    let fw : Fin (n - 1) → A := fun i ↦ Quotient.out (w i)
    have hx : x = mk I ∘ fx := funext fun i ↦ (Quotient.out_eq (x i)).symm
    have hy : y = mk I ∘ fy := funext fun i ↦ (Quotient.out_eq (y i)).symm
    have hw : w = mk I ∘ fw := funext fun i ↦ (Quotient.out_eq (w i)).symm
    rw [hx, hy, hw]
    induction z using QuotientRing.ind with | _ z =>
    change qOp I (snocN (one_le A) (mk I ∘ fx) (qOp I (snocN (one_le A) (mk I ∘ fy)
        (qOp I (consN (one_le A) (mk I z) (mk I ∘ fw)))))) =
      qOp I (snocN (one_le A) (mk I ∘ fw) (qOp I (snocN (one_le A) (mk I ∘ fy)
        (qOp I (consN (one_le A) (mk I z) (mk I ∘ fx))))))
    have hcons (t : A) (u : Fin (n - 1) → A) :
        consN (one_le A) (mk I t) (mk I ∘ u) = mk I ∘ consN (one_le A) t u :=
      (comp_consN (mk I) (one_le A) t u).symm
    have hsnoc (u : Fin (n - 1) → A) (t : A) :
        snocN (one_le A) (mk I ∘ u) (mk I t) = mk I ∘ snocN (one_le A) u t :=
      (comp_snocN (mk I) (one_le A) u t).symm
    rw [hcons z fw, hcons z fx, qOp_comp_mk, qOp_comp_mk,
      hsnoc fy, hsnoc fy, qOp_comp_mk, qOp_comp_mk,
      hsnoc fx, hsnoc fw, qOp_comp_mk, qOp_comp_mk,
      eg3 fx fy fw z]
  circ := qCirc I
  one := mk I (NaryEllipticRing.one n)
  circ_assoc a b c := by
    induction a using QuotientRing.ind with | _ a =>
    induction b using QuotientRing.ind with | _ b =>
    induction c using QuotientRing.ind with | _ c =>
    change mk I (NaryEllipticRing.circ n (NaryEllipticRing.circ n a b) c) =
      mk I (NaryEllipticRing.circ n a (NaryEllipticRing.circ n b c))
    rw [NaryEllipticRing.circ_assoc]
  one_circ a := by
    induction a using QuotientRing.ind with | _ a =>
    change mk I (NaryEllipticRing.circ n (NaryEllipticRing.one n) a) = mk I a
    rw [NaryEllipticRing.one_circ]
  circ_comm a b := by
    induction a using QuotientRing.ind with | _ a =>
    induction b using QuotientRing.ind with | _ b =>
    change mk I (NaryEllipticRing.circ n a b) = mk I (NaryEllipticRing.circ n b a)
    rw [NaryEllipticRing.circ_comm]
  distrib_right a b := by
    let fa : Fin n → A := fun i ↦ Quotient.out (a i)
    have ha : a = mk I ∘ fa := funext fun i ↦ (Quotient.out_eq (a i)).symm
    rw [ha]
    induction b using QuotientRing.ind with | _ b =>
    change qCirc I (qOp I (mk I ∘ fa)) (mk I b) =
      qOp I (fun i ↦ qCirc I (mk I (fa i)) (mk I b))
    rw [qOp_comp_mk, qCirc_mk, NaryEllipticRing.distrib_right]
    have hfun : (fun i ↦ qCirc I (mk I (fa i)) (mk I b)) =
        mk I ∘ (fun i ↦ NaryEllipticRing.circ n (fa i) b) := rfl
    rw [hfun, qOp_comp_mk]

/-- Canonical quotient surjection `π : A → QuotientRing I` as a `NaryEllipticRingHom`. -/
noncomputable def quotientHom (I : NaryEllipticIdeal n A) :
    NaryEllipticRingHom n A (QuotientRing I) where
  toFun := mk I
  map_op' a := (qOp_comp_mk I a).symm
  map_one' := rfl
  map_circ' _ _ := rfl

@[simp]
theorem quotientHom_apply (I : NaryEllipticIdeal n A) (x : A) : quotientHom I x = mk I x :=
  rfl

theorem quotientHom_surjective (I : NaryEllipticIdeal n A) :
    Function.Surjective (quotientHom I) :=
  mk_surjective I

end QuotientRing

end Quotient

/-! ### Cancellativity, Irreducibles, Primes, Maximal Ideals, and Fields -/

namespace NaryEllipticRing

section Arithmetic

/-- An `n`-ary elliptic ring `A` is `∘_n`-cancellative if whenever
`a ∘_n b = a ∘_n c`, either `b = c` or `a` is an absorbing element of `A`. -/
def IsNaryCancellative (n : ℕ) (A : Type*) [NaryEllipticRing n A] : Prop :=
  ∀ a b c : A, circ n a b = circ n a c → b = c ∨ IsAbsorbing n a

/-- A non-unit `p : A` is `∘_n`-irreducible (an atom) if `p = a ∘_n b` implies
`a` is a `∘_n`-unit or `b` is a `∘_n`-unit. -/
def IsNaryIrreducible (n : ℕ) {A : Type*} [NaryEllipticRing n A] (p : A) : Prop :=
  ¬ IsCircUnit n p ∧ ∀ a b : A, p = circ n a b → IsCircUnit n a ∨ IsCircUnit n b

/-- Sharp ACCP condition on `A`: strict ascending chain condition on principal `n`-ary ideals. -/
def SatisfiesACCP (n : ℕ) (A : Type*) [NaryEllipticRing n A] : Prop :=
  WellFounded (fun a b : A ↦
    NaryEllipticIdeal.principal n b < NaryEllipticIdeal.principal n a)

/-- A non-unit `p : A` is `∘_n`-prime if `(p)` is a `∘_n`-prime ideal. -/
def IsNaryPrime (n : ℕ) {A : Type*} [NaryEllipticRing n A] (p : A) : Prop :=
  ¬ IsCircUnit n p ∧
    (NaryEllipticIdeal.principal n p ≠ ⊤ ∧
      ∀ a b : A, circ n a b ∈ NaryEllipticIdeal.principal n p →
        a ∈ NaryEllipticIdeal.principal n p ∨ b ∈ NaryEllipticIdeal.principal n p)

/-- An `n`-ary elliptic ring `A` is an `n`-ary elliptic field if every element of `A`
(except possibly an absorbing element `z`) is a `∘_n`-unit. -/
def IsNaryField (n : ℕ) (A : Type*) [NaryEllipticRing n A] : Prop :=
  ∀ a : A, IsAbsorbing n a ∨ IsCircUnit n a

section

variable {n : ℕ} {A : Type*} [NaryEllipticRing n A]

/-- If `A` is `∘_n`-cancellative, every non-absorbing element is cancellative. -/
theorem IsNaryCancellative.cancel_left (hA : IsNaryCancellative n A) {a b c : A}
    (ha : ¬ IsAbsorbing n a) (h : circ n a b = circ n a c) : b = c :=
  (hA a b c h).resolve_right ha

/-- In a `∘_n`-cancellative `n`-ary elliptic ring, mutual `∘_n`-divisibility implies
`∘_n`-association. -/
theorem IsNaryCancellative.isCircAssociate_of_dvd_of_dvd (hA : IsNaryCancellative n A)
    {a b : A} (hab : CircDvd n a b) (hba : CircDvd n b a) :
    IsCircAssociate n a b := by
  rcases hab with ⟨r, rfl⟩
  rcases hba with ⟨s, hs⟩
  have heq : circ n a (one n) = circ n a (circ n r s) := by
    rw [circ_one]
    conv_lhs => rw [hs]
    exact circ_assoc a r s
  rcases hA a (one n) (circ n r s) heq with hrs | habs
  · exact ⟨s, ⟨r, by rw [circ_comm, hrs]⟩, hs⟩
  · rw [habs r]
    exact isCircAssociate_refl n a

/-- In a `∘_n`-cancellative `n`-ary elliptic ring, two elements generate the same principal ideal
iff they are `∘_n`-associates. -/
theorem IsNaryCancellative.principal_eq_iff_isCircAssociate (hA : IsNaryCancellative n A)
    {a b : A} :
    NaryEllipticIdeal.principal n a = NaryEllipticIdeal.principal n b ↔
      IsCircAssociate n a b :=
  ⟨fun h ↦
    let ⟨hba, hab⟩ := NaryEllipticIdeal.principal_eq_principal_iff_dvd.mp h
    hA.isCircAssociate_of_dvd_of_dvd hab hba,
   NaryEllipticIdeal.isCircAssociate_imp_principal_eq⟩

/-- In a sharp `∘_n`-cancellative `n`-ary elliptic ring (`one n` is the only unit),
mutual `∘_n`-divisibility implies equality. -/
theorem IsNaryCancellative.antisymm_of_sharp (hA : IsNaryCancellative n A)
    (hsharp : ∀ u : A, IsCircUnit n u → u = one n) {a b : A}
    (hab : CircDvd n a b) (hba : CircDvd n b a) : a = b := by
  rcases hA.isCircAssociate_of_dvd_of_dvd hab hba with ⟨u, hu, rfl⟩
  rw [hsharp u hu, circ_one]

/-- Sharp non-unit factorization into `∘_n`-irreducibles under ACCP, cancellativity, and absence
of absorbing elements. -/
theorem exists_irred_prod_of_accp_nonunit (hA : IsNaryCancellative n A)
    (hnoabs : ∀ z : A, ¬ IsAbsorbing n z) (haccp : SatisfiesACCP n A) {x : A}
    (hx : ¬ IsCircUnit n x) :
    ∃ factors : List A, factors ≠ [] ∧ (∀ p ∈ factors, IsNaryIrreducible n p) ∧
      x = circProd n factors := by
  induction x using haccp.induction with
  | h x ih =>
    by_cases hirr : IsNaryIrreducible n x
    · exact ⟨[x], List.cons_ne_nil _ _,
        fun p hp ↦ by simp only [List.mem_singleton] at hp; subst hp; exact hirr,
        by simp [circ_one]⟩
    · have hirr' := hirr
      rw [IsNaryIrreducible, not_and_or] at hirr'
      rcases hirr' with hu | hirr''
      · exact absurd hx hu
      · simp only [not_forall, not_or] at hirr''
        rcases hirr'' with ⟨a, b, rfl, ha, hb⟩
        have hpa : NaryEllipticIdeal.principal n (circ n a b) <
            NaryEllipticIdeal.principal n a := by
          refine lt_of_le_of_ne
            (NaryEllipticIdeal.principal_le_iff.mpr (circDvd_mul_left n a b)) ?_
          intro heq
          have hda : CircDvd n (circ n a b) a :=
            NaryEllipticIdeal.principal_le_iff.mp heq.ge
          rcases hda with ⟨c, hc⟩
          have heq1 : circ n a (one n) = circ n a (circ n b c) := by
            rw [circ_one]; conv_lhs => rw [hc]; exact circ_assoc a b c
          have hbc : one n = circ n b c := hA.cancel_left (hnoabs a) heq1
          exact hb ⟨c, hbc.symm⟩
        have hpb : NaryEllipticIdeal.principal n (circ n a b) <
            NaryEllipticIdeal.principal n b := by
          refine lt_of_le_of_ne
            (NaryEllipticIdeal.principal_le_iff.mpr (circDvd_mul_right n a b)) ?_
          intro heq
          have hdb : CircDvd n (circ n a b) b :=
            NaryEllipticIdeal.principal_le_iff.mp heq.ge
          rcases hdb with ⟨c, hc⟩
          have heq1 : circ n b (one n) = circ n b (circ n a c) := by
            rw [circ_one]; conv_lhs => rw [hc]; rw [circ_comm a b, circ_assoc b a c]
          have hac : one n = circ n a c := hA.cancel_left (hnoabs b) heq1
          exact ha ⟨c, hac.symm⟩
        rcases ih a hpa ha with ⟨fa, hfa_ne, hfa, rfl⟩
        rcases ih b hpb hb with ⟨fb, _, hfb, rfl⟩
        exact ⟨fa ++ fb, List.append_ne_nil_of_left_ne_nil hfa_ne fb,
          fun p hp ↦ (List.mem_append.mp hp).elim (hfa p) (hfb p),
          (circProd_append n fa fb).symm⟩

/-- Sharp general factorization (every element `x : A` is a unit times a product of
`∘_n`-irreducibles, so non-units are nonempty products of irreducibles). -/
theorem exists_unit_mul_irred_prod_of_accp (hA : IsNaryCancellative n A)
    (hnoabs : ∀ z : A, ¬ IsAbsorbing n z) (haccp : SatisfiesACCP n A) (x : A) :
    ∃ (u : A) (factors : List A), IsCircUnit n u ∧ (∀ p ∈ factors, IsNaryIrreducible n p) ∧
      x = circ n u (circProd n factors) := by
  by_cases hu : IsCircUnit n x
  · exact ⟨x, [], hu, (fun _ h ↦ nomatch h), (circ_one n x).symm⟩
  · rcases exists_irred_prod_of_accp_nonunit hA hnoabs haccp hu with ⟨factors, _, hirr, hx⟩
    exact ⟨one n, factors, isCircUnit_one n, hirr, by rw [one_circ, hx]⟩

/-- A proper ideal `p ≠ ⊤` is `∘_n`-prime if `circ n a b ∈ p → a ∈ p ∨ b ∈ p`. -/
def IsNaryPrimeIdeal (p : NaryEllipticIdeal n A) : Prop :=
  p ≠ ⊤ ∧ ∀ a b : A, circ n a b ∈ p → a ∈ p ∨ b ∈ p

theorem isNaryPrime_iff (p : A) :
    IsNaryPrime n p ↔ ¬ IsCircUnit n p ∧
      ∀ a b : A, CircDvd n p (circ n a b) → CircDvd n p a ∨ CircDvd n p b := by
  refine ⟨fun ⟨hnu, _, hp⟩ ↦ ⟨hnu, hp⟩, fun ⟨hnu, hp⟩ ↦ ⟨hnu, ?_, hp⟩⟩
  intro htop
  exact hnu (NaryEllipticIdeal.principal_eq_top_iff.mp htop)

/-- An ideal `p ≠ ⊤` is `∘_n`-prime iff `A \ p` is closed under `∘_n` and contains `one n`. -/
theorem isNaryPrimeIdeal_iff_compl_closed (p : NaryEllipticIdeal n A) :
    IsNaryPrimeIdeal p ↔
      one n ∉ p ∧ ∀ a b : A, a ∉ p → b ∉ p → circ n a b ∉ p := by
  constructor
  · rintro ⟨hne, hp⟩
    refine ⟨(p.eq_top_iff_one_mem).not.mp hne, fun a b ha hb hab ↦ ?_⟩
    exact (hp a b hab).elim ha hb
  · rintro ⟨hone, hclosed⟩
    refine ⟨(p.eq_top_iff_one_mem).not.mpr hone, fun a b hab ↦ ?_⟩
    by_contra h
    rw [not_or] at h
    exact hclosed a b h.1 h.2 hab

/-- A proper ideal `m ≠ ⊤` is maximal if no ideal `I` satisfies `m < I < ⊤`. -/
def IsNaryMaximalIdeal (m : NaryEllipticIdeal n A) : Prop :=
  m ≠ ⊤ ∧ ∀ I : NaryEllipticIdeal n A, m < I → I = ⊤

/-- Let `p : A` be `∘_n`-irreducible. If `(p) ≤ (a)` for a non-unit `a`, then `(a) = (p)`. -/
theorem IsNaryIrreducible.principal_eq_of_le {p a : A}
    (hp : IsNaryIrreducible n p)
    (hle : NaryEllipticIdeal.principal n p ≤ NaryEllipticIdeal.principal n a)
    (ha : ¬ IsCircUnit n a) :
    NaryEllipticIdeal.principal n a = NaryEllipticIdeal.principal n p := by
  rcases NaryEllipticIdeal.principal_le_iff.mp hle with ⟨r, hr⟩
  rcases hp.2 a r hr with hau | hru
  · exact absurd hau ha
  · exact le_antisymm
      (NaryEllipticIdeal.principal_le_iff.mpr ((isCircAssociate_symm ⟨r, hru, hr⟩).circDvd)) hle

/-- In a `∘_n`-cancellative `n`-ary elliptic ring, every non-absorbing `∘_n`-prime element `p`
is `∘_n`-irreducible. -/
theorem IsNaryPrime.isNaryIrreducible (hA : IsNaryCancellative n A) {p : A}
    (hp : IsNaryPrime n p) (hnoabs : ¬ IsAbsorbing n p) :
    IsNaryIrreducible n p := by
  refine ⟨hp.1, fun a b hab ↦ ?_⟩
  have hdvd : CircDvd n p (circ n a b) := ⟨one n, by rw [circ_one, hab]⟩
  rcases ((isNaryPrime_iff p).mp hp).2 a b hdvd with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · have heq : circ n p (one n) = circ n p (circ n c b) := by
      rw [circ_one]; conv_lhs => rw [hab]; exact circ_assoc p c b
    have hcb : one n = circ n c b := hA.cancel_left hnoabs heq
    exact Or.inr ⟨c, by rw [circ_comm, hcb]⟩
  · have heq : circ n p (one n) = circ n p (circ n a c) := by
      rw [circ_one]
      conv_lhs => rw [hab]
      rw [circ_comm a (circ n p c), circ_assoc p c a, circ_comm c a]
    have hac : one n = circ n a c := hA.cancel_left hnoabs heq
    exact Or.inl ⟨c, hac.symm⟩

/-- Every `n`-ary elliptic field is `∘_n`-cancellative. -/
theorem IsNaryField.isNaryCancellative (hF : IsNaryField n A) : IsNaryCancellative n A := by
  intro a b c hab
  rcases hF a with hza | ⟨a', ha'⟩
  · exact Or.inr hza
  · left
    calc
      b = circ n (one n) b := (one_circ b).symm
      _ = circ n (circ n a' a) b := by rw [circ_comm a' a, ha']
      _ = circ n a' (circ n a b) := circ_assoc a' a b
      _ = circ n a' (circ n a c) := by rw [hab]
      _ = circ n (circ n a' a) c := (circ_assoc a' a c).symm
      _ = circ n (one n) c := by rw [circ_comm a' a, ha']
      _ = c := one_circ c

end

end Arithmetic

end NaryEllipticRing

namespace NaryEllipticIdeal

/-- The empty ideal `⊥` is `∘_n`-prime in every `n`-ary elliptic ring. -/
theorem isNaryPrimeIdeal_bot {n : ℕ} {A : Type*} [NaryEllipticRing n A] :
    NaryEllipticRing.IsNaryPrimeIdeal (⊥ : NaryEllipticIdeal n A) := by
  refine ⟨?_, fun _ _ h ↦ False.elim (mem_bot h)⟩
  intro htop
  have hone : NaryEllipticRing.one n ∈ (⊥ : NaryEllipticIdeal n A) := by
    rw [htop]
    exact mem_top
  exact mem_bot hone

end NaryEllipticIdeal

end Papers.arxiv_2605_16974
