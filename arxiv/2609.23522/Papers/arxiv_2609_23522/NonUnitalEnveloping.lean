module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangqiuyu Jiang, Chuangchuang Kang,
   Jiafeng Lü, "Universal Enveloping Algebras of Hom-Lie Algebras with α-Derivations",
   arXiv:2609.23522, https://arxiv.org/abs/2609.23522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.LinearAlgebra.TensorAlgebra.Grading
public import Mathlib.Algebra.Lie.NonUnitalNonAssocAlgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Derivation.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Nonunital Universal Enveloping Algebras

Foundational theory of the classical nonunital universal enveloping algebra
$\mathcal{U}^+(L) := T^+(L)/J_0$ of a Lie algebra $L$, its universal property, its canonical
identification with the augmentation ideal of the unital universal enveloping algebra
$\mathcal{U}(L)$, functoriality, lifted Lie automorphisms $\widetilde{\alpha}$, and lifted Lie
derivations $\widetilde{\delta}$ (with uniqueness and commutation
$\widetilde{\alpha}\widetilde{\delta} = \widetilde{\delta}\widetilde{\alpha}$).

Nonunital algebra filtrations, associated graded algebras, and the classical
Poincaré–Birkhoff–Witt theorem for $\mathcal{U}(L)$ and $\mathcal{U}^+(L)$ are developed in the
companion module `Papers.arxiv_2609_23522.NonUnitalPBW`.

## Main declarations

- `Papers.arxiv_2609_23522.nonEmptyProd`: right-associated product of a nonempty list in a
  type with multiplication, agreeing with `List.prod` in any monoid and preserved by
  multiplicative morphisms.
- `Papers.arxiv_2609_23522.TensorAlgebraPos`, `Papers.arxiv_2609_23522.ιTensorPos`,
  `Papers.arxiv_2609_23522.tensorAlgebraPosGradedEquiv`: the positive tensor algebra
  $T^+(L) \subseteq T(L)$ and its direct-sum decomposition $\bigoplus_{n \ge 1} L^{\otimes n}$.
- `Papers.arxiv_2609_23522.envelopingRelIdealPos`,
  `Papers.arxiv_2609_23522.NonUnitalUniversalEnveloping`,
  `Papers.arxiv_2609_23522.mkPosAlgHom`, `Papers.arxiv_2609_23522.ιPos`,
  `Papers.arxiv_2609_23522.ιPosLinear`: the bracket-commutator ideal $J_0 \subseteq T^+(L)$,
  the quotient algebra $\mathcal{U}^+(L) := T^+(L)/J_0$, and the canonical injection of $L$.
- `Papers.arxiv_2609_23522.liftPos`, `Papers.arxiv_2609_23522.liftPos_ιPos`,
  `Papers.arxiv_2609_23522.liftPos_unique`, `Papers.arxiv_2609_23522.hom_ext_pos`,
  `Papers.arxiv_2609_23522.adjoin_range_ιPos`, `Papers.arxiv_2609_23522.induction_ιPos`:
  universal property and generation of $\mathcal{U}^+(L)$.
- `Papers.arxiv_2609_23522.AugmentationSubalgebra`,
  `Papers.arxiv_2609_23522.unitizationNonUnitalEnvelopingEquiv`,
  `Papers.arxiv_2609_23522.nonUnitalEnvelopingEquivAugmentation`: identification of
  $R \oplus \mathcal{U}^+(L) \simeq \mathcal{U}(L)$ and $\mathcal{U}^+(L) \simeq \ker(\varepsilon)$.
- `Papers.arxiv_2609_23522.mapPos`, `Papers.arxiv_2609_23522.mapPosEquiv`,
  `Papers.arxiv_2609_23522.envelopingDerivPos`, `Papers.arxiv_2609_23522.derivPos_ext`,
  `Papers.arxiv_2609_23522.bimodule_derivPos_ext`,
  `Papers.arxiv_2609_23522.mapPosEquiv_envelopingDerivPos`: functoriality, lifted automorphisms
  $\widetilde{\alpha}$, lifted derivations $\widetilde{\delta}$, uniqueness, and commutation
  $\widetilde{\alpha}\widetilde{\delta} = \widetilde{\delta}\widetilde{\alpha}$.

## Source correspondence

- `UEHom.tex`:
  - Section 4.2, lines 1700–1785 — `TensorAlgebraPos`, `envelopingRelIdealPos`,
    `NonUnitalUniversalEnveloping`, `ιPos`, `liftPos`, `mapPosEquiv`, `envelopingDerivPos`,
    `mapPosEquiv_envelopingDerivPos`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped DirectSum Pointwise NonUnitalAlgEquiv

namespace Papers.arxiv_2609_23522

universe u v w

/-! ### 0. Nonunital Algebra Equivalence Builders and Commutator Lie Algebras -/

section NonUnitalEquivBuilders

variable {R A B : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [NonUnitalNonAssocSemiring B] [Module R B]

/-- Underlying `LinearEquiv` of a `NonUnitalAlgEquiv`. -/
def nonUnitalAlgEquivToLinearEquiv (e : A ≃ₙₐ[R] B) : A ≃ₗ[R] B where
  toAddEquiv := e.toAddEquiv
  map_smul' := map_smul e

@[simp, grind =]
theorem nonUnitalAlgEquivToLinearEquiv_apply (e : A ≃ₙₐ[R] B) (a : A) :
    nonUnitalAlgEquivToLinearEquiv e a = e a := rfl

@[simp, grind =]
theorem nonUnitalAlgEquivToLinearEquiv_symm_apply (e : A ≃ₙₐ[R] B) (b : B) :
    (nonUnitalAlgEquivToLinearEquiv e).symm b = e.symm b := rfl

/-- Construct a `NonUnitalAlgEquiv` from mutually inverse `NonUnitalAlgHom`s. -/
def nonUnitalAlgEquivOfHom (f : A →ₙₐ[R] B) (g : B →ₙₐ[R] A)
    (h₁ : f.comp g = NonUnitalAlgHom.id R B) (h₂ : g.comp f = NonUnitalAlgHom.id R A) :
    A ≃ₙₐ[R] B where
  toFun := f
  invFun := g
  left_inv a := NonUnitalAlgHom.congr_fun h₂ a
  right_inv b := NonUnitalAlgHom.congr_fun h₁ b
  map_mul' := map_mul f
  map_add' := map_add f
  map_smul' := map_smul f

@[simp, grind =]
theorem nonUnitalAlgEquivOfHom_apply (f : A →ₙₐ[R] B) (g : B →ₙₐ[R] A)
    (h₁ h₂) (a : A) : nonUnitalAlgEquivOfHom f g h₁ h₂ a = f a := rfl

@[simp, grind =]
theorem nonUnitalAlgEquivOfHom_symm_apply (f : A →ₙₐ[R] B) (g : B →ₙₐ[R] A)
    (h₁ h₂) (b : B) : (nonUnitalAlgEquivOfHom f g h₁ h₂).symm b = g b := rfl

/-- Construct a `NonUnitalAlgEquiv` from a bijective `NonUnitalAlgHom`. -/
noncomputable def nonUnitalAlgEquivOfBijective (f : A →ₙₐ[R] B)
    (hf : Function.Bijective f) : A ≃ₙₐ[R] B :=
  let e := Equiv.ofBijective f hf
  nonUnitalAlgEquivOfHom f (f.inverse e.symm e.left_inv e.right_inv)
    (NonUnitalAlgHom.ext e.right_inv) (NonUnitalAlgHom.ext e.left_inv)

@[simp, grind =]
theorem nonUnitalAlgEquivOfBijective_apply (f : A →ₙₐ[R] B) (hf : Function.Bijective f)
    (a : A) : nonUnitalAlgEquivOfBijective f hf a = f a := rfl

end NonUnitalEquivBuilders

section CommutatorRingInstances

/-- Commutator `LieRing` structure on a nonunital associative ring `B`, with Lie bracket
`⁅a, b⁆ = a * b - b * a` (not registered as a global instance on `B` to avoid clashing with
module brackets; registered on `CommutatorRing B` below). -/
@[instance_reducible]
def lieRingOfNonUnitalRing (B : Type*) [NonUnitalRing B] : LieRing B where
  bracket a b := a * b - b * a
  add_lie a b c := by
    change (a + b) * c - c * (a + b) = a * c - c * a + (b * c - c * b)
    noncomm_ring
  lie_add a b c := by
    change a * (b + c) - (b + c) * a = a * b - b * a + (a * c - c * a)
    noncomm_ring
  lie_self a := sub_self (a * a)
  leibniz_lie a b c := by
    change a * (b * c - c * b) - (b * c - c * b) * a =
      ((a * b - b * a) * c - c * (a * b - b * a)) + (b * (a * c - c * a) - (a * c - c * a) * b)
    noncomm_ring

/-- Commutator `LieAlgebra` structure on a nonunital associative `R`-algebra `B` under
`lieRingOfNonUnitalRing B`. -/
@[instance_reducible]
def lieAlgebraOfNonUnitalAlg (R B : Type*) [CommRing R] [NonUnitalRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] :
    @LieAlgebra R B _ (lieRingOfNonUnitalRing B) :=
  let _ : LieRing B := lieRingOfNonUnitalRing B
  { lie_smul := fun r a b ↦ by
      change a * (r • b) - (r • b) * a = r • (a * b - b * a)
      rw [mul_smul_comm, smul_mul_assoc, smul_sub] }

/-- Commutator `LieRing` instance on `CommutatorRing B` for any nonunital associative ring `B`. -/
instance instLieRingCommutatorRing {B : Type*} [NonUnitalRing B] :
    LieRing (CommutatorRing B) :=
  let _ : LieRing B := lieRingOfNonUnitalRing B
  inferInstanceAs (LieRing B)

/-- Commutator `LieAlgebra` instance on `CommutatorRing B` for any nonunital associative
`R`-algebra `B`. -/
instance instLieAlgebraCommutatorRing {R B : Type*} [CommRing R] [NonUnitalRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] : LieAlgebra R (CommutatorRing B) :=
  let _ : LieRing B := lieRingOfNonUnitalRing B
  let _ : LieAlgebra R B := lieAlgebraOfNonUnitalAlg R B
  inferInstanceAs (LieAlgebra R B)

/-- View an element of `B` in `CommutatorRing B`. -/
def toCommutatorRing {B : Type*} (b : B) : CommutatorRing B := b

/-- Extract the underlying element of `B` from `CommutatorRing B`. -/
def ofCommutatorRing {B : Type*} (b : CommutatorRing B) : B := b

@[simp, grind =]
theorem ofCommutatorRing_toCommutatorRing {B : Type*} (b : B) :
    ofCommutatorRing (toCommutatorRing b) = b := rfl

@[simp, grind =]
theorem toCommutatorRing_ofCommutatorRing {B : Type*} (b : CommutatorRing B) :
    toCommutatorRing (ofCommutatorRing b) = b := rfl

@[simp, grind =]
theorem commutatorRing_lie_def {B : Type*} [NonUnitalRing B] (a b : CommutatorRing B) :
    ofCommutatorRing ⁅a, b⁆ = ofCommutatorRing a * ofCommutatorRing b -
      ofCommutatorRing b * ofCommutatorRing a := rfl

@[simp, grind =]
theorem toCommutatorRing_lie {B : Type*} [NonUnitalRing B] (a b : B) :
    ⁅toCommutatorRing a, toCommutatorRing b⁆ = toCommutatorRing (a * b - b * a) := rfl

/-- Every `NonUnitalAlgHom` `g : A →ₙₐ[R] B` between nonunital associative `R`-algebras induces a
Lie algebra morphism `CommutatorRing A →ₗ⁅R⁆ CommutatorRing B`. -/
def nonUnitalAlgHomToLieHom {R A B : Type*} [CommRing R]
    [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [NonUnitalRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (g : A →ₙₐ[R] B) : CommutatorRing A →ₗ⁅R⁆ CommutatorRing B where
  toFun a := toCommutatorRing (g (ofCommutatorRing a))
  map_add' a b := map_add g (ofCommutatorRing a) (ofCommutatorRing b)
  map_smul' r a := map_smul g r (ofCommutatorRing a)
  map_lie' {a b} := by
    change g (ofCommutatorRing a * ofCommutatorRing b - ofCommutatorRing b * ofCommutatorRing a) =
      g (ofCommutatorRing a) * g (ofCommutatorRing b) -
        g (ofCommutatorRing b) * g (ofCommutatorRing a)
    rw [map_sub, map_mul, map_mul]

@[simp, grind =]
theorem nonUnitalAlgHomToLieHom_apply {R A B : Type*} [CommRing R]
    [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [NonUnitalRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (g : A →ₙₐ[R] B) (a : A) :
    ofCommutatorRing (nonUnitalAlgHomToLieHom g (toCommutatorRing a)) = g a := rfl

end CommutatorRingInstances

/-! ### 1. Non-Empty Associative Products in Nonunital Algebras -/

/-- Right-associated product of a nonempty list in a type equipped with multiplication:
`[a] ↦ a` and `a :: b :: bs ↦ a * nonEmptyProd (b :: bs) _`. -/
def nonEmptyProd {A : Type*} [Mul A] : (l : List A) → l ≠ [] → A
  | [a], _ => a
  | a :: b :: bs, _ => a * nonEmptyProd (b :: bs) (List.cons_ne_nil b bs)

@[simp, grind =]
theorem nonEmptyProd_singleton {A : Type*} [Mul A] (a : A) :
    nonEmptyProd [a] (List.cons_ne_nil a []) = a := rfl

@[simp, grind =]
theorem nonEmptyProd_cons_cons {A : Type*} [Mul A] (a b : A) (bs : List A)
    (h : a :: b :: bs ≠ [] := List.cons_ne_nil a (b :: bs)) :
    nonEmptyProd (a :: b :: bs) h = a * nonEmptyProd (b :: bs) (List.cons_ne_nil b bs) := rfl

/-- `nonEmptyProd (a :: bs)` splits as `a * nonEmptyProd bs` whenever `bs ≠ []`. -/
theorem nonEmptyProd_cons_of_ne_nil {A : Type*} [Mul A] (a : A) {bs : List A} (hbs : bs ≠ [])
    (h : a :: bs ≠ [] := List.cons_ne_nil a bs) :
    nonEmptyProd (a :: bs) h = a * nonEmptyProd bs hbs := by
  cases bs with
  | nil => exact absurd rfl hbs
  | cons b bs' => rfl

/-- In a semigroup, `nonEmptyProd` distributes across list concatenation. -/
theorem nonEmptyProd_append {A : Type*} [Semigroup A] (l₁ l₂ : List A)
    (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ [])
    (h : l₁ ++ l₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hl₁ l₂) :
    nonEmptyProd (l₁ ++ l₂) h = nonEmptyProd l₁ hl₁ * nonEmptyProd l₂ hl₂ := by
  induction l₁ with
  | nil => exact absurd rfl hl₁
  | cons a bs ih =>
    cases bs with
    | nil =>
      simp only [List.singleton_append, nonEmptyProd_singleton]
      exact nonEmptyProd_cons_of_ne_nil a hl₂ h
    | cons b bs' =>
      have hbs : b :: bs' ≠ [] := List.cons_ne_nil b bs'
      have happ : b :: bs' ++ l₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hbs l₂
      change nonEmptyProd (a :: (b :: bs' ++ l₂)) h =
        nonEmptyProd (a :: b :: bs') hl₁ * nonEmptyProd l₂ hl₂
      rw [nonEmptyProd_cons_of_ne_nil a happ, ih hbs happ, nonEmptyProd_cons_cons, mul_assoc]

/-- Any multiplicative map (`MulHomClass`, including `MulHom`, `NonUnitalAlgHom`, and
`NonUnitalAlgEquiv`) preserves `nonEmptyProd`. -/
theorem map_nonEmptyProd {A B F : Type*} [Mul A] [Mul B] [FunLike F A B] [MulHomClass F A B]
    (f : F) (l : List A) (hl : l ≠ []) :
    f (nonEmptyProd l hl) =
      nonEmptyProd (l.map f) (by simpa only [ne_eq, List.map_eq_nil_iff] using hl) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a bs ih =>
    cases bs with
    | nil => rfl
    | cons b bs' =>
      simp only [List.map_cons, nonEmptyProd_cons_cons, map_mul, ih (List.cons_ne_nil b bs')]

/-- Specialized `MulHom` form of `map_nonEmptyProd`. -/
@[simp]
theorem MulHom.map_nonEmptyProd {A B : Type*} [Mul A] [Mul B] (f : A →ₙ* B)
    (l : List A) (hl : l ≠ []) :
    f (nonEmptyProd l hl) =
      nonEmptyProd (l.map f) (by simpa only [ne_eq, List.map_eq_nil_iff] using hl) :=
  Papers.arxiv_2609_23522.map_nonEmptyProd f l hl

/-- Specialized `NonUnitalAlgHom` form of `map_nonEmptyProd`. -/
@[simp]
theorem NonUnitalAlgHom.map_nonEmptyProd {R A B : Type*} [Monoid R]
    [NonUnitalNonAssocSemiring A] [DistribMulAction R A]
    [NonUnitalNonAssocSemiring B] [DistribMulAction R B]
    (f : A →ₙₐ[R] B) (l : List A) (hl : l ≠ []) :
    f (nonEmptyProd l hl) =
      nonEmptyProd (l.map f) (by simpa only [ne_eq, List.map_eq_nil_iff] using hl) :=
  Papers.arxiv_2609_23522.map_nonEmptyProd f l hl

/-- Specialized `NonUnitalAlgEquiv` form of `map_nonEmptyProd`. -/
@[simp]
theorem NonUnitalAlgEquiv.map_nonEmptyProd {R A B : Type*} [Add A] [Add B] [Mul A] [Mul B]
    [SMul R A] [SMul R B] (e : A ≃ₙₐ[R] B) (l : List A) (hl : l ≠ []) :
    e (nonEmptyProd l hl) =
      nonEmptyProd (l.map e) (by simpa only [ne_eq, List.map_eq_nil_iff] using hl) :=
  Papers.arxiv_2609_23522.map_nonEmptyProd e l hl

/-- In any `Monoid`, `nonEmptyProd` coincides with `List.prod`. -/
@[simp]
theorem nonEmptyProd_eq_prod {M : Type*} [Monoid M] (l : List M) (hl : l ≠ []) :
    nonEmptyProd l hl = l.prod := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a bs ih =>
    cases bs with
    | nil => simp
    | cons b bs' =>
      rw [nonEmptyProd_cons_cons, ih (List.cons_ne_nil b bs'), ← List.prod_cons]

/-! ### 2. Positive Tensor Algebra $T^+(L)$ and Nonunital Enveloping Algebra $\mathcal{U}^+(L)$ -/

section TensorAndEnvelopingPos

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The positive tensor algebra $T^+(L) \subseteq T(L)$, defined as the kernel of the zero-lift
augmentation `TensorAlgebra.lift R (0 : L →ₗ[R] R)`. -/
def TensorAlgebraPos : NonUnitalSubalgebra R (TensorAlgebra R L) :=
  (LinearMap.ker (TensorAlgebra.lift R (0 : L →ₗ[R] R)).toLinearMap).toNonUnitalSubalgebra
    fun x y hx hy ↦ by
      rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hx hy ⊢
      rw [map_mul, hx, zero_mul]

@[simp, grind =]
theorem mem_tensorAlgebraPos_iff {t : TensorAlgebra R L} :
    t ∈ TensorAlgebraPos R L ↔ TensorAlgebra.lift R (0 : L →ₗ[R] R) t = 0 :=
  Iff.rfl

/-- Canonical `R`-linear injection $\iota_{T^+} : L \to T^+(L)$. -/
def ιTensorPos : L →ₗ[R] TensorAlgebraPos R L :=
  (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L).codRestrict
    (TensorAlgebraPos R L).toSubmodule fun x ↦ by
      rw [NonUnitalSubalgebra.mem_toSubmodule, mem_tensorAlgebraPos_iff]
      simp

@[simp, grind =]
theorem coe_ιTensorPos (x : L) : (ιTensorPos R L x : TensorAlgebra R L) = TensorAlgebra.ι R x :=
  rfl

/-- Every positive tensor power $L^{\otimes n}$ ($n \ge 1$) lies inside $T^+(L)$. -/
theorem range_ι_pow_le_tensorAlgebraPos {n : ℕ} (hn : 1 ≤ n) :
    LinearMap.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L) ^ n ≤
      (TensorAlgebraPos R L).toSubmodule := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 k, pow_succ', Submodule.mul_le]
  rintro _ ⟨x, rfl⟩ b _
  rw [NonUnitalSubalgebra.mem_toSubmodule, mem_tensorAlgebraPos_iff, map_mul,
    TensorAlgebra.lift_ι_apply, LinearMap.zero_apply, zero_mul]

/-- Inclusion of the `n`-th tensor power ($n \ge 1$) into $T^+(L)$. -/
noncomputable def tensorPosSummandInclusion (n : {n : ℕ // 1 ≤ n}) :
    ↥(LinearMap.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L) ^ n.1) →ₗ[R]
      TensorAlgebraPos R L :=
  Submodule.inclusion (range_ι_pow_le_tensorAlgebraPos R L n.2)

/-- Inclusion of the positive direct sum $\bigoplus_{n \ge 1} L^{\otimes n}$ into
$\bigoplus_{i \in \mathbb{N}} L^{\otimes i}$. -/
noncomputable def tensorPosToAmbient :
    (⨁ (n : {n : ℕ // 1 ≤ n}),
      ↥(LinearMap.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L) ^ n.1)) →ₗ[R]
      ⨁ i : ℕ, ↥(LinearMap.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L) ^ i) :=
  DirectSum.toModule R _ _ fun n ↦
    DirectSum.lof R ℕ
      (fun i : ℕ ↦ ↥(LinearMap.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L) ^ i)) n.1

/-- Projection of $\bigoplus_{i \in \mathbb{N}} L^{\otimes i}$ onto
$\bigoplus_{n \ge 1} L^{\otimes n}$ killing degree `0`. -/
noncomputable def tensorAmbientToPos :
    (⨁ i : ℕ, ↥(LinearMap.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L) ^ i)) →ₗ[R]
      ⨁ (n : {n : ℕ // 1 ≤ n}),
        ↥(LinearMap.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L) ^ n.1) :=
  DirectSum.toModule R _ _ fun i ↦
    if hi : 1 ≤ i then
      DirectSum.lof R {n : ℕ // 1 ≤ n}
        (fun m ↦ ↥(LinearMap.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L) ^ m.1)) ⟨i, hi⟩
    else 0

private theorem tensorAmbientToPos_comp_tensorPosToAmbient :
    (tensorAmbientToPos R L).comp (tensorPosToAmbient R L) = LinearMap.id := by
  apply DirectSum.linearMap_ext R
  intro ⟨n, hn⟩
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, tensorPosToAmbient, tensorAmbientToPos,
    DirectSum.toModule_lof]
  split_ifs
  rfl

private theorem lift_zero_eq_projZero (t : TensorAlgebra R L) :
    algebraMap R (TensorAlgebra R L) (TensorAlgebra.lift R (0 : L →ₗ[R] R) t) =
      (DirectSum.decompose
        (fun i : ℕ ↦ LinearMap.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L) ^ i)
        t 0 : TensorAlgebra R L) := by
  induction t using DirectSum.Decomposition.inductionOn
    (ℳ := fun i : ℕ ↦ LinearMap.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L) ^ i) with
  | zero => simp
  | @homogeneous i p =>
    obtain ⟨x, hx⟩ := p
    cases i with
    | zero =>
      rw [DirectSum.decompose_of_mem_same _ hx]
      rw [pow_zero, Submodule.mem_one] at hx
      obtain ⟨r, rfl⟩ := hx
      simp [AlgHom.commutes]
    | succ k =>
      have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      rw [DirectSum.decompose_of_mem_ne _ hx hne]
      have hmem : x ∈ TensorAlgebraPos R L :=
        range_ι_pow_le_tensorAlgebraPos R L (Nat.succ_le_succ (Nat.zero_le k)) hx
      rw [(mem_tensorAlgebraPos_iff R L).mp hmem, map_zero]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]

private theorem tensorPos_subtype_comp_toModule :
    (TensorAlgebraPos R L).toSubmodule.subtype.comp
        (DirectSum.toModule R {n : ℕ // 1 ≤ n} (TensorAlgebraPos R L)
          (tensorPosSummandInclusion R L)) =
      (DirectSum.coeLinearMap
        (fun i : ℕ ↦ LinearMap.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L) ^ i)).comp
        (tensorPosToAmbient R L) := by
  apply DirectSum.linearMap_ext R
  intro ⟨n, hn⟩
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof,
    LinearMap.comp_apply, LinearMap.comp_apply, tensorPosToAmbient, DirectSum.toModule_lof,
    DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  rfl

private theorem tensorPosToAmbient_tensorAmbientToPos
    (d : ⨁ i : ℕ,
      ↥(LinearMap.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L) ^ i)) :
    tensorPosToAmbient R L (tensorAmbientToPos R L d) =
      d - DirectSum.of
        (fun i ↦ ↥(LinearMap.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L) ^ i))
        0 (d 0) := by
  let ℳ : ℕ → Submodule R (TensorAlgebra R L) :=
    fun i ↦ LinearMap.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L) ^ i
  have kill0 : ∀ y : ↥(ℳ 0),
      tensorAmbientToPos R L (DirectSum.of (fun i ↦ ↥(ℳ i)) 0 y) = 0 := by
    intro y
    change tensorAmbientToPos R L (DirectSum.lof R ℕ (fun i ↦ ↥(ℳ i)) 0 y) = 0
    rw [tensorAmbientToPos, DirectSum.toModule_lof]
    split_ifs with h0
    · omega
    · rfl
  induction d using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    cases i with
    | zero =>
      rw [kill0, map_zero, DirectSum.of_eq_same, sub_self]
    | succ k =>
      have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      change tensorPosToAmbient R L
        (tensorAmbientToPos R L (DirectSum.lof R ℕ (fun i ↦ ↥(ℳ i)) (k + 1) y)) = _
      rw [tensorAmbientToPos, DirectSum.toModule_lof]
      have hdite :
          (if hi : 1 ≤ k + 1 then
            DirectSum.lof R {n : ℕ // 1 ≤ n} (fun m ↦ ↥(ℳ m.1)) ⟨k + 1, hi⟩ y
          else (0 : ↥(ℳ (k + 1)) →ₗ[R] _) y) =
            DirectSum.lof R {n : ℕ // 1 ≤ n} (fun m ↦ ↥(ℳ m.1)) ⟨k + 1, hk⟩ y := by
        split_ifs
        rfl
      change tensorPosToAmbient R L
        (if hi : 1 ≤ k + 1 then
          DirectSum.lof R {n : ℕ // 1 ≤ n} (fun m ↦ ↥(ℳ m.1)) ⟨k + 1, hi⟩ y
        else (0 : ↥(ℳ (k + 1)) →ₗ[R] _) y) = _
      rw [hdite, tensorPosToAmbient, DirectSum.toModule_lof, DirectSum.lof_eq_of]
      have h0 : (DirectSum.of (fun i ↦ ↥(ℳ i)) (k + 1) y) 0 = 0 :=
        DirectSum.of_eq_of_ne (k + 1) 0 y (Nat.succ_ne_zero k).symm
      rw [h0, map_zero, sub_zero]
  | add u v hu hv =>
    rw [map_add, map_add, hu, hv, DirectSum.add_apply, map_add, add_sub_add_comm]

/-- Graded direct-sum `R`-linear equivalence identifying the positive tensor algebra $T^+(L)$ with
$\bigoplus_{n \ge 1} L^{\otimes n}$. -/
noncomputable def tensorAlgebraPosGradedEquiv :
    (⨁ (n : {n : ℕ // 1 ≤ n}),
      ↥(LinearMap.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L) ^ n.1)) ≃ₗ[R]
      TensorAlgebraPos R L :=
  let ℳ : ℕ → Submodule R (TensorAlgebra R L) :=
    fun i ↦ LinearMap.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L) ^ i
  LinearEquiv.ofLinearMap
    (DirectSum.toModule R {n : ℕ // 1 ≤ n} (TensorAlgebraPos R L)
      (tensorPosSummandInclusion R L))
    ((tensorAmbientToPos R L).comp
      ((DirectSum.decomposeLinearEquiv ℳ).toLinearMap.comp
        (TensorAlgebraPos R L).toSubmodule.subtype))
    (LinearMap.ext fun ⟨t, ht⟩ ↦ by
      have h0 : (DirectSum.decompose ℳ t 0 : TensorAlgebra R L) = 0 := by
        rw [← lift_zero_eq_projZero R L t, (mem_tensorAlgebraPos_iff R L).mp ht, map_zero]
      have h0' : DirectSum.decompose ℳ t 0 = 0 := Subtype.ext h0
      apply Subtype.ext
      have hsub := LinearMap.congr_fun (tensorPos_subtype_comp_toModule R L)
        (tensorAmbientToPos R L (DirectSum.decompose ℳ t))
      rw [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.comp_apply,
        tensorPosToAmbient_tensorAmbientToPos R L, h0', map_zero, sub_zero] at hsub
      have hinv : DirectSum.coeLinearMap ℳ (DirectSum.decompose ℳ t) = t :=
        (DirectSum.decomposeLinearEquiv ℳ).symm_apply_apply t
      exact hsub.trans hinv)
    (LinearMap.ext fun z ↦ by
      have hsub := LinearMap.congr_fun (tensorPos_subtype_comp_toModule R L) z
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hsub
      change (tensorAmbientToPos R L)
        ((DirectSum.decomposeLinearEquiv ℳ)
          ((TensorAlgebraPos R L).toSubmodule.subtype
            (DirectSum.toModule R {n : ℕ // 1 ≤ n} (TensorAlgebraPos R L)
              (tensorPosSummandInclusion R L) z))) = z
      rw [hsub]
      have hleft : (DirectSum.decomposeLinearEquiv ℳ)
          (DirectSum.coeLinearMap ℳ (tensorPosToAmbient R L z)) =
          tensorPosToAmbient R L z :=
        (DirectSum.decomposeLinearEquiv ℳ).apply_symm_apply (tensorPosToAmbient R L z)
      rw [hleft]
      exact LinearMap.congr_fun (tensorAmbientToPos_comp_tensorPosToAmbient R L) z)

@[simp, grind =]
theorem coe_tensorAlgebraPosGradedEquiv_lof (n : {n : ℕ // 1 ≤ n})
    (x : ↥(LinearMap.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L) ^ n.1)) :
    (tensorAlgebraPosGradedEquiv R L (DirectSum.lof R _ _ n x) : TensorAlgebra R L) = x.1 := by
  change (DirectSum.toModule R {n : ℕ // 1 ≤ n} (TensorAlgebraPos R L)
    (tensorPosSummandInclusion R L) (DirectSum.lof R _ _ n x) : TensorAlgebra R L) = x.1
  rw [DirectSum.toModule_lof]
  rfl

/-- Every element of $T(L)$ differs from its scalar augmentation by an element of $T^+(L)$:
`t - algebraMap R _ (lift 0 t) ∈ T^+(L)`. -/
theorem sub_algebraMap_lift_zero_mem_tensorAlgebraPos (t : TensorAlgebra R L) :
    t - algebraMap R (TensorAlgebra R L) (TensorAlgebra.lift R (0 : L →ₗ[R] R) t) ∈
      TensorAlgebraPos R L := by
  rw [mem_tensorAlgebraPos_iff, map_sub, AlgHom.commutes]
  change TensorAlgebra.lift R (0 : L →ₗ[R] R) t - TensorAlgebra.lift R (0 : L →ₗ[R] R) t = 0
  exact sub_self _

/-- $T^+(L)$ is generated as a nonunital `R`-algebra by the image of `ιTensorPos R L`. -/
theorem adjoin_range_ιTensorPos :
    NonUnitalAlgebra.adjoin R (Set.range (ιTensorPos R L)) = ⊤ := by
  rw [NonUnitalAlgebra.eq_top_iff]
  rintro ⟨t, ht⟩
  let S := (NonUnitalAlgebra.adjoin R (Set.range (ιTensorPos R L))).map
    (NonUnitalSubalgebraClass.subtype (TensorAlgebraPos R L))
  suffices hmem : ∀ u : TensorAlgebra R L,
      u - algebraMap R (TensorAlgebra R L) (TensorAlgebra.lift R (0 : L →ₗ[R] R) u) ∈ S by
    have h := hmem t
    rw [(mem_tensorAlgebraPos_iff R L).mp ht, map_zero, sub_zero] at h
    rcases NonUnitalSubalgebra.mem_map.mp h with ⟨w, hw, hwt⟩
    have hw_eq : w = ⟨t, ht⟩ := Subtype.ext hwt
    exact hw_eq ▸ hw
  intro u
  have hu : u ∈ Algebra.adjoin R (Set.range (TensorAlgebra.ι R : L →ₗ[R] TensorAlgebra R L)) := by
    rw [TensorAlgebra.adjoin_range_ι]
    exact Algebra.mem_top
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨y, rfl⟩
    simp only [TensorAlgebra.lift_ι_apply, LinearMap.zero_apply, map_zero, sub_zero]
    exact NonUnitalSubalgebra.mem_map.mpr
      ⟨ιTensorPos R L y, NonUnitalAlgebra.subset_adjoin R ⟨y, rfl⟩, rfl⟩
  | algebraMap r =>
    have hsub : algebraMap R (TensorAlgebra R L) r -
        algebraMap R (TensorAlgebra R L) (TensorAlgebra.lift R (0 : L →ₗ[R] R)
          (algebraMap R (TensorAlgebra R L) r)) = 0 := by
      rw [AlgHom.commutes]
      change algebraMap R (TensorAlgebra R L) r - algebraMap R (TensorAlgebra R L) r = 0
      exact sub_self _
    rw [hsub]
    exact zero_mem S
  | add a b _ _ ha hb =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem ha hb
  | mul a b _ _ ha hb =>
    set ra := TensorAlgebra.lift R (0 : L →ₗ[R] R) a
    set rb := TensorAlgebra.lift R (0 : L →ₗ[R] R) b
    have hsplit :
        a * b - algebraMap R (TensorAlgebra R L) (TensorAlgebra.lift R (0 : L →ₗ[R] R) (a * b)) =
          (a - algebraMap R (TensorAlgebra R L) ra) * (b - algebraMap R (TensorAlgebra R L) rb) +
            ra • (b - algebraMap R (TensorAlgebra R L) rb) +
            rb • (a - algebraMap R (TensorAlgebra R L) ra) := by
      rw [map_mul, map_mul, Algebra.smul_def, Algebra.smul_def,
        Algebra.commutes rb (a - algebraMap R (TensorAlgebra R L) ra)]
      noncomm_ring
    rw [hsplit]
    exact add_mem (add_mem (mul_mem ha hb) (SMulMemClass.smul_mem ra hb))
      (SMulMemClass.smul_mem rb ha)

/-- Generating set of bracket-commutator relations
`{ι(x) * ι(y) - ι(y) * ι(x) - ι(⁅x, y⁆) | x, y ∈ L}` inside $T^+(L)$. -/
def envelopingRelSetPos : Set (TensorAlgebraPos R L) :=
  {r | ∃ x y : L, r = ιTensorPos R L x * ιTensorPos R L y -
    ιTensorPos R L y * ιTensorPos R L x - ιTensorPos R L ⁅x, y⁆}

/-- The two-sided ideal $J_0 \subseteq T^+(L)$ (as an `R`-submodule closed under left and right
multiplication in $T^+(L)$) generated by `x ⊗ y - y ⊗ x - ⁅x, y⁆`. -/
def envelopingRelIdealPos : Submodule R (TensorAlgebraPos R L) :=
  sInf {I : Submodule R (TensorAlgebraPos R L) |
    envelopingRelSetPos R L ⊆ I ∧
      (∀ (a : TensorAlgebraPos R L) {u}, u ∈ I → a * u ∈ I) ∧
      (∀ {u}, u ∈ I → ∀ (b : TensorAlgebraPos R L), u * b ∈ I)}

theorem subset_envelopingRelIdealPos :
    envelopingRelSetPos R L ⊆ envelopingRelIdealPos R L := by
  intro r hr
  change r ∈ envelopingRelIdealPos R L
  rw [envelopingRelIdealPos, Submodule.mem_sInf]
  rintro I ⟨hsub, _, _⟩
  exact hsub hr

theorem generator_mem_envelopingRelIdealPos (x y : L) :
    ιTensorPos R L x * ιTensorPos R L y - ιTensorPos R L y * ιTensorPos R L x -
      ιTensorPos R L ⁅x, y⁆ ∈ envelopingRelIdealPos R L :=
  subset_envelopingRelIdealPos R L ⟨x, y, rfl⟩

theorem envelopingRelIdealPos_mul_left (a : TensorAlgebraPos R L) {u : TensorAlgebraPos R L}
    (hu : u ∈ envelopingRelIdealPos R L) :
    a * u ∈ envelopingRelIdealPos R L := by
  rw [envelopingRelIdealPos, Submodule.mem_sInf] at hu ⊢
  rintro I ⟨hsub, hL, hR⟩
  exact hL a (hu I ⟨hsub, hL, hR⟩)

theorem envelopingRelIdealPos_mul_right {u : TensorAlgebraPos R L}
    (hu : u ∈ envelopingRelIdealPos R L) (b : TensorAlgebraPos R L) :
    u * b ∈ envelopingRelIdealPos R L := by
  rw [envelopingRelIdealPos, Submodule.mem_sInf] at hu ⊢
  rintro I ⟨hsub, hL, hR⟩
  exact hR (hu I ⟨hsub, hL, hR⟩) b

/-- Induction/minimality principle for $J_0$: any two-sided ideal submodule of $T^+(L)$ containing
all generators `ι(x) * ι(y) - ι(y) * ι(x) - ι(⁅x, y⁆)` contains `envelopingRelIdealPos R L`. -/
theorem envelopingRelIdealPos_le {I : Submodule R (TensorAlgebraPos R L)}
    (hgen : ∀ x y : L,
      ιTensorPos R L x * ιTensorPos R L y - ιTensorPos R L y * ιTensorPos R L x -
        ιTensorPos R L ⁅x, y⁆ ∈ I)
    (hL : ∀ (a : TensorAlgebraPos R L) {u}, u ∈ I → a * u ∈ I)
    (hR : ∀ {u}, u ∈ I → ∀ (b : TensorAlgebraPos R L), u * b ∈ I) :
    envelopingRelIdealPos R L ≤ I :=
  sInf_le ⟨by rintro _ ⟨x, y, rfl⟩; exact hgen x y, hL, hR⟩

/-- The classical nonunital universal enveloping algebra $\mathcal{U}^+(L) := T^+(L)/J_0$. -/
abbrev NonUnitalUniversalEnveloping : Type (max u v) :=
  TensorAlgebraPos R L ⧸ envelopingRelIdealPos R L

/-- Bilinear multiplication on $\mathcal{U}^+(L) := T^+(L)/J_0$ descended via `LinearMap.liftQ₂`. -/
noncomputable def nonUnitalEnvelopingMul :
    NonUnitalUniversalEnveloping R L →ₗ[R]
      NonUnitalUniversalEnveloping R L →ₗ[R] NonUnitalUniversalEnveloping R L :=
  LinearMap.liftQ₂ (envelopingRelIdealPos R L) (envelopingRelIdealPos R L)
    ((LinearMap.mul R (TensorAlgebraPos R L)).compr₂ (envelopingRelIdealPos R L).mkQ)
    (fun u hu ↦ LinearMap.ext fun b ↦ by
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', Submodule.mkQ_apply,
        LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
      exact envelopingRelIdealPos_mul_right R L hu b)
    (fun v hv ↦ LinearMap.ext fun a ↦ by
      simp only [LinearMap.flip_apply, LinearMap.compr₂_apply, LinearMap.mul_apply',
        Submodule.mkQ_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
      exact envelopingRelIdealPos_mul_left R L a hv)

noncomputable instance instMulNonUnitalUniversalEnveloping :
    Mul (NonUnitalUniversalEnveloping R L) where
  mul u v := nonUnitalEnvelopingMul R L u v

@[simp, grind =]
theorem nonUnitalEnveloping_mk_mul_mk (a b : TensorAlgebraPos R L) :
    (Submodule.Quotient.mk a : NonUnitalUniversalEnveloping R L) *
      (Submodule.Quotient.mk b : NonUnitalUniversalEnveloping R L) =
      Submodule.Quotient.mk (a * b) := rfl

noncomputable instance instNonUnitalRingNonUnitalUniversalEnveloping :
    NonUnitalRing (NonUnitalUniversalEnveloping R L) where
  __ := (inferInstance : AddCommGroup (NonUnitalUniversalEnveloping R L))
  __ := instMulNonUnitalUniversalEnveloping R L
  left_distrib u v w := (nonUnitalEnvelopingMul R L u).map_add v w
  right_distrib u v w := by
    change nonUnitalEnvelopingMul R L (u + v) w =
      nonUnitalEnvelopingMul R L u w + nonUnitalEnvelopingMul R L v w
    rw [map_add, LinearMap.add_apply]
  zero_mul u := by
    change nonUnitalEnvelopingMul R L 0 u = 0
    rw [map_zero, LinearMap.zero_apply]
  mul_zero u := (nonUnitalEnvelopingMul R L u).map_zero
  mul_assoc u v w := by
    induction u using Submodule.Quotient.induction_on with | _ a =>
    induction v using Submodule.Quotient.induction_on with | _ b =>
    induction w using Submodule.Quotient.induction_on with | _ c =>
    change Submodule.Quotient.mk (a * b * c) = Submodule.Quotient.mk (a * (b * c))
    rw [mul_assoc]

noncomputable instance instIsScalarTowerNonUnitalUniversalEnveloping :
    IsScalarTower R (NonUnitalUniversalEnveloping R L) (NonUnitalUniversalEnveloping R L) where
  smul_assoc r u v := by
    change nonUnitalEnvelopingMul R L (r • u) v = r • nonUnitalEnvelopingMul R L u v
    rw [map_smul, LinearMap.smul_apply]

noncomputable instance instSMulCommClassNonUnitalUniversalEnveloping :
    SMulCommClass R (NonUnitalUniversalEnveloping R L) (NonUnitalUniversalEnveloping R L) where
  smul_comm r u v := by
    change r • nonUnitalEnvelopingMul R L u v = nonUnitalEnvelopingMul R L u (r • v)
    rw [(nonUnitalEnvelopingMul R L u).map_smul]

/-- Quotient nonunital `R`-algebra homomorphism $\pi_0 : T^+(L) \to \mathcal{U}^+(L)$. -/
noncomputable def mkPosAlgHom : TensorAlgebraPos R L →ₙₐ[R] NonUnitalUniversalEnveloping R L where
  toFun := (envelopingRelIdealPos R L).mkQ
  map_smul' := map_smul (envelopingRelIdealPos R L).mkQ
  map_zero' := map_zero (envelopingRelIdealPos R L).mkQ
  map_add' := map_add (envelopingRelIdealPos R L).mkQ
  map_mul' _ _ := rfl

@[simp, grind =]
theorem mkPosAlgHom_apply (a : TensorAlgebraPos R L) :
    mkPosAlgHom R L a = Submodule.Quotient.mk a := rfl

theorem mkPosAlgHom_surjective : Function.Surjective (mkPosAlgHom R L) :=
  Submodule.Quotient.mk_surjective (envelopingRelIdealPos R L)

/-- Canonical `R`-linear injection $\iota_0 : L \to \mathcal{U}^+(L)$ into the nonunital
universal enveloping algebra. -/
noncomputable def ιPosLinear : L →ₗ[R] NonUnitalUniversalEnveloping R L :=
  (envelopingRelIdealPos R L).mkQ.comp (ιTensorPos R L)

@[simp, grind =]
theorem ιPosLinear_apply (x : L) :
    ιPosLinear R L x = mkPosAlgHom R L (ιTensorPos R L x) := rfl

/-- Canonical Lie algebra homomorphism $\iota_0 : L \to \mathcal{U}^+(L)^-$ into the commutator
Lie algebra of $\mathcal{U}^+(L)$. -/
noncomputable def ιPos : L →ₗ⁅R⁆ CommutatorRing (NonUnitalUniversalEnveloping R L) where
  toFun x := toCommutatorRing (ιPosLinear R L x)
  map_add' x y := map_add (ιPosLinear R L) x y
  map_smul' r x := map_smul (ιPosLinear R L) r x
  map_lie' {x y} := by
    have hmem := generator_mem_envelopingRelIdealPos R L x y
    have hq : (Submodule.Quotient.mk
        (ιTensorPos R L x * ιTensorPos R L y - ιTensorPos R L y * ιTensorPos R L x -
          ιTensorPos R L ⁅x, y⁆) : NonUnitalUniversalEnveloping R L) = 0 :=
      (Submodule.Quotient.mk_eq_zero (envelopingRelIdealPos R L)).mpr hmem
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub,
      ← nonUnitalEnveloping_mk_mul_mk, ← nonUnitalEnveloping_mk_mul_mk, sub_eq_zero] at hq
    exact hq.symm

@[simp, grind =]
theorem ofCommutatorRing_ιPos (x : L) :
    ofCommutatorRing (ιPos R L x) = ιPosLinear R L x := rfl

theorem ιPos_def (x : L) :
    ofCommutatorRing (ιPos R L x) = mkPosAlgHom R L (ιTensorPos R L x) := rfl

/-- Defining commutator relation in $\mathcal{U}^+(L)$:
$\iota_0(x)\iota_0(y) - \iota_0(y)\iota_0(x) = \iota_0([x, y])$. -/
theorem ιPosLinear_mul_sub_mul (x y : L) :
    ιPosLinear R L x * ιPosLinear R L y - ιPosLinear R L y * ιPosLinear R L x =
      ιPosLinear R L ⁅x, y⁆ := by
  simpa only [commutatorRing_lie_def, ofCommutatorRing_ιPos] using
    congrArg ofCommutatorRing ((ιPos R L).map_lie (x := x) (y := y)).symm

/-- $\mathcal{U}^+(L)$ is generated as a nonunital `R`-algebra by `Set.range (ιPosLinear R L)`. -/
theorem adjoin_range_ιPos :
    NonUnitalAlgebra.adjoin R (Set.range (ιPosLinear R L)) = ⊤ := by
  have hrange : Set.range (ιPosLinear R L) = mkPosAlgHom R L '' Set.range (ιTensorPos R L) := by
    ext u
    simp only [Set.mem_range, Set.mem_image, ιPosLinear_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨ιTensorPos R L x, ⟨x, rfl⟩, hx⟩,
      fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩⟩
  rw [hrange, ← NonUnitalAlgHom.map_adjoin, adjoin_range_ιTensorPos, NonUnitalAlgebra.map_top,
    NonUnitalAlgebra.range_eq_top]
  exact mkPosAlgHom_surjective R L

/-- Structural induction principle on $\mathcal{U}^+(L)$: a predicate containing `0` and
`ιPosLinear R L x` and closed under addition, scalar multiplication, and multiplication holds on
all of $\mathcal{U}^+(L)$. -/
@[elab_as_elim]
theorem induction_ιPos {p : NonUnitalUniversalEnveloping R L → Prop}
    (ι : ∀ x : L, p (ιPosLinear R L x))
    (zero : p 0)
    (add : ∀ a b, p a → p b → p (a + b))
    (smul : ∀ (r : R) a, p a → p (r • a))
    (mul : ∀ a b, p a → p b → p (a * b))
    (u : NonUnitalUniversalEnveloping R L) : p u := by
  have hu : u ∈ NonUnitalAlgebra.adjoin R (Set.range (ιPosLinear R L)) := by
    rw [adjoin_range_ιPos R L]
    exact NonUnitalAlgebra.mem_top
  induction hu using NonUnitalAlgebra.adjoin_induction with
  | mem v hv => rcases hv with ⟨x, rfl⟩; exact ι x
  | add a b _ _ ha hb => exact add a b ha hb
  | zero => exact zero
  | mul a b _ _ ha hb => exact mul a b ha hb
  | smul r a _ ha => exact smul r a ha

section UniversalProperty

/-- Extensionality for nonunital `R`-algebra morphisms out of $\mathcal{U}^+(L)$. -/
theorem hom_ext_pos {B : Type w} [NonUnitalNonAssocSemiring B] [Module R B]
    {g₁ g₂ : NonUnitalUniversalEnveloping R L →ₙₐ[R] B} :
    g₁ = g₂ ↔ ∀ x : L, g₁ (ιPosLinear R L x) = g₂ (ιPosLinear R L x) := by
  refine ⟨fun h x ↦ NonUnitalAlgHom.congr_fun h _, fun h ↦ NonUnitalAlgHom.ext fun u ↦ ?_⟩
  induction u using induction_ιPos R L with
  | ι x => exact h x
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul r a ha => rw [map_smul, map_smul, ha]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]

variable {B : Type w} [NonUnitalRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]

/-- Auxiliary lift of `f : L →ₗ⁅R⁆ CommutatorRing B` to $T^+(L)$ via `Unitization R B`. -/
def liftTensorPos (f : L →ₗ⁅R⁆ CommutatorRing B) : TensorAlgebraPos R L →ₙₐ[R] B :=
  let fLin : L →ₗ[R] B :=
    { toFun := fun x ↦ ofCommutatorRing (f x)
      map_add' := fun x y ↦ f.map_add x y
      map_smul' := fun r x ↦ f.map_smul r x }
  let fUnit : L →ₗ[R] Unitization R B :=
    (LinearMap.ofClass (Unitization.inrNonUnitalAlgHom R B)).comp fLin
  { toFun := fun t ↦ (TensorAlgebra.lift R fUnit t.1).snd
    map_smul' := fun r t ↦ by
      simp only [NonUnitalSubalgebra.coe_smul, map_smul, Unitization.snd_smul, MonoidHom.id_apply]
    map_zero' := by
      simp only [ZeroMemClass.coe_zero, map_zero, Unitization.snd_zero]
    map_add' := fun t₁ t₂ ↦ by
      simp only [AddMemClass.coe_add, map_add, Unitization.snd_add]
    map_mul' := fun t₁ t₂ ↦ by
      have hfst : ∀ t : TensorAlgebraPos R L,
          (TensorAlgebra.lift R fUnit t.1).fst = 0 := by
        intro t
        have hcomp :
            ((0 : B →ₙₐ[R] R).toAlgHom).comp (TensorAlgebra.lift R fUnit) =
              TensorAlgebra.lift R (0 : L →ₗ[R] R) := by
          apply TensorAlgebra.hom_ext
          ext x
          simp [fUnit]
        have heval := AlgHom.congr_fun hcomp t.1
        rw [AlgHom.comp_apply, NonUnitalAlgHom.toAlgHom_zero] at heval
        exact heval.trans ((mem_tensorAlgebraPos_iff R L).mp t.2)
      simp only [MulMemClass.coe_mul, map_mul, Unitization.snd_mul, hfst t₁, hfst t₂,
        zero_smul, add_zero, zero_add] }

@[simp, grind =]
theorem liftTensorPos_ιTensorPos (f : L →ₗ⁅R⁆ CommutatorRing B) (x : L) :
    liftTensorPos R L f (ιTensorPos R L x) = ofCommutatorRing (f x) := by
  simp [liftTensorPos]
  rfl

/-- **Universal property of $\mathcal{U}^+(L)$**: every Lie algebra morphism
`f : L →ₗ⁅R⁆ CommutatorRing B` into the commutator Lie algebra of a nonunital associative
`R`-algebra `B` extends to a nonunital `R`-algebra morphism `liftPos R L f : U⁺(L) →ₙₐ[R] B`. -/
noncomputable def liftPos (f : L →ₗ⁅R⁆ CommutatorRing B) :
    NonUnitalUniversalEnveloping R L →ₙₐ[R] B :=
  let φ := liftTensorPos R L f
  let φLin : TensorAlgebraPos R L →ₗ[R] B :=
    { toFun := φ
      map_add' := map_add φ
      map_smul' := map_smul φ }
  have hker : envelopingRelIdealPos R L ≤ LinearMap.ker φLin :=
    envelopingRelIdealPos_le R L
      (fun x y ↦ by
        change φ (ιTensorPos R L x * ιTensorPos R L y - ιTensorPos R L y * ιTensorPos R L x -
          ιTensorPos R L ⁅x, y⁆) = 0
        rw [map_sub, map_sub, map_mul, map_mul, liftTensorPos_ιTensorPos, liftTensorPos_ιTensorPos,
          liftTensorPos_ιTensorPos]
        have hlie := congrArg ofCommutatorRing (f.map_lie (x := x) (y := y))
        rw [commutatorRing_lie_def] at hlie
        rw [hlie, sub_self])
      (fun a {u} hu ↦ by
        change φ (a * u) = 0
        have hu' : φ u = 0 := hu
        rw [map_mul, hu', mul_zero])
      (fun {u} hu b ↦ by
        change φ (u * b) = 0
        have hu' : φ u = 0 := hu
        rw [map_mul, hu', zero_mul])
  { toFun := (envelopingRelIdealPos R L).liftQ φLin hker
    map_smul' := fun r x ↦ ((envelopingRelIdealPos R L).liftQ φLin hker).map_smul r x
    map_zero' := ((envelopingRelIdealPos R L).liftQ φLin hker).map_zero
    map_add' := ((envelopingRelIdealPos R L).liftQ φLin hker).map_add
    map_mul' := by
      rintro ⟨a⟩ ⟨b⟩
      exact map_mul φ a b }

@[grind =]
theorem liftPos_mkPosAlgHom (f : L →ₗ⁅R⁆ CommutatorRing B) (t : TensorAlgebraPos R L) :
    liftPos R L f (mkPosAlgHom R L t) = liftTensorPos R L f t := rfl

/-- `liftPos R L f` restricts along `ιPosLinear R L` to `f`. -/
@[grind =]
theorem liftPos_ιPos (f : L →ₗ⁅R⁆ CommutatorRing B) (x : L) :
    liftPos R L f (ιPosLinear R L x) = ofCommutatorRing (f x) :=
  liftTensorPos_ιTensorPos R L f x

/-- Lie-homomorphism form of `liftPos_ιPos`:
`(nonUnitalAlgHomToLieHom (liftPos R L f)).comp ιPos = f`. -/
@[simp]
theorem nonUnitalAlgHomToLieHom_liftPos_comp_ιPos (f : L →ₗ⁅R⁆ CommutatorRing B) :
    (nonUnitalAlgHomToLieHom (liftPos R L f)).comp (ιPos R L) = f := by
  apply LieHom.ext
  intro x
  rw [LieHom.comp_apply]
  change toCommutatorRing (liftPos R L f (ιPosLinear R L x)) = f x
  rw [liftPos_ιPos, toCommutatorRing_ofCommutatorRing]

/-- Uniqueness half of the universal property of $\mathcal{U}^+(L)$: a nonunital algebra morphism
`g : U⁺(L) →ₙₐ[R] B` satisfies `g (ιPosLinear x) = f x` for all `x` iff `g = liftPos R L f`. -/
theorem liftPos_unique (f : L →ₗ⁅R⁆ CommutatorRing B)
    (g : NonUnitalUniversalEnveloping R L →ₙₐ[R] B) :
    (∀ x : L, g (ιPosLinear R L x) = ofCommutatorRing (f x)) ↔ g = liftPos R L f := by
  rw [hom_ext_pos R L]
  simp only [liftPos_ιPos]

end UniversalProperty

end TensorAndEnvelopingPos

/-! ### 3. Identification of $\mathcal{U}^+(L)$ with the Augmentation Ideal of $\mathcal{U}(L)$ -/

section AugmentationEquiv

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The augmentation ideal $\ker(\varepsilon)$ of the unital universal enveloping algebra
$\mathcal{U}(L)$, realized as a `NonUnitalSubalgebra R (UniversalEnvelopingAlgebra R L)`. -/
noncomputable def AugmentationSubalgebra :
    NonUnitalSubalgebra R (UniversalEnvelopingAlgebra R L) :=
  ((TauCeti.HopfIdeal.augmentation R (UniversalEnvelopingAlgebra R L)).toIdeal.restrictScalars R)
    |>.toNonUnitalSubalgebra fun x y hx hy ↦ by
      rw [Submodule.restrictScalars_mem] at hx hy ⊢
      exact Ideal.mul_mem_right y _ hx

@[simp, grind =]
theorem mem_augmentationSubalgebra_iff {u : UniversalEnvelopingAlgebra R L} :
    u ∈ AugmentationSubalgebra R L ↔ Coalgebra.counit (R := R) u = 0 := by
  change u ∈ (TauCeti.HopfIdeal.augmentation R (UniversalEnvelopingAlgebra R L)).toIdeal ↔ _
  rw [TauCeti.HopfIdeal.mem_toIdeal, TauCeti.HopfIdeal.mem_augmentation]

/-- Canonical Lie algebra morphism $L \to \ker(\varepsilon)^-$ induced by
`UniversalEnvelopingAlgebra.ι R`. -/
noncomputable def ιAugmentation :
    L →ₗ⁅R⁆ CommutatorRing (AugmentationSubalgebra R L) where
  toFun x := toCommutatorRing ⟨UniversalEnvelopingAlgebra.ι R x,
    TauCeti.HopfIdeal.mem_toIdeal.mpr
      (TauCeti.UniversalEnvelopingAlgebra.ι_mem_augmentation R L x)⟩
  map_add' x y := Subtype.ext <| map_add (UniversalEnvelopingAlgebra.ι R) x y
  map_smul' r x := Subtype.ext <| map_smul (UniversalEnvelopingAlgebra.ι R) r x
  map_lie' {x y} := Subtype.ext <| (UniversalEnvelopingAlgebra.ι R).map_lie (x := x) (y := y)

@[simp, grind =]
theorem coe_ofCommutatorRing_ιAugmentation (x : L) :
    ((ofCommutatorRing (ιAugmentation R L x) : AugmentationSubalgebra R L) :
      UniversalEnvelopingAlgebra R L) = UniversalEnvelopingAlgebra.ι R x := rfl

/-- Canonical `NonUnitalAlgHom` $\mathcal{U}^+(L) \to \ker(\varepsilon) \subseteq \mathcal{U}(L)$
extending `ιAugmentation R L`. -/
noncomputable def toAugmentationAlgHom :
    NonUnitalUniversalEnveloping R L →ₙₐ[R] AugmentationSubalgebra R L :=
  liftPos R L (ιAugmentation R L)

@[grind =]
theorem coe_toAugmentationAlgHom_ιPosLinear (x : L) :
    (toAugmentationAlgHom R L (ιPosLinear R L x) : UniversalEnvelopingAlgebra R L) =
      UniversalEnvelopingAlgebra.ι R x := by
  change ((liftPos R L (ιAugmentation R L) (ιPosLinear R L x) : AugmentationSubalgebra R L) :
    UniversalEnvelopingAlgebra R L) = UniversalEnvelopingAlgebra.ι R x
  rw [liftPos_ιPos]
  rfl

/-- Canonical `NonUnitalAlgHom` $\mathcal{U}^+(L) \to \mathcal{U}(L)$ sending $\iota_0(x)$ to
`UniversalEnvelopingAlgebra.ι R x`. -/
noncomputable def toUnitalEnvelopingAlgHom :
    NonUnitalUniversalEnveloping R L →ₙₐ[R] UniversalEnvelopingAlgebra R L :=
  (NonUnitalSubalgebraClass.subtype (AugmentationSubalgebra R L)).comp (toAugmentationAlgHom R L)

@[simp, grind =]
theorem toUnitalEnvelopingAlgHom_apply (u : NonUnitalUniversalEnveloping R L) :
    toUnitalEnvelopingAlgHom R L u =
      (toAugmentationAlgHom R L u : UniversalEnvelopingAlgebra R L) := rfl

@[grind =]
theorem toUnitalEnvelopingAlgHom_ιPosLinear (x : L) :
    toUnitalEnvelopingAlgHom R L (ιPosLinear R L x) = UniversalEnvelopingAlgebra.ι R x :=
  coe_toAugmentationAlgHom_ιPosLinear R L x

/-- Unital `AlgHom` $\mathcal{U}(L) \to R \oplus \mathcal{U}^+(L)$ into the unitization
`Unitization R (NonUnitalUniversalEnveloping R L)` induced by the universal property of
$\mathcal{U}(L)$. -/
noncomputable def unitalToUnitizationPos :
    UniversalEnvelopingAlgebra R L →ₐ[R] Unitization R (NonUnitalUniversalEnveloping R L) :=
  UniversalEnvelopingAlgebra.lift R
    { toFun := fun x ↦ Unitization.inr (ιPosLinear R L x)
      map_add' := fun x y ↦ by rw [map_add, Unitization.inr_add]
      map_smul' := fun r x ↦ by rw [map_smul, Unitization.inr_smul]; rfl
      map_lie' := fun {x y} ↦ by
        change Unitization.inr (ιPosLinear R L ⁅x, y⁆) =
          Unitization.inr (ιPosLinear R L x) * Unitization.inr (ιPosLinear R L y) -
            Unitization.inr (ιPosLinear R L y) * Unitization.inr (ιPosLinear R L x)
        rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_sub,
          ιPosLinear_mul_sub_mul] }

@[grind =]
theorem unitalToUnitizationPos_ι (x : L) :
    unitalToUnitizationPos R L (UniversalEnvelopingAlgebra.ι R x) =
      Unitization.inr (ιPosLinear R L x) :=
  UniversalEnvelopingAlgebra.lift_ι_apply _ _ x

private theorem fst_unitalToUnitizationPos_eq_counit (u : UniversalEnvelopingAlgebra R L) :
    (unitalToUnitizationPos R L u).fst = Coalgebra.counit (R := R) u := by
  have hcomp :
      ((0 : NonUnitalUniversalEnveloping R L →ₙₐ[R] R).toAlgHom).comp
        (unitalToUnitizationPos R L) =
      Bialgebra.counitAlgHom R (UniversalEnvelopingAlgebra R L) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    simp [unitalToUnitizationPos]
  have heval := AlgHom.congr_fun hcomp u
  rwa [AlgHom.comp_apply, NonUnitalAlgHom.toAlgHom_zero, Bialgebra.counitAlgHom_apply] at heval

/-- Inverse `NonUnitalAlgHom` $\ker(\varepsilon) \to \mathcal{U}^+(L)$ extracted from the second
component of `unitalToUnitizationPos R L`. -/
noncomputable def fromAugmentationAlgHom :
    AugmentationSubalgebra R L →ₙₐ[R] NonUnitalUniversalEnveloping R L where
  toFun u := (unitalToUnitizationPos R L u.1).snd
  map_smul' r u := by
    simp only [NonUnitalSubalgebra.coe_smul, map_smul, Unitization.snd_smul, MonoidHom.id_apply]
  map_zero' := by
    simp only [ZeroMemClass.coe_zero, map_zero, Unitization.snd_zero]
  map_add' u₁ u₂ := by
    simp only [AddMemClass.coe_add, map_add, Unitization.snd_add]
  map_mul' u₁ u₂ := by
    have h1 : (unitalToUnitizationPos R L u₁.1).fst = 0 :=
      (fst_unitalToUnitizationPos_eq_counit R L u₁.1).trans
        ((mem_augmentationSubalgebra_iff R L).mp u₁.2)
    have h2 : (unitalToUnitizationPos R L u₂.1).fst = 0 :=
      (fst_unitalToUnitizationPos_eq_counit R L u₂.1).trans
        ((mem_augmentationSubalgebra_iff R L).mp u₂.2)
    simp only [MulMemClass.coe_mul, map_mul, Unitization.snd_mul, h1, h2,
      zero_smul, add_zero, zero_add]

@[grind =]
theorem fromAugmentationAlgHom_ι (x : L) :
    fromAugmentationAlgHom R L ⟨UniversalEnvelopingAlgebra.ι R x,
      TauCeti.HopfIdeal.mem_toIdeal.mpr
        (TauCeti.UniversalEnvelopingAlgebra.ι_mem_augmentation R L x)⟩ =
      ιPosLinear R L x := by
  change (unitalToUnitizationPos R L (UniversalEnvelopingAlgebra.ι R x)).snd = ιPosLinear R L x
  rw [unitalToUnitizationPos_ι, Unitization.snd_inr]

/-- Unital `AlgHom` from `Unitization R (NonUnitalUniversalEnveloping R L)` to $\mathcal{U}(L)$
lifting `toUnitalEnvelopingAlgHom R L`. -/
noncomputable def unitizationPosToUnital :
    Unitization R (NonUnitalUniversalEnveloping R L) →ₐ[R] UniversalEnvelopingAlgebra R L :=
  (toUnitalEnvelopingAlgHom R L).toAlgHom

theorem unitizationPosToUnital_comp_unitalToUnitizationPos :
    (unitizationPosToUnital R L).comp (unitalToUnitizationPos R L) =
      AlgHom.id R (UniversalEnvelopingAlgebra R L) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change unitizationPosToUnital R L (unitalToUnitizationPos R L
    (UniversalEnvelopingAlgebra.ι R x)) = UniversalEnvelopingAlgebra.ι R x
  rw [unitalToUnitizationPos_ι, unitizationPosToUnital, NonUnitalAlgHom.toAlgHom_apply,
    Unitization.fst_inr, Unitization.snd_inr, map_zero, zero_add,
    toUnitalEnvelopingAlgHom_ιPosLinear]

/-- **Unital–nonunital comparison**: the unitization $R \oplus \mathcal{U}^+(L)$ is canonically
isomorphic as a unital `R`-algebra to $\mathcal{U}(L)$. -/
noncomputable def unitizationNonUnitalEnvelopingEquiv :
    Unitization R (NonUnitalUniversalEnveloping R L) ≃ₐ[R] UniversalEnvelopingAlgebra R L :=
  AlgEquiv.ofAlgHom (unitizationPosToUnital R L) (unitalToUnitizationPos R L)
    (unitizationPosToUnital_comp_unitalToUnitizationPos R L)
    (by
      apply Unitization.algHom_ext''
      intro u
      have hhom :
          ((unitalToUnitizationPos R L).comp (unitizationPosToUnital R L)).toNonUnitalAlgHom.comp
            (Unitization.inrNonUnitalAlgHom R (NonUnitalUniversalEnveloping R L)) =
          Unitization.inrNonUnitalAlgHom R (NonUnitalUniversalEnveloping R L) := by
        rw [hom_ext_pos R L]
        intro x
        change unitalToUnitizationPos R L (unitizationPosToUnital R L
          (Unitization.inr (ιPosLinear R L x))) = Unitization.inr (ιPosLinear R L x)
        rw [unitizationPosToUnital, NonUnitalAlgHom.toAlgHom_apply, Unitization.fst_inr,
          Unitization.snd_inr, map_zero, zero_add, toUnitalEnvelopingAlgHom_ιPosLinear,
          unitalToUnitizationPos_ι]
      exact NonUnitalAlgHom.congr_fun hhom u)

/-- **Canonical identification $\mathcal{U}^+(L) \simeq \ker(\varepsilon)$**: the classical
nonunital universal enveloping algebra $\mathcal{U}^+(L) = T^+(L)/J_0$ is canonically isomorphic
as a nonunital `R`-algebra to the augmentation ideal of $\mathcal{U}(L)$. -/
noncomputable def nonUnitalEnvelopingEquivAugmentation :
    NonUnitalUniversalEnveloping R L ≃ₙₐ[R] AugmentationSubalgebra R L :=
  nonUnitalAlgEquivOfHom (toAugmentationAlgHom R L) (fromAugmentationAlgHom R L)
    (NonUnitalAlgHom.ext fun ⟨u, hu⟩ ↦ Subtype.ext <| by
      have hid := AlgHom.congr_fun (unitizationPosToUnital_comp_unitalToUnitizationPos R L) u
      rw [AlgHom.comp_apply, AlgHom.id_apply, unitizationPosToUnital,
        NonUnitalAlgHom.toAlgHom_apply, fst_unitalToUnitizationPos_eq_counit R L u,
        (mem_augmentationSubalgebra_iff R L).mp hu, map_zero, zero_add] at hid
      exact hid)
    (by
      rw [hom_ext_pos R L]
      intro x
      change fromAugmentationAlgHom R L (toAugmentationAlgHom R L (ιPosLinear R L x)) =
        ιPosLinear R L x
      have harg : toAugmentationAlgHom R L (ιPosLinear R L x) =
          ⟨UniversalEnvelopingAlgebra.ι R x,
            TauCeti.HopfIdeal.mem_toIdeal.mpr
              (TauCeti.UniversalEnvelopingAlgebra.ι_mem_augmentation R L x)⟩ :=
        Subtype.ext (coe_toAugmentationAlgHom_ιPosLinear R L x)
      rw [harg, fromAugmentationAlgHom_ι])

@[simp, grind =]
theorem coe_nonUnitalEnvelopingEquivAugmentation_apply
    (u : NonUnitalUniversalEnveloping R L) :
    (nonUnitalEnvelopingEquivAugmentation R L u : UniversalEnvelopingAlgebra R L) =
      toUnitalEnvelopingAlgHom R L u := rfl

@[grind =]
theorem coe_nonUnitalEnvelopingEquivAugmentation_ιPosLinear (x : L) :
    (nonUnitalEnvelopingEquivAugmentation R L (ιPosLinear R L x) :
      UniversalEnvelopingAlgebra R L) = UniversalEnvelopingAlgebra.ι R x :=
  toUnitalEnvelopingAlgHom_ιPosLinear R L x

/-- The canonical nonunital algebra homomorphism $\mathcal{U}^+(L) \to \mathcal{U}(L)$ is
injective, with range equal to the augmentation ideal $\ker(\varepsilon)$. -/
theorem toUnitalEnvelopingAlgHom_injective :
    Function.Injective (toUnitalEnvelopingAlgHom R L) :=
  Subtype.val_injective.comp (EquivLike.injective (nonUnitalEnvelopingEquivAugmentation R L))

end AugmentationEquiv

/-! ### 4. Functoriality and Lifted Automorphisms & Derivations -/

section FunctorialityAndDerivations

variable {R : Type u} [CommRing R]
variable {L : Type v} [LieRing L] [LieAlgebra R L]
variable {L' : Type w} [LieRing L'] [LieAlgebra R L']

/-- Functorial lift $\widetilde{f} : \mathcal{U}^+(L) \to \mathcal{U}^+(L')$ of a Lie algebra
homomorphism `f : L →ₗ⁅R⁆ L'`. -/
noncomputable def mapPos (f : L →ₗ⁅R⁆ L') :
    NonUnitalUniversalEnveloping R L →ₙₐ[R] NonUnitalUniversalEnveloping R L' :=
  liftPos R L ((ιPos R L').comp f)

@[grind =]
theorem mapPos_ιPosLinear (f : L →ₗ⁅R⁆ L') (x : L) :
    mapPos f (ιPosLinear R L x) = ιPosLinear R L' (f x) :=
  liftPos_ιPos R L ((ιPos R L').comp f) x

@[simp]
theorem mapPos_id :
    mapPos (LieHom.id : L →ₗ⁅R⁆ L) =
      NonUnitalAlgHom.id R (NonUnitalUniversalEnveloping R L) := by
  rw [hom_ext_pos R L]
  intro x
  rw [mapPos_ιPosLinear, LieHom.id_apply]
  rfl

theorem mapPos_comp {L'' : Type*} [LieRing L''] [LieAlgebra R L'']
    (g : L' →ₗ⁅R⁆ L'') (f : L →ₗ⁅R⁆ L') :
    mapPos (g.comp f) = (mapPos g).comp (mapPos f) := by
  rw [hom_ext_pos R L]
  intro x
  rw [mapPos_ιPosLinear, LieHom.comp_apply, NonUnitalAlgHom.comp_apply, mapPos_ιPosLinear,
    mapPos_ιPosLinear]

/-- Uniqueness of `mapPos`: a nonunital algebra homomorphism `Φ` satisfying
`Φ (ιPosLinear x) = ιPosLinear (f x)` for all `x : L` coincides with `mapPos f`. -/
theorem mapPos_unique (f : L →ₗ⁅R⁆ L')
    (Φ : NonUnitalUniversalEnveloping R L →ₙₐ[R] NonUnitalUniversalEnveloping R L')
    (hΦ : ∀ x : L, Φ (ιPosLinear R L x) = ιPosLinear R L' (f x)) :
    Φ = mapPos f :=
  (liftPos_unique R L ((ιPos R L').comp f) Φ).mp hΦ

/-- Compatibility of `mapPos f` with `TauCeti.UniversalEnvelopingAlgebra.map R f` along the
inclusion into the unital enveloping algebra. -/
theorem toUnitalEnvelopingAlgHom_mapPos (f : L →ₗ⁅R⁆ L')
    (u : NonUnitalUniversalEnveloping R L) :
    toUnitalEnvelopingAlgHom R L' (mapPos f u) =
      TauCeti.UniversalEnvelopingAlgebra.map R f (toUnitalEnvelopingAlgHom R L u) := by
  have hhom :
      (toUnitalEnvelopingAlgHom R L').comp (mapPos f) =
        (TauCeti.UniversalEnvelopingAlgebra.map R f).toNonUnitalAlgHom.comp
          (toUnitalEnvelopingAlgHom R L) := by
    rw [hom_ext_pos R L]
    intro x
    change toUnitalEnvelopingAlgHom R L' (mapPos f (ιPosLinear R L x)) =
      TauCeti.UniversalEnvelopingAlgebra.map R f (toUnitalEnvelopingAlgHom R L (ιPosLinear R L x))
    rw [mapPos_ιPosLinear, toUnitalEnvelopingAlgHom_ιPosLinear,
      toUnitalEnvelopingAlgHom_ιPosLinear, TauCeti.UniversalEnvelopingAlgebra.map_ι]
  exact NonUnitalAlgHom.congr_fun hhom u

/-- Functorial nonunital algebra equivalence $\widetilde{\alpha} : \mathcal{U}^+(L) \simeq
\mathcal{U}^+(L')$ induced by a Lie algebra equivalence `α : L ≃ₗ⁅R⁆ L'`. -/
noncomputable def mapPosEquiv (α : L ≃ₗ⁅R⁆ L') :
    NonUnitalUniversalEnveloping R L ≃ₙₐ[R] NonUnitalUniversalEnveloping R L' :=
  nonUnitalAlgEquivOfHom (mapPos (α : L →ₗ⁅R⁆ L')) (mapPos (α.symm : L' →ₗ⁅R⁆ L))
    (by
      rw [← mapPos_comp]
      have hid : (α : L →ₗ⁅R⁆ L').comp (α.symm : L' →ₗ⁅R⁆ L) = LieHom.id :=
        LieHom.ext fun x ↦ α.apply_symm_apply x
      rw [hid, mapPos_id])
    (by
      rw [← mapPos_comp]
      have hid : (α.symm : L' →ₗ⁅R⁆ L).comp (α : L →ₗ⁅R⁆ L') = LieHom.id :=
        LieHom.ext fun x ↦ α.symm_apply_apply x
      rw [hid, mapPos_id])

@[simp, grind =]
theorem mapPosEquiv_apply (α : L ≃ₗ⁅R⁆ L') (u : NonUnitalUniversalEnveloping R L) :
    mapPosEquiv α u = mapPos (α : L →ₗ⁅R⁆ L') u := rfl

@[simp, grind =]
theorem mapPosEquiv_symm (α : L ≃ₗ⁅R⁆ L') :
    (mapPosEquiv α).symm = mapPosEquiv α.symm := rfl

@[grind =]
theorem mapPosEquiv_ιPosLinear (α : L ≃ₗ⁅R⁆ L') (x : L) :
    mapPosEquiv α (ιPosLinear R L x) = ιPosLinear R L' (α x) :=
  mapPos_ιPosLinear (α : L →ₗ⁅R⁆ L') x

/-- Augmentation vanishes on the image of any lifted Lie derivation `envelopingDerivation` on
$\mathcal{U}(L)$ (and in particular on $\ker(\varepsilon)$). -/
theorem augmentation_envelopingDerivation_mem
    (D : LieDerivation R L L) (u : UniversalEnvelopingAlgebra R L) :
    (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R L D : Module.End R _) u ∈
      AugmentationSubalgebra R L := by
  have hrange :
      LinearMap.range
          (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R L D : Module.End R _) ≤
        (TauCeti.HopfIdeal.augmentation R (UniversalEnvelopingAlgebra R L)).toIdeal.restrictScalars
          R :=
    (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_range_le_iff R L D
      (TauCeti.HopfIdeal.augmentation R (UniversalEnvelopingAlgebra R L)).toIdeal).mpr
      fun x ↦ TauCeti.HopfIdeal.mem_toIdeal.mpr
        (TauCeti.UniversalEnvelopingAlgebra.ι_mem_augmentation R L (D x))
  exact hrange ⟨u, rfl⟩

/-- Restriction of `envelopingDerivation R L D` to an `R`-derivation of
`AugmentationSubalgebra R L`. -/
noncomputable def augmentationDeriv (D : LieDerivation R L L) :
    TauCeti.derivationLieAlgebra R (AugmentationSubalgebra R L) :=
  let dU := TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R L D
  ⟨{ toFun := fun u ↦ ⟨(dU : Module.End R _) u.1, augmentation_envelopingDerivation_mem D u.1⟩
     map_add' := fun u v ↦ Subtype.ext <| map_add (dU : Module.End R _) u.1 v.1
     map_smul' := fun r u ↦ Subtype.ext <| map_smul (dU : Module.End R _) r u.1 },
   TauCeti.mem_derivationLieAlgebra.mpr fun u v ↦ Subtype.ext <|
     TauCeti.derivationLieAlgebra.leibniz dU u.1 v.1⟩

/-- **Unique derivation lift $\widetilde{\delta} \in \mathrm{Der}_R(\mathcal{U}^+(L))$** of a Lie
derivation `δ : LieDerivation R L L`, transported from `envelopingDerivation R L δ` along the
canonical isomorphism $\mathcal{U}^+(L) \simeq \ker(\varepsilon)$. -/
noncomputable def envelopingDerivPos (δ : LieDerivation R L L) :
    TauCeti.derivationLieAlgebra R (NonUnitalUniversalEnveloping R L) :=
  let e := nonUnitalEnvelopingEquivAugmentation R L
  let eLin := nonUnitalAlgEquivToLinearEquiv e
  let dAug : Module.End R (AugmentationSubalgebra R L) := (augmentationDeriv δ).1
  ⟨eLin.symm.toLinearMap.comp (dAug.comp eLin.toLinearMap),
    TauCeti.mem_derivationLieAlgebra.mpr fun a b ↦ by
      have hab : e (a * b) = e a * e b := map_mul e a b
      have hleib := TauCeti.derivationLieAlgebra.leibniz (augmentationDeriv δ) (e a) (e b)
      change e.symm (dAug (e (a * b))) = e.symm (dAug (e a)) * b + a * e.symm (dAug (e b))
      rw [hab, hleib, map_add, ← e.symm_apply_apply b, ← map_mul e.symm, e.apply_symm_apply,
        ← e.symm_apply_apply a, ← map_mul e.symm, e.apply_symm_apply]⟩

/-- Compatibility of `envelopingDerivPos δ` with `envelopingDerivation R L δ` along
`toUnitalEnvelopingAlgHom R L`. -/
theorem toUnitalEnvelopingAlgHom_envelopingDerivPos (δ : LieDerivation R L L)
    (u : NonUnitalUniversalEnveloping R L) :
    toUnitalEnvelopingAlgHom R L ((envelopingDerivPos δ : Module.End R _) u) =
      (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R L δ : Module.End R _)
        (toUnitalEnvelopingAlgHom R L u) := by
  let e := nonUnitalEnvelopingEquivAugmentation R L
  change (e (e.symm ((augmentationDeriv δ).1 (e u))) : UniversalEnvelopingAlgebra R L) =
    (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R L δ : Module.End R _) (e u).1
  rw [e.apply_symm_apply]
  rfl

/-- `envelopingDerivPos δ` extends `δ` along `ιPosLinear R L`:
$\widetilde{\delta}(\iota_0(x)) = \iota_0(\delta(x))$. -/
@[grind =]
theorem envelopingDerivPos_ιPosLinear (δ : LieDerivation R L L) (x : L) :
    (envelopingDerivPos δ : Module.End R (NonUnitalUniversalEnveloping R L))
        (ιPosLinear R L x) =
      ιPosLinear R L (δ x) := by
  apply toUnitalEnvelopingAlgHom_injective R L
  rw [toUnitalEnvelopingAlgHom_envelopingDerivPos, toUnitalEnvelopingAlgHom_ιPosLinear,
    toUnitalEnvelopingAlgHom_ιPosLinear,
    TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_ι]

/-- Bimodule-derivation extensionality on $\mathcal{U}^+(L)$: if `M` is a bimodule over
$\mathcal{U}^+(L)$ (given by `R`-bilinear left and right actions `actL` and `actR`) and two
`R`-linear maps `D₁, D₂ : U⁺(L) →ₗ[R] M` both satisfy the Leibniz rule
`D(a * b) = actR (D a) b + actL a (D b)` and agree on `ιPosLinear R L`, then `D₁ = D₂`. -/
theorem bimodule_derivPos_ext {M : Type*} [AddCommGroup M] [Module R M]
    (actL : NonUnitalUniversalEnveloping R L →ₗ[R] M →ₗ[R] M)
    (actR : M →ₗ[R] NonUnitalUniversalEnveloping R L →ₗ[R] M)
    {D₁ D₂ : NonUnitalUniversalEnveloping R L →ₗ[R] M}
    (h₁ : ∀ a b, D₁ (a * b) = actR (D₁ a) b + actL a (D₁ b))
    (h₂ : ∀ a b, D₂ (a * b) = actR (D₂ a) b + actL a (D₂ b))
    (hι : ∀ x : L, D₁ (ιPosLinear R L x) = D₂ (ιPosLinear R L x)) :
    D₁ = D₂ := by
  apply LinearMap.ext
  intro u
  induction u using induction_ιPos R L with
  | ι x => exact hι x
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul r a ha => rw [map_smul, map_smul, ha]
  | mul a b ha hb => rw [h₁, h₂, ha, hb]

/-- Derivation extensionality on $\mathcal{U}^+(L)$: two derivations in
`TauCeti.derivationLieAlgebra R (NonUnitalUniversalEnveloping R L)` are equal iff they agree on
all generators `ιPosLinear R L x`. -/
theorem derivPos_ext
    {D₁ D₂ : TauCeti.derivationLieAlgebra R (NonUnitalUniversalEnveloping R L)}
    (hι : ∀ x : L, (D₁ : Module.End R _) (ιPosLinear R L x) =
      (D₂ : Module.End R _) (ιPosLinear R L x)) :
    D₁ = D₂ := by
  apply Subtype.ext
  exact bimodule_derivPos_ext
    (LinearMap.mul R (NonUnitalUniversalEnveloping R L))
    (LinearMap.mul R (NonUnitalUniversalEnveloping R L))
    (fun a b ↦ TauCeti.derivationLieAlgebra.leibniz D₁ a b)
    (fun a b ↦ TauCeti.derivationLieAlgebra.leibniz D₂ a b)
    hι

/-- Uniqueness characterization of `envelopingDerivPos δ`: `D = envelopingDerivPos δ` iff
`D (ιPosLinear x) = ιPosLinear (δ x)` for all `x : L`. -/
theorem envelopingDerivPos_unique (δ : LieDerivation R L L)
    (D : TauCeti.derivationLieAlgebra R (NonUnitalUniversalEnveloping R L)) :
    (∀ x : L, (D : Module.End R _) (ιPosLinear R L x) = ιPosLinear R L (δ x)) ↔
      D = envelopingDerivPos δ := by
  refine ⟨fun h ↦ derivPos_ext fun x ↦ (h x).trans (envelopingDerivPos_ιPosLinear δ x).symm, ?_⟩
  rintro rfl x
  exact envelopingDerivPos_ιPosLinear δ x

/-- **Commutation of lifted Lie endomorphisms and derivations on $\mathcal{U}^+(L)$**: if a Lie
endomorphism `α : L →ₗ⁅R⁆ L` commutes with a Lie derivation `δ : LieDerivation R L L`
(`∀ x, α (δ x) = δ (α x)`), then `mapPos α` commutes with `envelopingDerivPos δ` on all of
$\mathcal{U}^+(L)$. -/
theorem mapPos_envelopingDerivPos_comm (α : L →ₗ⁅R⁆ L) (δ : LieDerivation R L L)
    (hcomm : ∀ x : L, α (δ x) = δ (α x)) (u : NonUnitalUniversalEnveloping R L) :
    mapPos α ((envelopingDerivPos δ : Module.End R _) u) =
      (envelopingDerivPos δ : Module.End R _) (mapPos α u) := by
  let αLin : Module.End R (NonUnitalUniversalEnveloping R L) :=
    { toFun := mapPos α, map_add' := map_add (mapPos α), map_smul' := map_smul (mapPos α) }
  let D : Module.End R (NonUnitalUniversalEnveloping R L) := (envelopingDerivPos δ).1
  let actL : NonUnitalUniversalEnveloping R L →ₗ[R]
      NonUnitalUniversalEnveloping R L →ₗ[R] NonUnitalUniversalEnveloping R L :=
    (LinearMap.mul R (NonUnitalUniversalEnveloping R L)).comp αLin
  let actR : NonUnitalUniversalEnveloping R L →ₗ[R]
      NonUnitalUniversalEnveloping R L →ₗ[R] NonUnitalUniversalEnveloping R L :=
    { toFun := fun m ↦ (LinearMap.mul R (NonUnitalUniversalEnveloping R L) m).comp αLin
      map_add' := fun m₁ m₂ ↦ LinearMap.ext fun b ↦ by simp
      map_smul' := fun r m ↦ LinearMap.ext fun b ↦ by simp }
  have heq : αLin.comp D = D.comp αLin :=
    bimodule_derivPos_ext actL actR
      (fun a b ↦ by
        change mapPos α (D (a * b)) = mapPos α (D a) * mapPos α b + mapPos α a * mapPos α (D b)
        rw [TauCeti.derivationLieAlgebra.leibniz (envelopingDerivPos δ) a b, map_add,
          map_mul, map_mul])
      (fun a b ↦ by
        change D (mapPos α (a * b)) = D (mapPos α a) * mapPos α b + mapPos α a * D (mapPos α b)
        rw [map_mul, TauCeti.derivationLieAlgebra.leibniz (envelopingDerivPos δ)])
      (fun x ↦ by
        change mapPos α (D (ιPosLinear R L x)) = D (mapPos α (ιPosLinear R L x))
        rw [envelopingDerivPos_ιPosLinear, mapPos_ιPosLinear, mapPos_ιPosLinear,
          envelopingDerivPos_ιPosLinear, hcomm])
  exact LinearMap.congr_fun heq u

/-- **Commutation of lifted Lie automorphisms and derivations on $\mathcal{U}^+(L)$**: if a Lie
automorphism `α : L ≃ₗ⁅R⁆ L` commutes with `δ : LieDerivation R L L`, then
$\widetilde{\alpha}(\widetilde{\delta}(u)) = \widetilde{\delta}(\widetilde{\alpha}(u))$ for all
$u \in \mathcal{U}^+(L)$. -/
theorem mapPosEquiv_envelopingDerivPos (α : L ≃ₗ⁅R⁆ L) (δ : LieDerivation R L L)
    (hcomm : ∀ x : L, α (δ x) = δ (α x)) (u : NonUnitalUniversalEnveloping R L) :
    mapPosEquiv α ((envelopingDerivPos δ : Module.End R _) u) =
      (envelopingDerivPos δ : Module.End R _) (mapPosEquiv α u) :=
  mapPos_envelopingDerivPos_comm (α : L →ₗ⁅R⁆ L) δ hcomm u

end FunctorialityAndDerivations

end Papers.arxiv_2609_23522
