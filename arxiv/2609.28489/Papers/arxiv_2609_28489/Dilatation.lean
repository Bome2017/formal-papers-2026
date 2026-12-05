module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mayeux, "Projective blowups: a formal
   and multicentered proof", arXiv:2609.28489, https://arxiv.org/abs/2609.28489. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring

/-!
# Multicentered Dilatations of Commutative Rings

Formalization of multicenters and affine multicentered dilatations over a commutative ring `A`,
proved under standard Lean axioms.

## Main declarations

* `Multicenter`, `Multicenter.largeIdeal`, `Multicenter.elemPow`, `Multicenter.largeIdealPow`.
* `Multicenter.PreDil`, `Multicenter.r`, `Multicenter.setoid`, `Dilatation` (notation `A[F]`).
* `Multicenter.elemPow_mem_nonZeroDivisors`, `Multicenter.span_elemPow_eq_map_largeIdealPow`.
* `Multicenter.desc`, `Multicenter.desc_unique`, `Multicenter.existsUnique_algHom`.
* `Multicenter.ofFamily`, `Multicenter.trivialEquiv`, `Multicenter.ofFamilyEquiv`.
* `Multicenter.map`, `Multicenter.functoDilAlg`, `Multicenter.functoDilAlg_unique`,
  `Multicenter.functoDilAlg_id`, `Multicenter.functoDilAlg_comp`.
* `Multicenter.flatBaseChangeEquiv`: canonical `B`-algebra isomorphism
  `B ⊗[A] A[F] ≃ₐ[B] B[F.map B]` for a flat `A`-algebra `B`.
-/

public section

namespace Papers.arxiv_2609_28489

universe u v w w'

/-! ### Multicenters and large ideals -/

/-- A multicenter `F = (Λ, (I_j)_{j ∈ Λ}, (a_j)_{j ∈ Λ})` on a commutative ring `A`. -/
@[ext]
structure Multicenter (A : Type u) [CommRing A] : Type (max u (v + 1)) where
  /-- The indexing type `Λ` of chart directions. -/
  index : Type v
  /-- The ideal `I_j` associated to each index `j : Λ`. -/
  ideal : index → Ideal A
  /-- The element `a_j ∈ A` associated to each index `j : Λ`. -/
  elem : index → A

namespace Multicenter

variable {A : Type u} [CommRing A] (F : Multicenter.{u, v} A)

/-- The large ideal `𝓛_i := I_i + (a_i)` at index `i`. -/
@[expose] def largeIdeal (i : F.index) : Ideal A := F.ideal i + Ideal.span {F.elem i}

/-- Definitional unfolding of `Multicenter.largeIdeal`. -/
theorem largeIdeal_def : F.largeIdeal = fun i ↦ F.ideal i + Ideal.span {F.elem i} := rfl

/-- Evaluation of `Multicenter.largeIdeal` at an index `i`. -/
theorem largeIdeal_apply (i : F.index) : F.largeIdeal i = F.ideal i + Ideal.span {F.elem i} :=
  rfl

/-- The element `a_i` lies in the large ideal `𝓛_i`. -/
theorem elem_mem_largeIdeal (i : F.index) : F.elem i ∈ F.largeIdeal i :=
  Ideal.mem_sup_right (Ideal.mem_span_singleton_self (F.elem i))

/-- The ideal `I_i` is contained in the large ideal `𝓛_i`. -/
theorem ideal_le_largeIdeal (i : F.index) : F.ideal i ≤ F.largeIdeal i := le_sup_left

/-- The principal ideal `(a_i)` is contained in the large ideal `𝓛_i`. -/
theorem span_elem_le_largeIdeal (i : F.index) : Ideal.span {F.elem i} ≤ F.largeIdeal i :=
  le_sup_right

/-- The multi-index power `a^ν := ∏ j, a_j ^ (ν j)` for `ν : F.index →₀ ℕ`. -/
@[expose] def elemPow (ν : F.index →₀ ℕ) : A := ν.prod fun i k ↦ F.elem i ^ k

/-- Definitional unfolding of `Multicenter.elemPow`. -/
theorem elemPow_def : F.elemPow = fun ν : F.index →₀ ℕ ↦ ν.prod fun i k ↦ F.elem i ^ k := rfl

/-- Evaluation of `Multicenter.elemPow` at `0`. -/
@[simp, grind =] theorem elemPow_zero : F.elemPow 0 = 1 := Finsupp.prod_zero_index

/-- Evaluation of `Multicenter.elemPow` at `Finsupp.single i k`. -/
@[simp, grind =] theorem elemPow_single (i : F.index) (k : ℕ) :
    F.elemPow (Finsupp.single i k) = F.elem i ^ k := Finsupp.prod_single_index (pow_zero _)

/-- Multiplicativity of `Multicenter.elemPow` under addition of multi-indices. -/
theorem elemPow_add (ν μ : F.index →₀ ℕ) : F.elemPow (ν + μ) = F.elemPow ν * F.elemPow μ :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ ↦ pow_add _)

private theorem elemPow_add_four (a b c d : F.index →₀ ℕ) :
    F.elemPow (a + b + (c + d)) = F.elemPow (a + c) * F.elemPow (b + d) := by
  rw [add_add_add_comm, F.elemPow_add]

/-- The multi-index ideal power `𝓛^ν := ∏ j, 𝓛_j ^ (ν j)` for `ν : F.index →₀ ℕ`. -/
@[expose] def largeIdealPow (ν : F.index →₀ ℕ) : Ideal A := ν.prod fun i k ↦ F.largeIdeal i ^ k

/-- Definitional unfolding of `Multicenter.largeIdealPow`. -/
theorem largeIdealPow_def :
    F.largeIdealPow = fun ν : F.index →₀ ℕ ↦ ν.prod fun i k ↦ F.largeIdeal i ^ k := rfl

/-- Evaluation of `Multicenter.largeIdealPow` at `0`. -/
@[simp, grind =] theorem largeIdealPow_zero : F.largeIdealPow 0 = ⊤ := by simp [largeIdealPow]

/-- Evaluation of `Multicenter.largeIdealPow` at `Finsupp.single i k`. -/
@[simp, grind =] theorem largeIdealPow_single (i : F.index) (k : ℕ) :
    F.largeIdealPow (Finsupp.single i k) = F.largeIdeal i ^ k :=
  Finsupp.prod_single_index (pow_zero _)

/-- Multiplicativity of `Multicenter.largeIdealPow` under addition of multi-indices. -/
theorem largeIdealPow_add (ν μ : F.index →₀ ℕ) :
    F.largeIdealPow (ν + μ) = F.largeIdealPow ν * F.largeIdealPow μ :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ ↦ pow_add _)

/-- The monomial `a^ν` lies in `𝓛^ν`. -/
theorem elemPow_mem_largeIdealPow (ν : F.index →₀ ℕ) : F.elemPow ν ∈ F.largeIdealPow ν :=
  Ideal.prod_mem_prod fun i _ ↦ Ideal.pow_mem_pow (F.elem_mem_largeIdeal i) (ν i)

/-- Multiplying an element of `𝓛^ν` by `a^μ` lands in `𝓛^(ν + μ)`. -/
theorem mul_elemPow_mem_largeIdealPow {ν μ : F.index →₀ ℕ} {m : A} (hm : m ∈ F.largeIdealPow ν) :
    m * F.elemPow μ ∈ F.largeIdealPow (ν + μ) := by
  rw [largeIdealPow_add]; exact Ideal.mul_mem_mul hm (F.elemPow_mem_largeIdealPow μ)

/-- Multiplying elements of `𝓛^ν` and `𝓛^μ` lands in `𝓛^(ν + μ)`. -/
theorem mul_mem_largeIdealPow {ν μ : F.index →₀ ℕ} {m n : A} (hm : m ∈ F.largeIdealPow ν)
    (hn : n ∈ F.largeIdealPow μ) : m * n ∈ F.largeIdealPow (ν + μ) := by
  rw [largeIdealPow_add]; exact Ideal.mul_mem_mul hm hn

/-- The principal ideal `(a^ν)` is contained in `𝓛^ν`. -/
theorem span_elemPow_le_largeIdealPow (ν : F.index →₀ ℕ) :
    Ideal.span {F.elemPow ν} ≤ F.largeIdealPow ν :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (F.elemPow_mem_largeIdealPow ν))

/-! ### Pre-dilatation fractions and the equivalence relation -/

/-- A pre-dilatation fraction `m / a^ν` with `m ∈ 𝓛^ν` (a `Subtype` per `structurePropField`). -/
@[expose] def PreDil (F : Multicenter.{u, v} A) : Type (max u v) :=
  { p : (F.index →₀ ℕ) × A // p.2 ∈ F.largeIdealPow p.1 }

namespace PreDil

variable {F}

/-- Constructor for `Multicenter.PreDil`. -/
abbrev mk (pow : F.index →₀ ℕ) (num : A) (num_mem : num ∈ F.largeIdealPow pow) : F.PreDil :=
  ⟨(pow, num), num_mem⟩

/-- The exponent multi-index `ν` of a pre-dilatation fraction `m / a^ν`. -/
abbrev pow (x : F.PreDil) : F.index →₀ ℕ := x.1.1

/-- The numerator `m` of a pre-dilatation fraction `m / a^ν`. -/
abbrev num (x : F.PreDil) : A := x.1.2

/-- Membership proof `m ∈ 𝓛^ν` for a pre-dilatation fraction `m / a^ν`. -/
theorem num_mem (x : F.PreDil) : x.num ∈ F.largeIdealPow x.pow := x.2

/-- Reduction of `(PreDil.mk ν m hm).pow`. -/
@[simp] theorem pow_mk (ν : F.index →₀ ℕ) (m : A) (hm : m ∈ F.largeIdealPow ν) :
    (mk ν m hm).pow = ν := rfl

/-- Reduction of `(PreDil.mk ν m hm).num`. -/
@[simp] theorem num_mk (ν : F.index →₀ ℕ) (m : A) (hm : m ∈ F.largeIdealPow ν) :
    (mk ν m hm).num = m := rfl

/-- Extensionality for `Multicenter.PreDil`. -/
@[ext] theorem ext {x y : F.PreDil} (hpow : x.pow = y.pow) (hnum : x.num = y.num) : x = y :=
  Subtype.ext (Prod.ext hpow hnum)

end PreDil

/-- The equivalence relation `m / a^ν ~ n / a^μ ↔ ∃ β, m * a^(β + μ) = n * a^(β + ν)`. -/
@[expose] def r (x y : F.PreDil) : Prop :=
  ∃ β : F.index →₀ ℕ, x.num * F.elemPow (β + y.pow) = y.num * F.elemPow (β + x.pow)

/-- Definitional unfolding of `Multicenter.r`. -/
theorem r_def (x y : F.PreDil) : F.r x y ↔
    ∃ β : F.index →₀ ℕ, x.num * F.elemPow (β + y.pow) = y.num * F.elemPow (β + x.pow) := Iff.rfl

/-- The setoid on `F.PreDil` induced by `Multicenter.r`. -/
@[expose] def setoid : Setoid F.PreDil where
  r := F.r
  iseqv :=
    { refl := fun _ ↦ ⟨0, rfl⟩
      symm := fun ⟨β, hβ⟩ ↦ ⟨β, hβ.symm⟩
      trans := by
        rintro x y z ⟨β₁, h₁⟩ ⟨β₂, h₂⟩
        refine ⟨β₁ + β₂ + y.pow, ?_⟩
        rw [show β₁ + β₂ + y.pow + z.pow = (β₁ + y.pow) + (β₂ + z.pow) by abel,
          show β₁ + β₂ + y.pow + x.pow = (β₂ + y.pow) + (β₁ + x.pow) by abel,
          F.elemPow_add (β₁ + y.pow), F.elemPow_add (β₂ + y.pow),
          ← mul_assoc, h₁, mul_right_comm, h₂]; ring }

end Multicenter

/-- The affine dilatation `A[F]` of `A` along a multicenter `F`. -/
structure Dilatation {A : Type u} [CommRing A] (F : Multicenter.{u, v} A) :
    Type (max u v) where
  /-- Construct a dilatation element from a quotient class of pre-dilatation fractions. -/
  ofQuot ::
  /-- Underlying quotient class of pre-dilatation fractions. -/
  toQuot : Quotient F.setoid

/-- Scoped notation `A[F]` for `Dilatation F` inside `Papers.arxiv_2609_28489`. -/
scoped notation:9000 R:max "[" F "]" => Dilatation (A := R) F

namespace Dilatation

variable {A : Type u} [CommRing A] {F : Multicenter.{u, v} A}

/-- Construct an element `m / a^ν` of `A[F]` from `ν`, `m`, and `hm : m ∈ 𝓛^ν`. -/
@[expose] def mk (ν : F.index →₀ ℕ) (m : A) (hm : m ∈ F.largeIdealPow ν) : A[F] :=
  ⟨Quotient.mk F.setoid (Multicenter.PreDil.mk ν m hm)⟩

/-- Characterization of equality of fractions in `A[F]`. -/
theorem eq_iff {ν μ : F.index →₀ ℕ} {m n : A} (hm : m ∈ F.largeIdealPow ν)
    (hn : n ∈ F.largeIdealPow μ) :
    mk ν m hm = mk μ n hn ↔
      ∃ β : F.index →₀ ℕ, m * F.elemPow (β + μ) = n * F.elemPow (β + ν) :=
  ⟨fun h ↦ Quotient.exact (congrArg toQuot h), fun h ↦ congrArg ofQuot (Quotient.sound h)⟩

/-- Induction principle for `Dilatation F` in terms of `Dilatation.mk`. -/
theorem ind {motive : A[F] → Prop}
    (h : ∀ (ν : F.index →₀ ℕ) (m : A) (hm : m ∈ F.largeIdealPow ν), motive (mk ν m hm))
    (x : A[F]) : motive x := by
  rcases x with ⟨x⟩; exact Quotient.inductionOn x fun p ↦ h p.pow p.num p.num_mem

/-- Pre-dilatation zero `0 / a^0`. -/
@[expose] def preZero (F : Multicenter.{u, v} A) : F.PreDil :=
  Multicenter.PreDil.mk 0 0 (F.largeIdealPow 0).zero_mem

/-- Pre-dilatation one `1 / a^0`. -/
@[expose] def preOne (F : Multicenter.{u, v} A) : F.PreDil := Multicenter.PreDil.mk 0 1 (by simp)

/-- Pre-dilatation negation `-(m / a^ν)`. -/
@[expose] def preNeg (x : F.PreDil) : F.PreDil :=
  Multicenter.PreDil.mk x.pow (-x.num) ((F.largeIdealPow x.pow).neg_mem x.num_mem)

/-- Pre-dilatation addition `m / a^ν + n / a^μ`. -/
@[expose] noncomputable def preAdd (x y : F.PreDil) : F.PreDil :=
  Multicenter.PreDil.mk (x.pow + y.pow) (x.num * F.elemPow y.pow + y.num * F.elemPow x.pow)
    ((F.largeIdealPow (x.pow + y.pow)).add_mem (F.mul_elemPow_mem_largeIdealPow x.num_mem)
      (add_comm x.pow y.pow ▸ F.mul_elemPow_mem_largeIdealPow y.num_mem))

/-- Pre-dilatation multiplication `(m / a^ν) * (n / a^μ)`. -/
@[expose] noncomputable def preMul (x y : F.PreDil) : F.PreDil :=
  Multicenter.PreDil.mk (x.pow + y.pow) (x.num * y.num)
    (F.mul_mem_largeIdealPow x.num_mem y.num_mem)

/-- Pre-dilatation scalar multiplication by `r : R`. -/
@[expose] def preSMul {R : Type w} [SMul R A] [IsScalarTower R A A] (r : R) (x : F.PreDil) :
    F.PreDil :=
  Multicenter.PreDil.mk x.pow (r • x.num)
    (by rw [← smul_one_mul r x.num]; exact Ideal.mul_mem_left _ _ x.num_mem)

/-- Compatibility of `preAdd` with `Multicenter.r`. -/
theorem preAdd_respects {x₁ x₂ y₁ y₂ : F.PreDil} (hx : F.r x₁ x₂) (hy : F.r y₁ y₂) :
    F.r (preAdd x₁ y₁) (preAdd x₂ y₂) := by
  obtain ⟨β₁, h₁⟩ := hx; obtain ⟨β₂, h₂⟩ := hy; refine ⟨β₁ + β₂, ?_⟩
  simp only [preAdd, Multicenter.PreDil.num_mk, Multicenter.PreDil.pow_mk, F.elemPow_add_four]
  have p₁ : F.elemPow y₁.pow * F.elemPow (β₂ + y₂.pow) =
      F.elemPow y₂.pow * F.elemPow (β₂ + y₁.pow) := by
    rw [← F.elemPow_add, ← F.elemPow_add]; congr 1; abel
  have p₂ : F.elemPow x₁.pow * F.elemPow (β₁ + x₂.pow) =
      F.elemPow x₂.pow * F.elemPow (β₁ + x₁.pow) := by
    rw [← F.elemPow_add, ← F.elemPow_add]; congr 1; abel
  calc (x₁.num * F.elemPow y₁.pow + y₁.num * F.elemPow x₁.pow) *
        (F.elemPow (β₁ + x₂.pow) * F.elemPow (β₂ + y₂.pow))
      = (x₁.num * F.elemPow (β₁ + x₂.pow)) * (F.elemPow y₁.pow * F.elemPow (β₂ + y₂.pow)) +
          (y₁.num * F.elemPow (β₂ + y₂.pow)) *
            (F.elemPow x₁.pow * F.elemPow (β₁ + x₂.pow)) := by ring
    _ = _ := by rw [h₁, h₂, p₁, p₂]; ring

/-- Zero element `0 / a^0` in `A[F]`. -/
instance instZero : Zero A[F] := ⟨⟨Quotient.mk F.setoid (preZero F)⟩⟩

/-- Multiplicative identity `1 / a^0` in `A[F]`. -/
instance instOne : One A[F] := ⟨⟨Quotient.mk F.setoid (preOne F)⟩⟩

/-- Additive negation on `A[F]`. -/
instance instNeg : Neg A[F] where
  neg x := ofQuot (Quotient.map preNeg (by
    rintro _ _ ⟨β, hβ⟩
    exact ⟨β, by
      simp only [preNeg, Multicenter.PreDil.num_mk, Multicenter.PreDil.pow_mk, neg_mul, hβ]⟩)
    x.toQuot)

/-- Addition on `A[F]`. -/
noncomputable instance instAdd : Add A[F] where
  add x y := ofQuot (Quotient.map₂ preAdd (fun _ _ hx _ _ hy ↦ preAdd_respects hx hy)
    x.toQuot y.toQuot)

/-- Multiplication on `A[F]`. -/
noncomputable instance instMul : Mul A[F] where
  mul x y := ofQuot (Quotient.map₂ preMul (by
    rintro x₁ x₂ ⟨β₁, h₁⟩ y₁ y₂ ⟨β₂, h₂⟩
    exact ⟨β₁ + β₂, by
      simp only [preMul, Multicenter.PreDil.num_mk, Multicenter.PreDil.pow_mk, F.elemPow_add_four]
      rw [show (x₁.num * y₁.num) * (F.elemPow (β₁ + x₂.pow) * F.elemPow (β₂ + y₂.pow)) =
        (x₁.num * F.elemPow (β₁ + x₂.pow)) * (y₁.num * F.elemPow (β₂ + y₂.pow)) by ring, h₁, h₂]
      ring⟩) x.toQuot y.toQuot)

/-- Scalar multiplication on `A[F]` induced by `R`-action on `A`. -/
instance instSMul {R : Type w} [SMul R A] [IsScalarTower R A A] : SMul R A[F] where
  smul r x := ofQuot (Quotient.map (preSMul r) (by
    rintro _ _ ⟨β, hβ⟩
    exact ⟨β, by
      simp only [preSMul, Multicenter.PreDil.num_mk, Multicenter.PreDil.pow_mk, smul_mul_assoc,
        hβ]⟩) x.toQuot)

/-- The commutative ring structure on `Dilatation F`. -/
noncomputable instance instCommRing : CommRing A[F] where
  add := (· + ·); zero := 0; neg := (-·); mul := (· * ·); one := 1
  nsmul n x := n • x; zsmul z x := z • x
  nsmul_zero x := by
    rcases x with ⟨x⟩; apply congrArg ofQuot
    refine Quotient.inductionOn x fun _ ↦ Quotient.sound ⟨0, by simp [preSMul, preZero]⟩
  nsmul_succ _ x := by
    rcases x with ⟨x⟩; apply congrArg ofQuot
    refine Quotient.inductionOn x fun _ ↦ Quotient.sound ⟨0, by
      simp [preSMul, preAdd, F.elemPow_add, add_smul]; ring⟩
  zsmul_zero' x := by
    rcases x with ⟨x⟩; apply congrArg ofQuot
    refine Quotient.inductionOn x fun _ ↦ Quotient.sound ⟨0, by simp [preSMul, preZero]⟩
  zsmul_succ' _ x := by
    rcases x with ⟨x⟩; apply congrArg ofQuot
    refine Quotient.inductionOn x fun _ ↦ Quotient.sound ⟨0, by
      simp [preSMul, preAdd, F.elemPow_add, zsmul_eq_mul]; ring⟩
  zsmul_neg' _ x := by
    rcases x with ⟨x⟩; apply congrArg ofQuot
    refine Quotient.inductionOn x fun _ ↦ Quotient.sound ⟨0, by
      simp [preSMul, preNeg, zsmul_eq_mul, Int.negSucc_eq]; ring⟩
  add_assoc x y z := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩; apply congrArg ofQuot
    refine Quotient.inductionOn₃ x y z fun _ _ _ ↦ Quotient.sound ⟨0, by
      simp [preAdd, F.elemPow_add]; ring⟩
  zero_add x := by
    rcases x with ⟨x⟩; apply congrArg ofQuot
    refine Quotient.inductionOn x fun _ ↦ Quotient.sound ⟨0, by simp [preZero, preAdd]⟩
  add_zero x := by
    rcases x with ⟨x⟩; apply congrArg ofQuot
    refine Quotient.inductionOn x fun _ ↦ Quotient.sound ⟨0, by simp [preZero, preAdd]⟩
  add_comm x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; apply congrArg ofQuot
    refine Quotient.inductionOn₂ x y fun _ _ ↦ Quotient.sound ⟨0, by
      simp [preAdd, F.elemPow_add]; ring⟩
  neg_add_cancel x := by
    rcases x with ⟨x⟩; apply congrArg ofQuot
    refine Quotient.inductionOn x fun _ ↦ Quotient.sound ⟨0, by simp [preNeg, preAdd, preZero]⟩
  mul_assoc x y z := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩; apply congrArg ofQuot
    refine Quotient.inductionOn₃ x y z fun _ _ _ ↦ Quotient.sound ⟨0, by
      simp [preMul, F.elemPow_add]; ring⟩
  one_mul x := by
    rcases x with ⟨x⟩; apply congrArg ofQuot
    refine Quotient.inductionOn x fun _ ↦ Quotient.sound ⟨0, by simp [preOne, preMul]⟩
  mul_one x := by
    rcases x with ⟨x⟩; apply congrArg ofQuot
    refine Quotient.inductionOn x fun _ ↦ Quotient.sound ⟨0, by simp [preOne, preMul]⟩
  mul_comm x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; apply congrArg ofQuot
    refine Quotient.inductionOn₂ x y fun _ _ ↦ Quotient.sound ⟨0, by
      simp [preMul, F.elemPow_add]; ring⟩
  left_distrib x y z := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩; apply congrArg ofQuot
    refine Quotient.inductionOn₃ x y z fun _ _ _ ↦ Quotient.sound ⟨0, by
      simp [preAdd, preMul, F.elemPow_add]; ring⟩
  right_distrib x y z := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩; apply congrArg ofQuot
    refine Quotient.inductionOn₃ x y z fun _ _ _ ↦ Quotient.sound ⟨0, by
      simp [preAdd, preMul, F.elemPow_add]; ring⟩
  zero_mul x := by
    rcases x with ⟨x⟩; apply congrArg ofQuot
    refine Quotient.inductionOn x fun _ ↦ Quotient.sound ⟨0, by simp [preZero, preMul]⟩
  mul_zero x := by
    rcases x with ⟨x⟩; apply congrArg ofQuot
    refine Quotient.inductionOn x fun _ ↦ Quotient.sound ⟨0, by simp [preZero, preMul]⟩

/-- Evaluation of `0` as a fraction `0 / a^0`. -/
theorem mk_zero : mk (F := F) 0 0 (F.largeIdealPow 0).zero_mem = 0 := rfl

/-- Evaluation of `1` as a fraction `1 / a^0`. -/
theorem mk_one : mk (F := F) 0 1 (by simp) = 1 := rfl

/-- Negation of a fraction `-(m / a^ν) = (-m) / a^ν`. -/
theorem mk_neg {ν : F.index →₀ ℕ} {m : A} (hm : m ∈ F.largeIdealPow ν) :
    -mk ν m hm = mk ν (-m) ((F.largeIdealPow ν).neg_mem hm) := rfl

/-- Addition of fractions `m / a^ν + n / a^μ = (m a^μ + n a^ν) / a^(ν + μ)`. -/
theorem mk_add {ν μ : F.index →₀ ℕ} {m n : A} (hm : m ∈ F.largeIdealPow ν)
    (hn : n ∈ F.largeIdealPow μ) :
    mk ν m hm + mk μ n hn = mk (ν + μ) (m * F.elemPow μ + n * F.elemPow ν)
      ((F.largeIdealPow (ν + μ)).add_mem (F.mul_elemPow_mem_largeIdealPow hm)
        (add_comm ν μ ▸ F.mul_elemPow_mem_largeIdealPow hn)) := rfl

/-- Multiplication of fractions `(m / a^ν) * (n / a^μ) = (m * n) / a^(ν + μ)`. -/
theorem mk_mul {ν μ : F.index →₀ ℕ} {m n : A} (hm : m ∈ F.largeIdealPow ν)
    (hn : n ∈ F.largeIdealPow μ) :
    mk ν m hm * mk μ n hn = mk (ν + μ) (m * n) (F.mul_mem_largeIdealPow hm hn) := rfl

/-- Canonical ring homomorphism `A →+* A[F]` sending `a ↦ a / a^0`. -/
@[expose] noncomputable def toDilatationHom (F : Multicenter.{u, v} A) : A →+* A[F] where
  toFun a := mk 0 a (by simp)
  map_one' := rfl; map_mul' _ _ := (eq_iff _ _).mpr ⟨0, by simp⟩
  map_zero' := rfl; map_add' _ _ := (eq_iff _ _).mpr ⟨0, by simp⟩

/-- The `R`-algebra structure on `A[F]` for any `R`-algebra `A`, including `R = A`. -/
noncomputable instance instAlgebra {R : Type w} [CommSemiring R] [Algebra R A]
    (F : Multicenter.{u, v} A) : Algebra R A[F] where
  algebraMap := (toDilatationHom F).comp (algebraMap R A)
  smul_def' r x := by
    rcases x with ⟨x⟩; apply congrArg ofQuot
    refine Quotient.inductionOn x fun _ ↦ Quotient.sound ⟨0, by
      simp [preSMul, preMul, Algebra.smul_def]⟩
  commutes' _ _ := mul_comm _ _

/-- Tower compatibility `R → S → A[F]` for any `IsScalarTower R S A`. -/
instance instIsScalarTower {R : Type w} {S : Type w'} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
    (F : Multicenter.{u, v} A) : IsScalarTower R S A[F] where
  smul_assoc r s x := by
    rcases x with ⟨x⟩; apply congrArg ofQuot
    refine Quotient.inductionOn x fun _ ↦ Quotient.sound ⟨0, by simp [preSMul, smul_assoc]⟩

/-- Evaluation of `algebraMap A A[F] a` as the fraction `a / a^0`. -/
theorem algebraMap_apply (a : A) : algebraMap A A[F] a = mk 0 a (by simp) := rfl

/-- Scalar multiplication on fractions in `A[F]`. -/
@[simp] theorem smul_mk {R : Type w} [SMul R A] [IsScalarTower R A A] (r : R)
    {ν : F.index →₀ ℕ} {m : A} (hm : m ∈ F.largeIdealPow ν) :
    r • mk ν m hm = mk ν (r • m) (by rw [← smul_one_mul r m]; exact Ideal.mul_mem_left _ _ hm) :=
  rfl

/-- Clearing the denominator on the right: `(m / a^ν) * a^ν = algebraMap A A[F] m`. -/
@[simp] theorem mk_mul_algebraMap_elemPow {ν : F.index →₀ ℕ} {m : A}
    (hm : m ∈ F.largeIdealPow ν) :
    mk ν m hm * algebraMap A A[F] (F.elemPow ν) = algebraMap A A[F] m := by
  rw [algebraMap_apply, mk_mul, algebraMap_apply, eq_iff]; exact ⟨0, by simp⟩

/-- Clearing the denominator on the left: `a^ν * (m / a^ν) = algebraMap A A[F] m`. -/
@[simp] theorem algebraMap_elemPow_mul_mk {ν : F.index →₀ ℕ} {m : A}
    (hm : m ∈ F.largeIdealPow ν) :
    algebraMap A A[F] (F.elemPow ν) * mk ν m hm = algebraMap A A[F] m := by
  rw [mul_comm, mk_mul_algebraMap_elemPow]

end Dilatation

/-! ### The two Cartier lemmas -/

namespace Multicenter

variable {A : Type u} [CommRing A] (F : Multicenter.{u, v} A)

/-- Lemma `lem:dil-nzd`: for every `ν`, the image of `a^ν` in `A[F]` is a non-zero-divisor. -/
theorem elemPow_mem_nonZeroDivisors (ν : F.index →₀ ℕ) :
    algebraMap A A[F] (F.elemPow ν) ∈ nonZeroDivisors A[F] := by
  have hleft : ∀ x : A[F], algebraMap A A[F] (F.elemPow ν) * x = 0 → x = 0 := fun x hx ↦ by
    induction x using Dilatation.ind with | h μ m hm =>
      rw [Dilatation.algebraMap_apply, Dilatation.mk_mul, ← Dilatation.mk_zero,
        Dilatation.eq_iff] at hx
      obtain ⟨β, hβ⟩ := hx
      rw [← Dilatation.mk_zero, Dilatation.eq_iff]; refine ⟨β + ν, ?_⟩
      simp only [zero_add, add_zero, zero_mul] at hβ ⊢
      rw [add_comm β ν, F.elemPow_add, ← mul_assoc, mul_comm m (F.elemPow ν), hβ]
  exact mem_nonZeroDivisors_iff.mpr ⟨hleft, fun x hx ↦ hleft x (mul_comm x _ ▸ hx)⟩

/-- Single-index Cartier non-zero-divisor lemma: `a_i` is a non-zero-divisor in `A[F]`. -/
theorem elem_mem_nonZeroDivisors (i : F.index) :
    algebraMap A A[F] (F.elem i) ∈ nonZeroDivisors A[F] := by
  simpa using F.elemPow_mem_nonZeroDivisors (Finsupp.single i 1)

/-- Lemma `lem:dil-gen`: for every `ν`, `(a^ν) = 𝓛^ν · A[F]` inside `A[F]`. -/
theorem span_elemPow_eq_map_largeIdealPow (ν : F.index →₀ ℕ) :
    Ideal.span {algebraMap A A[F] (F.elemPow ν)} =
      Ideal.map (algebraMap A A[F]) (F.largeIdealPow ν) :=
  le_antisymm
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_map_of_mem _ (F.elemPow_mem_largeIdealPow ν))))
    (Ideal.map_le_iff_le_comap.mpr fun m hm ↦ Ideal.mem_span_singleton.mpr
      ⟨Dilatation.mk ν m hm, (Dilatation.algebraMap_elemPow_mul_mk hm).symm⟩)

/-- Single-index Cartier generation lemma: `(a_i) = 𝓛_i · A[F]` inside `A[F]`. -/
theorem span_elem_eq_map_largeIdeal (i : F.index) :
    Ideal.span {algebraMap A A[F] (F.elem i)} =
      Ideal.map (algebraMap A A[F]) (F.largeIdeal i) := by
  simpa using F.span_elemPow_eq_map_largeIdealPow (Finsupp.single i 1)

/-! ### Universal property of dilatations -/

section Universal

variable {B : Type w} [CommRing B] [Algebra A B]

/-- Multi-index non-zero-divisor preservation from single-index hypotheses. -/
theorem elemPow_mem_nonZeroDivisors_of
    (hnzd : ∀ i : F.index, algebraMap A B (F.elem i) ∈ nonZeroDivisors B)
    (ν : F.index →₀ ℕ) : algebraMap A B (F.elemPow ν) ∈ nonZeroDivisors B := by
  simp only [elemPow, Finsupp.prod, map_prod, map_pow]
  exact Submonoid.prod_mem (nonZeroDivisors B) fun i _ ↦
    Submonoid.pow_mem (nonZeroDivisors B) (hnzd i) (ν i)

private theorem prod_span_singleton {ι : Type*} (s : Finset ι) (g : ι → B) :
    (∏ i ∈ s, Ideal.span {g i}) = Ideal.span {∏ i ∈ s, g i} := by
  classical
  refine Finset.induction_on s (by simp [Ideal.one_eq_top]) fun a s has ih ↦ ?_
  rw [Finset.prod_insert has, Finset.prod_insert has, ih, Ideal.span_singleton_mul_span_singleton]

/-- Multi-index ideal generation from single-index hypotheses. -/
theorem span_elemPow_eq_map_largeIdealPow_of
    (hgen : ∀ i : F.index,
      Ideal.span {algebraMap A B (F.elem i)} = Ideal.map (algebraMap A B) (F.largeIdeal i))
    (ν : F.index →₀ ℕ) :
    Ideal.span {algebraMap A B (F.elemPow ν)} =
      Ideal.map (algebraMap A B) (F.largeIdealPow ν) := by
  simp only [largeIdealPow, elemPow, Finsupp.prod]
  change Ideal.span {algebraMap A B (∏ i ∈ ν.support, F.elem i ^ ν i)} =
    Ideal.mapHom (algebraMap A B) (∏ i ∈ ν.support, F.largeIdeal i ^ ν i)
  rw [map_prod, map_prod, ← prod_span_singleton]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, ← Ideal.span_singleton_pow, hgen, Ideal.mapHom_apply, Ideal.map_pow]

private theorem cancel_nonZeroDivisor {c : B} (hc : c ∈ nonZeroDivisors B) {b₁ b₂ : B}
    (h : c * b₁ = c * b₂) : b₁ = b₂ :=
  sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hc).1 (b₁ - b₂) (by rw [mul_sub, h, sub_self]))

section

variable (hnzd : ∀ i : F.index, algebraMap A B (F.elem i) ∈ nonZeroDivisors B)
  (hgen : ∀ i : F.index,
    Ideal.span {algebraMap A B (F.elem i)} = Ideal.map (algebraMap A B) (F.largeIdeal i))

include hgen in
private theorem mem_span_elemPow_of (x : F.PreDil) :
    algebraMap A B x.num ∈ Ideal.span {algebraMap A B (F.elemPow x.pow)} := by
  rw [F.span_elemPow_eq_map_largeIdealPow_of hgen x.pow]
  exact Ideal.mem_map_of_mem _ x.num_mem

include hgen in
private noncomputable def descPre (x : F.PreDil) : B :=
  Classical.choose (Ideal.mem_span_singleton.mp (mem_span_elemPow_of F hgen x))

include hgen in
private theorem elemPow_mul_descPre (x : F.PreDil) :
    algebraMap A B (F.elemPow x.pow) * descPre F hgen x = algebraMap A B x.num :=
  (Classical.choose_spec (Ideal.mem_span_singleton.mp (mem_span_elemPow_of F hgen x))).symm

include hnzd hgen in
private theorem descPre_respects {x y : F.PreDil} (h : F.r x y) :
    descPre F hgen x = descPre F hgen y := by
  obtain ⟨β, hβ⟩ := h
  refine cancel_nonZeroDivisor (F.elemPow_mem_nonZeroDivisors_of hnzd (β + x.pow + y.pow)) ?_
  rw [show β + x.pow + y.pow = (β + y.pow) + x.pow by abel, F.elemPow_add (β + y.pow),
    map_mul, mul_assoc, elemPow_mul_descPre, ← map_mul, mul_comm, hβ]
  rw [← map_mul, ← F.elemPow_add (β + y.pow), show β + y.pow + x.pow = (β + x.pow) + y.pow by
    abel, F.elemPow_add (β + x.pow), map_mul, map_mul, mul_assoc, elemPow_mul_descPre, mul_comm]

include hnzd hgen in
private theorem descPre_mk_zero (m : A) (hm : m ∈ F.largeIdealPow 0) :
    descPre F hgen (PreDil.mk 0 m hm) = algebraMap A B m :=
  cancel_nonZeroDivisor (F.elemPow_mem_nonZeroDivisors_of hnzd 0) <| by
    have h := elemPow_mul_descPre F hgen (PreDil.mk 0 m hm)
    simpa [PreDil.pow_mk, PreDil.num_mk] using h

include hnzd hgen in
/-- Theorem `thm:dil-univ` (existence): the universal `A`-algebra morphism `A[F] →ₐ[A] B`. -/
noncomputable def desc : A[F] →ₐ[A] B where
  toFun x := Quotient.lift (descPre F hgen) (fun _ _ h ↦ descPre_respects F hnzd hgen h) x.toQuot
  map_one' := by
    change descPre F hgen (PreDil.mk 0 1 (by simp)) = 1; rw [descPre_mk_zero F hnzd]; simp
  map_mul' x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    refine Quotient.inductionOn₂ x y fun p q ↦
      cancel_nonZeroDivisor (F.elemPow_mem_nonZeroDivisors_of hnzd (p.pow + q.pow)) <| by
        have h := elemPow_mul_descPre F hgen (Dilatation.preMul p q)
        change algebraMap A B (F.elemPow (p.pow + q.pow)) *
            descPre F hgen (Dilatation.preMul p q) = algebraMap A B (p.num * q.num) at h
        change algebraMap A B (F.elemPow (p.pow + q.pow)) *
            descPre F hgen (Dilatation.preMul p q) =
          algebraMap A B (F.elemPow (p.pow + q.pow)) * (descPre F hgen p * descPre F hgen q)
        rw [h, F.elemPow_add, map_mul, map_mul,
          ← elemPow_mul_descPre F hgen p, ← elemPow_mul_descPre F hgen q]; ring
  map_zero' := by
    change descPre F hgen (PreDil.mk 0 0 (F.largeIdealPow 0).zero_mem) = 0
    rw [descPre_mk_zero F hnzd]; simp
  map_add' x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    refine Quotient.inductionOn₂ x y fun p q ↦
      cancel_nonZeroDivisor (F.elemPow_mem_nonZeroDivisors_of hnzd (p.pow + q.pow)) <| by
        have h := elemPow_mul_descPre F hgen (Dilatation.preAdd p q)
        change algebraMap A B (F.elemPow (p.pow + q.pow)) *
            descPre F hgen (Dilatation.preAdd p q) =
          algebraMap A B (p.num * F.elemPow q.pow + q.num * F.elemPow p.pow) at h
        change algebraMap A B (F.elemPow (p.pow + q.pow)) *
            descPre F hgen (Dilatation.preAdd p q) =
          algebraMap A B (F.elemPow (p.pow + q.pow)) * (descPre F hgen p + descPre F hgen q)
        rw [h, F.elemPow_add, map_add, map_mul, map_mul, map_mul,
          ← elemPow_mul_descPre F hgen p, ← elemPow_mul_descPre F hgen q]; ring
  commutes' a := by
    change descPre F hgen (PreDil.mk 0 a (by simp)) = algebraMap A B a
    exact descPre_mk_zero F hnzd hgen a (by simp)

/-- Clearing denominator for `Multicenter.desc`: `a^ν * desc (mk ν m hm) = algebraMap A B m`. -/
@[simp] theorem elemPow_mul_desc_mk (ν : F.index →₀ ℕ) (m : A) (hm : m ∈ F.largeIdealPow ν) :
    algebraMap A B (F.elemPow ν) * F.desc hnzd hgen (Dilatation.mk ν m hm) = algebraMap A B m :=
  elemPow_mul_descPre F hgen (PreDil.mk ν m hm)

/-- Uniqueness of division in `B`: `a^ν * b = algebraMap A B m` forces `desc (mk ν m hm) = b`. -/
theorem desc_mk_eq {ν : F.index →₀ ℕ} {m : A} (hm : m ∈ F.largeIdealPow ν) {b : B}
    (hb : algebraMap A B (F.elemPow ν) * b = algebraMap A B m) :
    F.desc hnzd hgen (Dilatation.mk ν m hm) = b :=
  cancel_nonZeroDivisor (F.elemPow_mem_nonZeroDivisors_of hnzd ν)
    ((F.elemPow_mul_desc_mk hnzd hgen ν m hm).trans hb.symm)

/-- Evaluation of `Multicenter.desc` on a degree-zero fraction `m / a^0`. -/
@[simp] theorem desc_mk (m : A) (hm : m ∈ F.largeIdealPow 0) :
    F.desc hnzd hgen (Dilatation.mk 0 m hm) = algebraMap A B m :=
  F.desc_mk_eq hnzd hgen hm (by simp)

/-- Evaluation of `Multicenter.desc` on `(m * a^ν) / a^ν`. -/
@[simp] theorem desc_mk_mul_elemPow (ν : F.index →₀ ℕ) (m : A)
    (hm : m * F.elemPow ν ∈ F.largeIdealPow ν) :
    F.desc hnzd hgen (Dilatation.mk ν (m * F.elemPow ν) hm) = algebraMap A B m :=
  F.desc_mk_eq hnzd hgen hm (by rw [map_mul, mul_comm])

/-- Theorem `thm:dil-univ` (uniqueness): any `A`-algebra morphism `A[F] →ₐ[A] B` equals `desc`. -/
theorem desc_unique (χ : A[F] →ₐ[A] B) : χ = F.desc hnzd hgen := by
  ext x; induction x using Dilatation.ind with | h ν m hm =>
    refine (F.desc_mk_eq hnzd hgen hm ?_).symm
    rw [← χ.commutes, ← map_mul, Dilatation.algebraMap_elemPow_mul_mk, χ.commutes]

include hnzd hgen in
/-- Full existence and uniqueness statement for Theorem `thm:dil-univ`. -/
theorem existsUnique_algHom : ∃! _ : A[F] →ₐ[A] B, True :=
  ⟨F.desc hnzd hgen, trivial, fun χ _ ↦ F.desc_unique hnzd hgen χ⟩

end

end Universal

/-! ### Trivial dilatations -/

/-- A multicenter built from a family of elements `(c_i)_{i ∈ idx}` with zero ideals `I_i = ⊥`. -/
@[expose] def ofFamily (idx : Type v) (c : idx → A) : Multicenter.{u, v} A where
  index := idx; ideal _ := ⊥; elem := c

/-- The large ideals of `Multicenter.ofFamily idx c` are the principal ideals `(c i)`. -/
@[simp] theorem ofFamily_largeIdeal (idx : Type v) (c : idx → A) (i : idx) :
    (ofFamily idx c).largeIdeal i = Ideal.span {c i} := by simp [largeIdeal, ofFamily]

/-- Corollary `cor:dil-trivial` (general form): if every `a_i` is already a non-zero-divisor in
`A` and `𝓛_i = (a_i)`, then `A[F] ≃ₐ[A] A`. -/
noncomputable def trivialEquiv (hnzd : ∀ i : F.index, F.elem i ∈ nonZeroDivisors A)
    (hgen : ∀ i : F.index, Ideal.span {F.elem i} = F.largeIdeal i) : A[F] ≃ₐ[A] A :=
  AlgEquiv.ofAlgHom
    (F.desc (B := A) (by simpa using hnzd) (by simpa using hgen)) (Algebra.ofId A A[F])
    (AlgHom.ext fun _ ↦ by simp)
    ((F.desc_unique F.elem_mem_nonZeroDivisors F.span_elem_eq_map_largeIdeal _).trans
      (F.desc_unique F.elem_mem_nonZeroDivisors F.span_elem_eq_map_largeIdeal _).symm)

/-- Evaluation of `trivialEquiv.symm` as `algebraMap A A[F]`. -/
@[simp] theorem trivialEquiv_symm_apply (hnzd : ∀ i : F.index, F.elem i ∈ nonZeroDivisors A)
    (hgen : ∀ i : F.index, Ideal.span {F.elem i} = F.largeIdeal i) (a : A) :
    (F.trivialEquiv hnzd hgen).symm a = algebraMap A A[F] a := by
  dsimp only [trivialEquiv]; rfl

/-- Evaluation of `trivialEquiv` on a degree-zero fraction `m / a^0`. -/
@[simp] theorem trivialEquiv_mk (hnzd : ∀ i : F.index, F.elem i ∈ nonZeroDivisors A)
    (hgen : ∀ i : F.index, Ideal.span {F.elem i} = F.largeIdeal i)
    (m : A) (hm : m ∈ F.largeIdealPow 0) :
    F.trivialEquiv hnzd hgen (Dilatation.mk 0 m hm) = m := by simp [trivialEquiv]

/-- Corollary `cor:dil-trivial` (family form): `A[ofFamily idx c] ≃ₐ[A] A`. -/
noncomputable def ofFamilyEquiv {idx : Type v} (c : idx → A)
    (hc : ∀ i : idx, c i ∈ nonZeroDivisors A) : A[ofFamily idx c] ≃ₐ[A] A :=
  (ofFamily idx c).trivialEquiv hc fun i ↦ (ofFamily_largeIdeal idx c i).symm

/-! ### Functoriality of dilatations -/

/-- Pushforward `F_B` of a multicenter `F` along an algebra map `A →+* B`. -/
@[expose] def map (B : Type w) [CommRing B] [Algebra A B] : Multicenter.{w, v} B where
  index := F.index
  ideal i := Ideal.map (algebraMap A B) (F.ideal i)
  elem i := algebraMap A B (F.elem i)

/-- The large ideals of `F.map B` are the pushforwards of the large ideals of `F`. -/
@[simp] theorem map_largeIdeal (B : Type w) [CommRing B] [Algebra A B] (i : F.index) :
    (F.map B).largeIdeal i = Ideal.map (algebraMap A B) (F.largeIdeal i) := by
  simp only [largeIdeal, map, Ideal.add_eq_sup, Ideal.map_sup, Ideal.map_span,
    Set.image_singleton]

/-- The monomial powers of `F.map B` are the images of `F.elemPow ν`. -/
@[simp] theorem map_elemPow (B : Type w) [CommRing B] [Algebra A B] (ν : F.index →₀ ℕ) :
    (F.map B).elemPow ν = algebraMap A B (F.elemPow ν) := by
  dsimp only [elemPow, map, Finsupp.prod]; simp only [map_prod, map_pow]

/-- The large ideal powers of `F.map B` are the pushforwards of `F.largeIdealPow ν`. -/
@[simp] theorem map_largeIdealPow (B : Type w) [CommRing B] [Algebra A B] (ν : F.index →₀ ℕ) :
    (F.map B).largeIdealPow ν = Ideal.map (algebraMap A B) (F.largeIdealPow ν) := by
  simp only [largeIdealPow, Finsupp.prod]
  change (∏ i ∈ ν.support, (F.map B).largeIdeal i ^ ν i) =
    Ideal.mapHom (algebraMap A B) (∏ i ∈ ν.support, F.largeIdeal i ^ ν i)
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [map_largeIdeal, Ideal.mapHom_apply, Ideal.map_pow]

/-- Pushing a multicenter forward along `Algebra.id A` recovers `F`. -/
@[simp] theorem map_id : F.map A = F := by
  ext <;> [rfl; exact heq_of_eq (funext fun i ↦ Ideal.map_id (F.ideal i)); rfl]

/-- Pushing a multicenter forward along `A → B → C` agrees with pushing along `A → C`. -/
theorem map_map (B : Type w) [CommRing B] [Algebra A B] (C : Type w') [CommRing C]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] : (F.map B).map C = F.map C := by
  ext <;> [rfl; exact heq_of_eq (funext fun i ↦ by
    simp [map, Ideal.map_map, IsScalarTower.algebraMap_eq A B C]);
    exact heq_of_eq (funext fun i ↦ by simp [map, IsScalarTower.algebraMap_apply A B C])]

/-- Equivalence of dilatations induced by an equality of multicenters `F = G`. -/
@[expose] noncomputable def congr {F G : Multicenter.{u, v} A} (h : F = G) :
    A[F] ≃ₐ[A] A[G] := h ▸ AlgEquiv.refl

/-- Proposition `prop:dil-funct`: the canonical `A`-algebra morphism `A[F] →ₐ[A] B[F.map B]`. -/
noncomputable def functoDilAlg (B : Type w) [CommRing B] [Algebra A B] :
    A[F] →ₐ[A] B[F.map B] :=
  F.desc
    (fun i ↦ by
      rw [IsScalarTower.algebraMap_apply A B B[F.map B]]
      exact (F.map B).elem_mem_nonZeroDivisors i)
    (fun i ↦ by
      have h := (F.map B).span_elem_eq_map_largeIdeal i
      rw [map_largeIdeal, Ideal.map_map] at h
      rwa [show (F.map B).elem i = algebraMap A B (F.elem i) from rfl,
        ← IsScalarTower.algebraMap_apply A B B[F.map B],
        ← IsScalarTower.algebraMap_eq A B B[F.map B]] at h)

/-- Evaluation of `Multicenter.functoDilAlg` on a fraction `m / a^ν`. -/
@[simp] theorem functoDilAlg_mk (B : Type w) [CommRing B] [Algebra A B]
    (ν : F.index →₀ ℕ) (m : A) (hm : m ∈ F.largeIdealPow ν) :
    F.functoDilAlg B (Dilatation.mk ν m hm) =
      Dilatation.mk (F := F.map B) ν (algebraMap A B m)
        (by rw [map_largeIdealPow]; exact Ideal.mem_map_of_mem _ hm) := by
  refine F.desc_mk_eq _ _ hm ?_
  have hmul := Dilatation.algebraMap_elemPow_mul_mk (F := F.map B) (ν := ν)
    (m := algebraMap A B m) (by rw [map_largeIdealPow]; exact Ideal.mem_map_of_mem _ hm)
  rw [IsScalarTower.algebraMap_apply A B B[F.map B], ← map_elemPow, hmul,
    ← IsScalarTower.algebraMap_apply A B B[F.map B]]

/-- Uniqueness in Proposition `prop:dil-funct`: any `A`-algebra map `A[F] →ₐ[A] B[F.map B]`
equals `Multicenter.functoDilAlg`. -/
theorem functoDilAlg_unique (B : Type w) [CommRing B] [Algebra A B]
    (χ : A[F] →ₐ[A] B[F.map B]) : χ = F.functoDilAlg B := F.desc_unique _ _ χ

/-- Identity law for `Multicenter.functoDilAlg`. -/
theorem functoDilAlg_id : F.functoDilAlg A = (congr F.map_id).symm.toAlgHom :=
  (F.functoDilAlg_unique A _).symm

/-- Composition law for `Multicenter.functoDilAlg` along `A → B → C`. -/
theorem functoDilAlg_comp (B : Type w) [CommRing B] [Algebra A B]
    (C : Type w') [CommRing C] [Algebra B C] [Algebra A C] [IsScalarTower A B C] :
    ((congr (F.map_map B C)).toAlgHom.restrictScalars A).comp
      (((F.map B).functoDilAlg C |>.restrictScalars A).comp (F.functoDilAlg B)) =
      F.functoDilAlg C :=
  F.functoDilAlg_unique C _

section FlatBaseChange

open scoped TensorProduct

/-- Under flat base change `A →+* B`, each pushed-forward denominator `(F.map B).elem j`
maps to a non-zero-divisor in `B ⊗[A] A[F]`. -/
theorem flatBaseChange_nzd (B : Type w) [CommRing B] [Algebra A B] [Module.Flat A B]
    (j : F.index) :
    algebraMap B (B ⊗[A] A[F]) ((F.map B).elem j) ∈ nonZeroDivisors (B ⊗[A] A[F]) := by
  rw [mem_nonZeroDivisors_iff_left]
  intro z hz
  let f : A[F] →ₗ[A] A[F] := Algebra.lmul A A[F] (algebraMap A A[F] (F.elem j))
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hmul : (x - y) * algebraMap A A[F] (F.elem j) = 0 := by
      change algebraMap A A[F] (F.elem j) * x = algebraMap A A[F] (F.elem j) * y at hxy
      rw [sub_mul, mul_comm x, mul_comm y, hxy, sub_self]
    exact sub_eq_zero.mp
      ((mem_nonZeroDivisors_iff_right.mp (F.elem_mem_nonZeroDivisors j)) (x - y) hmul)
  have hlt_inj : Function.Injective (LinearMap.lTensor B f) :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf_inj
  have hlt_eq : ∀ w : B ⊗[A] A[F], LinearMap.lTensor B f w =
      algebraMap B (B ⊗[A] A[F]) ((F.map B).elem j) * w := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul b x =>
      have he : (F.map B).elem j = algebraMap A B (F.elem j) := rfl
      rw [LinearMap.lTensor_tmul, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, he,
        ← Algebra.smul_def, _root_.TensorProduct.smul_tmul]
      simp [f, Algebra.smul_def]
    | add x y hx hy => rw [map_add, mul_add, hx, hy]
  exact hlt_inj (by rw [hlt_eq z, hz, map_zero])

/-- In `B ⊗[A] A[F]`, the principal ideal generated by `(F.map B).elem j` equals the extended
large ideal `(F.map B).largeIdeal j`. -/
theorem flatBaseChange_span (B : Type w) [CommRing B] [Algebra A B] (j : F.index) :
    Ideal.span {algebraMap B (B ⊗[A] A[F]) ((F.map B).elem j)} =
      Ideal.map (algebraMap B (B ⊗[A] A[F])) ((F.map B).largeIdeal j) := by
  have hincl : (Algebra.TensorProduct.includeRight : A[F] →ₐ[A] B ⊗[A] A[F]).toRingHom.comp
      (algebraMap A A[F]) = (algebraMap B (B ⊗[A] A[F])).comp (algebraMap A B) := by
    ext a
    simp [Algebra.TensorProduct.algebraMap_apply]
  have hmap : Ideal.map (Algebra.TensorProduct.includeRight : A[F] →ₐ[A] B ⊗[A] A[F]).toRingHom
      (Ideal.span {algebraMap A A[F] (F.elem j)}) =
      Ideal.map (Algebra.TensorProduct.includeRight : A[F] →ₐ[A] B ⊗[A] A[F]).toRingHom
        (Ideal.map (algebraMap A A[F]) (F.largeIdeal j)) :=
    congrArg (Ideal.map (Algebra.TensorProduct.includeRight : A[F] →ₐ[A] B ⊗[A] A[F]).toRingHom)
      (F.span_elem_eq_map_largeIdeal j)
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_map, hincl, ← Ideal.map_map,
    ← Multicenter.map_largeIdeal] at hmap
  have hElem : (Algebra.TensorProduct.includeRight : A[F] →ₐ[A] B ⊗[A] A[F]).toRingHom
      (algebraMap A A[F] (F.elem j)) =
      algebraMap B (B ⊗[A] A[F]) ((F.map B).elem j) := by
    change (1 : B) ⊗ₜ[A] algebraMap A A[F] (F.elem j) = _
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    have he : (F.map B).elem j = algebraMap A B (F.elem j) := rfl
    rw [he, Algebra.algebraMap_eq_smul_one, ← _root_.TensorProduct.smul_tmul,
      Algebra.algebraMap_eq_smul_one]
  rwa [hElem] at hmap

/-- Flat base change of dilatations (§3.4, `blowups.tex:898-904`): when `A →+* B` is flat, the
natural `B`-algebra map `B ⊗[A] A[F] →ₐ[B] B[F.map B]` is an isomorphism. -/
noncomputable def flatBaseChangeEquiv (B : Type w) [CommRing B] [Algebra A B]
    [Module.Flat A B] : B ⊗[A] A[F] ≃ₐ[B] B[F.map B] :=
  let fwd : B ⊗[A] A[F] →ₐ[B] B[F.map B] :=
    Algebra.TensorProduct.lift (Algebra.ofId B B[F.map B]) (F.functoDilAlg B)
      (fun x y ↦ mul_comm (Algebra.ofId B B[F.map B] x) (F.functoDilAlg B y))
  let inv : B[F.map B] →ₐ[B] B ⊗[A] A[F] :=
    (F.map B).desc (flatBaseChange_nzd (F := F) B) (flatBaseChange_span (F := F) B)
  AlgEquiv.ofAlgHom fwd inv
    ((F.map B).desc_unique (F.map B).elem_mem_nonZeroDivisors
      (F.map B).span_elem_eq_map_largeIdeal (fwd.comp inv) |>.trans
      ((F.map B).desc_unique (F.map B).elem_mem_nonZeroDivisors
        (F.map B).span_elem_eq_map_largeIdeal (AlgHom.id B B[F.map B])).symm)
    (Algebra.TensorProduct.ext' fun b x ↦ by
      have hfwd : fwd (b ⊗ₜ[A] x) = algebraMap B B[F.map B] b * F.functoDilAlg B x :=
        Algebra.TensorProduct.lift_tmul (Algebra.ofId B B[F.map B]) (F.functoDilAlg B)
          (fun _ _ ↦ mul_comm _ _) b x
      change inv (fwd (b ⊗ₜ[A] x)) = b ⊗ₜ[A] x
      rw [hfwd, map_mul, AlgHom.commutes]
      have h1 : ∀ y : A[F], inv (F.functoDilAlg B y) = 1 ⊗ₜ[A] y := fun y ↦ by
        let χ₁ : A[F] →ₐ[A] B ⊗[A] A[F] :=
          (inv.restrictScalars A).comp (F.functoDilAlg B)
        let χ₂ : A[F] →ₐ[A] B ⊗[A] A[F] := Algebra.TensorProduct.includeRight
        have hn : ∀ j, algebraMap A (B ⊗[A] A[F]) (F.elem j) ∈ nonZeroDivisors (B ⊗[A] A[F]) :=
          fun j ↦ by
            rw [IsScalarTower.algebraMap_apply A B (B ⊗[A] A[F])]
            exact flatBaseChange_nzd (F := F) B j
        have hg : ∀ j, Ideal.span {algebraMap A (B ⊗[A] A[F]) (F.elem j)} =
            Ideal.map (algebraMap A (B ⊗[A] A[F])) (F.largeIdeal j) := fun j ↦ by
          have h := flatBaseChange_span (F := F) B j
          rw [Multicenter.map_largeIdeal, Ideal.map_map,
            ← IsScalarTower.algebraMap_eq A B (B ⊗[A] A[F])] at h
          have he : (F.map B).elem j = algebraMap A B (F.elem j) := rfl
          rw [he, ← IsScalarTower.algebraMap_apply A B (B ⊗[A] A[F])] at h
          exact h
        exact DFunLike.congr_fun ((F.desc_unique hn hg χ₁).trans (F.desc_unique hn hg χ₂).symm) y
      rw [h1 x, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])

/-- Forward evaluation of `Multicenter.flatBaseChangeEquiv` on elementary tensors `b ⊗ₜ[A] x`. -/
@[simp] theorem flatBaseChangeEquiv_tmul (B : Type w) [CommRing B] [Algebra A B]
    [Module.Flat A B] (b : B) (x : A[F]) :
    F.flatBaseChangeEquiv B (b ⊗ₜ[A] x) = algebraMap B B[F.map B] b * F.functoDilAlg B x :=
  Algebra.TensorProduct.lift_tmul (Algebra.ofId B B[F.map B]) (F.functoDilAlg B)
    (fun _ _ ↦ mul_comm _ _) b x

/-- Characterization of `(F.flatBaseChangeEquiv B).symm` on fractions `m / a^ν` via clearing
the denominator `a^ν`. -/
@[simp] theorem flatBaseChangeEquiv_symm_mk_mul (B : Type w) [CommRing B] [Algebra A B]
    [Module.Flat A B] (ν : F.index →₀ ℕ) (m : B) (hm : m ∈ (F.map B).largeIdealPow ν) :
    (F.flatBaseChangeEquiv B).symm (Dilatation.mk (F := F.map B) ν m hm) *
        (1 ⊗ₜ[A] algebraMap A A[F] (F.elemPow ν)) = m ⊗ₜ[A] 1 := by
  have h1 : algebraMap B (B ⊗[A] A[F]) ((F.map B).elemPow ν) *
      (F.flatBaseChangeEquiv B).symm (Dilatation.mk (F := F.map B) ν m hm) =
      algebraMap B (B ⊗[A] A[F]) m :=
    (F.map B).elemPow_mul_desc_mk (flatBaseChange_nzd (F := F) B)
      (flatBaseChange_span (F := F) B) ν m hm
  have h2 : algebraMap B (B ⊗[A] A[F]) ((F.map B).elemPow ν) =
      1 ⊗ₜ[A] algebraMap A A[F] (F.elemPow ν) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Multicenter.map_elemPow, Algebra.algebraMap_eq_smul_one, _root_.TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one]
  rw [mul_comm, ← h2, h1, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

end FlatBaseChange

end Multicenter

/-! ### Concrete non-trivial sanity witnesses -/

/-- Trivial multicenter witness on `ℤ` (`I = 0`, `a = 2`): `ℤ[ofFamily] ≃ₐ[ℤ] ℤ`. -/
noncomputable def intTrivialWitnessEquiv :
    ℤ[Multicenter.ofFamily Unit fun _ ↦ (2 : ℤ)] ≃ₐ[ℤ] ℤ :=
  Multicenter.ofFamilyEquiv (A := ℤ) (fun _ ↦ (2 : ℤ)) fun _ ↦ by simp

/-- Non-trivial multicenter on `ℤ` with `I = (3)` and `a = 2`, whose dilatation adjoins `1/2`. -/
@[expose] def intInvertTwoMulticenter : Multicenter.{0, 0} ℤ where
  index := Unit; ideal _ := Ideal.span {(3 : ℤ)}; elem _ := (2 : ℤ)

/-- `ℤ[intInvertTwoMulticenter]` is nontrivial, inverts `2`, and strictly extends `ℤ`. -/
theorem intInvertTwo_witness :
    Nontrivial ℤ[intInvertTwoMulticenter] ∧
      IsUnit (algebraMap ℤ ℤ[intInvertTwoMulticenter] 2) ∧
      ¬ Function.Surjective (algebraMap ℤ ℤ[intInvertTwoMulticenter]) := by
  have i : intInvertTwoMulticenter.index := ()
  have h2 : intInvertTwoMulticenter.elem i = 2 := rfl
  have h1 : (1 : ℤ) ∈ intInvertTwoMulticenter.largeIdealPow (Finsupp.single i 1) := by
    rw [Multicenter.largeIdealPow_single, pow_one, Multicenter.largeIdeal_apply,
      Ideal.add_eq_sup, Submodule.mem_sup]
    exact ⟨3, Ideal.mem_span_singleton_self 3, -2,
      (Ideal.span {(2 : ℤ)}).neg_mem (Ideal.mem_span_singleton_self 2), by ring⟩
  have hpow (β : intInvertTwoMulticenter.index →₀ ℕ) :
      intInvertTwoMulticenter.elemPow (β + 0) = (2 : ℤ) ^ (β i) := by
    rw [add_zero]; dsimp only [Multicenter.elemPow, intInvertTwoMulticenter]
    exact Finsupp.prod_unique (by simp)
  let φ := algebraMap ℤ ℤ[intInvertTwoMulticenter]
  have hinv : φ 2 * Dilatation.mk (Finsupp.single i 1) 1 h1 = 1 := by
    simpa only [Multicenter.elemPow_single, pow_one, h2, map_one] using
      Dilatation.algebraMap_elemPow_mul_mk h1
  refine ⟨⟨⟨1, 0, fun h ↦ ?_⟩⟩,
    ⟨⟨φ 2, Dilatation.mk (Finsupp.single i 1) 1 h1, hinv, by rw [mul_comm, hinv]⟩, rfl⟩,
    fun hsurj ↦ ?_⟩
  · rw [← Dilatation.mk_one, ← Dilatation.mk_zero, Dilatation.eq_iff] at h
    obtain ⟨β, hβ⟩ := h; rw [one_mul, zero_mul, hpow] at hβ; exact pow_ne_zero _ (by norm_num) hβ
  · obtain ⟨n, hn⟩ := hsurj (Dilatation.mk (Finsupp.single i 1) 1 h1)
    have hmul : φ (2 * n) = φ 1 := by rw [map_mul, hn, hinv, map_one]
    rw [Dilatation.algebraMap_apply, Dilatation.algebraMap_apply, Dilatation.eq_iff] at hmul
    obtain ⟨β, hβ⟩ := hmul; rw [hpow, one_mul] at hβ
    rcases mul_eq_zero.mp (by linarith : (2 * n - 1) * (2 : ℤ) ^ (β i) = 0) with h | h <;>
      [omega; exact pow_ne_zero _ (by norm_num) h]

/-- Blowing up `ℤ[X₀, X₁]` at `(X₀, X₁)` along the `X₀`-chart (`I = (X₁)`, `a = X₀`). -/
@[expose] noncomputable def mvPolyOriginChart : Multicenter.{0, 0} (MvPolynomial (Fin 2) ℤ) where
  index := Unit; ideal _ := Ideal.span {MvPolynomial.X 1}; elem _ := MvPolynomial.X 0

/-- The dilatation of `ℤ[X₀, X₁]` along `mvPolyOriginChart` is nontrivial and strictly extends
`ℤ[X₀, X₁]`. -/
theorem mvPolyOriginChart_nontrivial_and_strict :
    Nontrivial (MvPolynomial (Fin 2) ℤ)[mvPolyOriginChart] ∧
      ¬ Function.Surjective (algebraMap (MvPolynomial (Fin 2) ℤ)
        (MvPolynomial (Fin 2) ℤ)[mvPolyOriginChart]) := by
  have i : mvPolyOriginChart.index := ()
  have hx0 : mvPolyOriginChart.elem i = MvPolynomial.X 0 := rfl
  have h1 : MvPolynomial.X 1 ∈ mvPolyOriginChart.largeIdealPow (Finsupp.single i 1) := by
    rw [Multicenter.largeIdealPow_single, pow_one]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hpow (ν : mvPolyOriginChart.index →₀ ℕ) : mvPolyOriginChart.elemPow ν ≠ 0 := by
    have heq : mvPolyOriginChart.elemPow ν =
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ ν i := by
      dsimp only [Multicenter.elemPow, mvPolyOriginChart]; exact Finsupp.prod_unique (by simp)
    rw [heq]; exact pow_ne_zero (ν i) (MvPolynomial.X_ne_zero 0)
  let φ := algebraMap (MvPolynomial (Fin 2) ℤ) (MvPolynomial (Fin 2) ℤ)[mvPolyOriginChart]
  refine ⟨⟨⟨1, 0, fun h ↦ ?_⟩⟩, fun hsurj ↦ ?_⟩
  · rw [← Dilatation.mk_one, ← Dilatation.mk_zero, Dilatation.eq_iff] at h
    obtain ⟨β, hβ⟩ := h; rw [one_mul, zero_mul] at hβ; exact hpow (β + 0) hβ
  · obtain ⟨p, hp⟩ := hsurj (Dilatation.mk (Finsupp.single i 1) (MvPolynomial.X 1) h1)
    have hmul : φ (MvPolynomial.X 0 * p) = φ (MvPolynomial.X 1) := by
      rw [map_mul, hp]; simpa only [Multicenter.elemPow_single, pow_one, hx0] using
        Dilatation.algebraMap_elemPow_mul_mk h1
    rw [Dilatation.algebraMap_apply, Dilatation.algebraMap_apply, Dilatation.eq_iff] at hmul
    obtain ⟨β, hβ⟩ := hmul
    have hx : MvPolynomial.X 0 * p = MvPolynomial.X 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by rw [sub_mul, hβ, sub_self])).resolve_right (hpow _))
    have hc := congr_arg (fun q : MvPolynomial (Fin 2) ℤ ↦ q.coeff (Finsupp.single 1 1)) hx
    rw [MvPolynomial.coeff_X_mul'] at hc; simp at hc

open scoped TensorProduct in
/-- Flat base change of `intInvertTwoMulticenter` to `ℚ` and `Polynomial ℤ` yields canonical
nontrivial `B`-algebra equivalences `B ⊗[ℤ] ℤ[F] ≃ₐ[B] B[F.map B]`, collapsing to `ℚ` over `ℚ`
and strictly extending `Polynomial ℤ` by `1/2` over `Polynomial ℤ`. -/
theorem intInvertTwo_flatBaseChange_witness :
    let F := intInvertTwoMulticenter
    let _ : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
    let eQ : ℚ ⊗[ℤ] ℤ[F] ≃ₐ[ℚ] ℚ[F.map ℚ] := F.flatBaseChangeEquiv ℚ
    let eP : Polynomial ℤ ⊗[ℤ] ℤ[F] ≃ₐ[Polynomial ℤ] (Polynomial ℤ)[F.map (Polynomial ℤ)] :=
      F.flatBaseChangeEquiv (Polynomial ℤ)
    Nontrivial (ℚ ⊗[ℤ] ℤ[F]) ∧ Nontrivial (Polynomial ℤ ⊗[ℤ] ℤ[F]) ∧
      eQ ((2⁻¹ : ℚ) ⊗ₜ[ℤ] algebraMap ℤ ℤ[F] 2) = 1 ∧
      eP ((Polynomial.X : Polynomial ℤ) ⊗ₜ[ℤ] 1) =
        algebraMap (Polynomial ℤ) (Polynomial ℤ)[F.map (Polynomial ℤ)] Polynomial.X ∧
      ¬ Function.Surjective (algebraMap (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] ℤ[F])) := by
  intro F _ eQ eP
  have i : F.index := ()
  have h1 : (1 : ℤ) ∈ F.largeIdealPow (Finsupp.single i 1) := by
    rw [Multicenter.largeIdealPow_single, pow_one, Multicenter.largeIdeal_apply,
      Ideal.add_eq_sup, Submodule.mem_sup]
    exact ⟨3, Ideal.mem_span_singleton_self 3, -2,
      (Ideal.span {(2 : ℤ)}).neg_mem (Ideal.mem_span_singleton_self 2), by ring⟩
  have hpowQ (β : (F.map ℚ).index →₀ ℕ) : (F.map ℚ).elemPow β = (2 : ℚ) ^ (β i) := by
    dsimp only [Multicenter.elemPow, Multicenter.map, F, intInvertTwoMulticenter]
    exact Finsupp.prod_unique (by simp)
  have hpowP (β : (F.map (Polynomial ℤ)).index →₀ ℕ) :
      (F.map (Polynomial ℤ)).elemPow β = (2 : Polynomial ℤ) ^ (β i) := by
    dsimp only [Multicenter.elemPow, Multicenter.map, F, intInvertTwoMulticenter]
    exact Finsupp.prod_unique (by simp)
  have hntQ : Nontrivial ℚ[F.map ℚ] := ⟨⟨1, 0, fun h ↦ by
    rw [← Dilatation.mk_one, ← Dilatation.mk_zero, Dilatation.eq_iff] at h
    obtain ⟨β, hβ⟩ := h; rw [one_mul, zero_mul, hpowQ] at hβ
    exact pow_ne_zero _ (by norm_num) hβ⟩⟩
  have hntP : Nontrivial (Polynomial ℤ)[F.map (Polynomial ℤ)] := ⟨⟨1, 0, fun h ↦ by
    rw [← Dilatation.mk_one, ← Dilatation.mk_zero, Dilatation.eq_iff] at h
    obtain ⟨β, hβ⟩ := h; rw [one_mul, zero_mul, hpowP] at hβ
    exact pow_ne_zero _ (by norm_num) hβ⟩⟩
  refine ⟨@Function.Injective.nontrivial _ _ hntQ _ eQ.symm.injective,
    @Function.Injective.nontrivial _ _ hntP _ eP.symm.injective, ?_, ?_, fun hsurj ↦ ?_⟩
  · rw [Multicenter.flatBaseChangeEquiv_tmul, AlgHom.commutes,
      IsScalarTower.algebraMap_apply ℤ ℚ ℚ[F.map ℚ], ← map_mul]
    simp
  · rw [Multicenter.flatBaseChangeEquiv_tmul, map_one, mul_one]
  · let ν : F.index →₀ ℕ := Finsupp.single i 1
    have h1P : (1 : Polynomial ℤ) ∈ (F.map (Polynomial ℤ)).largeIdealPow ν := by
      have h := Ideal.mem_map_of_mem (algebraMap ℤ (Polynomial ℤ)) h1
      rwa [← Multicenter.map_largeIdealPow] at h
    let x : (Polynomial ℤ)[F.map (Polynomial ℤ)] :=
      Dilatation.mk (F := F.map (Polynomial ℤ)) ν 1 h1P
    obtain ⟨p, hp⟩ := hsurj (eP.symm x)
    have hmul : algebraMap (Polynomial ℤ) (Polynomial ℤ)[F.map (Polynomial ℤ)] (2 * p) = 1 := by
      have hp' : algebraMap (Polynomial ℤ) (Polynomial ℤ)[F.map (Polynomial ℤ)] p = x := by
        rw [← eP.apply_symm_apply x, ← hp, AlgEquiv.commutes]
      have hx2 : algebraMap (Polynomial ℤ) (Polynomial ℤ)[F.map (Polynomial ℤ)] 2 * x = 1 := by
        have hm := Dilatation.algebraMap_elemPow_mul_mk (F := F.map (Polynomial ℤ)) h1P
        have he : (F.map (Polynomial ℤ)).elemPow ν = 2 :=
          ((F.map (Polynomial ℤ)).elemPow_single i 1).trans
            (by simp [Multicenter.map, F, intInvertTwoMulticenter])
        simpa [x, he] using hm
      rw [map_mul, hp', hx2]
    rw [← map_one (algebraMap (Polynomial ℤ) (Polynomial ℤ)[F.map (Polynomial ℤ)]),
      Dilatation.algebraMap_apply, Dilatation.algebraMap_apply, Dilatation.eq_iff] at hmul
    obtain ⟨β, hβ⟩ := hmul; rw [hpowP, one_mul] at hβ
    have hc := congr_arg (fun q : Polynomial ℤ ↦ q.coeff 0) hβ
    rw [show (2 : Polynomial ℤ) = Polynomial.C (2 : ℤ) from
        (map_ofNat (Polynomial.C : ℤ →+* Polynomial ℤ) 2).symm,
      ← map_pow, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
      Polynomial.coeff_C_zero, add_zero] at hc
    have hzero : (2 * p.coeff 0 - 1) * (2 : ℤ) ^ (β i) = 0 := by
      calc (2 * p.coeff 0 - 1) * (2 : ℤ) ^ (β i)
          = 2 * (p.coeff 0 * (2 : ℤ) ^ (β i)) - (2 : ℤ) ^ (β i) := by ring
        _ = 0 := sub_eq_zero.mpr hc
    have hc2 := (mul_eq_zero.mp hzero).resolve_right
      (pow_ne_zero (β i) (by norm_num : (2 : ℤ) ≠ 0))
    omega

open scoped TensorProduct in
/-- Flat base change of `mvPolyOriginChart` to `B = Localization.Away X₀` produces a canonical
`B`-algebra equivalence `B ⊗[ℤ[X₀, X₁]] (ℤ[X₀, X₁])[mvPolyOriginChart] ≃ₐ[B] B[F_B]` where `F_B`
trivializes (`B[F_B] ≃ₐ[B] B`) and the tensor product is nontrivial. -/
theorem mvPolyOriginChart_flatBaseChange_witness :
    let A := MvPolynomial (Fin 2) ℤ
    let B := Localization.Away (MvPolynomial.X 0 : A)
    let F := mvPolyOriginChart
    let e : B ⊗[A] A[F] ≃ₐ[B] B[F.map B] := F.flatBaseChangeEquiv B
    let i : F.index := ()
    have h1 : MvPolynomial.X 1 ∈ F.largeIdealPow (Finsupp.single i 1) := by
      rw [Multicenter.largeIdealPow_single, pow_one]
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    Nontrivial (B ⊗[A] A[F]) ∧
      Nonempty (B[F.map B] ≃ₐ[B] B) ∧
      e ((1 : B) ⊗ₜ[A] Dilatation.mk (Finsupp.single i 1) (MvPolynomial.X 1) h1) *
        algebraMap B B[F.map B] (algebraMap A B (MvPolynomial.X 0)) =
        algebraMap B B[F.map B] (algebraMap A B (MvPolynomial.X 1)) := by
  intro A B F e i h1
  have hunit : IsUnit (algebraMap A B (MvPolynomial.X 0)) :=
    IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 0)
  have hnzd : ∀ j : (F.map B).index, (F.map B).elem j ∈ nonZeroDivisors B := fun _ ↦
    hunit.mem_nonZeroDivisors
  have hgen : ∀ j : (F.map B).index,
      Ideal.span {(F.map B).elem j} = (F.map B).largeIdeal j := fun _ ↦ by
    have htop : Ideal.span {(F.map B).elem ()} = ⊤ :=
      Ideal.span_singleton_eq_top.mpr hunit
    exact le_antisymm ((F.map B).span_elem_le_largeIdeal ()) (htop ▸ le_top)
  let eqvB : B[F.map B] ≃ₐ[B] B := (F.map B).trivialEquiv hnzd hgen
  let eval1 : A →+* ℤ := MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℤ))
  have heval1 : IsUnit (eval1 (MvPolynomial.X 0)) := by
    rw [show eval1 (MvPolynomial.X 0) = 1 from MvPolynomial.eval_X 0]; exact isUnit_one
  let g : B →+* ℤ := IsLocalization.Away.lift (MvPolynomial.X 0) heval1
  have hntB : Nontrivial B := RingHom.domain_nontrivial g
  have hntFB : Nontrivial B[F.map B] :=
    @Function.Injective.nontrivial _ _ hntB _ eqvB.symm.injective
  refine ⟨@Function.Injective.nontrivial _ _ hntFB _ e.symm.injective, ⟨eqvB⟩, ?_⟩
  rw [Multicenter.flatBaseChangeEquiv_tmul, map_one, one_mul, Multicenter.functoDilAlg_mk]
  let ν : F.index →₀ ℕ := Finsupp.single i 1
  have hmB : algebraMap A B (MvPolynomial.X 1) ∈ (F.map B).largeIdealPow ν := by
    have h := Ideal.mem_map_of_mem (algebraMap A B) h1
    rwa [← Multicenter.map_largeIdealPow] at h
  have he : (F.map B).elemPow ν = algebraMap A B (MvPolynomial.X 0) :=
    ((F.map B).elemPow_single i 1).trans (pow_one _)
  simpa only [ν, he] using Dilatation.mk_mul_algebraMap_elemPow (F := F.map B) hmB

end Papers.arxiv_2609_28489
