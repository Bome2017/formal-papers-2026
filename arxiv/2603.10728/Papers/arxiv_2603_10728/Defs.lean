module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On the leading and penultimate leading coefficients for NRS(2) applied to a cubic
polynomial", arXiv:2603.10728 (2026-03-11), https://arxiv.org/abs/2603.10728. Original paper
copyright (c) 2026 Mario DeFranco, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Core Carriers and Definitions for `arXiv:2603.10728`

Foundational carriers and definitions for Mario DeFranco, *On the leading and penultimate leading
coefficients for NRS(2) applied to a cubic polynomial* (`arXiv:2603.10728`), inside
`Papers.«arxiv-2603.10728»`:

* `ChebyshevShift`, `ti`, `shift`, `actX`, `linearEquivFinsupp`: the Chebyshev shift space
  $\tilde{\mathrm{CH}}_2$ modeled on `ℤ →₀ R`.
* `IsCHPos`, `homogBivar`: the Chebyshev positive cone $\mathrm{CH}_2^+ \subset \mathbb{Z}[X]$ and
  bivariate symmetric homogenization into `MvPolynomial (Fin 2) ℤ`.
* `IsNonnegMultiset`, `minkowskiAdd`, `multisetShift`, `stepTwoInterval`, `ParityCone`,
  `LiteralPaperRc`: integer multiset operations and parity cones $R(c)$.
-/

namespace Papers.arxiv_2603_10728

open Polynomial
open scoped Polynomial

public section

/-! ### 1. The Chebyshev shift carrier `ChebyshevShift R` -/

/-- The Chebyshev shift space $\tilde{\mathrm{CH}}_2$ over `R`, modeled on finitely supported
`ℤ`-indexed formal sums `ℤ →₀ R` of basis elements $\tilde{h}_i$ (`i : ℤ`). -/
@[ext]
structure ChebyshevShift (R : Type*) [Zero R] where
  /-- The underlying finitely supported `ℤ`-indexed coefficient function. -/
  toFinsupp : ℤ →₀ R

namespace ChebyshevShift

noncomputable section

variable {R : Type*}

/-- Zero element of `ChebyshevShift R`. -/
instance instZero [Zero R] : Zero (ChebyshevShift R) := ⟨⟨0⟩⟩
/-- Inhabited instance for `ChebyshevShift R`. -/
instance instInhabited [Zero R] : Inhabited (ChebyshevShift R) := ⟨0⟩
/-- Addition on `ChebyshevShift R` induced pointwise on `toFinsupp`. -/
instance instAdd [AddZeroClass R] : Add (ChebyshevShift R) :=
  ⟨fun f g ↦ ⟨f.toFinsupp + g.toFinsupp⟩⟩
/-- Negation on `ChebyshevShift R` induced pointwise on `toFinsupp`. -/
instance instNeg [AddGroup R] : Neg (ChebyshevShift R) := ⟨fun f ↦ ⟨-f.toFinsupp⟩⟩
/-- Subtraction on `ChebyshevShift R` induced pointwise on `toFinsupp`. -/
instance instSub [AddGroup R] : Sub (ChebyshevShift R) :=
  ⟨fun f g ↦ ⟨f.toFinsupp - g.toFinsupp⟩⟩
/-- Scalar action on `ChebyshevShift R` induced pointwise on `toFinsupp`. -/
instance instSMul {S : Type*} [Zero R] [SMulZeroClass S R] :
    SMul S (ChebyshevShift R) :=
  ⟨fun s f ↦ ⟨s • f.toFinsupp⟩⟩

/-- `ChebyshevShift.toFinsupp` is injective. -/
theorem toFinsupp_injective [Zero R] :
    Function.Injective (ChebyshevShift.toFinsupp : ChebyshevShift R → ℤ →₀ R) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg ChebyshevShift.mk h

@[simp] theorem toFinsupp_zero [Zero R] : (0 : ChebyshevShift R).toFinsupp = 0 := rfl
@[simp] theorem toFinsupp_add [AddZeroClass R] (f g : ChebyshevShift R) :
    (f + g).toFinsupp = f.toFinsupp + g.toFinsupp := rfl
@[simp] theorem toFinsupp_neg [AddGroup R] (f : ChebyshevShift R) :
    (-f).toFinsupp = -f.toFinsupp := rfl
@[simp] theorem toFinsupp_sub [AddGroup R] (f g : ChebyshevShift R) :
    (f - g).toFinsupp = f.toFinsupp - g.toFinsupp := rfl
@[simp] theorem toFinsupp_smul {S : Type*} [Zero R] [SMulZeroClass S R] (s : S)
    (f : ChebyshevShift R) : (s • f).toFinsupp = s • f.toFinsupp := rfl

/-- Additive commutative monoid structure on `ChebyshevShift R`. -/
instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (ChebyshevShift R) :=
  fast_instance% Function.Injective.addCommMonoid ChebyshevShift.toFinsupp toFinsupp_injective
    toFinsupp_zero toFinsupp_add fun _ _ ↦ toFinsupp_smul _ _

/-- Additive commutative group structure on `ChebyshevShift R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (ChebyshevShift R) :=
  { instAddCommMonoid with
    neg := (-·)
    sub := (· - ·)
    zsmul := (· • ·)
    neg_add_cancel := fun a ↦ toFinsupp_injective (neg_add_cancel a.toFinsupp)
    sub_eq_add_neg := fun a b ↦ toFinsupp_injective (sub_eq_add_neg a.toFinsupp b.toFinsupp)
    zsmul_zero' := fun a ↦ toFinsupp_injective (zero_zsmul a.toFinsupp)
    zsmul_succ' := fun n a ↦ toFinsupp_injective (SubNegMonoid.zsmul_succ' n a.toFinsupp)
    zsmul_neg' := fun n a ↦ toFinsupp_injective (SubNegMonoid.zsmul_neg' n a.toFinsupp) }

/-- `R`-module structure on `ChebyshevShift R`. -/
instance instModule [Semiring R] : Module R (ChebyshevShift R) :=
  fast_instance% Function.Injective.module R
    ⟨⟨ChebyshevShift.toFinsupp, toFinsupp_zero⟩, toFinsupp_add⟩
    toFinsupp_injective toFinsupp_smul

/-- Linear equivalence between `ChebyshevShift R` and `ℤ →₀ R`. -/
@[expose] def linearEquivFinsupp (R : Type*) [Semiring R] : ChebyshevShift R ≃ₗ[R] (ℤ →₀ R) where
  toFun := ChebyshevShift.toFinsupp
  invFun := ChebyshevShift.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem linearEquivFinsupp_apply [Semiring R] (g : ChebyshevShift R) :
    linearEquivFinsupp R g = g.toFinsupp := rfl
@[simp] theorem linearEquivFinsupp_symm_apply [Semiring R] (f : ℤ →₀ R) :
    (linearEquivFinsupp R).symm f = ⟨f⟩ := rfl
@[simp] theorem toFinsupp_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → ChebyshevShift R) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp :=
  map_sum ({ toFun := ChebyshevShift.toFinsupp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    ChebyshevShift R →+ (ℤ →₀ R)) f s

variable (R) [Semiring R]

/-- The basis generator $\tilde{h}_i$ in `ChebyshevShift R`, with coefficient `1` at `i : ℤ`. -/
@[expose] def ti (i : ℤ) : ChebyshevShift R := ⟨Finsupp.single i 1⟩

/-- Definitional unfolding of the basis generator `ti R i`. -/
theorem ti_def (i : ℤ) : ti R i = ⟨Finsupp.single i 1⟩ := rfl

@[simp, grind =] theorem toFinsupp_ti (i : ℤ) :
    (ti R i).toFinsupp = Finsupp.single i 1 := rfl

/-- The shift operator $S_k$ on `ChebyshevShift R`, sending $\tilde{h}_i$ to $\tilde{h}_{i+k}$. -/
@[expose] def shift (k : ℤ) : ChebyshevShift R →ₗ[R] ChebyshevShift R where
  toFun g := ⟨Finsupp.mapDomain (· + k) g.toFinsupp⟩
  map_add' f g := by ext; simp [Finsupp.mapDomain_add]
  map_smul' r g := by ext; simp [Finsupp.mapDomain_smul]

/-- Definitional unfolding of the shift operator `shift R k`. -/
theorem shift_def (k : ℤ) (g : ChebyshevShift R) :
    shift R k g = ⟨Finsupp.mapDomain (· + k) g.toFinsupp⟩ := rfl

/-- Action of the polynomial indeterminate $X$ on `ChebyshevShift R`, given by $S_{-1} + S_1$. -/
@[expose] def actX : ChebyshevShift R →ₗ[R] ChebyshevShift R := shift R (-1) + shift R 1

/-- Definitional unfolding of `actX R`. -/
theorem actX_def (g : ChebyshevShift R) : actX R g = shift R (-1) g + shift R 1 g := rfl

end

end ChebyshevShift

/-! ### 2. Chebyshev positive cone `IsCHPos` and bivariate homogenization `homogBivar` -/

/-- The Chebyshev positive cone $\mathrm{CH}_2^+$ in `ℤ[X]`: finite sums of rescaled Chebyshev
polynomials of the second kind `Polynomial.Chebyshev.S ℤ i` with `0 ≤ i`. -/
def IsCHPos (p : ℤ[X]) : Prop :=
  ∃ M : Multiset ℤ, (∀ i ∈ M, 0 ≤ i) ∧ p = (M.map (Polynomial.Chebyshev.S ℤ)).sum

/-- Definitional characterization of `IsCHPos`. -/
theorem isCHPos_def (p : ℤ[X]) :
    IsCHPos p ↔
      ∃ M : Multiset ℤ, (∀ i ∈ M, 0 ≤ i) ∧ p = (M.map (Polynomial.Chebyshev.S ℤ)).sum :=
  Iff.rfl

/-- Bivariate symmetric homogenization of `p : ℤ[X]` at degree bound `d`: replaces `X^j` by
`(u₁ + u₂)^j * (u₁ * u₂)^((d - j) / 2)` for `0 ≤ j ≤ d`. -/
@[expose] noncomputable def homogBivar (d : ℕ) (p : ℤ[X]) : MvPolynomial (Fin 2) ℤ :=
  ∑ j ∈ Finset.range (d + 1),
    MvPolynomial.C (p.coeff j) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j *
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ ((d - j) / 2)

/-- Definitional unfolding of `homogBivar`. -/
theorem homogBivar_def (d : ℕ) (p : ℤ[X]) :
    homogBivar d p =
      ∑ j ∈ Finset.range (d + 1),
        MvPolynomial.C (p.coeff j) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j *
          (MvPolynomial.X 0 * MvPolynomial.X 1) ^ ((d - j) / 2) := rfl

/-! ### 3. Integer multiset operations and parity cones -/

/-- Predicate expressing that every integer element of a finite multiset `M` is nonnegative
($M \in \mathrm{MultiSets}^+$). -/
def IsNonnegMultiset (M : Multiset ℤ) : Prop := ∀ i ∈ M, 0 ≤ i

/-- Definitional characterization of `IsNonnegMultiset`. -/
theorem isNonnegMultiset_def (M : Multiset ℤ) :
    IsNonnegMultiset M ↔ ∀ i ∈ M, 0 ≤ i := Iff.rfl

/-- Minkowski sum `M₁ + M₂` of two integer multisets, formed by adding each element of `M₁` to each
element of `M₂` with multiplicity. -/
@[expose] def minkowskiAdd (M₁ M₂ : Multiset ℤ) : Multiset ℤ :=
  M₁.bind fun a ↦ M₂.map fun b ↦ a + b

/-- Definitional unfolding of `minkowskiAdd`. -/
theorem minkowskiAdd_def (M₁ M₂ : Multiset ℤ) :
    minkowskiAdd M₁ M₂ = M₁.bind fun a ↦ M₂.map fun b ↦ a + b := rfl

/-- Shift operator `S_i(M) = M + {i}` on integer multisets. -/
@[expose] def multisetShift (i : ℤ) (M : Multiset ℤ) : Multiset ℤ :=
  minkowskiAdd M {i}

/-- Definitional unfolding of `multisetShift`. -/
theorem multisetShift_def (i : ℤ) (M : Multiset ℤ) :
    multisetShift i M = minkowskiAdd M {i} := rfl

/-- Step-2 arithmetic progression multiset `[a, b] = {a, a + 2, ..., b}`, totalized to `0` when
`b < a` or `b - a` is odd. -/
@[expose] def stepTwoInterval (a b : ℤ) : Multiset ℤ :=
  if a ≤ b ∧ Even (b - a) then
    (Multiset.range ((b - a).toNat / 2 + 1)).map fun j : ℕ ↦ a + 2 * (j : ℤ)
  else 0

/-- Definitional unfolding of `stepTwoInterval`. -/
theorem stepTwoInterval_def (a b : ℤ) :
    stepTwoInterval a b =
      if a ≤ b ∧ Even (b - a) then
        (Multiset.range ((b - a).toNat / 2 + 1)).map fun j : ℕ ↦ a + 2 * (j : ℤ)
      else 0 := rfl

/-- Step-2 parity cone `R(c)` of integer multisets satisfying
`M.count (c - i - 2) ≤ M.count (c - i) ≤ M.count (c + i)` for all `i : ℕ`. -/
def ParityCone (c : ℤ) (M : Multiset ℤ) : Prop :=
  ∀ i : ℕ, M.count (c - i - 2) ≤ M.count (c - i) ∧ M.count (c - i) ≤ M.count (c + i)

/-- Definitional characterization of `ParityCone`. -/
theorem parityCone_def (c : ℤ) (M : Multiset ℤ) :
    ParityCone c M ↔
      ∀ i : ℕ, M.count (c - i - 2) ≤ M.count (c - i) ∧ M.count (c - i) ≤ M.count (c + i) :=
  Iff.rfl

/-- Literal step-1 inequality written in the source definition of `R(c)`:
`M.count (c - i - 1) ≤ M.count (c - i) ≤ M.count (c + i)` for all `i : ℕ`. -/
def LiteralPaperRc (c : ℤ) (M : Multiset ℤ) : Prop :=
  ∀ i : ℕ, M.count (c - i - 1) ≤ M.count (c - i) ∧ M.count (c - i) ≤ M.count (c + i)

/-- Definitional characterization of `LiteralPaperRc`. -/
theorem literalPaperRc_def (c : ℤ) (M : Multiset ℤ) :
    LiteralPaperRc c M ↔
      ∀ i : ℕ, M.count (c - i - 1) ≤ M.count (c - i) ∧ M.count (c - i) ≤ M.count (c + i) :=
  Iff.rfl

end
end Papers.arxiv_2603_10728
