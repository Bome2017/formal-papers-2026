module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Finite
   $\mathbf{BM}$-algebras and fixed-point combinators", arXiv:2610.37108,
   https://arxiv.org/abs/2610.37108v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import Papers.arxiv_2610_37108.Defs

/-!
# Finite BI- and BMI-Algebras as Semigroups and Bands

This module formalizes the characterization of finite $\mathbf{BI}$- and $\mathbf{BMI}$-algebras
from Takuma Imamura, *Finite $\mathbf{BM}$--algebras and fixed-point combinators*:

1. **Finite $\mathbf{BI}$-algebras and semigroups with two left units**:
   Using the surjectivity-hence-bijectivity of the map $\varphi(f) = L_{f(I)}$ on the finite range
   $\mathcal{L} = \{L_a \mid a \in A\}$ of left translations, we show that in every finite
   $\mathbf{BI}$-algebra, `bComb` is a left unit (`CombinatoryLogic.bComb_mul_of_finite_biAlgebra`,
   `CombinatoryLogic.isLeftUnit_bComb_of_finite_biAlgebra`), and hence binary application is
   associative (`CombinatoryLogic.mul_assoc_of_finite_biAlgebra`,
   `CombinatoryLogic.semigroupOfFiniteBIAlgebra`). Conversely, any semigroup equipped with two
   (not necessarily distinct) left units $B$ and $I$ forms a $\mathbf{BI}$-algebra
   (`CombinatoryLogic.biAlgebraOfSemigroupLeftUnits`), characterizing finite $\mathbf{BI}$-algebras
   on a finite magma (`CombinatoryLogic.isBElement_and_isIElement_iff_of_finite`).

2. **Finite $\mathbf{BMI}$-algebras and idempotent semigroups (bands) with three left units**:
   Every finite $\mathbf{BMI}$-algebra is an idempotent semigroup (`Semigroup.IsBand`) in which
   `bComb`, `mComb`, and `iComb` are left units (`CombinatoryLogic.mul_self_of_finite_bmiAlgebra`,
   `CombinatoryLogic.isLeftUnit_mComb_of_finite_bmiAlgebra`,
   `CombinatoryLogic.finite_bmiAlgebra_isBand_and_leftUnits`). Conversely, any band equipped with
   three left units $B$, $M$, and $I$ forms a $\mathbf{BMI}$-algebra
   (`CombinatoryLogic.bmiAlgebraOfIdempotentSemigroupLeftUnits`), characterizing finite
   $\mathbf{BMI}$-algebras on a finite magma
   (`CombinatoryLogic.isBElement_and_isMElement_and_isIElement_iff_of_finite`).

3. **Existence of $\mathbf{Y}$-elements and absence of finite separating invariants**:
   In any finite $\mathbf{BMI}$-algebra, every left unit — and hence every closed
   $\mathbf{BMI}$-term interpretation, including `bComb`, `mComb`, and `iComb` — is a
   $\mathbf{Y}$-element (`CombinatoryLogic.isYElement_of_finite_bmiAlgebra_of_isLeftUnit`,
   `CombinatoryLogic.hasYElement_of_finite_bmiAlgebra`,
   `CombinatoryLogic.isYElement_interp_of_finite_bmiAlgebra`). Consequently, there is no pair
   $(\mathcal{A}, f)$ consisting of a finite $\mathbf{BMI}$-algebra $\mathcal{A}$ and a
   homomorphism $f \colon \mathcal{T}_{\mathbf{BMI}} / {=_w} \to \mathcal{A}$ separating $Yx$ from
   $x(Yx)$ across closed terms $Y$ (`CombinatoryLogic.not_exists_finite_bmiAlgebra_separating_fpc`,
   `CombinatoryLogic.no_finite_bmi_separating_invariant`).

4. **Concrete non-degenerate finite $\mathbf{BMI}$-algebras**:
   We equip right-zero semigroups `Semigroup.RightZeroSemigroup α` with explicit
   $\mathbf{BMI}$-algebra structures (`CombinatoryLogic.bmiAlgebraRightZero`) and exhibit a finite,
   non-commutative $\mathbf{BMI}$-algebra with pairwise distinct combinators `bComb`, `mComb`,
   `iComb` alongside elements that are neither left units nor $\mathbf{Y}$-elements
   (`CombinatoryLogic.exists_nontrivial_finite_bmiAlgebra`).

## Main declarations

- `CombinatoryLogic.bComb_mul_of_finite_biAlgebra`,
  `CombinatoryLogic.isLeftUnit_bComb_of_finite_biAlgebra`,
  `CombinatoryLogic.mul_assoc_of_finite_biAlgebra`,
  `CombinatoryLogic.semigroupOfFiniteBIAlgebra`,
  `CombinatoryLogic.finite_biAlgebra_semigroup_and_leftUnits`: finite $\mathbf{BI}$-algebras are
  semigroups with `bComb` and `iComb` as left units.
- `CombinatoryLogic.isBElement_of_semigroup_leftUnit`,
  `CombinatoryLogic.biAlgebraOfSemigroupLeftUnits`,
  `CombinatoryLogic.isBElement_and_isIElement_iff_of_finite`: semigroups with two left units form
  $\mathbf{BI}$-algebras, yielding an exact characterization in the finite case.
- `CombinatoryLogic.mul_self_of_finite_bmiAlgebra`,
  `CombinatoryLogic.mComb_mul_of_finite_bmiAlgebra`,
  `CombinatoryLogic.isLeftUnit_mComb_of_finite_bmiAlgebra`,
  `CombinatoryLogic.isBand_of_finite_bmiAlgebra`,
  `CombinatoryLogic.finite_bmiAlgebra_isBand_and_leftUnits`: finite $\mathbf{BMI}$-algebras are
  idempotent semigroups (bands) with `bComb`, `mComb`, and `iComb` as left units.
- `CombinatoryLogic.isMElement_of_isBand_leftUnit`,
  `CombinatoryLogic.bmiAlgebraOfIdempotentSemigroupLeftUnits`,
  `CombinatoryLogic.isBElement_and_isMElement_and_isIElement_iff_of_finite`: bands with three left
  units form $\mathbf{BMI}$-algebras, yielding an exact characterization in the finite case.
- `CombinatoryLogic.isYElement_of_finite_bmiAlgebra_of_isLeftUnit`,
  `CombinatoryLogic.isYElement_bComb_of_finite_bmiAlgebra`,
  `CombinatoryLogic.isYElement_mComb_of_finite_bmiAlgebra`,
  `CombinatoryLogic.isYElement_iComb_of_finite_bmiAlgebra`,
  `CombinatoryLogic.hasYElement_of_finite_bmiAlgebra`: every finite $\mathbf{BMI}$-algebra has a
  $\mathbf{Y}$-element.
- `CombinatoryLogic.isLeftUnit_interp_of_finite_bmiAlgebra`,
  `CombinatoryLogic.isYElement_interp_of_finite_bmiAlgebra`,
  `CombinatoryLogic.map_mk_castEmpty_mul_eq_of_finite_bmiAlgebra`,
  `CombinatoryLogic.exists_closed_bmiterm_eq_of_finite_bmiHom`,
  `CombinatoryLogic.not_exists_finite_bmiAlgebra_separating_fpc`,
  `CombinatoryLogic.no_finite_bmi_separating_invariant`: closed $\mathbf{BMI}$-terms evaluate to
  $\mathbf{Y}$-elements in finite $\mathbf{BMI}$-algebras, precluding any finite-valued separating
  invariant on $\mathcal{T}_{\mathbf{BMI}} / {=_w}$.
- `CombinatoryLogic.bmiAlgebraRightZero`,
  `CombinatoryLogic.exists_nontrivial_finite_bmiAlgebra`: concrete non-degenerate finite
  $\mathbf{BMI}$-algebra constructions.

## Source correspondence

Corresponds to `main.tex`:

- `\label{sec:finite-bmi-algebras}`: `CombinatoryLogic.isLeftUnit_iff_leftTrans_eq_id`,
  `CombinatoryLogic.isBElement_and_isIElement_iff_of_finite`,
  `CombinatoryLogic.isBElement_and_isMElement_and_isIElement_iff_of_finite`,
  `CombinatoryLogic.isLeftUnit_interp_of_finite_bmiAlgebra`,
  `CombinatoryLogic.isYElement_interp_of_finite_bmiAlgebra`,
  `CombinatoryLogic.map_mk_castEmpty_mul_eq_of_finite_bmiAlgebra`,
  `CombinatoryLogic.exists_closed_bmiterm_eq_of_finite_bmiHom`,
  `CombinatoryLogic.not_exists_finite_bmiAlgebra_separating_fpc`,
  `CombinatoryLogic.no_finite_bmi_separating_invariant`.
- `\label{prop:finite-bi-is-semigrp-w-left-unit}`:
  `CombinatoryLogic.bComb_mul_of_finite_biAlgebra`,
  `CombinatoryLogic.isLeftUnit_bComb_of_finite_biAlgebra`,
  `CombinatoryLogic.isIElement_bComb_of_finite_biAlgebra`,
  `CombinatoryLogic.leftTrans_bComb_of_finite_biAlgebra`,
  `CombinatoryLogic.mul_assoc_of_finite_biAlgebra`,
  `CombinatoryLogic.semigroupOfFiniteBIAlgebra`,
  `CombinatoryLogic.finite_biAlgebra_semigroup_and_leftUnits`.
- `\label{prop:semigrp-w-left-unit-is-bi}`:
  `CombinatoryLogic.isBElement_of_semigroup_leftUnit`,
  `CombinatoryLogic.biAlgebraOfSemigroupLeftUnits`.
- `\label{thm:finite-bmi-is-idempotent}`:
  `CombinatoryLogic.mul_self_of_finite_bmiAlgebra`,
  `CombinatoryLogic.mComb_mul_of_finite_bmiAlgebra`,
  `CombinatoryLogic.isLeftUnit_mComb_of_finite_bmiAlgebra`,
  `CombinatoryLogic.isIElement_mComb_of_finite_bmiAlgebra`,
  `CombinatoryLogic.leftTrans_mComb_of_finite_bmiAlgebra`,
  `CombinatoryLogic.isBand_of_finite_bmiAlgebra`,
  `CombinatoryLogic.finite_bmiAlgebra_isBand_and_leftUnits`.
- `\label{thm:idempotent-semigrp-w-left-unit-is-bmi}`:
  `CombinatoryLogic.isMElement_of_isBand_leftUnit`,
  `CombinatoryLogic.bmiAlgebraOfIdempotentSemigroupLeftUnits`.
- `\label{cor:finite-bmi-has-y}`:
  `CombinatoryLogic.isYElement_of_isBand_of_isLeftUnit`,
  `CombinatoryLogic.isYElement_of_finite_bmiAlgebra_of_isLeftUnit`,
  `CombinatoryLogic.isYElement_bComb_of_finite_bmiAlgebra`,
  `CombinatoryLogic.isYElement_mComb_of_finite_bmiAlgebra`,
  `CombinatoryLogic.isYElement_iComb_of_finite_bmiAlgebra`,
  `CombinatoryLogic.hasYElement_of_finite_bmiAlgebra`.

## Formalization Notes

None.
-/

@[expose] public section

namespace CombinatoryLogic

/-! ### Left units and left translations -/

section LeftUnits

/-- An element $a \in A$ of a magma is a left unit if and only if its left translation $L_a$
equals the identity map $\mathrm{id}_A$. -/
theorem isLeftUnit_iff_leftTrans_eq_id {A : Type*} [Mul A] {a : A} :
    IsLeftUnit a ↔ leftTrans a = id :=
  funext_iff.symm

/-- Left translation by `iComb` in any $\mathbf{BI}$-algebra is the identity map. -/
theorem leftTrans_iComb {A : Type*} [BIAlgebra A] : leftTrans (iComb : A) = id :=
  funext iComb_mul

/-- In any semigroup, the product of two left units is again a left unit. -/
theorem IsLeftUnit.mul {A : Type*} [Semigroup A] {a b : A} (ha : IsLeftUnit a)
    (hb : IsLeftUnit b) : IsLeftUnit (a * b) :=
  fun x ↦ by rw [mul_assoc, hb x, ha x]

end LeftUnits

/-! ### Finite $\mathbf{BI}$-algebras as semigroups with two left units -/

section FiniteBIAlgebras

/-- The self-map $\varphi \colon \mathcal{L} \to \mathcal{L}$ on the range
$\mathcal{L} = \{L_a \mid a \in A\}$ of left translations defined by $\varphi(f) = L_{f(I)}$. -/
private def leftTransEvalI (A : Type*) [BIAlgebra A] :
    Set.range (leftTrans (A := A)) → Set.range (leftTrans (A := A)) :=
  fun f ↦ ⟨leftTrans (f.1 iComb), f.1 iComb, rfl⟩

/-- Surjectivity of $\varphi \colon \mathcal{L} \to \mathcal{L}$ on any $\mathbf{BI}$-algebra,
witnessed by $\varphi(L_{Ba}) = L_{BaI} = L_a$. -/
private lemma leftTransEvalI_surjective (A : Type*) [BIAlgebra A] :
    Function.Surjective (leftTransEvalI A) := by
  rintro ⟨_, a, rfl⟩
  refine ⟨⟨leftTrans (bComb * a), bComb * a, rfl⟩, Subtype.ext (funext fun x ↦ ?_)⟩
  calc
    leftTrans (leftTrans (bComb * a) iComb) x = bComb * a * iComb * x := rfl
    _ = a * (iComb * x) := bComb_mul_mul_mul a iComb x
    _ = leftTrans a x := by rw [iComb_mul, leftTrans_apply]

/-- Bijectivity of $\varphi \colon \mathcal{L} \to \mathcal{L}$ on any finite
$\mathbf{BI}$-algebra. -/
private lemma leftTransEvalI_bijective (A : Type*) [BIAlgebra A] [Finite A] :
    Function.Bijective (leftTransEvalI A) :=
  (leftTransEvalI_surjective A).bijective_of_finite

/-- In any finite $\mathbf{BI}$-algebra, left multiplication by `bComb` is the identity
($B x = x$). -/
theorem bComb_mul_of_finite_biAlgebra {A : Type*} [BIAlgebra A] [Finite A] (x : A) :
    (bComb : A) * x = x := by
  have hinj := (leftTransEvalI_bijective A).1
  let fB : Set.range (leftTrans (A := A)) := ⟨leftTrans bComb, bComb, rfl⟩
  let fI : Set.range (leftTrans (A := A)) := ⟨leftTrans iComb, iComb, rfl⟩
  have hsq : leftTransEvalI A (leftTransEvalI A fB) =
      leftTransEvalI A (leftTransEvalI A fI) := by
    apply Subtype.ext
    funext y
    calc
      (bComb : A) * iComb * iComb * y = iComb * (iComb * y) := bComb_mul_mul_mul iComb iComb y
      _ = y := by rw [iComb_mul, iComb_mul]
      _ = (iComb : A) * iComb * iComb * y := by simp
  have heq : leftTrans (bComb : A) = leftTrans (iComb : A) :=
    congrArg Subtype.val (hinj (hinj hsq))
  exact (congrFun heq x).trans (iComb_mul x)

/-- In any finite $\mathbf{BI}$-algebra, the distinguished element `bComb` is a left unit. -/
theorem isLeftUnit_bComb_of_finite_biAlgebra {A : Type*} [BIAlgebra A] [Finite A] :
    IsLeftUnit (bComb : A) :=
  bComb_mul_of_finite_biAlgebra

/-- In any finite $\mathbf{BI}$-algebra, the distinguished element `bComb` is an
$\mathbf{I}$-element. -/
theorem isIElement_bComb_of_finite_biAlgebra {A : Type*} [BIAlgebra A] [Finite A] :
    IsIElement (bComb : A) :=
  bComb_mul_of_finite_biAlgebra

/-- In any finite $\mathbf{BI}$-algebra, the left translation by `bComb` equals the identity map.
-/
theorem leftTrans_bComb_of_finite_biAlgebra {A : Type*} [BIAlgebra A] [Finite A] :
    leftTrans (bComb : A) = id :=
  funext bComb_mul_of_finite_biAlgebra

/-- Binary application in any finite $\mathbf{BI}$-algebra is associative:
$(x y) z = ((B x) y) z = x (y z)$. -/
theorem mul_assoc_of_finite_biAlgebra {A : Type*} [BIAlgebra A] [Finite A] (x y z : A) :
    x * y * z = x * (y * z) :=
  calc
    x * y * z = (bComb * x) * y * z := by rw [bComb_mul_of_finite_biAlgebra x]
    _ = x * (y * z) := bComb_mul_mul_mul x y z

/-- The semigroup structure underlying any finite $\mathbf{BI}$-algebra, sharing its binary
multiplication `*`. -/
@[instance_reducible]
def semigroupOfFiniteBIAlgebra (A : Type*) [BIAlgebra A] [Finite A] : Semigroup A where
  mul_assoc := mul_assoc_of_finite_biAlgebra

/-- Every finite $\mathbf{BI}$-algebra has associative multiplication and `bComb` and `iComb` as
left units. -/
theorem finite_biAlgebra_semigroup_and_leftUnits (A : Type*) [BIAlgebra A] [Finite A] :
    (∀ x y z : A, x * y * z = x * (y * z)) ∧ IsLeftUnit (bComb : A) ∧ IsLeftUnit (iComb : A) :=
  ⟨mul_assoc_of_finite_biAlgebra, isLeftUnit_bComb_of_finite_biAlgebra, isLeftUnit_iComb⟩

/-- Every left unit $B$ of a semigroup is a $\mathbf{B}$-element:
$((B x) y) z = (x y) z = x (y z)$. -/
theorem isBElement_of_semigroup_leftUnit {A : Type*} [Semigroup A] {B : A} (hB : IsLeftUnit B) :
    IsBElement B :=
  fun x y z ↦ by rw [hB x, mul_assoc]

/-- Any semigroup equipped with two (not necessarily distinct) left units $B$ and $I$ forms a
$\mathbf{BI}$-algebra. -/
@[instance_reducible]
def biAlgebraOfSemigroupLeftUnits {A : Type*} [Semigroup A] (B I : A) (hB : IsLeftUnit B)
    (hI : IsLeftUnit I) : BIAlgebra A where
  bComb := B
  mul_bComb := isBElement_of_semigroup_leftUnit hB
  iComb := I
  mul_iComb := hI

/-- The distinguished `bComb` of `biAlgebraOfSemigroupLeftUnits B I hB hI` is `B`. -/
theorem bComb_biAlgebraOfSemigroupLeftUnits {A : Type*} [Semigroup A] (B I : A)
    (hB : IsLeftUnit B) (hI : IsLeftUnit I) :
    @bComb A (biAlgebraOfSemigroupLeftUnits B I hB hI).toBAlgebra = B := rfl

/-- The distinguished `iComb` of `biAlgebraOfSemigroupLeftUnits B I hB hI` is `I`. -/
theorem iComb_biAlgebraOfSemigroupLeftUnits {A : Type*} [Semigroup A] (B I : A)
    (hB : IsLeftUnit B) (hI : IsLeftUnit I) :
    @iComb A (biAlgebraOfSemigroupLeftUnits B I hB hI) = I := rfl

/-- On a finite magma $A$, two elements $B, I \in A$ form $\mathbf{B}$- and $\mathbf{I}$-elements
if and only if multiplication on $A$ is associative and both $B$ and $I$ are left units. -/
theorem isBElement_and_isIElement_iff_of_finite {A : Type*} [Mul A] [Finite A] {B I : A} :
    IsBElement B ∧ IsIElement I ↔
      (∀ x y z : A, x * y * z = x * (y * z)) ∧ IsLeftUnit B ∧ IsLeftUnit I := by
  refine ⟨fun ⟨hB, hI⟩ ↦ ?_, fun ⟨hAssoc, hB, hI⟩ ↦ ?_⟩
  · let _ : BIAlgebra A := { bComb := B, mul_bComb := hB, iComb := I, mul_iComb := hI }
    exact finite_biAlgebra_semigroup_and_leftUnits A
  · let _ : Semigroup A := { mul_assoc := hAssoc }
    exact ⟨isBElement_of_semigroup_leftUnit hB, hI⟩

end FiniteBIAlgebras

/-! ### Finite $\mathbf{BMI}$-algebras as idempotent semigroups (bands) -/

section FiniteBMIAlgebras

/-- Every element of a finite $\mathbf{BMI}$-algebra is idempotent:
$x x = M x = M (I x) = (M I) x = (I I) x = x$. -/
theorem mul_self_of_finite_bmiAlgebra {A : Type*} [BMIAlgebra A] [Finite A] (x : A) :
    x * x = x :=
  calc
    x * x = (mComb : A) * x := (mComb_mul x).symm
    _ = mComb * (iComb * x) := by rw [iComb_mul]
    _ = mComb * iComb * x := (mul_assoc_of_finite_biAlgebra mComb iComb x).symm
    _ = (iComb : A) * iComb * x := by rw [mComb_mul]
    _ = x := by rw [iComb_mul, iComb_mul]

/-- In any finite $\mathbf{BMI}$-algebra, left multiplication by `mComb` is the identity
($M x = x$). -/
theorem mComb_mul_of_finite_bmiAlgebra {A : Type*} [BMIAlgebra A] [Finite A] (x : A) :
    (mComb : A) * x = x :=
  (mComb_mul x).trans (mul_self_of_finite_bmiAlgebra x)

/-- In any finite $\mathbf{BMI}$-algebra, the distinguished element `mComb` is a left unit. -/
theorem isLeftUnit_mComb_of_finite_bmiAlgebra {A : Type*} [BMIAlgebra A] [Finite A] :
    IsLeftUnit (mComb : A) :=
  mComb_mul_of_finite_bmiAlgebra

/-- In any finite $\mathbf{BMI}$-algebra, the distinguished element `mComb` is an
$\mathbf{I}$-element. -/
theorem isIElement_mComb_of_finite_bmiAlgebra {A : Type*} [BMIAlgebra A] [Finite A] :
    IsIElement (mComb : A) :=
  mComb_mul_of_finite_bmiAlgebra

/-- In any finite $\mathbf{BMI}$-algebra, the left translation by `mComb` equals the identity map.
-/
theorem leftTrans_mComb_of_finite_bmiAlgebra {A : Type*} [BMIAlgebra A] [Finite A] :
    leftTrans (mComb : A) = id :=
  funext mComb_mul_of_finite_bmiAlgebra

/-- Equipped with `semigroupOfFiniteBIAlgebra A`, every finite $\mathbf{BMI}$-algebra is a band
(`Semigroup.IsBand`). -/
theorem isBand_of_finite_bmiAlgebra (A : Type*) [BMIAlgebra A] [Finite A] :
    (let _ := semigroupOfFiniteBIAlgebra A; Semigroup.IsBand A) :=
  mul_self_of_finite_bmiAlgebra

/-- Every finite $\mathbf{BMI}$-algebra is an idempotent semigroup (`Semigroup.IsBand`) whose
distinguished elements `bComb`, `mComb`, and `iComb` are left units. -/
theorem finite_bmiAlgebra_isBand_and_leftUnits (A : Type*) [BMIAlgebra A] [Finite A] :
    (let _ := semigroupOfFiniteBIAlgebra A; Semigroup.IsBand A) ∧
      IsLeftUnit (bComb : A) ∧ IsLeftUnit (mComb : A) ∧ IsLeftUnit (iComb : A) :=
  ⟨isBand_of_finite_bmiAlgebra A, isLeftUnit_bComb_of_finite_biAlgebra,
    isLeftUnit_mComb_of_finite_bmiAlgebra, isLeftUnit_iComb⟩

/-- Every left unit $M$ of an idempotent semigroup (`Semigroup.IsBand`) is an
$\mathbf{M}$-element: $M x = x = x x$. -/
theorem isMElement_of_isBand_leftUnit {A : Type*} [Semigroup A] (hIdem : Semigroup.IsBand A)
    {M : A} (hM : IsLeftUnit M) : IsMElement M :=
  fun x ↦ (hM x).trans (hIdem x).symm

/-- Any idempotent semigroup (`Semigroup.IsBand`) equipped with three (not necessarily distinct)
left units $B$, $M$, and $I$ forms a $\mathbf{BMI}$-algebra. -/
@[instance_reducible]
def bmiAlgebraOfIdempotentSemigroupLeftUnits {A : Type*} [Semigroup A]
    (hIdem : Semigroup.IsBand A) (B M I : A) (hB : IsLeftUnit B) (hM : IsLeftUnit M)
    (hI : IsLeftUnit I) : BMIAlgebra A :=
  { biAlgebraOfSemigroupLeftUnits B I hB hI with
    mComb := M
    mul_mComb := isMElement_of_isBand_leftUnit hIdem hM }

/-- The distinguished `bComb` of `bmiAlgebraOfIdempotentSemigroupLeftUnits` is `B`. -/
theorem bComb_bmiAlgebraOfIdempotentSemigroupLeftUnits {A : Type*} [Semigroup A]
    (hIdem : Semigroup.IsBand A) (B M I : A) (hB : IsLeftUnit B) (hM : IsLeftUnit M)
    (hI : IsLeftUnit I) :
    @bComb A (bmiAlgebraOfIdempotentSemigroupLeftUnits hIdem B M I hB hM hI).toBAlgebra = B := rfl

/-- The distinguished `mComb` of `bmiAlgebraOfIdempotentSemigroupLeftUnits` is `M`. -/
theorem mComb_bmiAlgebraOfIdempotentSemigroupLeftUnits {A : Type*} [Semigroup A]
    (hIdem : Semigroup.IsBand A) (B M I : A) (hB : IsLeftUnit B) (hM : IsLeftUnit M)
    (hI : IsLeftUnit I) :
    @mComb A (bmiAlgebraOfIdempotentSemigroupLeftUnits hIdem B M I hB hM hI).toBMAlgebra = M := rfl

/-- The distinguished `iComb` of `bmiAlgebraOfIdempotentSemigroupLeftUnits` is `I`. -/
theorem iComb_bmiAlgebraOfIdempotentSemigroupLeftUnits {A : Type*} [Semigroup A]
    (hIdem : Semigroup.IsBand A) (B M I : A) (hB : IsLeftUnit B) (hM : IsLeftUnit M)
    (hI : IsLeftUnit I) :
    @iComb A (bmiAlgebraOfIdempotentSemigroupLeftUnits hIdem B M I hB hM hI).toBIAlgebra = I := rfl

/-- On a finite magma $A$, three elements $B, M, I \in A$ form $\mathbf{B}$-, $\mathbf{M}$-, and
$\mathbf{I}$-elements if and only if multiplication on $A$ is associative and idempotent and $B$,
$M$, and $I$ are all left units. -/
theorem isBElement_and_isMElement_and_isIElement_iff_of_finite {A : Type*} [Mul A] [Finite A]
    {B M I : A} :
    IsBElement B ∧ IsMElement M ∧ IsIElement I ↔
      (∀ x y z : A, x * y * z = x * (y * z)) ∧ (∀ x : A, x * x = x) ∧
        IsLeftUnit B ∧ IsLeftUnit M ∧ IsLeftUnit I := by
  refine ⟨fun ⟨hB, hM, hI⟩ ↦ ?_, fun ⟨hAssoc, hIdem, hB, hM, hI⟩ ↦ ?_⟩
  · let _ : BMIAlgebra A :=
      { bComb := B, mul_bComb := hB, mComb := M, mul_mComb := hM, iComb := I, mul_iComb := hI }
    exact ⟨mul_assoc_of_finite_biAlgebra, mul_self_of_finite_bmiAlgebra,
      isLeftUnit_bComb_of_finite_biAlgebra, isLeftUnit_mComb_of_finite_bmiAlgebra,
      isLeftUnit_iComb⟩
  · let _ : Semigroup A := { mul_assoc := hAssoc }
    have hBand : Semigroup.IsBand A := hIdem
    exact ⟨isBElement_of_semigroup_leftUnit hB, isMElement_of_isBand_leftUnit hBand hM, hI⟩

end FiniteBMIAlgebras

/-! ### $\mathbf{Y}$-elements and absence of finite separating invariants -/

section FiniteBMIYElements

/-- In any idempotent semigroup (`Semigroup.IsBand`), every left unit $y$ is a
$\mathbf{Y}$-element: $y x = x = x x = x (y x)$. -/
theorem isYElement_of_isBand_of_isLeftUnit {A : Type*} [Semigroup A] (hIdem : Semigroup.IsBand A)
    {y : A} (hy : IsLeftUnit y) : IsYElement y :=
  fun x ↦ by rw [hy x, hIdem x]

/-- In any finite $\mathbf{BMI}$-algebra, every left unit is a $\mathbf{Y}$-element. -/
theorem isYElement_of_finite_bmiAlgebra_of_isLeftUnit {A : Type*} [BMIAlgebra A] [Finite A]
    {y : A} (hy : IsLeftUnit y) : IsYElement y :=
  let _ := semigroupOfFiniteBIAlgebra A
  isYElement_of_isBand_of_isLeftUnit (isBand_of_finite_bmiAlgebra A) hy

/-- In any finite $\mathbf{BMI}$-algebra, `bComb` is a $\mathbf{Y}$-element. -/
theorem isYElement_bComb_of_finite_bmiAlgebra {A : Type*} [BMIAlgebra A] [Finite A] :
    IsYElement (bComb : A) :=
  isYElement_of_finite_bmiAlgebra_of_isLeftUnit isLeftUnit_bComb_of_finite_biAlgebra

/-- In any finite $\mathbf{BMI}$-algebra, `mComb` is a $\mathbf{Y}$-element. -/
theorem isYElement_mComb_of_finite_bmiAlgebra {A : Type*} [BMIAlgebra A] [Finite A] :
    IsYElement (mComb : A) :=
  isYElement_of_finite_bmiAlgebra_of_isLeftUnit isLeftUnit_mComb_of_finite_bmiAlgebra

/-- In any finite $\mathbf{BMI}$-algebra, `iComb` is a $\mathbf{Y}$-element. -/
theorem isYElement_iComb_of_finite_bmiAlgebra {A : Type*} [BMIAlgebra A] [Finite A] :
    IsYElement (iComb : A) :=
  isYElement_of_finite_bmiAlgebra_of_isLeftUnit isLeftUnit_iComb

/-- Every finite $\mathbf{BMI}$-algebra possesses a $\mathbf{Y}$-element. -/
theorem hasYElement_of_finite_bmiAlgebra (A : Type*) [BMIAlgebra A] [Finite A] :
    HasYElement A :=
  ⟨iComb, isYElement_iComb_of_finite_bmiAlgebra⟩

/-- Every closed $\mathbf{BMI}$-term `Y : BMITerm Empty` interprets to a left unit in any finite
$\mathbf{BMI}$-algebra. -/
theorem isLeftUnit_interp_of_finite_bmiAlgebra {A : Type*} [BMIAlgebra A] [Finite A]
    (Y : BMITerm Empty) : IsLeftUnit (Y.interp A) := by
  let _ := semigroupOfFiniteBIAlgebra A
  induction Y with
  | var e => exact e.elim
  | bConst => exact isLeftUnit_bComb_of_finite_biAlgebra
  | mConst => exact isLeftUnit_mComb_of_finite_bmiAlgebra
  | iConst => exact isLeftUnit_iComb
  | app u v ihu ihv =>
    rw [BMITerm.app_eq_mul, BMITerm.interp_mul]
    exact ihu.mul ihv

/-- Every closed $\mathbf{BMI}$-term `Y : BMITerm Empty` interprets to a $\mathbf{Y}$-element in
any finite $\mathbf{BMI}$-algebra. -/
theorem isYElement_interp_of_finite_bmiAlgebra {A : Type*} [BMIAlgebra A] [Finite A]
    (Y : BMITerm Empty) : IsYElement (Y.interp A) :=
  isYElement_of_finite_bmiAlgebra_of_isLeftUnit (isLeftUnit_interp_of_finite_bmiAlgebra Y)

/-- Any $\mathbf{BMI}$-algebra homomorphism out of `BMIQuot V` maps the equivalence class of an
embedded closed term `t.castEmpty` to `t.interp A`. -/
@[simp, grind =]
theorem BMIHom.map_mk_castEmpty {V A : Type*} [BMIAlgebra A] (f : BMIHom (BMIQuot V) A)
    (t : BMITerm Empty) : f (BMIQuot.mk t.castEmpty) = t.interp A := by
  have hmk : BMIQuot.mk (t.castEmpty : BMITerm V) = t.interp (BMIQuot V) := by
    rw [← BMIQuot.eval_mk_var t.castEmpty, BMITerm.eval_castEmpty]
  rw [hmk, BMITerm.map_interp]

/-- For every finite $\mathbf{BMI}$-algebra $A$, homomorphism
$f \colon \mathcal{T}_{\mathbf{BMI}}(V) / {=_w} \to A$, closed term $Y$, and term $u$, the images
$f([Y u])$ and $f([u (Y u)])$ are equal. -/
theorem map_mk_castEmpty_mul_eq_of_finite_bmiAlgebra {V A : Type*} [BMIAlgebra A] [Finite A]
    (f : BMIHom (BMIQuot V) A) (Y : BMITerm Empty) (u : BMITerm V) :
    f (BMIQuot.mk (Y.castEmpty * u)) = f (BMIQuot.mk (u * (Y.castEmpty * u))) := by
  simp only [BMIQuot.mk_mul, map_mul, BMIHom.map_mk_castEmpty]
  exact isYElement_interp_of_finite_bmiAlgebra Y (f (BMIQuot.mk u))

/-- Every homomorphism $f \colon \mathcal{T}_{\mathbf{BMI}}(V) / {=_w} \to A$ into a finite
$\mathbf{BMI}$-algebra admits a closed $\mathbf{BMI}$-term $Y$ satisfying $f([Y x]) = f([x (Y x)])$
for every variable $x \in V$. -/
theorem exists_closed_bmiterm_eq_of_finite_bmiHom {V A : Type*} [BMIAlgebra A] [Finite A]
    (f : BMIHom (BMIQuot V) A) :
    ∃ Y : BMITerm Empty, ∀ x : V,
      f (BMIQuot.mk (Y.castEmpty * .var x)) =
        f (BMIQuot.mk (.var x * (Y.castEmpty * .var x))) :=
  ⟨.iConst, fun x ↦ map_mk_castEmpty_mul_eq_of_finite_bmiAlgebra f .iConst (.var x)⟩

/-- Given any variable symbol $x \in V$, there is no pair $(A, f)$ of a finite
$\mathbf{BMI}$-algebra $A$ and a homomorphism
$f \colon \mathcal{T}_{\mathbf{BMI}}(V) / {=_w} \to A$ satisfying $f([Y x]) \neq f([x (Y x)])$ for
all closed terms $Y$. -/
theorem not_exists_finite_bmiAlgebra_separating_fpc.{u} {V : Type*} (x : V) :
    ¬ ∃ (A : Type u) (_ : BMIAlgebra A) (_ : Finite A) (f : BMIHom (BMIQuot V) A),
      ∀ Y : BMITerm Empty,
        f (BMIQuot.mk (Y.castEmpty * .var x)) ≠
          f (BMIQuot.mk (.var x * (Y.castEmpty * .var x))) := by
  rintro ⟨A, _, _, f, hf⟩
  exact hf .iConst (map_mk_castEmpty_mul_eq_of_finite_bmiAlgebra f .iConst (.var x))

/-- Over any nonempty variable alphabet $V$, there is no pair $(A, f)$ of a finite
$\mathbf{BMI}$-algebra $A$ and a homomorphism
$f \colon \mathcal{T}_{\mathbf{BMI}}(V) / {=_w} \to A$ satisfying $f([Y x]) \neq f([x (Y x)])$ for
all closed terms $Y$ and variables $x \in V$. -/
theorem no_finite_bmi_separating_invariant.{u} (V : Type*) [Nonempty V] :
    ¬ ∃ (A : Type u) (_ : BMIAlgebra A) (_ : Finite A) (f : BMIHom (BMIQuot V) A),
      ∀ (Y : BMITerm Empty) (x : V),
        f (BMIQuot.mk (Y.castEmpty * .var x)) ≠
          f (BMIQuot.mk (.var x * (Y.castEmpty * .var x))) := by
  let ⟨x⟩ := ‹Nonempty V›
  rintro ⟨A, hBMI, hFin, f, hf⟩
  exact not_exists_finite_bmiAlgebra_separating_fpc x ⟨A, hBMI, hFin, f, fun Y ↦ hf Y x⟩

end FiniteBMIYElements

/-! ### Concrete non-degenerate finite $\mathbf{BMI}$-algebras -/

section ConcreteExamples

/-- Every right-zero semigroup `Semigroup.RightZeroSemigroup α` is a band (`Semigroup.IsBand`). -/
theorem isBand_rightZeroSemigroup (α : Type*) :
    Semigroup.IsBand (Semigroup.RightZeroSemigroup α) :=
  (Semigroup.RightZeroSemigroup.isRightZeroSemigroup α).isRectangularBand.isBand

/-- Every element of a right-zero semigroup `Semigroup.RightZeroSemigroup α` is a left unit. -/
theorem isLeftUnit_rightZeroSemigroup {α : Type*} (e : Semigroup.RightZeroSemigroup α) :
    IsLeftUnit e :=
  Semigroup.RightZeroSemigroup.mul_eq e

/-- Canonical $\mathbf{BMI}$-algebra structure on `Semigroup.RightZeroSemigroup α` with
arbitrarily chosen combinator elements `b`, `m`, `i`. -/
@[instance_reducible]
def bmiAlgebraRightZero {α : Type*} (b m i : α) :
    BMIAlgebra (Semigroup.RightZeroSemigroup α) :=
  bmiAlgebraOfIdempotentSemigroupLeftUnits (isBand_rightZeroSemigroup α) ⟨b⟩ ⟨m⟩ ⟨i⟩
    (isLeftUnit_rightZeroSemigroup ⟨b⟩) (isLeftUnit_rightZeroSemigroup ⟨m⟩)
    (isLeftUnit_rightZeroSemigroup ⟨i⟩)

/-- The distinguished `bComb` of `bmiAlgebraRightZero b m i` is `⟨b⟩`. -/
theorem bComb_bmiAlgebraRightZero {α : Type*} (b m i : α) :
    @bComb (Semigroup.RightZeroSemigroup α) (bmiAlgebraRightZero b m i).toBAlgebra = ⟨b⟩ := rfl

/-- The distinguished `mComb` of `bmiAlgebraRightZero b m i` is `⟨m⟩`. -/
theorem mComb_bmiAlgebraRightZero {α : Type*} (b m i : α) :
    @mComb (Semigroup.RightZeroSemigroup α) (bmiAlgebraRightZero b m i).toBMAlgebra = ⟨m⟩ := rfl

/-- The distinguished `iComb` of `bmiAlgebraRightZero b m i` is `⟨i⟩`. -/
theorem iComb_bmiAlgebraRightZero {α : Type*} (b m i : α) :
    @iComb (Semigroup.RightZeroSemigroup α) (bmiAlgebraRightZero b m i).toBIAlgebra = ⟨i⟩ := rfl

/-- Non-vacuity witness: there exists a finite, nontrivial, non-commutative $\mathbf{BMI}$-algebra
whose distinguished combinators `bComb`, `mComb`, and `iComb` are pairwise distinct and which also
contains elements that are neither left units nor $\mathbf{Y}$-elements. -/
theorem exists_nontrivial_finite_bmiAlgebra :
    ∃ (A : Type) (_ : BMIAlgebra A) (_ : Finite A) (_ : Nontrivial A),
      (bComb : A) ≠ mComb ∧ (bComb : A) ≠ iComb ∧ (mComb : A) ≠ iComb ∧
        (∃ x y : A, x * y ≠ y * x) ∧ (∃ z : A, ¬ IsLeftUnit z ∧ ¬ IsYElement z) := by
  let R := Semigroup.RightZeroSemigroup (Fin 3)
  let L := WithOne (Semigroup.LeftZeroSemigroup Bool)
  let _ : BMIAlgebra R := bmiAlgebraRightZero 0 1 2
  have _ : Finite L := inferInstanceAs (Finite (Option (Semigroup.LeftZeroSemigroup Bool)))
  have hBandL : Semigroup.IsBand L := WithOne.forall.mpr
    ⟨rfl, fun a ↦ (WithOne.coe_mul a a).symm.trans
      (congrArg WithOne.coe (Semigroup.LeftZeroSemigroup.mul_eq a a))⟩
  have hUnitL : IsLeftUnit (1 : L) := one_mul
  let _ : BMIAlgebra L :=
    bmiAlgebraOfIdempotentSemigroupLeftUnits hBandL 1 1 1 hUnitL hUnitL hUnitL
  refine ⟨R × L, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h01 : (⟨0⟩ : R) = ⟨1⟩ := congrArg Prod.fst h
    exact absurd (congrArg Semigroup.RightZeroSemigroup.val h01) (by decide)
  · intro h
    have h02 : (⟨0⟩ : R) = ⟨2⟩ := congrArg Prod.fst h
    exact absurd (congrArg Semigroup.RightZeroSemigroup.val h02) (by decide)
  · intro h
    have h12 : (⟨1⟩ : R) = ⟨2⟩ := congrArg Prod.fst h
    exact absurd (congrArg Semigroup.RightZeroSemigroup.val h12) (by decide)
  · refine ⟨(⟨0⟩, 1), (⟨1⟩, 1), fun h ↦ ?_⟩
    have h10 : (⟨1⟩ : R) = ⟨0⟩ := congrArg Prod.fst h
    exact absurd (congrArg Semigroup.RightZeroSemigroup.val h10) (by decide)
  · refine ⟨(⟨0⟩, WithOne.coe ⟨false⟩), fun hu ↦ ?_, fun hy ↦ ?_⟩
    · have h1 := congrArg Prod.snd (hu (⟨0⟩, 1))
      exact WithOne.coe_ne_one h1
    · have h2 := congrArg Prod.snd (hy (⟨0⟩, WithOne.coe ⟨true⟩))
      change WithOne.coe (⟨false⟩ : Semigroup.LeftZeroSemigroup Bool) =
        WithOne.coe (⟨true⟩ : Semigroup.LeftZeroSemigroup Bool) at h2
      have hft : (⟨false⟩ : Semigroup.LeftZeroSemigroup Bool) = ⟨true⟩ :=
        WithOne.coe_inj.mp h2
      exact absurd (congrArg Semigroup.LeftZeroSemigroup.val hft) (by decide)

end ConcreteExamples

end CombinatoryLogic
