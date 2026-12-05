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

public import PaperLib.ModelTheory.UniversalAlgebra.Variety
public import Papers.arxiv_2610_37108.FiniteBM
public import Papers.arxiv_2610_37108.InfiniteBMI

/-!
# Failure of Finite Generation for the Variety of $\mathbf{BM}$-Algebras

This module formalizes the universal-algebraic corollary concluding Section 4 of Takuma Imamura,
*Finite $\mathbf{BM}$--algebras and fixed-point combinators*: the equational variety of
$\mathbf{BM}$-algebras is not generated (under direct products, subalgebras, and homomorphic images)
by the class of finite $\mathbf{BM}$-algebras.

1. **First-order algebraic language and equational variety of $\mathbf{BM}$-algebras**:
   We define the algebraic first-order language `CombinatoryLogic.bmLanguage` (`BMConstSym.bSym`,
   `BMConstSym.mSym`, and one binary application symbol), equip every `BMAlgebra` with its canonical
   structure `CombinatoryLogic.bmStructure` and bundled object `CombinatoryLogic.bmBundled`,
   translate `BMTerm V` to `bmLanguage.Term V` via `CombinatoryLogic.BMTerm.toFOLTerm`
   (`CombinatoryLogic.realize_toFOLTerm`), establish `CombinatoryLogic.BMHom.folHomEquiv`, and
   characterize `CombinatoryLogic.bmVariety` and `CombinatoryLogic.finiteBMClass`
   (`CombinatoryLogic.mem_bmVariety_iff`, `CombinatoryLogic.mem_finiteBMClass_iff`,
   `CombinatoryLogic.bmBundled_threeElemBMMagma_mem_finiteBMClass`).

2. **Equational separation via Statman's combinator and failure of `HSP` finite generation**:
   We formulate $T x = x (T x)$ for
   $T = \mathbf{B}\mathbf{M}(\mathbf{B}(\mathbf{B}\mathbf{M})\mathbf{B})$
   as `CombinatoryLogic.statmanFixedPointFinEquation`, prove that it holds across `finiteBMClass`
   (`CombinatoryLogic.statmanFixedPointFinEquation_mem_finEquationalTheory_finiteBMClass`) and
   `classHSP finiteBMClass`
   (`CombinatoryLogic.satisfiesEquation_statmanFixedPointFinEquation_of_mem_classHSP`), and refute
   it on $\mathcal{A}_{\mathbf{BMI}}$ (`CombinatoryLogic.ABMI.eval_statmanCombinator_mul_var_ne`,
   `CombinatoryLogic.not_satisfiesEquation_statmanFixedPointFinEquation_ulift_abmi`), deducing via
   Birkhoff's variety theorem
   (`FirstOrder.Language.modelsFinEquations_finEquationalTheory_eq_classHSP`)
   both `CombinatoryLogic.classHSP_finiteBMClass_ssubset_bmVariety`
   (`CombinatoryLogic.bmVariety_ne_classHSP_finiteBMClass`) and
   `CombinatoryLogic.finEquationalTheory_bmVariety_ssubset_finiteBMClass`.

3. **Direct subalgebra and inductive `HSP`-generation characterization on `BMAlgebra`**:
   We define `CombinatoryLogic.BMSubalgebra` (`SetLike`, induced `BMAlgebra`, `subtypeHom`,
   `CombinatoryLogic.BMHom.range`, and `CombinatoryLogic.ThreeElemBMMagma.twoElemSubalgebra`) and
   `CombinatoryLogic.IsGeneratedByFiniteBM`, proving equivalence with `classHSP finiteBMClass`
   (`CombinatoryLogic.isGeneratedByFiniteBM_iff_mem_classHSP`), existence of $\mathbf{Y}$-elements
   (`CombinatoryLogic.hasYElement_of_isGeneratedByFiniteBM`), and non-generation of
   $\mathcal{A}_{\mathbf{BMI}}$ (`CombinatoryLogic.not_isGeneratedByFiniteBM_abmi`,
   `CombinatoryLogic.exists_bmAlgebra_not_isGeneratedByFiniteBM`).

## Main declarations

- `CombinatoryLogic.BMConstSym`, `CombinatoryLogic.bmLanguage`,
  `CombinatoryLogic.instIsAlgebraicBMLanguage`, `CombinatoryLogic.bmStructure`,
  `CombinatoryLogic.bmBundled`, `CombinatoryLogic.BMTerm.toFOLTerm`,
  `CombinatoryLogic.realize_toFOLTerm`, `CombinatoryLogic.BMHom.folHomEquiv`: algebraic language,
  canonical structures, term translation, and homomorphism equivalence for $\mathbf{BM}$-algebras.
- `CombinatoryLogic.bmAxiomB`, `CombinatoryLogic.bmAxiomM`, `CombinatoryLogic.bmFinEquations`,
  `CombinatoryLogic.bmVariety`, `CombinatoryLogic.finiteBMClass`,
  `CombinatoryLogic.isEquationalVariety_bmVariety`, `CombinatoryLogic.mem_bmVariety_iff`,
  `CombinatoryLogic.mem_finiteBMClass_iff`,
  `CombinatoryLogic.bmBundled_threeElemBMMagma_mem_finiteBMClass`: defining equations, equational
  variety, and finite subclass of $\mathbf{BM}$-algebras.
- `CombinatoryLogic.statmanFixedPointLHS`, `CombinatoryLogic.statmanFixedPointRHS`,
  `CombinatoryLogic.statmanFixedPointFinEquation`,
  `CombinatoryLogic.satisfiesEquation_statmanFixedPointFinEquation_iff`,
  `CombinatoryLogic.statmanFixedPointFinEquation_mem_finEquationalTheory_finiteBMClass`,
  `CombinatoryLogic.satisfiesEquation_statmanFixedPointFinEquation_of_mem_classHSP`,
  `CombinatoryLogic.hasYElement_of_mem_classHSP`: satisfaction of $T x = x (T x)$ across
  `finiteBMClass` and its `HSP`-closure.
- `CombinatoryLogic.ABMI.eval_statmanCombinator_mul_var_ne`,
  `CombinatoryLogic.ABMI.not_isYElement_interp_statmanCombinator`,
  `CombinatoryLogic.bmBundled_abmi_notMem_classHSP_finiteBMClass`,
  `CombinatoryLogic.bmBundled_ulift_abmi_notMem_classHSP_finiteBMClass`,
  `CombinatoryLogic.classHSP_finiteBMClass_ssubset_bmVariety`,
  `CombinatoryLogic.bmVariety_ne_classHSP_finiteBMClass`,
  `CombinatoryLogic.finEquationalTheory_bmVariety_ssubset_finiteBMClass`: refutation of
  $T x = x (T x)$ on $\mathcal{A}_{\mathbf{BMI}}$ and failure of `HSP` finite generation.
- `CombinatoryLogic.BMSubalgebra`, `CombinatoryLogic.BMHom.range`,
  `CombinatoryLogic.ThreeElemBMMagma.twoElemSubalgebra`, `CombinatoryLogic.IsGeneratedByFiniteBM`,
  `CombinatoryLogic.isGeneratedByFiniteBM_iff_mem_classHSP`,
  `CombinatoryLogic.hasYElement_of_isGeneratedByFiniteBM`,
  `CombinatoryLogic.not_isGeneratedByFiniteBM_abmi`,
  `CombinatoryLogic.exists_bmAlgebra_not_isGeneratedByFiniteBM`: direct subalgebra and inductive
  `HSP`-generation formulation on `BMAlgebra`.

## Source correspondence

Corresponds to `main.tex` (Section 4.4, lines 970–985):

- `\label{sec:finite-bm-algebras}` (final Corollary of Section 4.4, combining
  `\label{thm:ns-fpc-is-y}` and `\label{thm:infinite-bmi-wo-y}` via Birkhoff's variety theorem):
  `CombinatoryLogic.bmLanguage`, `CombinatoryLogic.bmVariety`, `CombinatoryLogic.finiteBMClass`,
  `CombinatoryLogic.isEquationalVariety_bmVariety`, `CombinatoryLogic.mem_bmVariety_iff`,
  `CombinatoryLogic.mem_finiteBMClass_iff`, `CombinatoryLogic.statmanFixedPointFinEquation`,
  `CombinatoryLogic.statmanFixedPointFinEquation_mem_finEquationalTheory_finiteBMClass`,
  `CombinatoryLogic.ABMI.eval_statmanCombinator_mul_var_ne`,
  `CombinatoryLogic.ABMI.not_isYElement_interp_statmanCombinator`,
  `CombinatoryLogic.bmBundled_abmi_notMem_classHSP_finiteBMClass`,
  `CombinatoryLogic.bmBundled_ulift_abmi_notMem_classHSP_finiteBMClass`,
  `CombinatoryLogic.modelsFinEquations_finEquationalTheory_finiteBMClass`,
  `CombinatoryLogic.classHSP_finiteBMClass_ssubset_bmVariety`,
  `CombinatoryLogic.bmVariety_ne_classHSP_finiteBMClass`,
  `CombinatoryLogic.finEquationalTheory_bmVariety_ssubset_finiteBMClass`,
  `CombinatoryLogic.BMSubalgebra`, `CombinatoryLogic.IsGeneratedByFiniteBM`,
  `CombinatoryLogic.isGeneratedByFiniteBM_iff_mem_classHSP`,
  `CombinatoryLogic.hasYElement_of_isGeneratedByFiniteBM`,
  `CombinatoryLogic.not_isGeneratedByFiniteBM_abmi`,
  `CombinatoryLogic.exists_bmAlgebra_not_isGeneratedByFiniteBM`.

## Formalization Notes

None.
-/

@[expose] public section

universe w

open CategoryTheory (Bundled)
open FirstOrder FirstOrder.Language

namespace CombinatoryLogic

/-! ### First-order algebraic language and equational variety of $\mathbf{BM}$-algebras -/

/-- Nullary constant symbols (`bSym` and `mSym`) of the first-order language of
$\mathbf{BM}$-algebras. -/
inductive BMConstSym : Type
  /-- Constant symbol representing the composition combinator $\mathbf{B}$. -/
  | bSym
  /-- Constant symbol representing the self-application combinator $\mathbf{M}$. -/
  | mSym
  deriving DecidableEq

/-- The purely algebraic first-order language $\mathcal{L}_{\mathbf{BM}}$ of
$\mathbf{BM}$-algebras, equipped with two nullary constant symbols (`BMConstSym.bSym`,
`BMConstSym.mSym`), one binary application symbol (`()`), and no relation symbols. -/
def bmLanguage : FirstOrder.Language.{0, 0} where
  Functions | 0 => BMConstSym | 2 => Unit | _ => Empty
  Relations _ := Empty
/-- Definitional unfolding of `bmLanguage`. -/
theorem bmLanguage_def :
    bmLanguage =
      { Functions := fun | 0 => BMConstSym | 2 => Unit | _ => Empty
        Relations := fun _ ↦ Empty } := rfl
/-- `bmLanguage` has no relation symbols and is therefore an algebraic first-order language. -/
instance instIsAlgebraicBMLanguage : bmLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)
/-- The constant symbol $\mathbf{B}$ typed in `bmLanguage.Constants`. -/
abbrev bmBSym : bmLanguage.Constants := BMConstSym.bSym
/-- The constant symbol $\mathbf{M}$ typed in `bmLanguage.Constants`. -/
abbrev bmMSym : bmLanguage.Constants := BMConstSym.mSym
/-- The binary application symbol typed in `bmLanguage.Functions 2`. -/
abbrev bmAppSym : bmLanguage.Functions 2 := ()

/-- Canonical `bmLanguage.Structure` induced by a `BMAlgebra` instance on `A`. -/
@[instance_reducible]
def bmStructure (A : Type*) [BMAlgebra A] : bmLanguage.Structure A where
  funMap {n} f xs :=
    match n, f with
    | 0, .bSym => bComb | 0, .mSym => mComb | 2, () => xs 0 * xs 1
    | 1, f => f.elim | _ + 3, f => f.elim
  RelMap r _ := r.elim
/-- Definitional unfolding of `bmStructure`. -/
theorem bmStructure_def (A : Type*) [BMAlgebra A] :
    bmStructure A =
      { funMap := fun {n} f xs ↦
          match n, f with
          | 0, .bSym => bComb | 0, .mSym => mComb | 2, () => xs 0 * xs 1
          | 1, f => f.elim | _ + 3, f => f.elim
        RelMap := fun r _ ↦ r.elim } := rfl

/-- Bundled `bmLanguage.Structure` associated to a $\mathbf{BM}$-algebra `A : Type w`. -/
def bmBundled (A : Type w) [BMAlgebra A] : Bundled.{w} bmLanguage.Structure :=
  ⟨A, bmStructure A⟩
/-- Definitional unfolding of `bmBundled`. -/
theorem bmBundled_def (A : Type w) [BMAlgebra A] : bmBundled A = ⟨A, bmStructure A⟩ := rfl
@[simp, grind =] theorem coe_bmBundled (A : Type w) [BMAlgebra A] :
    (bmBundled A : Type w) = A := rfl
@[simp, grind =] theorem str_bmBundled (A : Type w) [BMAlgebra A] :
    (bmBundled A).str = bmStructure A := rfl

/-- Translate a syntactic $\mathbf{BM}$-term `t : BMTerm V` into `bmLanguage.Term V`. -/
def BMTerm.toFOLTerm {V : Type*} : BMTerm V → bmLanguage.Term V
  | .var x => .var x
  | .bConst => Constants.term bmBSym
  | .mConst => Constants.term bmMSym
  | .app u v => Functions.apply₂ bmAppSym u.toFOLTerm v.toFOLTerm
@[simp, grind =] theorem BMTerm.toFOLTerm_var {V : Type*} (x : V) :
    (BMTerm.var x).toFOLTerm = Term.var x := rfl
@[simp, grind =] theorem BMTerm.toFOLTerm_bConst {V : Type*} :
    (BMTerm.bConst : BMTerm V).toFOLTerm = Constants.term bmBSym := rfl
@[simp, grind =] theorem BMTerm.toFOLTerm_mConst {V : Type*} :
    (BMTerm.mConst : BMTerm V).toFOLTerm = Constants.term bmMSym := rfl
@[simp, grind =] theorem BMTerm.toFOLTerm_mul {V : Type*} (u v : BMTerm V) :
    (u * v).toFOLTerm = Functions.apply₂ bmAppSym u.toFOLTerm v.toFOLTerm := rfl

/-- Realizing `t.toFOLTerm` in `bmStructure A` under `val : V → A` coincides with `t.eval val`. -/
@[simp, grind =]
theorem realize_toFOLTerm {V A : Type*} [BMAlgebra A] (val : V → A) (t : BMTerm V) :
    @Term.realize bmLanguage A (bmStructure A) V val t.toFOLTerm = t.eval val := by
  let _ : bmLanguage.Structure A := bmStructure A
  induction t with
  | var _ | bConst | mConst => rfl
  | app u v ihu ihv =>
    change (Functions.apply₂ bmAppSym u.toFOLTerm v.toFOLTerm).realize val =
      u.eval val * v.eval val
    rw [Term.realize_functions_apply₂, ihu, ihv]; rfl

namespace BMHom

section FOLMap
attribute [local instance] bmStructure
variable {A B : Type*} [BMAlgebra A] [BMAlgebra B]

/-- Turn a `BMHom A B` into a first-order `bmLanguage`-homomorphism with respect to `bmStructure`.
-/
def toFOLHom (f : BMHom A B) : A →[bmLanguage] B where
  toFun := f
  map_fun' {n} fn xs :=
    match n, fn with
    | 0, .bSym => f.map_bComb | 0, .mSym => f.map_mComb | 2, () => map_mul f (xs 0) (xs 1)
    | 1, fn => fn.elim | _ + 3, fn => fn.elim
  map_rel' {_} r := r.elim
/-- Definitional unfolding of `BMHom.toFOLHom`. -/
theorem toFOLHom_def (f : BMHom A B) :
    f.toFOLHom =
      { toFun := f
        map_fun' := fun {n} fn xs ↦
          match n, fn with
          | 0, .bSym => f.map_bComb | 0, .mSym => f.map_mComb | 2, () => map_mul f (xs 0) (xs 1)
          | 1, fn => fn.elim | _ + 3, fn => fn.elim
        map_rel' := fun {_} r ↦ r.elim } := rfl
@[simp] theorem coe_toFOLHom (f : BMHom A B) : ⇑f.toFOLHom = ⇑f := rfl

/-- Turn a first-order `bmLanguage`-homomorphism between `bmStructure A` and `bmStructure B` into a
`BMHom A B`. -/
def ofFOLHom (f : A →[bmLanguage] B) : BMHom A B where
  toFun := f
  map_mul' x y := f.map_fun bmAppSym ![x, y]
  map_bComb' := f.map_fun bmBSym Fin.elim0
  map_mComb' := f.map_fun bmMSym Fin.elim0
/-- Definitional unfolding of `BMHom.ofFOLHom`. -/
theorem ofFOLHom_def (f : A →[bmLanguage] B) :
    ofFOLHom f =
      { toFun := f
        map_mul' := fun x y ↦ f.map_fun bmAppSym ![x, y]
        map_bComb' := f.map_fun bmBSym Fin.elim0
        map_mComb' := f.map_fun bmMSym Fin.elim0 } := rfl
@[simp] theorem coe_ofFOLHom (f : A →[bmLanguage] B) : ⇑(ofFOLHom f) = ⇑f := rfl
end FOLMap

section FOLEquiv
attribute [local instance] bmStructure
/-- Canonical bijection between `BMHom A B` and first-order `bmLanguage`-homomorphisms from
`bmStructure A` to `bmStructure B`. -/
def folHomEquiv (A B : Type*) [BMAlgebra A] [BMAlgebra B] :
    BMHom A B ≃ (A →[bmLanguage] B) where
  toFun := toFOLHom
  invFun := ofFOLHom
  left_inv _ := BMHom.ext fun _ ↦ rfl
  right_inv _ := Language.Hom.ext fun _ ↦ rfl
/-- Definitional unfolding of `BMHom.folHomEquiv`. -/
theorem folHomEquiv_def (A B : Type*) [BMAlgebra A] [BMAlgebra B] :
    folHomEquiv A B =
      ⟨toFOLHom, ofFOLHom, fun _ ↦ BMHom.ext fun _ ↦ rfl,
        fun _ ↦ Language.Hom.ext fun _ ↦ rfl⟩ := rfl
@[simp] theorem folHomEquiv_apply {A B : Type*} [BMAlgebra A] [BMAlgebra B] (f : BMHom A B) :
    folHomEquiv A B f = f.toFOLHom := rfl
@[simp] theorem folHomEquiv_symm_apply {A B : Type*} [BMAlgebra A] [BMAlgebra B]
    (f : A →[bmLanguage] B) : (folHomEquiv A B).symm f = ofFOLHom f := rfl
end FOLEquiv

end BMHom

/-- Left-hand side $((B x_0) x_1) x_2$ of the $\mathbf{B}$-combinator axiom in `bmLanguage`. -/
def bmAxiomBLHS : bmLanguage.Term (Fin 3) :=
  (BMTerm.bConst * .var 0 * .var 1 * .var 2).toFOLTerm
/-- Right-hand side $x_0 (x_1 x_2)$ of the $\mathbf{B}$-combinator axiom in `bmLanguage`. -/
def bmAxiomBRHS : bmLanguage.Term (Fin 3) :=
  (BMTerm.var 0 * (.var 1 * .var 2)).toFOLTerm
/-- The three-variable finitary equation $((B x_0) x_1) x_2 = x_0 (x_1 x_2)$ in `bmLanguage`. -/
def bmAxiomB : bmLanguage.FinEquation := ⟨3, bmAxiomBLHS, bmAxiomBRHS⟩
/-- Definitional unfolding of `bmAxiomB`. -/
theorem bmAxiomB_def : bmAxiomB = ⟨3, bmAxiomBLHS, bmAxiomBRHS⟩ := rfl
/-- Left-hand side $M x_0$ of the $\mathbf{M}$-combinator axiom in `bmLanguage`. -/
def bmAxiomMLHS : bmLanguage.Term (Fin 1) := (BMTerm.mConst * .var 0).toFOLTerm
/-- Right-hand side $x_0 x_0$ of the $\mathbf{M}$-combinator axiom in `bmLanguage`. -/
def bmAxiomMRHS : bmLanguage.Term (Fin 1) := (BMTerm.var 0 * .var 0).toFOLTerm
/-- The one-variable finitary equation $M x_0 = x_0 x_0$ in `bmLanguage`. -/
def bmAxiomM : bmLanguage.FinEquation := ⟨1, bmAxiomMLHS, bmAxiomMRHS⟩
/-- Definitional unfolding of `bmAxiomM`. -/
theorem bmAxiomM_def : bmAxiomM = ⟨1, bmAxiomMLHS, bmAxiomMRHS⟩ := rfl
/-- The two defining finitary equations $\{((B x_0) x_1) x_2 = x_0 (x_1 x_2),\; M x_0 = x_0 x_0\}$
cutting out $\mathbf{BM}$-algebras in `bmLanguage`. -/
def bmFinEquations : Set bmLanguage.FinEquation := {bmAxiomB, bmAxiomM}
/-- Definitional unfolding of `bmFinEquations`. -/
theorem bmFinEquations_def : bmFinEquations = {bmAxiomB, bmAxiomM} := rfl
/-- The equational variety of bundled $\mathbf{BM}$-algebras in universe `w`, defined as the model
class `modelsFinEquations bmFinEquations`. -/
def bmVariety : Set (Bundled.{w} bmLanguage.Structure) := modelsFinEquations bmFinEquations
/-- Definitional unfolding of `bmVariety`. -/
theorem bmVariety_def : bmVariety.{w} = modelsFinEquations bmFinEquations := rfl
/-- The class of finite bundled $\mathbf{BM}$-algebras in universe `w`. -/
def finiteBMClass : Set (Bundled.{w} bmLanguage.Structure) := {A ∈ bmVariety.{w} | Finite A}
/-- Definitional unfolding of `finiteBMClass`. -/
theorem finiteBMClass_def : finiteBMClass.{w} = {A ∈ bmVariety.{w} | Finite A} := rfl
/-- Every structure in `finiteBMClass` belongs to `bmVariety`. -/
theorem finiteBMClass_subset_bmVariety : finiteBMClass.{w} ⊆ bmVariety.{w} := fun _ h ↦ h.1
/-- `bmVariety` is an equational variety over `bmLanguage`. -/
theorem isEquationalVariety_bmVariety : IsEquationalVariety bmVariety.{w} :=
  isEquationalVariety_modelsFinEquations bmFinEquations
/-- `bmVariety` is closed under `classHSP`: `HSP(bmVariety) = bmVariety`. -/
@[simp] theorem classHSP_bmVariety : classHSP bmVariety.{w} = bmVariety.{w} :=
  classHSP_modelsFinEquations bmFinEquations

@[instance_reducible]
private def bmAlgebraOfMemBMVariety {M : Type w} (str : bmLanguage.Structure M)
    (h : (⟨M, str⟩ : Bundled.{w} bmLanguage.Structure) ∈ bmVariety.{w}) : BMAlgebra M := by
  let _ : bmLanguage.Structure M := str
  rw [bmVariety_def, mem_modelsFinEquations_iff, bmFinEquations_def] at h
  have hB : SatisfiesEquation M bmAxiomBLHS bmAxiomBRHS :=
    h ⟨3, bmAxiomBLHS, bmAxiomBRHS⟩ (Set.mem_insert _ _)
  have hM : SatisfiesEquation M bmAxiomMLHS bmAxiomMRHS :=
    h ⟨1, bmAxiomMLHS, bmAxiomMRHS⟩ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  refine
    { mul := fun x y ↦ Structure.funMap bmAppSym ![x, y]
      bComb := (bmBSym : M)
      mul_bComb := fun x y z ↦ ?_
      mComb := (bmMSym : M)
      mul_mComb := fun x ↦ ?_ }
  · have hxyz := satisfiesEquation_iff.mp hB ![x, y, z]
    rw [bmAxiomBLHS, bmAxiomBRHS] at hxyz
    simp only [BMTerm.toFOLTerm_mul, BMTerm.toFOLTerm_bConst, BMTerm.toFOLTerm_var,
      Term.realize_functions_apply₂, Term.realize_constants, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hxyz; exact hxyz
  · have hx := satisfiesEquation_iff.mp hM ![x]
    rw [bmAxiomMLHS, bmAxiomMRHS] at hx
    simp only [BMTerm.toFOLTerm_mul, BMTerm.toFOLTerm_mConst, BMTerm.toFOLTerm_var,
      Term.realize_functions_apply₂, Term.realize_constants, Term.realize_var,
      Matrix.cons_val_zero] at hx; exact hx

private lemma bmStructure_bmAlgebraOfMemBMVariety {M : Type w} (str : bmLanguage.Structure M)
    (h : (⟨M, str⟩ : Bundled.{w} bmLanguage.Structure) ∈ bmVariety.{w}) :
    @bmStructure M (bmAlgebraOfMemBMVariety str h) = str := by
  apply Language.Structure.ext
  · funext n f xs
    match n, f with
    | 0, .bSym => exact congrArg (str.funMap bmBSym) (Subsingleton.elim default xs)
    | 0, .mSym => exact congrArg (str.funMap bmMSym) (Subsingleton.elim default xs)
    | 2, () => refine congrArg (str.funMap bmAppSym) (funext fun i ↦ ?_); fin_cases i <;> rfl
    | 1, f => exact f.elim
    | _ + 3, f => exact f.elim
  · funext _ r; exact r.elim

/-- Every bundled `BMAlgebra` belongs to `bmVariety`. -/
theorem bmBundled_mem_bmVariety (A : Type w) [BMAlgebra A] :
    bmBundled A ∈ bmVariety.{w} := by
  let _ : bmLanguage.Structure A := bmStructure A
  rw [bmVariety_def, mem_modelsFinEquations_iff, bmFinEquations_def]
  rintro e (rfl | rfl)
  · change SatisfiesEquation A bmAxiomBLHS bmAxiomBRHS
    rw [satisfiesEquation_iff, bmAxiomBLHS, bmAxiomBRHS]; intro v
    simp only [realize_toFOLTerm, BMTerm.eval_mul, BMTerm.eval_bConst, BMTerm.eval_var,
      bComb_mul_mul_mul]
  · change SatisfiesEquation A bmAxiomMLHS bmAxiomMRHS
    rw [satisfiesEquation_iff, bmAxiomMLHS, bmAxiomMRHS]; intro v
    simp only [realize_toFOLTerm, BMTerm.eval_mul, BMTerm.eval_mConst, BMTerm.eval_var, mComb_mul]

/-- A bundled `bmLanguage`-structure `A` belongs to `bmVariety` if and only if `A` carries a
`BMAlgebra` instance whose canonical `bmStructure` equals `A.str`. -/
theorem mem_bmVariety_iff {A : Bundled.{w} bmLanguage.Structure} :
    A ∈ bmVariety.{w} ↔ ∃ inst : BMAlgebra A, @bmStructure A inst = A.str := by
  rcases A with ⟨M, str⟩
  change (⟨M, str⟩ : Bundled.{w} bmLanguage.Structure) ∈ bmVariety.{w} ↔
    ∃ inst : BMAlgebra M, @bmStructure M inst = str
  refine ⟨fun h ↦ ⟨bmAlgebraOfMemBMVariety str h, bmStructure_bmAlgebraOfMemBMVariety str h⟩, ?_⟩
  rintro ⟨inst, rfl⟩; exact @bmBundled_mem_bmVariety M inst

/-- A bundled `bmLanguage`-structure `A` belongs to `finiteBMClass` if and only if `A` carries a
compatible `BMAlgebra` instance and its underlying carrier is finite. -/
theorem mem_finiteBMClass_iff {A : Bundled.{w} bmLanguage.Structure} :
    A ∈ finiteBMClass.{w} ↔ (∃ inst : BMAlgebra A, @bmStructure A inst = A.str) ∧ Finite A := by
  rw [finiteBMClass_def, Set.mem_sep_iff, mem_bmVariety_iff]

/-- Every finite `BMAlgebra` bundles into a member of `finiteBMClass`. -/
theorem bmBundled_mem_finiteBMClass (A : Type w) [BMAlgebra A] [Finite A] :
    bmBundled A ∈ finiteBMClass.{w} :=
  ⟨bmBundled_mem_bmVariety A, ‹Finite A›⟩

/-- Non-vacuity benchmark: the universe-lifted three-element non-idempotent, non-associative
$\mathbf{BM}$-algebra `ULift.{w} ThreeElemBMMagma` belongs to `finiteBMClass.{w}`. -/
theorem bmBundled_threeElemBMMagma_mem_finiteBMClass :
    bmBundled (ULift.{w} ThreeElemBMMagma) ∈ finiteBMClass.{w} :=
  bmBundled_mem_finiteBMClass (ULift.{w} ThreeElemBMMagma)

/-! ### Failure of finite generation (`HSP`) for the variety of $\mathbf{BM}$-algebras -/

/-- Left-hand side $T x_0$ of Statman's fixed-point equation in `bmLanguage.Term (Fin 1)`. -/
def statmanFixedPointLHS : bmLanguage.Term (Fin 1) :=
  (statmanCombinator * BMTerm.var (0 : Fin 1)).toFOLTerm
/-- Right-hand side $x_0 (T x_0)$ of Statman's fixed-point equation in `bmLanguage.Term (Fin 1)`. -/
def statmanFixedPointRHS : bmLanguage.Term (Fin 1) :=
  (BMTerm.var (0 : Fin 1) * (statmanCombinator * BMTerm.var (0 : Fin 1))).toFOLTerm
/-- The one-variable finitary equation $T x_0 = x_0 (T x_0)$ in `bmLanguage`, where
$T = \mathbf{B}\mathbf{M}(\mathbf{B}(\mathbf{B}\mathbf{M})\mathbf{B})$ is `statmanCombinator`. -/
def statmanFixedPointFinEquation : bmLanguage.FinEquation :=
  ⟨1, statmanFixedPointLHS, statmanFixedPointRHS⟩
/-- Definitional unfolding of `statmanFixedPointFinEquation`. -/
theorem statmanFixedPointFinEquation_def :
    statmanFixedPointFinEquation = ⟨1, statmanFixedPointLHS, statmanFixedPointRHS⟩ := rfl

/-- A $\mathbf{BM}$-algebra `A` (equipped with `bmStructure A`) satisfies
`statmanFixedPointFinEquation` if and only if `(statmanCombinator : BMTerm Empty).interp A` is a
$\mathbf{Y}$-element of `A`. -/
theorem satisfiesEquation_statmanFixedPointFinEquation_iff {A : Type*} [BMAlgebra A] :
    @SatisfiesEquation bmLanguage A (bmStructure A) (Fin 1)
        statmanFixedPointFinEquation.2.1 statmanFixedPointFinEquation.2.2 ↔
      IsYElement ((statmanCombinator : BMTerm Empty).interp A) := by
  let _ : bmLanguage.Structure A := bmStructure A
  change SatisfiesEquation A statmanFixedPointLHS statmanFixedPointRHS ↔
    IsYElement ((statmanCombinator : BMTerm Empty).interp A)
  rw [satisfiesEquation_iff, isYElement_iff, statmanFixedPointLHS, statmanFixedPointRHS]
  have heval : ∀ (v : Fin 1 → A),
      (statmanCombinator : BMTerm (Fin 1)).eval v =
        (statmanCombinator : BMTerm Empty).interp A := fun v ↦ by
    rw [← castEmpty_statmanCombinator, BMTerm.eval_castEmpty]
  refine ⟨fun h a ↦ ?_, fun h v ↦ ?_⟩
  · simpa only [realize_toFOLTerm, BMTerm.eval_mul, BMTerm.eval_var, heval] using h (fun _ ↦ a)
  · simp only [realize_toFOLTerm, BMTerm.eval_mul, BMTerm.eval_var, heval]; exact h (v 0)

/-- Every finite $\mathbf{BM}$-algebra in `finiteBMClass.{w}` satisfies
`statmanFixedPointFinEquation`. -/
theorem satisfiesEquation_statmanFixedPointFinEquation_of_mem_finiteBMClass
    {A : Bundled.{w} bmLanguage.Structure} (hA : A ∈ finiteBMClass.{w}) :
    SatisfiesEquation A statmanFixedPointFinEquation.2.1 statmanFixedPointFinEquation.2.2 := by
  have hmem := mem_finiteBMClass_iff.mp hA
  rcases A with ⟨M, str⟩
  change (∃ inst : BMAlgebra M, @bmStructure M inst = str) ∧ Finite M at hmem
  rcases hmem with ⟨⟨inst, rfl⟩, hFin⟩
  exact (@satisfiesEquation_statmanFixedPointFinEquation_iff M inst).mpr
    (@isYElement_interp_statmanCombinator_of_finite M inst hFin)

/-- `statmanFixedPointFinEquation` belongs to the finitary equational theory of `finiteBMClass.{w}`.
-/
theorem statmanFixedPointFinEquation_mem_finEquationalTheory_finiteBMClass :
    statmanFixedPointFinEquation ∈ finEquationalTheory finiteBMClass.{w} :=
  mem_finEquationalTheory_iff.mpr fun _ hA ↦
    satisfiesEquation_statmanFixedPointFinEquation_of_mem_finiteBMClass hA

/-- The `HSP`-closure of `finiteBMClass.{w}` is contained in `bmVariety.{w}`. -/
theorem classHSP_finiteBMClass_subset_bmVariety :
    classHSP finiteBMClass.{w} ⊆ bmVariety.{w} := by
  rw [bmVariety_def]; exact classHSP_subset_modelsFinEquations finiteBMClass_subset_bmVariety

/-- Every bundled structure in `classHSP finiteBMClass.{w}` satisfies
`statmanFixedPointFinEquation`. -/
theorem satisfiesEquation_statmanFixedPointFinEquation_of_mem_classHSP
    {B : Bundled.{w} bmLanguage.Structure} (hB : B ∈ classHSP finiteBMClass.{w}) :
    SatisfiesEquation B statmanFixedPointFinEquation.2.1 statmanFixedPointFinEquation.2.2 :=
  mem_modelsFinEquations_iff.mp
    (classHSP_subset_modelsFinEquations_finEquationalTheory finiteBMClass.{w} hB)
    statmanFixedPointFinEquation statmanFixedPointFinEquation_mem_finEquationalTheory_finiteBMClass

/-- In any $\mathbf{BM}$-algebra `A : Type w` with `bmBundled A ∈ classHSP finiteBMClass.{w}`, the
interpretation of `statmanCombinator` is a $\mathbf{Y}$-element. -/
theorem isYElement_interp_statmanCombinator_of_mem_classHSP {A : Type w} [BMAlgebra A]
    (hA : bmBundled A ∈ classHSP finiteBMClass.{w}) :
    IsYElement ((statmanCombinator : BMTerm Empty).interp A) :=
  satisfiesEquation_statmanFixedPointFinEquation_iff.mp
    (satisfiesEquation_statmanFixedPointFinEquation_of_mem_classHSP hA)

/-- Every $\mathbf{BM}$-algebra `A : Type w` with `bmBundled A ∈ classHSP finiteBMClass.{w}` has a
$\mathbf{Y}$-element. -/
theorem hasYElement_of_mem_classHSP {A : Type w} [BMAlgebra A]
    (hA : bmBundled A ∈ classHSP finiteBMClass.{w}) : HasYElement A :=
  ⟨(statmanCombinator : BMTerm Empty).interp A,
    isYElement_interp_statmanCombinator_of_mem_classHSP hA⟩

/-- Explicit evaluation witness in $\mathcal{A}_{\mathbf{BMI}}$: evaluating $T x$ and $x (T x)$
under `y ↦ ABMI.inl (NTerm.var y)` yields distinct elements of `ABMI x`. -/
theorem ABMI.eval_statmanCombinator_mul_var_ne {V : Type*} [DecidableEq V] (x : V) :
    (statmanCombinator * BMTerm.var x).eval (fun y ↦ (.inl (.var y) : ABMI x)) ≠
      (BMTerm.var x * (statmanCombinator * BMTerm.var x)).eval
        (fun y ↦ (.inl (.var y) : ABMI x)) := by
  rw [← castEmpty_statmanCombinator, ← BMTerm.eval_toBMI, ← BMTerm.eval_toBMI,
    ← traceInv_eq_eval, ← traceInv_eq_eval]
  change traceInv x ((statmanCombinator : BMTerm Empty).toBMI.castEmpty * .var x) ≠
    traceInv x (iterMulLeft (.var x) 1
      ((statmanCombinator : BMTerm Empty).toBMI.castEmpty * .var x))
  exact traceInv_mul_var_ne_iterMulLeft x le_rfl
    (BMITerm.isFreeOf_castEmpty x (statmanCombinator : BMTerm Empty).toBMI)

/-- In the infinite trace algebra `ABMI x`, the interpretation of `statmanCombinator` is not a
$\mathbf{Y}$-element. -/
theorem ABMI.not_isYElement_interp_statmanCombinator {V : Type*} [DecidableEq V] (x : V) :
    ¬ IsYElement ((statmanCombinator : BMTerm Empty).interp (ABMI x)) :=
  ABMI.not_isYElement x _

/-- The bundled trace algebra `bmBundled (ABMI x)` does not satisfy `statmanFixedPointFinEquation`.
-/
theorem not_satisfiesEquation_statmanFixedPointFinEquation_abmi {V : Type w} [DecidableEq V]
    (x : V) :
    ¬ SatisfiesEquation (bmBundled (ABMI x))
        statmanFixedPointFinEquation.2.1 statmanFixedPointFinEquation.2.2 :=
  mt (satisfiesEquation_statmanFixedPointFinEquation_iff (A := ABMI x)).mp
    (ABMI.not_isYElement_interp_statmanCombinator x)

/-- For any variable type `V : Type w` with decidable equality and `x : V`, `bmBundled (ABMI x)`
does not belong to `classHSP finiteBMClass.{w}`. -/
theorem bmBundled_abmi_notMem_classHSP_finiteBMClass {V : Type w} [DecidableEq V] (x : V) :
    bmBundled (ABMI x) ∉ classHSP finiteBMClass.{w} :=
  fun h ↦ not_satisfiesEquation_statmanFixedPointFinEquation_abmi x
    (satisfiesEquation_statmanFixedPointFinEquation_of_mem_classHSP h)

/-- `bmBundled (ULift.{w} (ABMI (0 : ℕ)))` belongs to `bmVariety.{w}`. -/
theorem bmBundled_ulift_abmi_mem_bmVariety :
    bmBundled (ULift.{w} (ABMI (0 : ℕ))) ∈ bmVariety.{w} :=
  bmBundled_mem_bmVariety (ULift.{w} (ABMI (0 : ℕ)))

/-- `bmBundled (ULift.{w} (ABMI (0 : ℕ)))` does not satisfy `statmanFixedPointFinEquation`. -/
theorem not_satisfiesEquation_statmanFixedPointFinEquation_ulift_abmi :
    ¬ SatisfiesEquation (bmBundled (ULift.{w} (ABMI (0 : ℕ))))
        statmanFixedPointFinEquation.2.1 statmanFixedPointFinEquation.2.2 := by
  intro hsat
  have hy : IsYElement ((statmanCombinator : BMTerm Empty).interp (ULift.{w} (ABMI (0 : ℕ)))) :=
    (satisfiesEquation_statmanFixedPointFinEquation_iff
      (A := ULift.{w} (ABMI (0 : ℕ)))).mp hsat
  let upHom : BMHom (ABMI (0 : ℕ)) (ULift.{w} (ABMI (0 : ℕ))) :=
    ⟨⟨ULift.up, fun _ _ ↦ rfl⟩, rfl, rfl⟩
  rw [← BMTerm.map_interp upHom statmanCombinator] at hy
  exact ABMI.not_isYElement_interp_statmanCombinator (0 : ℕ) (isYElement_up_iff.mp hy)

/-- `bmBundled (ULift.{w} (ABMI (0 : ℕ)))` does not belong to `classHSP finiteBMClass.{w}`. -/
theorem bmBundled_ulift_abmi_notMem_classHSP_finiteBMClass :
    bmBundled (ULift.{w} (ABMI (0 : ℕ))) ∉ classHSP finiteBMClass.{w} :=
  fun h ↦ not_satisfiesEquation_statmanFixedPointFinEquation_ulift_abmi
    (satisfiesEquation_statmanFixedPointFinEquation_of_mem_classHSP h)

/-- `statmanFixedPointFinEquation` does not belong to `finEquationalTheory bmVariety.{w}`. -/
theorem statmanFixedPointFinEquation_notMem_finEquationalTheory_bmVariety :
    statmanFixedPointFinEquation ∉ finEquationalTheory bmVariety.{w} :=
  fun h ↦ not_satisfiesEquation_statmanFixedPointFinEquation_ulift_abmi
    (mem_finEquationalTheory_iff.mp h _ bmBundled_ulift_abmi_mem_bmVariety)

/-- Tarski–Birkhoff characterization of the variety generated by finite $\mathbf{BM}$-algebras:
`modelsFinEquations (finEquationalTheory finiteBMClass.{w}) = classHSP finiteBMClass.{w}`. -/
theorem modelsFinEquations_finEquationalTheory_finiteBMClass :
    modelsFinEquations (finEquationalTheory finiteBMClass.{w}) = classHSP finiteBMClass.{w} :=
  modelsFinEquations_finEquationalTheory_eq_classHSP finiteBMClass.{w}

/-- The `HSP`-closure of finite $\mathbf{BM}$-algebras is a proper subclass of `bmVariety.{w}`. -/
theorem classHSP_finiteBMClass_ssubset_bmVariety :
    classHSP finiteBMClass.{w} ⊂ bmVariety.{w} :=
  ⟨classHSP_finiteBMClass_subset_bmVariety, fun h ↦
    bmBundled_ulift_abmi_notMem_classHSP_finiteBMClass (h bmBundled_ulift_abmi_mem_bmVariety)⟩

/-- The variety of $\mathbf{BM}$-algebras is not generated under direct products, subalgebras, and
homomorphic images by the class of finite $\mathbf{BM}$-algebras. -/
theorem bmVariety_ne_classHSP_finiteBMClass :
    bmVariety.{w} ≠ classHSP finiteBMClass.{w} :=
  classHSP_finiteBMClass_ssubset_bmVariety.ne.symm

/-- Finite $\mathbf{BM}$-algebras satisfy strictly more finitary equations than all
$\mathbf{BM}$-algebras: `finEquationalTheory bmVariety ⊂ finEquationalTheory finiteBMClass`,
witnessed by `statmanFixedPointFinEquation` ($T x = x (T x)$). -/
theorem finEquationalTheory_bmVariety_ssubset_finiteBMClass :
    finEquationalTheory bmVariety.{w} ⊂ finEquationalTheory finiteBMClass.{w} :=
  ⟨finEquationalTheory_anti finiteBMClass_subset_bmVariety, fun h ↦
    statmanFixedPointFinEquation_notMem_finEquationalTheory_bmVariety
      (h statmanFixedPointFinEquation_mem_finEquationalTheory_finiteBMClass)⟩

/-! ### Subalgebras and direct inductive `HSP`-generation on `BMAlgebra` -/

/-- A subalgebra of a $\mathbf{BM}$-algebra `A`: a subset of `A` containing `bComb` and `mComb` and
closed under binary application `*`. -/
structure BMSubalgebra (A : Type*) [BMAlgebra A] where
  /-- Underlying carrier set of the subalgebra. -/
  carrier : Set A
  /-- Membership of the composition combinator `bComb`. -/
  bComb_mem' : bComb ∈ carrier
  /-- Membership of the self-application combinator `mComb`. -/
  mComb_mem' : mComb ∈ carrier
  /-- Closure of the carrier under binary application `*`. -/
  mul_mem' : ∀ {x y : A}, x ∈ carrier → y ∈ carrier → x * y ∈ carrier

namespace BMSubalgebra
section Basic
variable {A : Type*} [BMAlgebra A]

/-- `SetLike` coercion from `BMSubalgebra A` to subsets of `A`. -/
instance instSetLike : SetLike (BMSubalgebra A) A where
  coe := carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr
@[simp] theorem mem_carrier {S : BMSubalgebra A} {x : A} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl
/-- Two subalgebras of `A` are equal if and only if they contain the same elements. -/
@[ext] theorem ext {S₁ S₂ : BMSubalgebra A} (h : ∀ x : A, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h
/-- Every $\mathbf{BM}$-subalgebra contains `bComb`. -/
theorem bComb_mem (S : BMSubalgebra A) : (bComb : A) ∈ S := S.bComb_mem'
/-- Every $\mathbf{BM}$-subalgebra contains `mComb`. -/
theorem mComb_mem (S : BMSubalgebra A) : (mComb : A) ∈ S := S.mComb_mem'
/-- Every $\mathbf{BM}$-subalgebra is closed under `*`. -/
theorem mul_mem (S : BMSubalgebra A) {x y : A} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S :=
  S.mul_mem' hx hy
/-- Induced binary multiplication on the subtype carrier `S` of a `BMSubalgebra A`. -/
instance instMul (S : BMSubalgebra A) : Mul S := ⟨fun x y ↦ ⟨x.1 * y.1, S.mul_mem x.2 y.2⟩⟩
@[simp, grind =] theorem coe_mul (S : BMSubalgebra A) (x y : S) :
    ((x * y : S) : A) = x.1 * y.1 := rfl
/-- Induced `BAlgebra` structure on `S : BMSubalgebra A`. -/
instance instBAlgebra (S : BMSubalgebra A) : BAlgebra S where
  bComb := ⟨bComb, S.bComb_mem⟩
  mul_bComb x y z := Subtype.ext (bComb_mul_mul_mul x.1 y.1 z.1)
@[simp] theorem coe_bComb (S : BMSubalgebra A) : ((bComb : S) : A) = bComb := rfl
/-- Induced `BMAlgebra` structure on `S : BMSubalgebra A`. -/
instance instBMAlgebra (S : BMSubalgebra A) : BMAlgebra S where
  mComb := ⟨mComb, S.mComb_mem⟩
  mul_mComb x := Subtype.ext (mComb_mul x.1)
@[simp] theorem coe_mComb (S : BMSubalgebra A) : ((mComb : S) : A) = mComb := rfl
/-- Canonical injective inclusion homomorphism `BMHom S A` of a `BMSubalgebra A`. -/
def subtypeHom (S : BMSubalgebra A) : BMHom S A := ⟨⟨Subtype.val, fun _ _ ↦ rfl⟩, rfl, rfl⟩
/-- Definitional unfolding of `BMSubalgebra.subtypeHom`. -/
theorem subtypeHom_def (S : BMSubalgebra A) :
    S.subtypeHom = ⟨⟨Subtype.val, fun _ _ ↦ rfl⟩, rfl, rfl⟩ := rfl
@[simp, grind =] theorem subtypeHom_apply (S : BMSubalgebra A) (x : S) :
    S.subtypeHom x = x.1 := rfl
/-- The inclusion homomorphism `S.subtypeHom` is injective. -/
theorem subtypeHom_injective (S : BMSubalgebra A) : Function.Injective S.subtypeHom :=
  Subtype.val_injective
/-- The full subalgebra `⊤` of `A` with carrier `Set.univ`. -/
instance instTop : Top (BMSubalgebra A) := ⟨⟨Set.univ, trivial, trivial, fun _ _ ↦ trivial⟩⟩
@[simp] theorem mem_top (x : A) : x ∈ (⊤ : BMSubalgebra A) := trivial

end Basic
end BMSubalgebra

/-- Set-theoretic image of a `BMHom A B` as a `BMSubalgebra B`. -/
def BMHom.range {A B : Type*} [BMAlgebra A] [BMAlgebra B] (f : BMHom A B) : BMSubalgebra B where
  carrier := Set.range f
  bComb_mem' := ⟨bComb, f.map_bComb⟩
  mComb_mem' := ⟨mComb, f.map_mComb⟩
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, map_mul f x y⟩
@[simp, grind =]
theorem BMHom.mem_range {A B : Type*} [BMAlgebra A] [BMAlgebra B] {f : BMHom A B} {y : B} :
    y ∈ f.range ↔ ∃ x : A, f x = y := Iff.rfl

/-- Concrete proper subalgebra $\{0, 1\} \subsetneq \{0, 1, 2\}$ of `ThreeElemBMMagma`. -/
def ThreeElemBMMagma.twoElemSubalgebra : BMSubalgebra ThreeElemBMMagma where
  carrier := {x | x = e0 ∨ x = e1}
  bComb_mem' := Or.inl rfl
  mComb_mem' := Or.inr rfl
  mul_mem' {x y} _ hy := by
    left; apply ThreeElemBMMagma.ext; rcases x with ⟨x⟩; rcases y with ⟨y⟩
    rcases hy with hy | hy
    · have hy0 : y = 0 := congrArg ThreeElemBMMagma.val hy; subst hy0; revert x; decide
    · have hy1 : y = 1 := congrArg ThreeElemBMMagma.val hy; subst hy1; revert x; decide

/-- `e2` does not belong to `ThreeElemBMMagma.twoElemSubalgebra`, confirming it is a proper
subalgebra. -/
theorem ThreeElemBMMagma.e2_notMem_twoElemSubalgebra :
    e2 ∉ ThreeElemBMMagma.twoElemSubalgebra := by
  rintro (h | h) <;> have hval := congrArg ThreeElemBMMagma.val h <;> revert hval <;> decide

private noncomputable def BMHom.rangeInvOfInjective {A B : Type*} [BMAlgebra A] [BMAlgebra B]
    (f : BMHom A B) (hf : Function.Injective f) : BMHom f.range A where
  toFun y := y.2.choose
  map_mul' y₁ y₂ := hf <| by
    rw [map_mul, y₁.2.choose_spec, y₂.2.choose_spec]; exact (y₁ * y₂).2.choose_spec
  map_bComb' := hf <| by rw [f.map_bComb]; exact (bComb : f.range).2.choose_spec
  map_mComb' := hf <| by rw [f.map_mComb]; exact (mComb : f.range).2.choose_spec

private lemma BMHom.rangeInvOfInjective_surjective {A B : Type*} [BMAlgebra A] [BMAlgebra B]
    (f : BMHom A B) (hf : Function.Injective f) :
    Function.Surjective (f.rangeInvOfInjective hf) :=
  fun x ↦ ⟨⟨f x, ⟨x, rfl⟩⟩, hf (⟨f x, ⟨x, rfl⟩⟩ : f.range).2.choose_spec⟩

private lemma bmStructure_pi_eq {ι : Type*} (P : ι → Type*) [∀ i, BMAlgebra (P i)] :
    bmStructure (∀ i, P i) =
      @FirstOrder.Language.piStructure bmLanguage ι P (fun i ↦ bmStructure (P i)) := by
  apply Language.Structure.ext
  · funext n f xs
    match n, f with
    | 0, .bSym => rfl | 0, .mSym => rfl | 2, () => rfl
    | 1, f => exact f.elim | _ + 3, f => exact f.elim
  · funext _ r; exact r.elim

private lemma bmBundled_pi_eq {ι : Type w} (P : ι → Type w) [∀ i, BMAlgebra (P i)] :
    bmBundled (∀ i, P i) =
      Bundled.of (c := bmLanguage.Structure) (∀ i, bmBundled (P i)) :=
  congrArg (fun s ↦ (⟨∀ i, P i, s⟩ : Bundled.{w} bmLanguage.Structure)) (bmStructure_pi_eq P)

/-- Inductive predicate characterizing $\mathbf{BM}$-algebras in `Type w` generated from finite
$\mathbf{BM}$-algebras under indexed direct products, subalgebras, and surjective homomorphisms. -/
inductive IsGeneratedByFiniteBM : ∀ (A : Type w) [BMAlgebra A], Prop
  /-- Every finite $\mathbf{BM}$-algebra is generated by finite $\mathbf{BM}$-algebras. -/
  | of_finite (A : Type w) [BMAlgebra A] [Finite A] : IsGeneratedByFiniteBM A
  /-- Closure under `Type w`-indexed direct products $\prod_{i : \iota} P_i$. -/
  | pi {ι : Type w} (P : ι → Type w) [∀ i, BMAlgebra (P i)]
      (hP : ∀ i, IsGeneratedByFiniteBM (P i)) : IsGeneratedByFiniteBM (∀ i, P i)
  /-- Closure under subalgebras `S : BMSubalgebra A`. -/
  | subalgebra {A : Type w} [BMAlgebra A] (hA : IsGeneratedByFiniteBM A)
      (S : BMSubalgebra A) : IsGeneratedByFiniteBM S
  /-- Closure under surjective $\mathbf{BM}$-algebra homomorphisms `f : BMHom A B`. -/
  | homImage {A B : Type w} [BMAlgebra A] [BMAlgebra B] (hA : IsGeneratedByFiniteBM A)
      (f : BMHom A B) (hf : Function.Surjective f) : IsGeneratedByFiniteBM B

/-- Direct `HSP`-generation `IsGeneratedByFiniteBM A` is equivalent to membership of `bmBundled A`
in `FirstOrder.Language.classHSP finiteBMClass.{w}`. -/
theorem isGeneratedByFiniteBM_iff_mem_classHSP {A : Type w} [BMAlgebra A] :
    IsGeneratedByFiniteBM A ↔ bmBundled A ∈ classHSP finiteBMClass.{w} := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | of_finite B => exact subset_classHSP _ (bmBundled_mem_finiteBMClass B)
    | pi P _ ih => rw [bmBundled_pi_eq P, ← classP_classHSP]; exact pi_mem_classP ih
    | @subalgebra B _ _ S ih =>
      rw [← classS_classHSP]
      let _ : bmLanguage.Structure B := bmStructure B
      let _ : bmLanguage.Structure S := bmStructure S
      have hinj : Function.Injective S.subtypeHom.toFOLHom := S.subtypeHom_injective
      let emb : (bmBundled S : Bundled.{w} bmLanguage.Structure) ↪[bmLanguage] bmBundled B :=
        Embedding.ofInjective (L := bmLanguage) hinj
      exact mem_classS_of_embedding ih emb
    | homImage _ f hf ih =>
      rw [← classH_classHSP]; exact mem_classH_of_surjective ih f.toFOLHom hf
  · rw [mem_classHSP_iff] at h
    rcases mem_classH_iff.mp h with ⟨U, hU_S, g, hg⟩
    have hU_var : U ∈ bmVariety.{w} := by
      rw [bmVariety_def]
      exact classS_subset_modelsFinEquations
        (classP_subset_modelsFinEquations finiteBMClass_subset_bmVariety) hU_S
    have hU_bm := mem_bmVariety_iff.mp hU_var
    rcases U with ⟨U_ty, U_str⟩
    change ∃ inst : BMAlgebra U_ty, @bmStructure U_ty inst = U_str at hU_bm
    rcases hU_bm with ⟨instU, rfl⟩
    rcases mem_classS_iff.mp hU_S with ⟨P_bun, hP_mem, ⟨e⟩⟩
    rcases mem_classP_iff.mp hP_mem with ⟨ι, F, hF_mem, ⟨iso⟩⟩
    have hFinF : ∀ i, Finite (F i) := fun i ↦ (mem_finiteBMClass_iff.mp (hF_mem i)).2
    choose instF hstrF using fun i ↦ (mem_finiteBMClass_iff.mp (hF_mem i)).1
    let Q (i : ι) : Type w := F i
    let instQ : ∀ i, BMAlgebra (Q i) := fun i ↦ instF i
    let instPi : BMAlgebra (∀ i, Q i) := @instBMAlgebraPi ι Q instQ
    have hgen_pi : @IsGeneratedByFiniteBM (∀ i, Q i) instPi :=
      @IsGeneratedByFiniteBM.pi ι Q instQ fun i ↦
        @IsGeneratedByFiniteBM.of_finite (Q i) (instQ i) (hFinF i)
    have hstr_pi :
        (@FirstOrder.Language.piStructure bmLanguage ι Q fun i ↦ (F i).str) =
          @bmStructure (∀ i, Q i) instPi := by
      have hfun : (fun i ↦ (F i).str) = fun i ↦ @bmStructure (Q i) (instQ i) :=
        funext fun i ↦ (hstrF i).symm
      rw [hfun]; exact (@bmStructure_pi_eq ι Q instQ).symm
    let _ : BMAlgebra U_ty := instU
    let _ : bmLanguage.Structure U_ty := bmStructure U_ty
    let _ : bmLanguage.Structure A := bmStructure A
    let embFOL :
        @Language.Embedding bmLanguage U_ty (∀ i, Q i)
          (@bmStructure U_ty instU) (@bmStructure (∀ i, Q i) instPi) :=
      hstr_pi ▸ (iso.toEmbedding.comp e)
    let _ : bmLanguage.Structure (∀ i, Q i) := @bmStructure (∀ i, Q i) instPi
    let embHom : @BMHom U_ty (∀ i, Q i) instU instPi :=
      @BMHom.ofFOLHom U_ty (∀ i, Q i) instU instPi embFOL.toHom
    have hemb_inj : Function.Injective embHom := embFOL.injective
    have hgen_range : IsGeneratedByFiniteBM embHom.range :=
      @IsGeneratedByFiniteBM.subalgebra (∀ i, Q i) instPi hgen_pi embHom.range
    let gHom : BMHom U_ty A := BMHom.ofFOLHom g
    let invHom : BMHom embHom.range U_ty :=
      @BMHom.rangeInvOfInjective U_ty (∀ i, Q i) instU instPi embHom hemb_inj
    have hinv_surj : Function.Surjective invHom :=
      @BMHom.rangeInvOfInjective_surjective U_ty (∀ i, Q i) instU instPi embHom hemb_inj
    exact IsGeneratedByFiniteBM.homImage hgen_range (gHom.comp invHom) (hg.comp hinv_surj)

/-- In every $\mathbf{BM}$-algebra `A` generated by finite $\mathbf{BM}$-algebras, the
interpretation of `statmanCombinator` is a $\mathbf{Y}$-element. -/
theorem isYElement_interp_statmanCombinator_of_isGeneratedByFiniteBM {A : Type w} [BMAlgebra A]
    (hA : IsGeneratedByFiniteBM A) :
    IsYElement ((statmanCombinator : BMTerm Empty).interp A) :=
  isYElement_interp_statmanCombinator_of_mem_classHSP (isGeneratedByFiniteBM_iff_mem_classHSP.mp hA)

/-- Every $\mathbf{BM}$-algebra `A` generated by finite $\mathbf{BM}$-algebras has a
$\mathbf{Y}$-element. -/
theorem hasYElement_of_isGeneratedByFiniteBM {A : Type w} [BMAlgebra A]
    (hA : IsGeneratedByFiniteBM A) : HasYElement A :=
  ⟨(statmanCombinator : BMTerm Empty).interp A,
    isYElement_interp_statmanCombinator_of_isGeneratedByFiniteBM hA⟩

/-- Over any variable type `V` with decidable equality and `x : V`, the trace algebra `ABMI x` is
not generated under direct products, subalgebras, and homomorphic images by finite
$\mathbf{BM}$-algebras. -/
theorem not_isGeneratedByFiniteBM_abmi {V : Type w} [DecidableEq V] (x : V) :
    ¬ IsGeneratedByFiniteBM (ABMI x) :=
  fun h ↦ ABMI.not_hasYElement x (hasYElement_of_isGeneratedByFiniteBM h)

/-- `ULift.{w} (ABMI (0 : ℕ))` is not generated by finite $\mathbf{BM}$-algebras. -/
theorem not_isGeneratedByFiniteBM_ulift_abmi :
    ¬ IsGeneratedByFiniteBM (ULift.{w} (ABMI (0 : ℕ))) :=
  mt isGeneratedByFiniteBM_iff_mem_classHSP.mp bmBundled_ulift_abmi_notMem_classHSP_finiteBMClass

/-- In every universe `w`, there exists a $\mathbf{BM}$-algebra that is not generated under direct
products, subalgebras, and homomorphic images by finite $\mathbf{BM}$-algebras. -/
theorem exists_bmAlgebra_not_isGeneratedByFiniteBM :
    ∃ (A : Type w) (_ : BMAlgebra A), ¬ IsGeneratedByFiniteBM A :=
  ⟨ULift.{w} (ABMI (0 : ℕ)), inferInstance, not_isGeneratedByFiniteBM_ulift_abmi⟩

end CombinatoryLogic
