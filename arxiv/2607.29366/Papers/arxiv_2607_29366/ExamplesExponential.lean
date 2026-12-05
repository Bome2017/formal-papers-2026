module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Stannett, "Definability from
   Factorised Symmetry in Ultrapowers", arXiv:2607.29366 (v1), https://arxiv.org/abs/2607.29366v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29366.SemilinearErlangen
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.AlgebraicDependence
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Frame-Expanded Exponential Geometry

This module formalizes Section 8.2 of Mike Stannett, *"Definability from Factorised Symmetry in
Ultrapowers (Affine Geometries and Beyond)"* (`arXiv:2607.29366v1`), constructing the non-FFD,
semilinearly faithful coordinate geometry $\mathcal{G}_{\exp}$ over an ordered field expanded by a
unary exponential symbol $\exp$.

## Main declarations

- `Papers.arxiv_2607_29366.expFuncLang`, `expFieldLang`, `expFieldHom`, `expFuncSymb`,
  `expFieldStruct`, `expUltrapowerMap`: first-order language and structure
  $\mathcal{F}_{\exp} = \langle F; +, \cdot, 0, 1, <, \exp \rangle$ and its ultrapower
  interpretation.
- `Papers.arxiv_2607_29366.originRel`, `basisRel`, `expGraphRel`, `originFormula`,
  `basisFormula`, `expGraphFormula`, `expGeometry`: the frame relations $O, E_1, \dots, E_d$, the
  graph relation $\Gamma_{\exp}$, and the coordinate geometry $\mathcal{G}_{\exp}$.
- `Papers.arxiv_2607_29366.not_isBaseDefinable_realExpGraph`,
  `Papers.arxiv_2607_29366.not_isFFD_realExpGeometry`: non-definability of $\Gamma_{\exp}$ in the
  pure ordered-field language over $\mathbb{R}$ and failure of FFD for $\mathcal{G}_{\exp}$ over
  $\mathbb{R}$ (Remark 8.3).
- `Papers.arxiv_2607_29366.expGeometry_affAut_eq_bot`,
  `Papers.arxiv_2607_29366.expGeometry_ultrapower_affAut_eq_bot`: triviality of
  $\mathrm{AffAut}(\mathcal{G}_{\exp})$ and
  $\mathrm{AffAut}(\mathcal{G}_{\exp}(\mathcal{F}_{\exp}^U))$ (Lemmas 8.4–8.5).
- `Papers.arxiv_2607_29366.expGeometry_semilinearlyFaithful`: semilinear faithfulness of
  $\mathcal{G}_{\exp}$ over $\mathcal{F}_{\exp}$ for $d \ge 2$ (Proposition 8.6).
- `Papers.arxiv_2607_29366.expGeometry_erlangen_every_definable`,
  `Papers.arxiv_2607_29366.realExpGeometry`, `Papers.arxiv_2607_29366.realExpGeometry_erlangen`:
  every parameter-free $\mathcal{F}_{\exp}$-definable relation is a concept of $\mathcal{G}_{\exp}$,
  instantiated concretely over $\mathbb{R}$ (Remark 8.7).

## Source correspondence

- Compiled source:
  `stannett_-_factorised_symmetry_in_ultrapowers.tex`,
  Section 8.2.

## Formalization Notes

None.
-/

public section

open Filter FirstOrder FirstOrder.Language Topology

namespace Papers.arxiv_2607_29366

universe u v w z

section ExponentialLanguage

/-- Pure unary function language `{exp}` used to expand the ordered-field language. -/
@[expose] def expFuncLang : Language.{0, 0} where
  Functions
    | 1 => Unit
    | _ => PEmpty
  Relations _ := Empty

/-- First-order language `L_{F_exp} = {+, ·, 0, 1, ≤, exp}` of an ordered field expanded by a unary
function symbol `exp` (Section 8.2). -/
abbrev expFieldLang : Language.{0, 0} :=
  BaseKind.orderedField.lang.sum expFuncLang

/-- Canonical inclusion of the pure ordered-field language into `expFieldLang`. -/
abbrev expFieldHom : BaseKind.orderedField.lang →ᴸ expFieldLang :=
  LHom.sumInl

/-- The unary function symbol `exp` in `expFieldLang`. -/
@[expose] def expFuncSymb : expFieldLang.Functions 1 :=
  Sum.inr ()

/-- Expansion of a `BaseKind.orderedField.lang`-structure on `F` by a unary function
`expFn : F → F`. -/
@[expose, instance_reducible]
def expFieldStruct {F : Type w} [inst : BaseKind.orderedField.lang.Structure F] (expFn : F → F) :
    expFieldLang.Structure F :=
  @Language.sumStructure BaseKind.orderedField.lang expFuncLang F inst
    { funMap := fun {n} f xs ↦
        match n, f with
        | 1, () => expFn (xs 0)
        | 0, f => PEmpty.elim f
        | _ + 2, f => PEmpty.elim f
      RelMap := fun r _ ↦ Empty.elim r }

/-- The `expFieldHom`-reduct of `expFieldStruct expFn` equals the original ordered-field
structure. -/
theorem expFieldHom_reduct_eq {F : Type w} [inst : BaseKind.orderedField.lang.Structure F]
    (expFn : F → F) :
    @LHom.reduct BaseKind.orderedField.lang expFieldLang expFieldHom F (expFieldStruct expFn) =
      inst :=
  rfl

/-- `expFieldStruct expFn` is an expansion along `expFieldHom`. -/
theorem expFieldHom_isExpansionOn {F : Type w} [BaseKind.orderedField.lang.Structure F]
    (expFn : F → F) :
    let _ := expFieldStruct expFn
    expFieldHom.IsExpansionOn F :=
  let _ := expFieldStruct expFn
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Interpretation of `expFuncSymb` in `expFieldStruct expFn`. -/
theorem expFieldStruct_funMap_expFuncSymb {F : Type w} [BaseKind.orderedField.lang.Structure F]
    (expFn : F → F) (xs : Fin 1 → F) :
    let _ := expFieldStruct expFn
    Structure.funMap expFuncSymb xs = expFn (xs 0) :=
  rfl

/-- Coordinatewise lift `exp^U : F^U → F^U` of a unary function `expFn : F → F` to the ultrapower
`Ultrapower U F`. -/
@[expose] noncomputable def expUltrapowerMap {F : Type w} {I : Type z} (U : Ultrafilter I)
    (expFn : F → F) : Ultrapower U F → Ultrapower U F :=
  Quotient.map' (fun f i ↦ expFn (f i)) fun _ _ hEq ↦
    Eventually.mono hEq fun _ hi ↦ congrArg expFn hi

/-- Evaluation of `expUltrapowerMap` on a representative sequence `f : I → F`. -/
@[simp]
theorem expUltrapowerMap_coe {F : Type w} {I : Type z} (U : Ultrafilter I) (expFn : F → F)
    (f : I → F) :
    expUltrapowerMap U expFn (f : Ultrapower U F) = (fun i ↦ expFn (f i) : Ultrapower U F) :=
  rfl

/-- Interpretation of `expFuncSymb` in `Ultrapower U F` recovers `expUltrapowerMap U expFn`. -/
@[simp]
theorem ultrapower_funMap_expFuncSymb {F : Type w} [BaseKind.orderedField.lang.Structure F]
    (expFn : F → F) {I : Type z} (U : Ultrafilter I) (xs : Fin 1 → Ultrapower U F) :
    let _ := expFieldStruct expFn
    Structure.funMap expFuncSymb xs = expUltrapowerMap U expFn (xs 0) := by
  let _ := expFieldStruct expFn
  rcases Quotient.exists_rep (xs 0) with ⟨f, hf⟩
  have h1 : Structure.funMap expFuncSymb xs =
      Structure.funMap expFuncSymb (fun (_ : Fin 1) ↦ (f : Ultrapower U F)) := by
    congr 1
    ext k
    fin_cases k
    exact hf.symm
  refine h1.trans ((Ultraproduct.funMap_cast (L := expFieldLang) (M := fun _ : I ↦ F)
    expFuncSymb (fun _ ↦ f)).trans ?_)
  rw [← hf]
  rfl

end ExponentialLanguage

section ExponentialGeometry

/-- Unary origin relation `O(x) ↔ x = 0` on `F^d` (Section 8.2). -/
@[expose] def originRel (d : ℕ) (F : Type w) [Zero F] : Set (Fin 1 → Fin d → F) :=
  { xs | xs 0 = 0 }

/-- Membership characterization for `originRel`. -/
@[simp]
theorem mem_originRel_iff {d : ℕ} {F : Type w} [Zero F] (xs : Fin 1 → Fin d → F) :
    xs ∈ originRel d F ↔ xs 0 = 0 :=
  Iff.rfl

/-- Unary standard basis point relation `E_i(x) ↔ x = e_i` on `F^d` (Section 8.2). -/
@[expose] def basisRel (d : ℕ) (F : Type w) [Zero F] [One F] (i : Fin d) :
    Set (Fin 1 → Fin d → F) :=
  { xs | xs 0 = Pi.single i 1 }

/-- Membership characterization for `basisRel`. -/
@[simp]
theorem mem_basisRel_iff {d : ℕ} {F : Type w} [Zero F] [One F] (i : Fin d)
    (xs : Fin 1 → Fin d → F) :
    xs ∈ basisRel d F i ↔ xs 0 = Pi.single i 1 :=
  Iff.rfl

/-- Binary exponential graph relation `Γ_exp(p, q)` on `F^d` for `d ≥ 2`: `p` lies on the first
coordinate axis, `q` lies on the second coordinate axis, and `q₁ = expFn p₀` (Section 8.2). -/
@[expose] def expGraphRel {d : ℕ} (hd : 2 ≤ d) {F : Type w} [Zero F] (expFn : F → F) :
    Set (Fin 2 → Fin d → F) :=
  { xs | (∀ j : Fin d, j ≠ ⟨0, by omega⟩ → xs 0 j = 0) ∧
         (∀ j : Fin d, j ≠ ⟨1, by omega⟩ → xs 1 j = 0) ∧
         xs 1 ⟨1, by omega⟩ = expFn (xs 0 ⟨0, by omega⟩) }

/-- Membership characterization for `expGraphRel`. -/
@[simp]
theorem mem_expGraphRel_iff {d : ℕ} (hd : 2 ≤ d) {F : Type w} [Zero F] (expFn : F → F)
    (xs : Fin 2 → Fin d → F) :
    xs ∈ expGraphRel hd expFn ↔
      (∀ j : Fin d, j ≠ ⟨0, by omega⟩ → xs 0 j = 0) ∧
      (∀ j : Fin d, j ≠ ⟨1, by omega⟩ → xs 1 j = 0) ∧
      xs 1 ⟨1, by omega⟩ = expFn (xs 0 ⟨0, by omega⟩) :=
  Iff.rfl

private noncomputable def expZeroTerm (α : Type*) : expFieldLang.Term α :=
  expFieldHom.onTerm (LHom.sumInl.onTerm (0 : Language.ring.Term α))

private noncomputable def expOneTerm (α : Type*) : expFieldLang.Term α :=
  expFieldHom.onTerm (LHom.sumInl.onTerm (1 : Language.ring.Term α))

private theorem realize_expZeroTerm {M : Type w} [sM : expFieldLang.Structure M]
    (hM : let _ := expFieldHom.reduct M; M ⊨ BaseKind.orderedField.theory)
    {α : Type*} (v : α → M) :
    let _ := @BaseKind.toField .orderedField M (expFieldHom.reduct M) hM
    Term.realize v (expZeroTerm α) = (0 : M) := by
  let sOrd := expFieldHom.reduct M
  let rM : Language.ring.Structure M :=
    @FirstOrder.OrderedRing.ringStructureOfOrderedRingStructure M sOrd
  have _ : @Theory.Model Language.ring M rM Theory.field :=
    @FirstOrder.OrderedRing.modelField_of_model_orderedField M sOrd hM
  let _ := @BaseKind.toField .orderedField M sOrd hM
  let _ := @FirstOrder.OrderedRing.compatibleRingOfModelOrderedField M sOrd hM
  have hExp1 : @LHom.IsExpansionOn BaseKind.orderedField.lang expFieldLang expFieldHom M sOrd sM :=
    LHom.isExpansionOn_reduct expFieldHom M
  have hExp0 : @LHom.IsExpansionOn Language.ring BaseKind.orderedField.lang LHom.sumInl M rM sOrd :=
    ⟨fun _ _ ↦ rfl, fun r _ ↦ isEmptyElim r⟩
  rw [expZeroTerm,
    @LHom.realize_onTerm BaseKind.orderedField.lang expFieldLang M sOrd α sM expFieldHom hExp1,
    @LHom.realize_onTerm Language.ring BaseKind.orderedField.lang M rM α sOrd LHom.sumInl hExp0]
  exact FirstOrder.Ring.realize_zero v

private theorem realize_expOneTerm {M : Type w} [sM : expFieldLang.Structure M]
    (hM : let _ := expFieldHom.reduct M; M ⊨ BaseKind.orderedField.theory)
    {α : Type*} (v : α → M) :
    let _ := @BaseKind.toField .orderedField M (expFieldHom.reduct M) hM
    Term.realize v (expOneTerm α) = (1 : M) := by
  let sOrd := expFieldHom.reduct M
  let rM : Language.ring.Structure M :=
    @FirstOrder.OrderedRing.ringStructureOfOrderedRingStructure M sOrd
  have _ : @Theory.Model Language.ring M rM Theory.field :=
    @FirstOrder.OrderedRing.modelField_of_model_orderedField M sOrd hM
  let _ := @BaseKind.toField .orderedField M sOrd hM
  let _ := @FirstOrder.OrderedRing.compatibleRingOfModelOrderedField M sOrd hM
  have hExp1 : @LHom.IsExpansionOn BaseKind.orderedField.lang expFieldLang expFieldHom M sOrd sM :=
    LHom.isExpansionOn_reduct expFieldHom M
  have hExp0 : @LHom.IsExpansionOn Language.ring BaseKind.orderedField.lang LHom.sumInl M rM sOrd :=
    ⟨fun _ _ ↦ rfl, fun r _ ↦ isEmptyElim r⟩
  rw [expOneTerm,
    @LHom.realize_onTerm BaseKind.orderedField.lang expFieldLang M sOrd α sM expFieldHom hExp1,
    @LHom.realize_onTerm Language.ring BaseKind.orderedField.lang M rM α sOrd LHom.sumInl hExp0]
  exact FirstOrder.Ring.realize_one v

/-- Parameter-free `expFieldLang`-formula defining the origin relation `O` on `F^d`. -/
noncomputable def originFormula (d : ℕ) : expFieldLang.Formula (Fin (1 * d)) :=
  Formula.iInf fun j : Fin d ↦
    Term.equal (Term.var (finProdFinEquiv (0, j))) (expZeroTerm (Fin (1 * d)))

/-- Parameter-free `expFieldLang`-formula defining the `i`-th standard basis relation `E_i` on
`F^d`. -/
noncomputable def basisFormula (d : ℕ) (i : Fin d) : expFieldLang.Formula (Fin (1 * d)) :=
  Formula.iInf fun j : Fin d ↦
    if j = i then
      Term.equal (Term.var (finProdFinEquiv (0, j))) (expOneTerm (Fin (1 * d)))
    else
      Term.equal (Term.var (finProdFinEquiv (0, j))) (expZeroTerm (Fin (1 * d)))

/-- Parameter-free `expFieldLang`-formula defining the exponential graph relation `Γ_exp` on
`F^d` for `d ≥ 2`. -/
noncomputable def expGraphFormula {d : ℕ} (hd : 2 ≤ d) : expFieldLang.Formula (Fin (2 * d)) :=
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  (Formula.iInf fun j : Fin d ↦
    if j = i0 then ⊤
    else Term.equal (Term.var (finProdFinEquiv (0, j))) (expZeroTerm (Fin (2 * d)))) ⊓
  (Formula.iInf fun j : Fin d ↦
    if j = i1 then ⊤
    else Term.equal (Term.var (finProdFinEquiv (1, j))) (expZeroTerm (Fin (2 * d)))) ⊓
  Term.equal (Term.var (finProdFinEquiv (1, i1)))
    (expFuncSymb.apply₁ (Term.var (finProdFinEquiv (0, i0))))

private theorem realize_originFormula {d : ℕ} {M : Type w} [expFieldLang.Structure M]
    (hM : let _ := expFieldHom.reduct M; M ⊨ BaseKind.orderedField.theory)
    (xs : Fin 1 → Fin d → M) :
    (originFormula d).Realize (coordPack xs) ↔
      let _ := @BaseKind.toField .orderedField M (expFieldHom.reduct M) hM
      xs ∈ originRel d M := by
  let _ := @BaseKind.toField .orderedField M (expFieldHom.reduct M) hM
  simp only [originFormula, Formula.realize_iInf, Formula.realize_equal, Term.realize_var,
    coordPack_finProd, realize_expZeroTerm hM, mem_originRel_iff, funext_iff]
  rfl

private theorem realize_basisFormula {d : ℕ} (i : Fin d) {M : Type w} [expFieldLang.Structure M]
    (hM : let _ := expFieldHom.reduct M; M ⊨ BaseKind.orderedField.theory)
    (xs : Fin 1 → Fin d → M) :
    (basisFormula d i).Realize (coordPack xs) ↔
      let _ := @BaseKind.toField .orderedField M (expFieldHom.reduct M) hM
      xs ∈ basisRel d M i := by
  let _ := @BaseKind.toField .orderedField M (expFieldHom.reduct M) hM
  simp only [basisFormula, Formula.realize_iInf, mem_basisRel_iff, funext_iff, Pi.single_apply]
  refine forall_congr' fun j ↦ ?_
  split_ifs with hj
  · simp only [Formula.realize_equal, Term.realize_var, coordPack_finProd, realize_expOneTerm hM]
  · simp only [Formula.realize_equal, Term.realize_var, coordPack_finProd, realize_expZeroTerm hM]

private theorem realize_expGraphFormula {d : ℕ} (hd : 2 ≤ d) {M : Type w} [expFieldLang.Structure M]
    (hM : let _ := expFieldHom.reduct M; M ⊨ BaseKind.orderedField.theory)
    (expM : M → M) (hexp : ∀ x : M, Structure.funMap expFuncSymb ![x] = expM x)
    (xs : Fin 2 → Fin d → M) :
    (expGraphFormula hd).Realize (coordPack xs) ↔
      let _ := @BaseKind.toField .orderedField M (expFieldHom.reduct M) hM
      xs ∈ expGraphRel hd expM := by
  let _ := @BaseKind.toField .orderedField M (expFieldHom.reduct M) hM
  rw [expGraphFormula, Formula.realize_inf, Formula.realize_inf, mem_expGraphRel_iff]
  have h1 : (Formula.iInf fun j : Fin d ↦
      if j = ⟨0, by omega⟩ then (⊤ : expFieldLang.Formula (Fin (2 * d)))
      else Term.equal (Term.var (finProdFinEquiv (0, j))) (expZeroTerm (Fin (2 * d)))).Realize
        (coordPack xs) ↔
      ∀ j : Fin d, j ≠ ⟨0, by omega⟩ → xs 0 j = 0 := by
    rw [Formula.realize_iInf]
    refine forall_congr' fun j ↦ ?_
    split_ifs with hj
    · simp [hj]
    · simp only [Formula.realize_equal, Term.realize_var, coordPack_finProd,
        realize_expZeroTerm hM, hj, ne_eq, not_false_eq_true, forall_true_left]
  have h2 : (Formula.iInf fun j : Fin d ↦
      if j = ⟨1, by omega⟩ then (⊤ : expFieldLang.Formula (Fin (2 * d)))
      else Term.equal (Term.var (finProdFinEquiv (1, j))) (expZeroTerm (Fin (2 * d)))).Realize
        (coordPack xs) ↔
      ∀ j : Fin d, j ≠ ⟨1, by omega⟩ → xs 1 j = 0 := by
    rw [Formula.realize_iInf]
    refine forall_congr' fun j ↦ ?_
    split_ifs with hj
    · simp [hj]
    · simp only [Formula.realize_equal, Term.realize_var, coordPack_finProd,
        realize_expZeroTerm hM, hj, ne_eq, not_false_eq_true, forall_true_left]
  have h3 : (Term.equal (Term.var (finProdFinEquiv (1, ⟨1, by omega⟩)))
      (expFuncSymb.apply₁ (Term.var (finProdFinEquiv (0, ⟨0, by omega⟩))))).Realize
        (coordPack xs) ↔
      xs 1 ⟨1, by omega⟩ = expM (xs 0 ⟨0, by omega⟩) := by
    rw [Formula.realize_equal, Term.realize_var, coordPack_finProd, Functions.apply₁,
      Term.realize_func]
    have hvec : (fun i : Fin 1 ↦ Term.realize (coordPack xs)
        (![(Term.var (finProdFinEquiv (0, ⟨0, by omega⟩)) :
          expFieldLang.Term (Fin (2 * d)))] i)) = ![xs 0 ⟨0, by omega⟩] := by
      ext i
      fin_cases i
      simp
    rw [hvec, hexp]
  rw [h1, h2, h3, and_assoc]

/-- Arities of the `d + 2` auxiliary primitives of `expGeometry`: index `0` is `O` (arity 1),
index `1` is `Γ_exp` (arity 2), and index `i + 2` is `E_i` (arity 1). -/
@[expose] def expPrimArity (d : ℕ) : Fin (d + 2) → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨_ + 2, _⟩ => 1

/-- Index of the origin relation `O` among the primitives of `expGeometry`. -/
@[expose] def originPrimIdx (d : ℕ) : Fin (d + 2) :=
  ⟨0, by omega⟩

/-- Index of the exponential graph relation `Γ_exp` among the primitives of `expGeometry`. -/
@[expose] def expGraphPrimIdx (d : ℕ) : Fin (d + 2) :=
  ⟨1, by omega⟩

/-- Index of the `i`-th standard basis relation `E_i` among the primitives of `expGeometry`. -/
@[expose] def basisPrimIdx {d : ℕ} (i : Fin d) : Fin (d + 2) :=
  ⟨i.1 + 2, by omega⟩

/-- Defining `expFieldLang`-formulas for the `d + 2` auxiliary primitives of `expGeometry`. -/
noncomputable def expPrimFormula {d : ℕ} (hd : 2 ≤ d) :
    (k : Fin (d + 2)) → expFieldLang.Formula (Fin (expPrimArity d k * d))
  | ⟨0, _⟩ => originFormula d
  | ⟨1, _⟩ => expGraphFormula hd
  | ⟨i + 2, hi⟩ => basisFormula d ⟨i, by omega⟩

/-- The frame-expanded exponential coordinate geometry
`G_exp = ⟨F^d; Bw, O, E_1, ..., E_d, Γ_exp⟩` over an ordered field `F` expanded by `expFn`
for `d ≥ 2` (Section 8.2). -/
@[expose] noncomputable def expGeometry {d : ℕ} (hd : 2 ≤ d) (F : Type w)
    [(BaseKind.orderedField.lang).Structure F] [hF : F ⊨ BaseKind.orderedField.theory]
    (expFn : F → F) :
    let _ := expFieldStruct expFn
    CoordGeometry .orderedField expFieldHom d F :=
  let _ := expFieldStruct expFn
  { baseModel := hF
    numPrims := d + 2
    arity := expPrimArity d
    primFormula := expPrimFormula hd }

/-- Characterization of the origin primitive of `expGeometry`. -/
@[simp]
theorem expGeometry_primRel_origin {d : ℕ} (hd : 2 ≤ d) (F : Type w)
    [(BaseKind.orderedField.lang).Structure F] [hF : F ⊨ BaseKind.orderedField.theory]
    (expFn : F → F) (xs : Fin 1 → Fin d → F) :
    let _ := expFieldStruct expFn
    let _ := BaseKind.toField .orderedField F
    xs ∈ (expGeometry hd F expFn).primRel (originPrimIdx d) ↔ xs ∈ originRel d F := by
  let _ := expFieldStruct expFn
  exact realize_originFormula hF xs

/-- Characterization of the `i`-th basis primitive of `expGeometry`. -/
@[simp]
theorem expGeometry_primRel_basis {d : ℕ} (hd : 2 ≤ d) (F : Type w)
    [(BaseKind.orderedField.lang).Structure F] [hF : F ⊨ BaseKind.orderedField.theory]
    (expFn : F → F) (i : Fin d) (xs : Fin 1 → Fin d → F) :
    let _ := expFieldStruct expFn
    let _ := BaseKind.toField .orderedField F
    xs ∈ (expGeometry hd F expFn).primRel (basisPrimIdx i) ↔ xs ∈ basisRel d F i := by
  let _ := expFieldStruct expFn
  exact realize_basisFormula i hF xs

/-- Characterization of the exponential graph primitive `Γ_exp` of `expGeometry`. -/
@[simp]
theorem expGeometry_primRel_expGraph {d : ℕ} (hd : 2 ≤ d) (F : Type w)
    [(BaseKind.orderedField.lang).Structure F] [hF : F ⊨ BaseKind.orderedField.theory]
    (expFn : F → F) (xs : Fin 2 → Fin d → F) :
    let _ := expFieldStruct expFn
    let _ := BaseKind.toField .orderedField F
    xs ∈ (expGeometry hd F expFn).primRel (expGraphPrimIdx d) ↔ xs ∈ expGraphRel hd expFn := by
  let _ := expFieldStruct expFn
  exact realize_expGraphFormula hd hF expFn (fun _ ↦ rfl) xs

/-- Characterization of the origin primitive in the ultrapower geometry
`(expGeometry hd F expFn).ultrapower U`. -/
@[simp]
theorem expGeometry_ultrapower_primRel_origin {d : ℕ} (hd : 2 ≤ d) (F : Type w)
    [(BaseKind.orderedField.lang).Structure F] [hF : F ⊨ BaseKind.orderedField.theory]
    (expFn : F → F) {I : Type z} (U : Ultrafilter I) (xs : Fin 1 → Fin d → Ultrapower U F) :
    let _ := expFieldStruct expFn
    let _ := @BaseKind.toField .orderedField (Ultrapower U F)
      (expFieldHom.reduct (Ultrapower U F)) ((expGeometry hd F expFn).ultrapower U).baseModel
    xs ∈ ((expGeometry hd F expFn).ultrapower U).primRel (originPrimIdx d) ↔
      xs ∈ originRel d (Ultrapower U F) := by
  let _ := expFieldStruct expFn
  exact realize_originFormula ((expGeometry hd F expFn).ultrapower U).baseModel xs

/-- Characterization of the `i`-th basis primitive in the ultrapower geometry
`(expGeometry hd F expFn).ultrapower U`. -/
@[simp]
theorem expGeometry_ultrapower_primRel_basis {d : ℕ} (hd : 2 ≤ d) (F : Type w)
    [(BaseKind.orderedField.lang).Structure F] [hF : F ⊨ BaseKind.orderedField.theory]
    (expFn : F → F) {I : Type z} (U : Ultrafilter I) (i : Fin d)
    (xs : Fin 1 → Fin d → Ultrapower U F) :
    let _ := expFieldStruct expFn
    let _ := @BaseKind.toField .orderedField (Ultrapower U F)
      (expFieldHom.reduct (Ultrapower U F)) ((expGeometry hd F expFn).ultrapower U).baseModel
    xs ∈ ((expGeometry hd F expFn).ultrapower U).primRel (basisPrimIdx i) ↔
      xs ∈ basisRel d (Ultrapower U F) i := by
  let _ := expFieldStruct expFn
  exact realize_basisFormula i ((expGeometry hd F expFn).ultrapower U).baseModel xs

/-- Characterization of the exponential graph primitive `Γ_exp` in the ultrapower geometry
`(expGeometry hd F expFn).ultrapower U`. -/
@[simp]
theorem expGeometry_ultrapower_primRel_expGraph {d : ℕ} (hd : 2 ≤ d) (F : Type w)
    [(BaseKind.orderedField.lang).Structure F] [hF : F ⊨ BaseKind.orderedField.theory]
    (expFn : F → F) {I : Type z} (U : Ultrafilter I) (xs : Fin 2 → Fin d → Ultrapower U F) :
    let _ := expFieldStruct expFn
    let _ := @BaseKind.toField .orderedField (Ultrapower U F)
      (expFieldHom.reduct (Ultrapower U F)) ((expGeometry hd F expFn).ultrapower U).baseModel
    xs ∈ ((expGeometry hd F expFn).ultrapower U).primRel (expGraphPrimIdx d) ↔
      xs ∈ expGraphRel hd (expUltrapowerMap U expFn) := by
  let _ := expFieldStruct expFn
  exact realize_expGraphFormula hd ((expGeometry hd F expFn).ultrapower U).baseModel
    (expUltrapowerMap U expFn) (fun x ↦ ultrapower_funMap_expFuncSymb expFn U ![x]) xs

end ExponentialGeometry

section NonDefinabilityOverReals

/-- Canonical `BaseKind.orderedField.lang`-structure on `ℝ` matching `TauCeti` semialgebraic
definability. -/
@[expose, instance_reducible]
noncomputable def realOrdStruct : (BaseKind.orderedField.lang).Structure ℝ :=
  @Language.sumStructure Language.ring Language.order ℝ
    (FirstOrder.Ring.compatibleRingOfRing ℝ).toStructure (Language.orderStructure ℝ)

/-- Canonical `BaseKind.orderedField.lang`-model on `ℝ` matching `realOrdStruct`. -/
theorem real_orderedFieldModel :
    let _ := realOrdStruct
    ℝ ⊨ BaseKind.orderedField.theory := by
  let _ := realOrdStruct
  let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
  have _ : (Language.ring.sum Language.order).OrderedStructure ℝ := ⟨fun _ ↦ Iff.rfl⟩
  change ℝ ⊨ Theory.orderedField
  exact FirstOrder.OrderedRing.instModelOrderedField

private theorem real_baseToField_zero :
    let _ := realOrdStruct
    (0 : ℝ) =
      (let _ := @BaseKind.toField .orderedField ℝ realOrdStruct real_orderedFieldModel;
       (0 : ℝ)) := by
  let _ := realOrdStruct
  let _ := expFieldStruct Real.exp
  have h0 := realize_expZeroTerm (M := ℝ) (sM := expFieldStruct Real.exp)
    real_orderedFieldModel (fun _ : Unit ↦ (0 : ℝ))
  have h1 : Term.realize (fun _ : Unit ↦ (0 : ℝ)) (expZeroTerm Unit) = (0 : ℝ) := by
    let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
    let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
    have hExp0 : @LHom.IsExpansionOn Language.ring BaseKind.orderedField.lang LHom.sumInl ℝ
        (FirstOrder.Ring.compatibleRingOfRing ℝ).toStructure realOrdStruct :=
      ⟨fun _ _ ↦ rfl, fun r _ ↦ isEmptyElim r⟩
    have hExp1 : @LHom.IsExpansionOn BaseKind.orderedField.lang expFieldLang expFieldHom ℝ
        realOrdStruct (expFieldStruct Real.exp) :=
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    rw [expZeroTerm,
      @LHom.realize_onTerm BaseKind.orderedField.lang expFieldLang ℝ realOrdStruct Unit
        (expFieldStruct Real.exp) expFieldHom hExp1,
      @LHom.realize_onTerm Language.ring BaseKind.orderedField.lang ℝ
        (FirstOrder.Ring.compatibleRingOfRing ℝ).toStructure Unit realOrdStruct LHom.sumInl hExp0]
    exact FirstOrder.Ring.realize_zero (fun _ : Unit ↦ (0 : ℝ))
  exact h1.symm.trans h0

/-- Concrete real exponential coordinate geometry `G_exp` on `ℝ^d` (`d ≥ 2`). -/
@[expose] noncomputable def realExpGeometry {d : ℕ} (hd : 2 ≤ d) :
    let _ := realOrdStruct
    let _ := expFieldStruct Real.exp
    CoordGeometry .orderedField expFieldHom d ℝ :=
  let _ := realOrdStruct
  let _ : ℝ ⊨ BaseKind.orderedField.theory := real_orderedFieldModel
  let _ := expFieldStruct Real.exp
  expGeometry hd ℝ Real.exp

private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ ∑ i ∈ s, f i x) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfn : (fun x : ℝ ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_insert ha
    rw [hfn]
    simpa only [add_zero] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem interior_expGraph_eq_empty :
    interior { z : Fin 2 → ℝ | z 1 = Real.exp (z 0) } = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  have hmem : z ∈ { w : Fin 2 → ℝ | w 1 = Real.exp (w 0) } := interior_subset hz
  have hnhds : { w : Fin 2 → ℝ | w 1 = Real.exp (w 0) } ∈ 𝓝 z :=
    mem_interior_iff_mem_nhds.mp hz
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let w : Fin 2 → ℝ := ![z 0, z 1 + ε / 2]
  have hwball : w ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    fin_cases i
    · simpa [w] using hε
    · dsimp only [w]
      change |z 1 + ε / 2 - z 1| < ε
      rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith
  have hw : w 1 = Real.exp (w 0) := hball hwball
  simp only [w, Matrix.cons_val_one, Matrix.cons_val_zero] at hw
  have hz' : z 1 = Real.exp (z 0) := hmem
  linarith

private theorem tendsto_poly_mul_exp_neg_mul_atTop_zero (q : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ q.eval x * Real.exp (-(c * x))) atTop (𝓝 0) := by
  have hsum : (fun x : ℝ ↦ q.eval x * Real.exp (-(c * x))) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (q.natDegree + 1),
        q.coeff k * (x ^ k * Real.exp (-(c * x))) := by
    ext x
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  refine tendsto_finset_sum_zero _ _ fun k _ ↦ ?_
  have hterm : Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-(c * x))) atTop (𝓝 0) := by
    have hrpow := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) c hc
    refine hrpow.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_natCast, neg_mul]
  simpa using hterm.const_mul (q.coeff k)

private theorem not_tendsto_eval_atTop_zero_of_ne_zero {q : Polynomial ℝ} (hq : q ≠ 0) :
    ¬ Tendsto (fun x : ℝ ↦ q.eval x) atTop (𝓝 0) := by
  intro h0
  set n := q.natDegree
  have hinv_pow : ∀ m : ℕ, 0 < m → Tendsto (fun x : ℝ ↦ (x ^ m)⁻¹) atTop (𝓝 0) := fun m hm ↦
    (tendsto_pow_atTop hm.ne').inv_tendsto_atTop
  have hmul_zero : Tendsto (fun x : ℝ ↦ q.eval x * (x ^ n)⁻¹) atTop (𝓝 0) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simpa [hn] using h0
    · simpa using h0.mul (hinv_pow n hn)
  have hmul_lead : Tendsto (fun x : ℝ ↦ q.eval x * (x ^ n)⁻¹) atTop (𝓝 (q.coeff n)) := by
    have htail : Tendsto
        (fun x : ℝ ↦ q.coeff n + ∑ k ∈ Finset.range n, q.coeff k * (x ^ (n - k))⁻¹)
        atTop (𝓝 (q.coeff n)) := by
      have hsum0 : Tendsto (fun x : ℝ ↦ ∑ k ∈ Finset.range n, q.coeff k * (x ^ (n - k))⁻¹)
          atTop (𝓝 0) := by
        refine tendsto_finset_sum_zero _ _ fun k hk ↦ ?_
        have hkn : 0 < n - k := Nat.sub_pos_of_lt (Finset.mem_range.mp hk)
        simpa using (hinv_pow (n - k) hkn).const_mul (q.coeff k)
      simpa using tendsto_const_nhds.add hsum0
    refine htail.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx0 : x ≠ 0 := hx.ne'
    dsimp only [n]
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_mul, Finset.sum_mul]
    conv_rhs => rw [add_comm]
    congr 1
    · rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero q.natDegree hx0), mul_one]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ q.natDegree := (Finset.mem_range.mp hk).le
      rw [mul_assoc]
      congr 1
      have hpow : x ^ (q.natDegree - k) * x ^ k = x ^ q.natDegree := by
        rw [← pow_add, add_comm, Nat.add_sub_of_le hle]
      field_simp [pow_ne_zero _ hx0]
      exact hpow.symm
  have hlead0 : q.coeff n = 0 := tendsto_nhds_unique hmul_lead hmul_zero
  exact Polynomial.leadingCoeff_ne_zero.mpr hq hlead0

private theorem mvPoly_eval_exp_eq_zero_imp_eq_zero (P : MvPolynomial (Fin 2) ℝ)
    (hP : ∀ x : ℝ, MvPolynomial.eval ![x, Real.exp x] P = 0) :
    P = 0 := by
  by_contra hP0
  let Q : MvPolynomial (Fin 2) ℝ := MvPolynomial.rename (Equiv.swap 0 1) P
  have hQ0 : Q ≠ 0 := by
    intro hQ
    have hP' : MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1) P = 0 := hQ
    exact hP0 ((MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).injective
      (hP'.trans (map_zero _).symm))
  have hQ : ∀ x : ℝ, MvPolynomial.eval ![Real.exp x, x] Q = 0 := fun x ↦ by
    rw [MvPolynomial.eval_rename]
    have hcomp : (![Real.exp x, x] ∘ Equiv.swap (0 : Fin 2) 1) = ![x, Real.exp x] := by
      ext i
      fin_cases i <;> rfl
    rw [hcomp]
    exact hP x
  let R : Polynomial (MvPolynomial (Fin 1) ℝ) := MvPolynomial.finSuccEquiv ℝ 1 Q
  have hR0 : R ≠ 0 := by
    intro hR
    exact hQ0 ((MvPolynomial.finSuccEquiv ℝ 1).injective (hR.trans (map_zero _).symm))
  let e1 : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval fun _ : Fin 1 ↦ Polynomial.X
  let e1Inv : Polynomial ℝ →ₐ[ℝ] MvPolynomial (Fin 1) ℝ :=
    Polynomial.aeval (MvPolynomial.X 0)
  have he1_left : ∀ f : MvPolynomial (Fin 1) ℝ, e1Inv (e1 f) = f := by
    intro f
    have hcomp : e1Inv.comp e1 = AlgHom.id ℝ (MvPolynomial (Fin 1) ℝ) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      simp [e1, e1Inv]
    exact congrArg (fun φ : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] MvPolynomial (Fin 1) ℝ ↦ φ f) hcomp
  have he1_eval : ∀ (f : MvPolynomial (Fin 1) ℝ) (x : ℝ),
      (e1 f).eval x = MvPolynomial.eval ![x] f := by
    intro f x
    have hcomp : (Polynomial.aeval x).comp e1 = MvPolynomial.aeval ![x] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      simp [e1]
    exact congrArg (fun φ : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] ℝ ↦ φ f) hcomp
  let m := R.natDegree
  have hlead_ne : e1 (R.coeff m) ≠ 0 := by
    intro h0
    have hRm : R.coeff m = 0 := by
      calc R.coeff m = e1Inv (e1 (R.coeff m)) := (he1_left (R.coeff m)).symm
        _ = e1Inv 0 := congrArg e1Inv h0
        _ = 0 := map_zero e1Inv
    exact Polynomial.leadingCoeff_ne_zero.mpr hR0 hRm
  have hvanish : ∀ x : ℝ,
      (e1 (R.coeff m)).eval x +
        ∑ j ∈ Finset.range m,
          (e1 (R.coeff j)).eval x * Real.exp (-(((m - j : ℕ) : ℝ) * x)) = 0 := by
    intro x
    have hcons : Fin.cons (Real.exp x) ![x] = ![Real.exp x, x] := by
      ext i
      fin_cases i <;> rfl
    have hQx : Polynomial.eval (Real.exp x) (Polynomial.map (MvPolynomial.eval ![x]) R) = 0 := by
      rw [← MvPolynomial.eval_eq_eval_mv_eval' ![x] (Real.exp x) Q, hcons]
      exact hQ x
    have hsum : ∑ j ∈ Finset.range (m + 1),
        (e1 (R.coeff j)).eval x * (Real.exp x) ^ j = 0 := by
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le
        (Nat.lt_succ_self m))] at hQx
      simpa only [Polynomial.coeff_map, he1_eval] using hQx
    have hmul : (∑ j ∈ Finset.range (m + 1),
        (e1 (R.coeff j)).eval x * (Real.exp x) ^ j) * Real.exp (-((m : ℝ) * x)) = 0 := by
      rw [hsum, zero_mul]
    rw [Finset.sum_range_succ, add_mul, Finset.sum_mul, add_comm] at hmul
    have hlead_term : (e1 (R.coeff m)).eval x * (Real.exp x) ^ m * Real.exp (-((m : ℝ) * x)) =
        (e1 (R.coeff m)).eval x := by
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [hlead_term] at hmul
    rw [← hmul]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := (Finset.mem_range.mp hj).le
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    rw [Nat.cast_sub hjm]
    ring
  have htail_tendsto : Tendsto
      (fun x : ℝ ↦ ∑ j ∈ Finset.range m,
        (e1 (R.coeff j)).eval x * Real.exp (-(((m - j : ℕ) : ℝ) * x)))
      atTop (𝓝 0) := by
    refine tendsto_finset_sum_zero _ _ fun j hj ↦ ?_
    have hc : (0 : ℝ) < ((m - j : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Finset.mem_range.mp hj))
    exact tendsto_poly_mul_exp_neg_mul_atTop_zero (e1 (R.coeff j)) hc
  have hlead_tendsto : Tendsto (fun x : ℝ ↦ (e1 (R.coeff m)).eval x) atTop (𝓝 0) := by
    have hneg : (fun x : ℝ ↦ (e1 (R.coeff m)).eval x) =
        fun x : ℝ ↦ -(∑ j ∈ Finset.range m,
          (e1 (R.coeff j)).eval x * Real.exp (-(((m - j : ℕ) : ℝ) * x))) := funext fun x ↦ by
      linarith [hvanish x]
    rw [hneg]
    simpa using htail_tendsto.neg
  exact not_tendsto_eval_atTop_zero_of_ne_zero hlead_ne hlead_tendsto

/-- **Remark 8.3**: over `ℝ`, the exponential graph relation `Γ_exp` is not parameter-free
definable in the pure ordered-field language `⟨ℝ; +, ·, 0, 1, ≤⟩`. -/
theorem not_isBaseDefinable_realExpGraph {d : ℕ} (hd : 2 ≤ d) :
    let _ := realOrdStruct
    ¬ IsBaseDefinable BaseKind.orderedField.lang ℝ (expGraphRel hd Real.exp) := by
  let _ := realOrdStruct
  dsimp only
  intro hdef
  have huniv : (Set.univ : Set ℝ).Definable (Language.ring.sum Language.order)
      ((coordPackEquiv 2 d ℝ) '' expGraphRel hd Real.exp) :=
    (isBaseDefinable_iff.mp hdef).mono (Set.empty_subset Set.univ)
  have hsa : TauCeti.IsSemialgebraic ((coordPackEquiv 2 d ℝ) '' expGraphRel hd Real.exp) :=
    TauCeti.isSemialgebraic_iff_definable_real.mpr huniv
  let ι : Fin 2 → Fin (2 * d) :=
    ![finProdFinEquiv (0, ⟨0, by omega⟩), finProdFinEquiv (1, ⟨1, by omega⟩)]
  have hproj : TauCeti.IsSemialgebraic
      ((fun v : Fin (2 * d) → ℝ ↦ v ∘ ι) ''
        ((coordPackEquiv 2 d ℝ) '' expGraphRel hd Real.exp)) :=
    hsa.image_comp ι
  have hgraph_eq : (fun v : Fin (2 * d) → ℝ ↦ v ∘ ι) ''
      ((coordPackEquiv 2 d ℝ) '' expGraphRel hd Real.exp) =
      { z : Fin 2 → ℝ | z 1 = Real.exp (z 0) } := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, ⟨xs, hxs, rfl⟩, rfl⟩
      rw [mem_expGraphRel_iff] at hxs
      simp only [Function.comp_apply, ι, Matrix.cons_val_one, Matrix.cons_val_zero]
      change coordPack xs (finProdFinEquiv (1, ⟨1, by omega⟩)) =
        Real.exp (coordPack xs (finProdFinEquiv (0, ⟨0, by omega⟩)))
      rw [coordPack_finProd, coordPack_finProd]
      exact hxs.2.2
    · intro hz
      let xs : Fin 2 → Fin d → ℝ :=
        ![Pi.single ⟨0, by omega⟩ (z 0), Pi.single ⟨1, by omega⟩ (z 1)]
      refine ⟨coordPack xs, ⟨xs, ?_, rfl⟩, ?_⟩
      · rw [mem_expGraphRel_iff]
        refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
        · simp [xs, Pi.single_eq_of_ne hj]
        · simp [xs, Pi.single_eq_of_ne hj]
        · simpa [xs] using hz
      · ext i
        fin_cases i <;> simp [ι, xs]
  rw [hgraph_eq] at hproj
  obtain ⟨P, hP0, hP⟩ :=
    hproj.exists_ne_zero_polynomial_of_interior_eq_empty interior_expGraph_eq_empty
  exact hP0 (mvPoly_eval_exp_eq_zero_imp_eq_zero P fun x ↦ hP ![x, Real.exp x] rfl)

/-- **Remark 8.3 (Failure of FFD)**: over `ℝ` with `d ≥ 2`, the frame-expanded exponential
coordinate geometry `realExpGeometry hd` is not finitely field-definable. -/
theorem not_isFFD_realExpGeometry {d : ℕ} (hd : 2 ≤ d) :
    let _ := realOrdStruct
    let _ := expFieldStruct Real.exp
    ¬ (realExpGeometry hd).IsFFD := by
  let _ := realOrdStruct
  let _ := expFieldStruct Real.exp
  dsimp only
  intro hFFD
  have hgraph : IsBaseDefinable BaseKind.orderedField.lang ℝ
      ((realExpGeometry hd).primRel (expGraphPrimIdx d)) :=
    hFFD.primRel_isBaseDefinable (expGraphPrimIdx d)
  have hrel : (realExpGeometry hd).primRel (expGraphPrimIdx d) = expGraphRel hd Real.exp := by
    refine Set.ext fun (xs : Fin 2 → Fin d → ℝ) ↦ ?_
    let _ := real_orderedFieldModel
    have h1 := expGeometry_primRel_expGraph hd ℝ Real.exp xs
    simp only [mem_expGraphRel_iff] at h1
    exact h1
  rw [hrel] at hgraph
  exact not_isBaseDefinable_realExpGraph hd hgraph

end NonDefinabilityOverReals

section AffineAutomorphismsAndFaithfulness

private theorem affineEquiv_eq_refl_of_fixes_frame {d : ℕ} {F : Type w} [Field F]
    (A : (Fin d → F) ≃ᵃ[F] (Fin d → F)) (h0 : A 0 = 0)
    (hbasis : ∀ i : Fin d, A (Pi.single i 1) = Pi.single i 1) :
    A = AffineEquiv.refl F (Fin d → F) := by
  have hlin_basis : ∀ i : Fin d, A.linear (Pi.single i 1) = Pi.single i 1 := fun i ↦ by
    have h := A.map_vadd 0 (Pi.single i 1)
    simpa [h0, hbasis i] using h.symm
  have hlin_eq : ∀ x : Fin d → F, A.linear x = x := fun x ↦ by
    have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : F) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    conv_rhs => rw [hx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hlin_basis i]
  ext x j
  have h := A.map_vadd 0 x
  have hx : A x = x := by
    have h' : A x = A.linear x + A 0 := by simpa [add_comm] using h
    rw [h', hlin_eq x, h0, add_zero]
  exact congrFun hx j

/-- **Lemmas 8.4 & 8.5 (Base case)**: because `O, E_1, ..., E_d` name the standard affine frame,
every affine automorphism of `expGeometry hd F expFn` is the identity. -/
theorem expGeometry_affAut_eq_bot {d : ℕ} (hd : 2 ≤ d) (F : Type w)
    [(BaseKind.orderedField.lang).Structure F] [hF : F ⊨ BaseKind.orderedField.theory]
    (expFn : F → F) :
    let _ := expFieldStruct expFn
    AffAut (expGeometry hd F expFn) = ⊥ := by
  let _ := expFieldStruct expFn
  let _ := BaseKind.toField .orderedField F
  rw [Subgroup.eq_bot_iff_forall]
  intro π hπ
  let A : (Fin d → F) ≃ᵃ[F] (Fin d → F) := AffAut.toAffineEquiv hπ
  have hAeq : (A.toEquiv : Equiv.Perm (Fin d → F)) = π :=
    Equiv.ext fun x ↦ AffAut.toAffineEquiv_apply hπ x
  have hAmem : (A.toEquiv : Equiv.Perm (Fin d → F)) ∈ AffAut (expGeometry hd F expFn) := by
    rwa [hAeq]
  have hprim := (affineEquiv_mem_affAut_iff (expGeometry hd F expFn) A).mp hAmem
  have h0 : A 0 = 0 := by
    have horig := (hprim (originPrimIdx d) (fun _ ↦ 0)).mpr
      ((expGeometry_primRel_origin hd F expFn (fun _ ↦ 0)).mpr rfl)
    exact (expGeometry_primRel_origin hd F expFn (A ∘ fun _ ↦ 0)).mp horig
  have hbasis : ∀ i : Fin d, A (Pi.single i 1) = Pi.single i 1 := fun i ↦ by
    have hb := (hprim (basisPrimIdx i) (fun _ ↦ Pi.single i 1)).mpr
      ((expGeometry_primRel_basis hd F expFn i (fun _ ↦ Pi.single i 1)).mpr rfl)
    exact (expGeometry_primRel_basis hd F expFn i (A ∘ fun _ ↦ Pi.single i 1)).mp hb
  have hrefl : A = AffineEquiv.refl F (Fin d → F) :=
    affineEquiv_eq_refl_of_fixes_frame A h0 hbasis
  ext x j
  rw [← hAeq]
  exact congrFun (congrArg (fun f : (Fin d → F) ≃ᵃ[F] (Fin d → F) ↦ f x) hrefl) j

/-- **Lemmas 8.4 & 8.5 (Ultrapower case)**: for every ultrafilter `U`, every affine automorphism
of `(expGeometry hd F expFn).ultrapower U` is the identity. -/
theorem expGeometry_ultrapower_affAut_eq_bot {d : ℕ} (hd : 2 ≤ d) (F : Type w)
    [(BaseKind.orderedField.lang).Structure F] [hF : F ⊨ BaseKind.orderedField.theory]
    (expFn : F → F) {I : Type z} (U : Ultrafilter I) :
    let _ := expFieldStruct expFn
    AffAut ((expGeometry hd F expFn).ultrapower U) = ⊥ := by
  let _ := expFieldStruct expFn
  let GU := (expGeometry hd F expFn).ultrapower U
  let _ := @BaseKind.toField .orderedField (Ultrapower U F)
    (expFieldHom.reduct (Ultrapower U F)) GU.baseModel
  rw [Subgroup.eq_bot_iff_forall]
  intro π hπ
  let A : (Fin d → Ultrapower U F) ≃ᵃ[Ultrapower U F] (Fin d → Ultrapower U F) :=
    AffAut.toAffineEquiv hπ
  have hAeq : (A.toEquiv : Equiv.Perm (Fin d → Ultrapower U F)) = π :=
    Equiv.ext fun x ↦ AffAut.toAffineEquiv_apply hπ x
  have hAmem : (A.toEquiv : Equiv.Perm (Fin d → Ultrapower U F)) ∈ AffAut GU := by
    rwa [hAeq]
  have hprim := (affineEquiv_mem_affAut_iff GU A).mp hAmem
  have h0 : A 0 = 0 := by
    have horig := (hprim (originPrimIdx d) (fun _ ↦ 0)).mpr
      ((expGeometry_ultrapower_primRel_origin hd F expFn U (fun _ ↦ 0)).mpr rfl)
    exact (expGeometry_ultrapower_primRel_origin hd F expFn U (A ∘ fun _ ↦ 0)).mp horig
  have hbasis : ∀ i : Fin d, A (Pi.single i 1) = Pi.single i 1 := fun i ↦ by
    have hb := (hprim (basisPrimIdx i) (fun _ ↦ Pi.single i 1)).mpr
      ((expGeometry_ultrapower_primRel_basis hd F expFn U i (fun _ ↦ Pi.single i 1)).mpr rfl)
    exact (expGeometry_ultrapower_primRel_basis hd F expFn U i (A ∘ fun _ ↦ Pi.single i 1)).mp hb
  have hrefl : A = AffineEquiv.refl (Ultrapower U F) (Fin d → Ultrapower U F) :=
    affineEquiv_eq_refl_of_fixes_frame A h0 hbasis
  ext x j
  rw [← hAeq]
  exact congrFun (congrArg
    (fun f : (Fin d → Ultrapower U F) ≃ᵃ[Ultrapower U F] (Fin d → Ultrapower U F) ↦ f x)
    hrefl) j

private theorem exp_ultrapower_wbtw_iff {L : Language.{u, v}}
    {φ : BaseKind.orderedField.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F]
    (G : CoordGeometry .orderedField φ d F) {I : Type z} (U : Ultrafilter I) :
    let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
    ∀ (α : (Fin d → Ultrapower U F) ≃[G.geomLang] (Fin d → Ultrapower U F))
      (a b c : Fin d → Ultrapower U F),
      let sOrdU := φ.reduct (Ultrapower U F)
      let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField (Ultrapower U F) sOrdU
        (G.ultrapower U).baseModel
      let _ := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField (Ultrapower U F) sOrdU
        (G.ultrapower U).baseModel
      Wbtw (Ultrapower U F) (α a) (α b) (α c) ↔ Wbtw (Ultrapower U F) a b c := by
  intro _ α a b c
  let _ : (BaseKind.orderedField.lang).Structure (Ultrapower U F) := φ.reduct (Ultrapower U F)
  let _ : Ultrapower U F ⊨ BaseKind.orderedField.theory := (G.ultrapower U).baseModel
  have hm := α.map_rel G.keySymb ![a, b, c]
  have hcomp : α ∘ ![a, b, c] = ![α a, α b, α c] := funext fun i ↦ by fin_cases i <;> rfl
  change ((α ∘ ![a, b, c]) ∈ (G.ultrapower U).keyRel) ↔
    (![a, b, c] ∈ (G.ultrapower U).keyRel) at hm
  rw [hcomp, CoordGeometry.keyRel_def] at hm
  simpa [keyRel_orderedField_iff] using hm

private theorem exp_ultrapower_aut_preserves_primRel {k : BaseKind}
    {L : Language.{u, v}} {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F]
    (G : CoordGeometry k φ d F) {I : Type z} (U : Ultrafilter I) :
    let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
    ∀ (α : (Fin d → Ultrapower U F) ≃[G.geomLang] (Fin d → Ultrapower U F))
      (i : Fin G.numPrims) (xs : Fin (G.arity i) → Fin d → Ultrapower U F),
      (α ∘ xs) ∈ (G.ultrapower U).primRel i ↔ xs ∈ (G.ultrapower U).primRel i := by
  intro _ α i xs
  exact α.map_rel (G.primSymb i) xs

/-- **Proposition 8.6**: for `d ≥ 2`, the frame-expanded exponential geometry
`expGeometry hd F expFn` is semilinearly faithful over `F_exp`. -/
theorem expGeometry_semilinearlyFaithful {d : ℕ} (hd : 2 ≤ d) (F : Type w)
    [(BaseKind.orderedField.lang).Structure F] [hF : F ⊨ BaseKind.orderedField.theory]
    (expFn : F → F) :
    let _ := expFieldStruct expFn
    IsSemilinearlyFaithful (expGeometry hd F expFn) := by
  let _ := expFieldStruct expFn
  rw [isSemilinearlyFaithful_iff]
  intro I U _ α
  let G := expGeometry hd F expFn
  let GU := G.ultrapower U
  let sOrdU : (BaseKind.orderedField.lang).Structure (Ultrapower U F) :=
    expFieldHom.reduct (Ultrapower U F)
  let hOrdU : @Theory.Model BaseKind.orderedField.lang (Ultrapower U F) sOrdU
      BaseKind.orderedField.theory := GU.baseModel
  let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField (Ultrapower U F) sOrdU hOrdU
  let _ := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField (Ultrapower U F) sOrdU hOrdU
  have _ : IsStrictOrderedRing (Ultrapower U F) :=
    @BaseKind.isStrictOrderedRing (Ultrapower U F) sOrdU hOrdU
  have hwbtw : ∀ a b c : Fin d → Ultrapower U F,
      Wbtw (Ultrapower U F) (α a) (α b) (α c) ↔ Wbtw (Ultrapower U F) a b c :=
    exp_ultrapower_wbtw_iff G U α
  obtain ⟨⟨A, σo⟩, hfac, _⟩ := Affine.ftag_wbtw_fin hd α.toEquiv hwbtw
  have hα0 : α 0 = 0 := by
    have hm := (exp_ultrapower_aut_preserves_primRel G U α (originPrimIdx d)
      (fun _ ↦ 0)).mpr ((expGeometry_ultrapower_primRel_origin hd F expFn U (fun _ ↦ 0)).mpr rfl)
    exact (expGeometry_ultrapower_primRel_origin hd F expFn U (α ∘ fun _ ↦ 0)).mp hm
  have hαbasis : ∀ i : Fin d, α (Pi.single i 1) = Pi.single i 1 := fun i ↦ by
    have hm := (exp_ultrapower_aut_preserves_primRel G U α (basisPrimIdx i)
      (fun _ ↦ Pi.single i 1)).mpr
      ((expGeometry_ultrapower_primRel_basis hd F expFn U i (fun _ ↦ Pi.single i 1)).mpr rfl)
    exact (expGeometry_ultrapower_primRel_basis hd F expFn U i (α ∘ fun _ ↦ Pi.single i 1)).mp hm
  have hA0 : A 0 = 0 := by
    have hσ0 : (fun j : Fin d ↦ σo ((0 : Fin d → Ultrapower U F) j)) = 0 := by
      ext j
      exact map_zero σo
    calc A 0 = A (fun j ↦ σo ((0 : Fin d → Ultrapower U F) j)) := by rw [hσ0]
      _ = α 0 := (hfac 0).symm
      _ = 0 := hα0
  have hAbasis : ∀ i : Fin d, A (Pi.single i 1) = Pi.single i 1 := fun i ↦ by
    have hσb : (fun j : Fin d ↦ σo ((Pi.single i 1 : Fin d → Ultrapower U F) j)) =
        Pi.single i 1 := by
      ext j
      by_cases hji : j = i
      · simp [hji, map_one]
      · simp [hji, map_zero]
    calc A (Pi.single i 1) =
          A (fun j ↦ σo ((Pi.single i 1 : Fin d → Ultrapower U F) j)) := by rw [hσb]
      _ = α (Pi.single i 1) := (hfac (Pi.single i 1)).symm
      _ = Pi.single i 1 := hαbasis i
  have hA_refl : A = AffineEquiv.refl (Ultrapower U F) (Fin d → Ultrapower U F) :=
    affineEquiv_eq_refl_of_fixes_frame A hA0 hAbasis
  have hα_eq : ∀ x : Fin d → Ultrapower U F, α x = fun j ↦ σo (x j) := fun x ↦ by
    change α.toEquiv x = fun j ↦ σo (x j)
    rw [hfac x, hA_refl]
    rfl
  have hσ_exp : ∀ c : Ultrapower U F,
      σo (expUltrapowerMap U expFn c) = expUltrapowerMap U expFn (σo c) := fun c ↦ by
    let p : Fin d → Ultrapower U F := Pi.single ⟨0, by omega⟩ c
    let q : Fin d → Ultrapower U F := Pi.single ⟨1, by omega⟩ (expUltrapowerMap U expFn c)
    have hpq : ![p, q] ∈ GU.primRel (expGraphPrimIdx d) := by
      have h0 := expGeometry_ultrapower_primRel_expGraph hd F expFn U ![p, q]
      dsimp only at h0
      refine h0.mpr ?_
      rw [mem_expGraphRel_iff]
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
      · simp [p, Pi.single_eq_of_ne hj]
      · simp [q, Pi.single_eq_of_ne hj]
      · simp [p, q]
    have hmap := (exp_ultrapower_aut_preserves_primRel G U α (expGraphPrimIdx d) ![p, q]).mpr hpq
    have hmem := (expGeometry_ultrapower_primRel_expGraph hd F expFn U (α ∘ ![p, q])).mp hmap
    have hEq := hmem.2.2
    simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hα_eq] at hEq
    simpa [p, q] using hEq
  let σOrd : @Language.Equiv BaseKind.orderedField.lang (Ultrapower U F) (Ultrapower U F)
      sOrdU sOrdU :=
    @orderRingIsoToLangEquiv (Ultrapower U F) (Ultrapower U F) sOrdU hOrdU sOrdU hOrdU σo
  let σL : Ultrapower U F ≃[expFieldLang] Ultrapower U F :=
    { toEquiv := σOrd.toEquiv
      map_fun' := fun {n} f xs ↦ by
        rcases f with f | f
        · exact σOrd.map_fun' f xs
        · match n, f with
          | 1, () =>
            have h1 := ultrapower_funMap_expFuncSymb expFn U (σOrd.toEquiv ∘ xs)
            have h2 := ultrapower_funMap_expFuncSymb expFn U xs
            change σOrd (Structure.funMap expFuncSymb xs) =
              Structure.funMap expFuncSymb (σOrd.toEquiv ∘ xs)
            rw [h1, h2]
            have hσa : ∀ y : Ultrapower U F, σOrd y = σo y := fun y ↦
              @orderRingIsoToLangEquiv_apply (Ultrapower U F) (Ultrapower U F)
                sOrdU hOrdU sOrdU hOrdU σo y
            dsimp only [Function.comp_apply]
            change σOrd (expUltrapowerMap U expFn (xs 0)) =
              expUltrapowerMap U expFn (σOrd (xs 0))
            rw [hσa (expUltrapowerMap U expFn (xs 0)), hσa (xs 0)]
            exact hσ_exp (xs 0)
          | 0, f => exact PEmpty.elim f
          | _ + 2, f => exact PEmpty.elim f
      map_rel' := fun {_} r xs ↦ by
        rcases r with r | r
        · exact σOrd.map_rel' r xs
        · exact Empty.elim r }
  refine ⟨1, (AffAut GU).one_mem, σL, fun x ↦ ?_⟩
  rw [hα_eq x]
  ext j
  change σo (x j) = σOrd (x j)
  exact (@orderRingIsoToLangEquiv_apply (Ultrapower U F) (Ultrapower U F)
    sOrdU hOrdU sOrdU hOrdU σo (x j)).symm

end AffineAutomorphismsAndFaithfulness

section ErlangenConsequences

/-- **Remark 8.7**: for `d ≥ 2`, because `AffAut (expGeometry hd F expFn) = ⊥` and
`expGeometry hd F expFn` is semilinearly faithful over `F_exp`, every parameter-free
`expFieldLang`-definable relation on `(F^d)^n` is a concept of `expGeometry hd F expFn`. -/
theorem expGeometry_erlangen_every_definable {d : ℕ} (hd : 2 ≤ d) (F : Type w)
    [(BaseKind.orderedField.lang).Structure F] [hF : F ⊨ BaseKind.orderedField.theory]
    (expFn : F → F) {n : ℕ} {R : Set (Fin n → Fin d → F)}
    (hR : let _ := expFieldStruct expFn; IsBaseDefinable expFieldLang F R) :
    let _ := expFieldStruct expFn
    R ∈ geomConcN (expGeometry hd F expFn) n := by
  let _ := expFieldStruct expFn
  rw [semilinear_erlangen_characterisation (expGeometry hd F expFn)
    (expGeometry_semilinearlyFaithful hd F expFn) hR]
  rw [expGeometry_affAut_eq_bot hd F expFn]
  intro π hπ
  rw [Subgroup.mem_bot.mp hπ, Set.ext_iff]
  intro xs
  rw [mem_relImage_iff]
  change Equiv.symm (1 : Equiv.Perm (Fin d → F)) ∘ xs ∈ R ↔ xs ∈ R
  have hsymm : Equiv.symm (1 : Equiv.Perm (Fin d → F)) = 1 := rfl
  rw [hsymm]
  rfl

/-- Full iff characterization for `expGeometry hd F expFn` (Remark 8.7 and Lemma 7.1):
a relation on `(F^d)^n` is a concept of `expGeometry hd F expFn` if and only if it is
parameter-free `expFieldLang`-definable. -/
theorem expGeometry_mem_geomConcN_iff {d : ℕ} (hd : 2 ≤ d) (F : Type w)
    [(BaseKind.orderedField.lang).Structure F] [hF : F ⊨ BaseKind.orderedField.theory]
    (expFn : F → F) {n : ℕ} {R : Set (Fin n → Fin d → F)} :
    let _ := expFieldStruct expFn
    R ∈ geomConcN (expGeometry hd F expFn) n ↔ IsBaseDefinable expFieldLang F R :=
  let _ := expFieldStruct expFn
  ⟨isBaseDefinable_of_mem_geomConcN (expGeometry hd F expFn),
    expGeometry_erlangen_every_definable hd F expFn⟩

/-- Concrete semilinear faithfulness of `realExpGeometry hd` over `ℝ_exp` (`d ≥ 2`). -/
theorem realExpGeometry_semilinearlyFaithful {d : ℕ} (hd : 2 ≤ d) :
    let _ := realOrdStruct
    let _ := expFieldStruct Real.exp
    IsSemilinearlyFaithful (realExpGeometry hd) := by
  let _ := realOrdStruct
  let _ : ℝ ⊨ BaseKind.orderedField.theory := real_orderedFieldModel
  let _ := expFieldStruct Real.exp
  exact expGeometry_semilinearlyFaithful hd ℝ Real.exp

/-- Concrete Erlangen characterization for the non-FFD real exponential geometry
`realExpGeometry hd`: every parameter-free `ℝ_exp`-definable relation on `(ℝ^d)^n` is a concept of
`realExpGeometry hd` (Remark 8.7). -/
theorem realExpGeometry_erlangen {d : ℕ} (hd : 2 ≤ d) {n : ℕ} {R : Set (Fin n → Fin d → ℝ)} :
    let _ := realOrdStruct
    let _ := expFieldStruct Real.exp
    R ∈ geomConcN (realExpGeometry hd) n ↔ IsBaseDefinable expFieldLang ℝ R := by
  let _ := realOrdStruct
  let _ : ℝ ⊨ BaseKind.orderedField.theory := real_orderedFieldModel
  let _ := expFieldStruct Real.exp
  exact expGeometry_mem_geomConcN_iff hd ℝ Real.exp

/-- Non-vacuity witness showing that `expGraphRel hd Real.exp` is a concept of
`realExpGeometry hd` (despite not being definable in the pure ordered-field language of `ℝ`). -/
theorem realExpGeometry_expGraph_mem_geomConcN {d : ℕ} (hd : 2 ≤ d) :
    let _ := realOrdStruct
    let _ := expFieldStruct Real.exp
    expGraphRel hd Real.exp ∈ geomConcN (realExpGeometry hd) 2 := by
  let _ := realOrdStruct
  let _ : ℝ ⊨ BaseKind.orderedField.theory := real_orderedFieldModel
  let _ := expFieldStruct Real.exp
  have hrel : (realExpGeometry hd).primRel (expGraphPrimIdx d) = expGraphRel hd Real.exp := by
    refine Set.ext fun (xs : Fin 2 → Fin d → ℝ) ↦ ?_
    have h1 := expGeometry_primRel_expGraph hd ℝ Real.exp xs
    simp only [mem_expGraphRel_iff] at h1
    exact h1
  rw [← hrel]
  exact primRel_mem_geomConcN (realExpGeometry hd) (expGraphPrimIdx d)

end ErlangenConsequences

end Papers.arxiv_2607_29366
