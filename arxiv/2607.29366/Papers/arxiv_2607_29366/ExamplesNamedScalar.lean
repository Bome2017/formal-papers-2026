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

import Mathlib.Analysis.Real.Cardinality
import Mathlib.ModelTheory.Encoding

/-!
# Named-Scalar Coordinate Geometries Beyond Pure-Field Definability

This module formalizes Section 8.1 of Mike Stannett, *"Definability from Factorised Symmetry in
Ultrapowers (Affine Geometries and Beyond)"* (`arXiv:2607.29366v1`), proving that named-scalar
coordinate geometries $\mathcal{G}_c = \langle F^d; \mathsf{Bw}, Q_c \rangle$ over ordered-field
expansions $\mathcal{F}_c = \langle F; +, \cdot, 0, 1, <, c \rangle$ are semilinearly faithful
(`namedScalarGeometry_semilinearlyFaithful`), yet fail to be finitely field-definable whenever
$c$ is not parameter-free definable in the pure ordered-field reduct
(`not_isFFD_namedScalarGeometry`), with an unconditional non-vacuity witness over `ℝ`
(`exists_real_not_definable_orderedField`,
`exists_real_namedScalarGeometry_faithful_and_not_isFFD`).

## Main declarations

- `Papers.arxiv_2607_29366.namedScalarLang`, `namedScalarHom`, `namedScalarConstSymb`,
  `namedScalarStruct`: the language $\mathcal{F}_c = \langle F; +, \cdot, 0, 1, <, c \rangle$
  and its canonical structure and ultrapower constant evaluation.
- `Papers.arxiv_2607_29366.namedScalarRel`, `namedScalarFormula`, `namedScalarGeometry`:
  the ternary affine-combination relation $Q_c(x, y, z) \iff y = x + c(z - x)$, its defining
  formula, and the coordinate geometry $\mathcal{G}_c$.
- `Papers.arxiv_2607_29366.namedScalar_affine_preserves`: invariance of $Q_c$ under all
  affine equivalences on $F^d$.
- `Papers.arxiv_2607_29366.namedScalarGeometry_semilinearlyFaithful`: Proposition 8.1
  (semilinear faithfulness of $\mathcal{G}_c$ for $d \ge 2$).
- `Papers.arxiv_2607_29366.not_isBaseDefinable_namedScalarRel_of_not_definable`,
  `Papers.arxiv_2607_29366.not_isFFD_namedScalarGeometry`: Remark 8.2 (failure of pure
  ordered-field definability and FFD when $c$ is not $\emptyset$-definable).
- `Papers.arxiv_2607_29366.exists_real_not_definable_orderedField`,
  `Papers.arxiv_2607_29366.exists_real_namedScalarGeometry_faithful_and_not_isFFD`:
  concrete non-vacuity witness over `ℝ` showing semilinear faithfulness, failure of FFD,
  and the semilinear Erlangen characterization simultaneously.

## Source correspondence

- Compiled source:
  `stannett_-_factorised_symmetry_in_ultrapowers.tex`,
  Section 8.1.

## Formalization Notes

None.
-/

public section

open Filter FirstOrder FirstOrder.Language

namespace Papers.arxiv_2607_29366

universe u v w z

section NamedScalarLanguage

/-- The first-order language `L_c = ⟨+, ·, 0, 1, ≤, c⟩` obtained by adjoining a single constant
symbol `c` to `BaseKind.orderedField.lang`. -/
abbrev namedScalarLang : Language.{0, 0} :=
  (BaseKind.orderedField.lang)[[Unit]]

/-- Canonical language inclusion `BaseKind.orderedField.lang →ᴸ namedScalarLang`. -/
abbrev namedScalarHom : BaseKind.orderedField.lang →ᴸ namedScalarLang :=
  BaseKind.orderedField.lang.lhomWithConstants Unit

/-- The distinguished constant symbol naming the scalar `c` in `namedScalarLang`. -/
abbrev namedScalarConstSymb : namedScalarLang.Constants :=
  Sum.inr ()

/-- Canonical `namedScalarLang`-structure expanding a given ordered-field structure on `F` by
interpreting `namedScalarConstSymb` as `c : F`. -/
@[expose, instance_reducible]
def namedScalarStruct {F : Type w} [inst : (BaseKind.orderedField.lang).Structure F] (c : F) :
    namedScalarLang.Structure F :=
  @Language.sumStructure BaseKind.orderedField.lang (Language.constantsOn Unit) F inst
    (Language.constantsOn.structure fun _ ↦ c)

/-- The `namedScalarHom`-reduct of `namedScalarStruct c` coincides with the original
ordered-field structure on `F`. -/
theorem namedScalarHom_reduct_eq {F : Type w} [inst : (BaseKind.orderedField.lang).Structure F]
    (c : F) :
    @LHom.reduct BaseKind.orderedField.lang namedScalarLang namedScalarHom F
      (namedScalarStruct c) = inst := by
  cases inst
  rfl

/-- `namedScalarStruct c` is a `namedScalarHom`-expansion of the underlying ordered-field
structure on `F`. -/
theorem namedScalarHom_isExpansionOn {F : Type w}
    [inst : (BaseKind.orderedField.lang).Structure F] (c : F) :
    let _ := namedScalarStruct c
    namedScalarHom.IsExpansionOn F :=
  let _ := namedScalarStruct c
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Interpretation of the named constant symbol in `namedScalarStruct c`. -/
theorem namedScalarStruct_funMap_const {F : Type w} [(BaseKind.orderedField.lang).Structure F]
    (c : F) :
    @Structure.funMap namedScalarLang F (namedScalarStruct c) 0 namedScalarConstSymb Fin.elim0 =
      c :=
  rfl

/-- Interpretation of the named constant symbol in the ultrapower `Ultrapower U F` equipped with
`namedScalarStruct c` equals the constant element `Ultrapower.const U c`. -/
theorem namedScalarStruct_ultrapower_funMap_const {F : Type w}
    [(BaseKind.orderedField.lang).Structure F] (c : F) {I : Type z} (U : Ultrafilter I) :
    let _ := namedScalarStruct c
    @Structure.funMap namedScalarLang (Ultrapower U F) _ 0 namedScalarConstSymb Fin.elim0 =
      Ultrapower.const U c := by
  let _ := namedScalarStruct c
  let g : Fin 0 → I → F := fun k _ ↦ k.elim0
  have h1 : @Structure.funMap namedScalarLang (Ultrapower U F) _ 0 namedScalarConstSymb
      Fin.elim0 =
    @Structure.funMap namedScalarLang (Ultrapower U F) _ 0 namedScalarConstSymb
      (fun k ↦ (g k : Ultrapower U F)) := by
    congr 1
    ext k
    exact k.elim0
  have h2 : @Structure.funMap namedScalarLang (Ultrapower U F) _ 0 namedScalarConstSymb
      (fun k ↦ (g k : Ultrapower U F)) =
    ((fun i : I ↦ @Structure.funMap namedScalarLang F (namedScalarStruct c) 0
      namedScalarConstSymb (fun k ↦ g k i)) : Ultrapower U F) :=
    Ultraproduct.funMap_cast (L := namedScalarLang) (M := fun _ : I ↦ F) namedScalarConstSymb g
  have hg : ∀ i : I, (fun k : Fin 0 ↦ g k i) = Fin.elim0 := fun _ ↦ funext fun k ↦ k.elim0
  refine h1.trans (h2.trans ?_)
  simp only [hg]
  rfl

end NamedScalarLanguage

section NamedScalarGeometry

/-- The ternary relation `Q_c(x, y, z) ↔ y = x + c • (z - x)` on `Fin d → F` (Section 8.1). -/
def namedScalarRel (d : ℕ) {F : Type w} [Field F] (c : F) : Set (Fin 3 → Fin d → F) :=
  { xs | xs 1 = xs 0 + c • (xs 2 - xs 0) }

/-- Definitional equation for `namedScalarRel`. -/
theorem namedScalarRel_def (d : ℕ) {F : Type w} [Field F] (c : F) :
    namedScalarRel d c = { xs : Fin 3 → Fin d → F | xs 1 = xs 0 + c • (xs 2 - xs 0) } := by
  unfold namedScalarRel
  rfl

/-- Membership characterization for `namedScalarRel`. -/
@[simp]
theorem mem_namedScalarRel_iff {d : ℕ} {F : Type w} [Field F] {c : F}
    {xs : Fin 3 → Fin d → F} :
    xs ∈ namedScalarRel d c ↔ xs 1 = xs 0 + c • (xs 2 - xs 0) :=
  Iff.rfl

private noncomputable def namedScalarRingHom : Language.ring →ᴸ namedScalarLang :=
  namedScalarHom.comp LHom.sumInl

private noncomputable def namedScalarCoordExpr : Language.ring.Term (Fin 4) :=
  Term.var 0 + Term.var 3 * (Term.var 2 + (-Term.var 0))

/-- Parameter-free `namedScalarLang`-formula on `Fin (3 * d)` scalar variables defining
`namedScalarRel d c` via `coordPack`. -/
noncomputable def namedScalarFormula (d : ℕ) : namedScalarLang.Formula (Fin (3 * d)) :=
  Formula.iInf fun r : Fin d ↦
    let rhs : namedScalarLang.Term (Fin (3 * d)) :=
      (namedScalarRingHom.onTerm namedScalarCoordExpr).subst
        ![Term.var (finProdFinEquiv (0, r)),
          Term.var (finProdFinEquiv (1, r)),
          Term.var (finProdFinEquiv (2, r)),
          Constants.term namedScalarConstSymb]
    Term.equal (Term.var (finProdFinEquiv (1, r))) rhs

/-- Realization of `namedScalarFormula d` in any `namedScalarLang`-structure whose
`namedScalarHom`-reduct models `BaseKind.orderedField.theory`. -/
theorem realize_namedScalarFormula {d : ℕ} {F' : Type w} [inst : namedScalarLang.Structure F']
    (hM : @Theory.Model BaseKind.orderedField.lang F' (namedScalarHom.reduct F')
      BaseKind.orderedField.theory)
    (v : Fin (3 * d) → F') :
    (namedScalarFormula d).Realize v ↔
      let _ := @BaseKind.toField .orderedField F' (namedScalarHom.reduct F') hM
      coordUnpack v ∈ namedScalarRel d
        (@Structure.funMap namedScalarLang F' inst 0 namedScalarConstSymb Fin.elim0) := by
  let sOrd : (BaseKind.orderedField.lang).Structure F' := namedScalarHom.reduct F'
  let _ := hM
  let _ := @BaseKind.toField .orderedField F' sOrd hM
  let rF := @FirstOrder.OrderedRing.ringStructureOfOrderedRingStructure F' sOrd
  let _ := @FirstOrder.OrderedRing.modelField_of_model_orderedField F' sOrd hM
  let _ := @FirstOrder.OrderedRing.compatibleRingOfModelOrderedField F' sOrd hM
  have hExpOrd : @LHom.IsExpansionOn BaseKind.orderedField.lang namedScalarLang namedScalarHom
      F' sOrd inst :=
    LHom.isExpansionOn_reduct namedScalarHom F'
  have hExpRing : @LHom.IsExpansionOn Language.ring namedScalarLang namedScalarRingHom
      F' rF inst :=
    ⟨fun f xs ↦ hExpOrd.map_onFunction (LHom.sumInl.onFunction f) xs, fun r _ ↦ isEmptyElim r⟩
  rw [namedScalarFormula, Formula.realize_iInf, mem_namedScalarRel_iff, funext_iff]
  refine forall_congr' fun r ↦ ?_
  rw [Formula.realize_equal, Term.realize_var, Term.realize_subst]
  rw [@LHom.realize_onTerm Language.ring namedScalarLang F' rF (Fin 4) inst namedScalarRingHom
    hExpRing]
  simp only [namedScalarCoordExpr, FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_mul,
    FirstOrder.Ring.realize_neg, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val,
    Constants.term, Term.realize_func, coordUnpack_apply, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, ← sub_eq_add_neg]
  congr!

/-- Reinterpret an ordered-field model on `F` along `namedScalarHom_reduct_eq c`. -/
theorem namedScalarHom_model {F : Type w}
    [inst : (BaseKind.orderedField.lang).Structure F] [hF : F ⊨ BaseKind.orderedField.theory]
    (c : F) :
    let _ := namedScalarStruct c
    @Theory.Model BaseKind.orderedField.lang F (namedScalarHom.reduct F)
      BaseKind.orderedField.theory := by
  let _ := namedScalarStruct c
  change @Theory.Model BaseKind.orderedField.lang F
    (@LHom.reduct BaseKind.orderedField.lang namedScalarLang namedScalarHom F
      (namedScalarStruct c)) BaseKind.orderedField.theory
  rw [namedScalarHom_reduct_eq c]
  exact hF

/-- The named-scalar coordinate geometry `G_c = ⟨F^d; Bw, Q_c⟩` over an ordered-field structure
`F` expanded by a distinguished constant `c : F` (Section 8.1). -/
@[expose] noncomputable def namedScalarGeometry (d : ℕ) (F : Type w)
    [(BaseKind.orderedField.lang).Structure F] [F ⊨ BaseKind.orderedField.theory] (c : F) :
    let _ := namedScalarStruct c
    CoordGeometry .orderedField namedScalarHom d F :=
  let _ := namedScalarStruct c
  { baseModel := namedScalarHom_model c
    numPrims := 1
    arity := fun _ ↦ 3
    primFormula := fun _ ↦ namedScalarFormula d }

/-- The unique auxiliary primitive of `namedScalarGeometry d F c` is `namedScalarRel d c`. -/
theorem namedScalarGeometry_primRel (d : ℕ) (F : Type w)
    [inst : (BaseKind.orderedField.lang).Structure F] [hF : F ⊨ BaseKind.orderedField.theory]
    (c : F) :
    let _ := namedScalarStruct c
    let _ := @BaseKind.toField .orderedField F inst hF
    (namedScalarGeometry d F c).primRel (0 : Fin 1) = namedScalarRel d c := by
  let _ := namedScalarStruct c
  let _ := @BaseKind.toField .orderedField F inst hF
  refine Set.ext fun (xs : Fin 3 → Fin d → F) ↦ ?_
  have h := realize_namedScalarFormula (namedScalarGeometry d F c).baseModel (coordPack xs)
  rw [coordUnpack_coordPack, namedScalarStruct_funMap_const] at h
  cases inst
  exact h

/-- In any ultrapower `Ultrapower U F`, the unique auxiliary primitive of
`(namedScalarGeometry d F c).ultrapower U` is `namedScalarRel d (Ultrapower.const U c)`. -/
theorem namedScalarGeometry_ultrapower_primRel (d : ℕ) (F : Type w)
    [(BaseKind.orderedField.lang).Structure F] [F ⊨ BaseKind.orderedField.theory]
    (c : F) {I : Type z} (U : Ultrafilter I) :
    let _ := namedScalarStruct c
    let GU := (namedScalarGeometry d F c).ultrapower U
    let _ := @BaseKind.toField .orderedField (Ultrapower U F)
      (namedScalarHom.reduct (Ultrapower U F)) GU.baseModel
    GU.primRel (0 : Fin 1) = namedScalarRel d (Ultrapower.const U c) := by
  let _ := namedScalarStruct c
  let GU := (namedScalarGeometry d F c).ultrapower U
  let _ := @BaseKind.toField .orderedField (Ultrapower U F)
    (namedScalarHom.reduct (Ultrapower U F)) GU.baseModel
  refine Set.ext fun (xs : Fin 3 → Fin d → Ultrapower U F) ↦ ?_
  change (namedScalarFormula d).Realize (coordPack xs) ↔
    xs ∈ namedScalarRel d (Ultrapower.const U c)
  rw [realize_namedScalarFormula GU.baseModel (coordPack xs), coordUnpack_coordPack,
    namedScalarStruct_ultrapower_funMap_const]

/-- Every affine equivalence on `Fin d → F` preserves the named-scalar ternary relation
`namedScalarRel d c` (Section 8.1). -/
theorem namedScalar_affine_preserves {d : ℕ} {F : Type w} [Field F] (c : F)
    (A : (Fin d → F) ≃ᵃ[F] (Fin d → F)) (xs : Fin 3 → Fin d → F) :
    (A ∘ xs) ∈ namedScalarRel d c ↔ xs ∈ namedScalarRel d c := by
  simp only [mem_namedScalarRel_iff, Function.comp_apply]
  have hline : ∀ p q : Fin d → F, p + c • (q - p) = AffineMap.lineMap p q c := fun p q ↦ by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  rw [hline (xs 0) (xs 2), hline (A (xs 0)) (A (xs 2)), ← A.apply_lineMap (xs 0) (xs 2) c]
  exact A.injective.eq_iff

end NamedScalarGeometry

section Proposition8_1

private theorem orderedField_ultrapower_wbtw_iff {L : Language.{u, v}}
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

private theorem ultrapower_aut_preserves_primRel {k : BaseKind}
    {L : Language.{u, v}} {φ : k.lang →ᴸ L} {d : ℕ} {F : Type w} [L.Structure F]
    (G : CoordGeometry k φ d F) {I : Type z} (U : Ultrafilter I) :
    let _ : G.geomLang.Structure (Fin d → Ultrapower U F) := (G.ultrapower U).geomStruct
    ∀ (α : (Fin d → Ultrapower U F) ≃[G.geomLang] (Fin d → Ultrapower U F))
      (i : Fin G.numPrims) (xs : Fin (G.arity i) → Fin d → Ultrapower U F),
      (α ∘ xs) ∈ (G.ultrapower U).primRel i ↔ xs ∈ (G.ultrapower U).primRel i := by
  intro _ α i xs
  exact α.map_rel (G.primSymb i) xs

/-- **Proposition 8.1**: for `d ≥ 2`, the named-scalar coordinate geometry
`G_c = ⟨F^d; Bw, Q_c⟩` is semilinearly faithful over `F_c = ⟨F; +, ·, 0, 1, <, c⟩`. -/
theorem namedScalarGeometry_semilinearlyFaithful {d : ℕ} (hd : 2 ≤ d)
    {F : Type w} [(BaseKind.orderedField.lang).Structure F] [F ⊨ BaseKind.orderedField.theory]
    (c : F) :
    let _ := namedScalarStruct c
    IsSemilinearlyFaithful (namedScalarGeometry d F c) := by
  let _ := namedScalarStruct c
  rw [isSemilinearlyFaithful_iff]
  intro I U _ α
  let G := namedScalarGeometry d F c
  let GU := G.ultrapower U
  let sOrdU : (BaseKind.orderedField.lang).Structure (Ultrapower U F) :=
    namedScalarHom.reduct (Ultrapower U F)
  let hMU : @Theory.Model BaseKind.orderedField.lang (Ultrapower U F) sOrdU
      BaseKind.orderedField.theory := GU.baseModel
  let _ := @FirstOrder.OrderedRing.fieldOfModelOrderedField (Ultrapower U F) sOrdU hMU
  let _ := @FirstOrder.OrderedRing.linearOrderOfModelOrderedField (Ultrapower U F) sOrdU hMU
  have _ : IsStrictOrderedRing (Ultrapower U F) :=
    @BaseKind.isStrictOrderedRing (Ultrapower U F) sOrdU hMU
  have hwbtw : ∀ a b e : Fin d → Ultrapower U F,
      Wbtw (Ultrapower U F) (α a) (α b) (α e) ↔ Wbtw (Ultrapower U F) a b e :=
    orderedField_ultrapower_wbtw_iff G U α
  obtain ⟨⟨A, σo⟩, hfac, _⟩ := Affine.ftag_wbtw_fin hd α.toEquiv hwbtw
  let cU : Ultrapower U F := Ultrapower.const U c
  have hprimU : GU.primRel (0 : Fin 1) = namedScalarRel d cU :=
    namedScalarGeometry_ultrapower_primRel d F c U
  have hAmem : (A.toEquiv : Equiv.Perm (Fin d → Ultrapower U F)) ∈ AffAut GU := by
    refine (affineEquiv_mem_affAut_iff GU A).mpr fun i xs ↦ ?_
    rcases i with ⟨i, hi⟩
    rw [CoordGeometry.ultrapower_numPrims] at hi
    dsimp only [G, namedScalarGeometry] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    have hidx : (⟨0, hi⟩ : Fin GU.numPrims) = (0 : Fin 1) := rfl
    rw [hidx]
    change (A ∘ xs) ∈ GU.primRel (0 : Fin 1) ↔ xs ∈ GU.primRel (0 : Fin 1)
    rw [hprimU]
    exact namedScalar_affine_preserves cU A xs
  have hσ_rel : ∀ xs : Fin 3 → Fin d → Ultrapower U F,
      (fun m j ↦ σo (xs m j)) ∈ namedScalarRel d cU ↔ xs ∈ namedScalarRel d cU := fun xs ↦ by
    have hA_comp : A ∘ (fun m j ↦ σo (xs m j)) = α ∘ xs := funext fun m ↦ (hfac (xs m)).symm
    have h1 := (namedScalar_affine_preserves cU A (fun m j ↦ σo (xs m j))).symm
    rw [hA_comp] at h1
    have hm : (α ∘ xs) ∈ GU.primRel (0 : Fin 1) ↔ xs ∈ GU.primRel (0 : Fin 1) :=
      ultrapower_aut_preserves_primRel G U α (0 : Fin 1) xs
    rw [hprimU] at hm
    exact h1.trans hm
  let i0 : Fin d := ⟨0, by omega⟩
  let e0 : Fin d → Ultrapower U F := Pi.single i0 1
  let xs0 : Fin 3 → Fin d → Ultrapower U F := ![0, cU • e0, e0]
  have hxs0 : xs0 ∈ namedScalarRel d cU := by
    simp [xs0, mem_namedScalarRel_iff]
  have hσxs0 : (fun m j ↦ σo (xs0 m j)) ∈ namedScalarRel d cU := (hσ_rel xs0).mpr hxs0
  rw [mem_namedScalarRel_iff] at hσxs0
  have hcoord := congrFun hσxs0 i0
  simp only [xs0, e0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one, map_zero, map_one, sub_zero, zero_add] at hcoord
  let σ0 : @Language.Equiv BaseKind.orderedField.lang (Ultrapower U F) (Ultrapower U F)
      sOrdU sOrdU :=
    @orderRingIsoToLangEquiv (Ultrapower U F) (Ultrapower U F) sOrdU hMU sOrdU hMU σo
  have hσ0_apply : ∀ y : Ultrapower U F, σ0 y = σo y := fun y ↦
    @orderRingIsoToLangEquiv_apply (Ultrapower U F) (Ultrapower U F)
      sOrdU hMU sOrdU hMU σo y
  let σL : Ultrapower U F ≃[namedScalarLang] Ultrapower U F :=
    { toEquiv := σ0.toEquiv
      map_fun' := fun {n} f xs ↦ by
        rcases f with f | f
        · exact σ0.map_fun' f xs
        · cases n with
          | zero =>
            have hxs0' : xs = Fin.elim0 := funext fun k ↦ k.elim0
            rw [hxs0']
            have hcomp0 : (σ0.toFun ∘ Fin.elim0) = Fin.elim0 := funext fun k ↦ k.elim0
            rw [hcomp0]
            have hf : (Sum.inr f : namedScalarLang.Functions 0) = namedScalarConstSymb := by
              cases f; rfl
            change σ0 (@Structure.funMap namedScalarLang (Ultrapower U F) _ 0
              (Sum.inr f) Fin.elim0) =
              @Structure.funMap namedScalarLang (Ultrapower U F) _ 0
              (Sum.inr f) Fin.elim0
            rw [hf, namedScalarStruct_ultrapower_funMap_const, hσ0_apply]
            exact hcoord
          | succ n => exact PEmpty.elim f
      map_rel' := fun {_} r xs ↦ by
        rcases r with r | r
        · exact σ0.map_rel' r xs
        · exact Empty.elim r }
  refine ⟨(A.toEquiv : Equiv.Perm (Fin d → Ultrapower U F)), hAmem, σL, fun x ↦ ?_⟩
  change α.toEquiv x = A.toEquiv (σL ∘ x)
  rw [hfac x]
  exact congrArg A.toEquiv (funext fun j ↦ (hσ0_apply (x j)).symm)

/-- Specialization of the Semilinear Erlangen Theorem (Theorem 6.1) to `namedScalarGeometry d F c`
for `d ≥ 2`: a parameter-free `namedScalarLang`-definable relation on `(F^d)^n` is a concept of
`G_c` if and only if it is preserved by `AffAut G_c`. -/
theorem namedScalarGeometry_erlangen {d : ℕ} (hd : 2 ≤ d)
    {F : Type w} [(BaseKind.orderedField.lang).Structure F] [F ⊨ BaseKind.orderedField.theory]
    (c : F) {n : ℕ} {R : Set (Fin n → Fin d → F)}
    (hR : let _ := namedScalarStruct c; IsBaseDefinable namedScalarLang F R) :
    let _ := namedScalarStruct c
    R ∈ geomConcN (namedScalarGeometry d F c) n ↔
      Preserves (AffAut (namedScalarGeometry d F c)) R := by
  let _ := namedScalarStruct c
  exact semilinear_erlangen_characterisation (namedScalarGeometry d F c)
    (namedScalarGeometry_semilinearlyFaithful hd c) hR

end Proposition8_1

section Remark8_2

private noncomputable def namedScalarTestTerm (d : ℕ) (hd : 1 ≤ d) :
    Fin (3 * d) → (BaseKind.orderedField.lang).Term (Fin 1) :=
  let i0 : Fin d := ⟨0, by omega⟩
  let zeroT : (BaseKind.orderedField.lang).Term (Fin 1) :=
    LHom.sumInl.onTerm (0 : Language.ring.Term (Fin 1))
  let oneT : (BaseKind.orderedField.lang).Term (Fin 1) :=
    LHom.sumInl.onTerm (1 : Language.ring.Term (Fin 1))
  fun q ↦
    let mj := finProdFinEquiv.symm q
    if mj.1 = 0 then zeroT
    else if mj.1 = 1 then
      if mj.2 = i0 then Term.var 0 else zeroT
    else
      if mj.2 = i0 then oneT else zeroT

private theorem realize_namedScalarTestTerm {d : ℕ} (hd : 1 ≤ d) {F : Type w}
    [instF : (BaseKind.orderedField.lang).Structure F] [hF : F ⊨ BaseKind.orderedField.theory]
    (v : Fin 1 → F) :
    let _ := @BaseKind.toField .orderedField F instF hF
    let i0 : Fin d := ⟨0, by omega⟩
    let e0 : Fin d → F := Pi.single i0 1
    (fun q : Fin (3 * d) ↦ Term.realize v (namedScalarTestTerm d hd q)) =
      coordPack ![0, (v 0) • e0, e0] := by
  let _ := @BaseKind.toField .orderedField F instF hF
  let rF := @FirstOrder.OrderedRing.ringStructureOfOrderedRingStructure F instF
  let _ := @FirstOrder.OrderedRing.modelField_of_model_orderedField F instF hF
  let _ := @FirstOrder.OrderedRing.compatibleRingOfModelOrderedField F instF hF
  have hExp : @LHom.IsExpansionOn Language.ring BaseKind.orderedField.lang LHom.sumInl
      F rF instF :=
    ⟨fun _ _ ↦ rfl, fun R _ ↦ isEmptyElim R⟩
  have hzero : Term.realize v
      ((LHom.sumInl : Language.ring →ᴸ BaseKind.orderedField.lang).onTerm
        (0 : Language.ring.Term (Fin 1))) = (0 : F) := by
    rw [@LHom.realize_onTerm Language.ring BaseKind.orderedField.lang F rF (Fin 1) instF
      LHom.sumInl hExp]
    exact FirstOrder.Ring.realize_zero v
  have hone : Term.realize v
      ((LHom.sumInl : Language.ring →ᴸ BaseKind.orderedField.lang).onTerm
        (1 : Language.ring.Term (Fin 1))) = (1 : F) := by
    rw [@LHom.realize_onTerm Language.ring BaseKind.orderedField.lang F rF (Fin 1) instF
      LHom.sumInl hExp]
    exact FirstOrder.Ring.realize_one v
  let i0 : Fin d := ⟨0, by omega⟩
  let e0 : Fin d → F := Pi.single i0 1
  ext q
  rw [coordPack_apply, namedScalarTestTerm]
  dsimp only
  generalize finProdFinEquiv.symm q = mj
  rcases mj with ⟨m, j⟩
  dsimp only
  fin_cases m
  · simp [hzero]
  · by_cases hj : j = i0
    · subst hj
      simp [i0]
    · simp [i0, hj, hzero]
  · by_cases hj : j = i0
    · subst hj
      simp [i0, hone]
    · simp [i0, hj, hzero]

/-- **Remark 8.2 (non-definability of `Q_c` in the pure ordered-field language)**: if `1 ≤ d`
and `c : F` is not parameter-free definable in `BaseKind.orderedField.lang`, then
`namedScalarRel d c` is not parameter-free definable in `BaseKind.orderedField.lang`. -/
theorem not_isBaseDefinable_namedScalarRel_of_not_definable {d : ℕ} (hd : 1 ≤ d)
    {F : Type w} [instF : (BaseKind.orderedField.lang).Structure F]
    [hF : F ⊨ BaseKind.orderedField.theory] {c : F}
    (hc : ¬ (∅ : Set F).Definable BaseKind.orderedField.lang {v : Fin 1 → F | v 0 = c}) :
    let _ := @BaseKind.toField .orderedField F instF hF
    ¬ IsBaseDefinable BaseKind.orderedField.lang F (namedScalarRel d c) := by
  let _ := @BaseKind.toField .orderedField F instF hF
  dsimp only
  intro hdef
  rw [isBaseDefinable_iff, Set.empty_definable_iff] at hdef
  obtain ⟨ψ, hψ⟩ := hdef
  have hψ_mem : ∀ xs : Fin 3 → Fin d → F,
      xs ∈ namedScalarRel d c ↔ ψ.Realize (coordPack xs) := fun xs ↦ by
    have h := Set.ext_iff.mp hψ (coordPack xs)
    rwa [mem_image_coordPackEquiv, coordUnpack_coordPack, Set.mem_ofPred_eq] at h
  let χ : (BaseKind.orderedField.lang).Formula (Fin 1) :=
    BoundedFormula.subst ψ (namedScalarTestTerm d hd)
  apply hc
  rw [Set.empty_definable_iff]
  refine ⟨χ, ?_⟩
  ext v
  rw [Set.mem_ofPred_eq]
  change v 0 = c ↔ χ.Realize v
  dsimp only [χ]
  rw [Formula.Realize, BoundedFormula.realize_subst]
  change v 0 = c ↔ ψ.Realize (fun q ↦ Term.realize v (namedScalarTestTerm d hd q))
  rw [realize_namedScalarTestTerm hd v, ← hψ_mem]
  let i0 : Fin d := ⟨0, by omega⟩
  let e0 : Fin d → F := Pi.single i0 1
  change v 0 = c ↔ ![0, (v 0) • e0, e0] ∈ namedScalarRel d c
  rw [mem_namedScalarRel_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero, zero_add]
  constructor
  · intro h
    rw [h]
  · intro h
    have h0 := congrFun h i0
    simpa [e0, i0] using h0

/-- **Remark 8.2 (failure of FFD)**: if `1 ≤ d` and `c : F` is not parameter-free definable in
`BaseKind.orderedField.lang`, then `namedScalarGeometry d F c` is not finitely field-definable. -/
theorem not_isFFD_namedScalarGeometry {d : ℕ} (hd : 1 ≤ d)
    {F : Type w} [instF : (BaseKind.orderedField.lang).Structure F]
    [hF : F ⊨ BaseKind.orderedField.theory] {c : F}
    (hc : ¬ (∅ : Set F).Definable BaseKind.orderedField.lang {v : Fin 1 → F | v 0 = c}) :
    let _ := namedScalarStruct c
    ¬ (namedScalarGeometry d F c).IsFFD := by
  let _ := namedScalarStruct c
  dsimp only
  intro hFFD
  have hdef := hFFD.primRel_isBaseDefinable (0 : Fin 1)
  have hprim := namedScalarGeometry_primRel d F c
  have hred : @LHom.reduct BaseKind.orderedField.lang namedScalarLang namedScalarHom F
      (namedScalarStruct c) = instF := namedScalarHom_reduct_eq c
  rw [hprim] at hdef
  exact not_isBaseDefinable_namedScalarRel_of_not_definable hd hc hdef

end Remark8_2

section RealNonVacuity

private theorem countable_orderedField_symbols :
    Countable (BaseKind.orderedField.lang).Symbols := by
  let encFun : (Σ n, (BaseKind.orderedField.lang).Functions n) → Fin 5
    | ⟨_, .inl .add⟩ => 0
    | ⟨_, .inl .mul⟩ => 1
    | ⟨_, .inl .neg⟩ => 2
    | ⟨_, .inl .zero⟩ => 3
    | ⟨_, .inl .one⟩ => 4
    | ⟨_, .inr f⟩ => Empty.elim f
  have hfunInj : Function.Injective encFun := by
    rintro ⟨n₁, f₁ | f₁⟩ ⟨n₂, f₂ | f₂⟩ h
    · cases f₁ <;> cases f₂ <;> first | rfl | exact absurd h (by decide)
    · exact Empty.elim f₂
    · exact Empty.elim f₁
    · exact Empty.elim f₁
  let encRel : (Σ n, (BaseKind.orderedField.lang).Relations n) → Unit
    | ⟨_, .inl r⟩ => Empty.elim r
    | ⟨_, .inr _⟩ => ()
  have hrelInj : Function.Injective encRel := by
    rintro ⟨n₁, r₁ | r₁⟩ ⟨n₂, r₂ | r₂⟩ _
    · exact Empty.elim r₁
    · exact Empty.elim r₁
    · exact Empty.elim r₂
    · cases r₁; cases r₂; rfl
  have _ : Countable (Σ n, (BaseKind.orderedField.lang).Functions n) :=
    Function.Injective.countable hfunInj
  have _ : Countable (Σ n, (BaseKind.orderedField.lang).Relations n) :=
    Function.Injective.countable hrelInj
  change Countable ((Σ n, (BaseKind.orderedField.lang).Functions n) ⊕
    (Σ n, (BaseKind.orderedField.lang).Relations n))
  infer_instance

/-- Canonical model witness for `BaseKind.orderedField.theory` on `ℝ` using
`orderedFieldStructure ℝ`. -/
theorem real_model_orderedField :
    let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
    let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
    let _ : (BaseKind.orderedField.lang).Structure ℝ := orderedFieldStructure ℝ
    ℝ ⊨ BaseKind.orderedField.theory := by
  let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
  let _ : (BaseKind.orderedField.lang).Structure ℝ := orderedFieldStructure ℝ
  exact r2PlaneGeometry.baseModel

/-- Concrete non-vacuity over `ℝ`: since `BaseKind.orderedField.lang.Formula (Fin 1)` is
countable while `ℝ` is uncountable, there exists a real number `c : ℝ` that is not
parameter-free definable in the pure ordered-field language `⟨ℝ; +, ·, 0, 1, <⟩`. -/
theorem exists_real_not_definable_orderedField :
    ∃ c : ℝ,
      let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
      let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
      let _ : (BaseKind.orderedField.lang).Structure ℝ := orderedFieldStructure ℝ
      ¬ (∅ : Set ℝ).Definable BaseKind.orderedField.lang {v : Fin 1 → ℝ | v 0 = c} := by
  let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
  let _ : (BaseKind.orderedField.lang).Structure ℝ := orderedFieldStructure ℝ
  by_contra hall
  have hform : ∀ c : ℝ, ∃ φ : (BaseKind.orderedField.lang).Formula (Fin 1),
      {v : Fin 1 → ℝ | v 0 = c} = Set.ofPred φ.Realize := fun c ↦ by
    have hdef : (∅ : Set ℝ).Definable BaseKind.orderedField.lang {v : Fin 1 → ℝ | v 0 = c} := by
      by_contra hc
      exact hall ⟨c, by dsimp only; exact hc⟩
    exact (Set.empty_definable_iff).mp hdef
  choose φ hφ using hform
  have hinj : Function.Injective φ := fun c₁ c₂ hEq ↦ by
    have hset : {v : Fin 1 → ℝ | v 0 = c₁} = {v : Fin 1 → ℝ | v 0 = c₂} := by
      rw [hφ c₁, hφ c₂, hEq]
    have hmem : (![c₁] : Fin 1 → ℝ) ∈ {v : Fin 1 → ℝ | v 0 = c₂} := by
      rw [← hset]
      rfl
    exact hmem
  have _ : Countable (BaseKind.orderedField.lang).Symbols := countable_orderedField_symbols
  have _ : Countable ((BaseKind.orderedField.lang).Formula (Fin 1)) := inferInstance
  have hcount : Countable ℝ := Function.Injective.countable hinj
  exact not_countable hcount

/-- Non-vacuity witness for Section 8.1 over `ℝ^d` (`d ≥ 2`): there exists `c : ℝ` such that
`namedScalarGeometry d ℝ c` is semilinearly faithful over `ℝ_c`, fails to be FFD, and satisfies
the semilinear Erlangen characterization (Theorem 6.1). -/
theorem exists_real_namedScalarGeometry_faithful_and_not_isFFD {d : ℕ} (hd : 2 ≤ d) :
    let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
    let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
    let _ : (BaseKind.orderedField.lang).Structure ℝ := orderedFieldStructure ℝ
    let _ : ℝ ⊨ BaseKind.orderedField.theory := real_model_orderedField
    ∃ c : ℝ,
      let _ := namedScalarStruct c
      IsSemilinearlyFaithful (namedScalarGeometry d ℝ c) ∧
      ¬ (namedScalarGeometry d ℝ c).IsFFD ∧
      ∀ {n : ℕ} {R : Set (Fin n → Fin d → ℝ)},
        IsBaseDefinable namedScalarLang ℝ R →
        (R ∈ geomConcN (namedScalarGeometry d ℝ c) n ↔
          Preserves (AffAut (namedScalarGeometry d ℝ c)) R) := by
  let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
  let _ : (BaseKind.orderedField.lang).Structure ℝ := orderedFieldStructure ℝ
  let _ : ℝ ⊨ BaseKind.orderedField.theory := real_model_orderedField
  obtain ⟨c, hc⟩ := exists_real_not_definable_orderedField
  refine ⟨c, namedScalarGeometry_semilinearlyFaithful hd c,
    not_isFFD_namedScalarGeometry (by omega) hc, fun hR ↦ ?_⟩
  exact namedScalarGeometry_erlangen hd c hR

/-- Concrete planar (`d = 2`) non-vacuity witness for Section 8.1 over `ℝ²`. -/
theorem exists_r2_namedScalarGeometry_witness :
    let _ : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
    let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
    let _ : (BaseKind.orderedField.lang).Structure ℝ := orderedFieldStructure ℝ
    let _ : ℝ ⊨ BaseKind.orderedField.theory := real_model_orderedField
    ∃ c : ℝ,
      let _ := namedScalarStruct c
      IsSemilinearlyFaithful (namedScalarGeometry 2 ℝ c) ∧
      ¬ (namedScalarGeometry 2 ℝ c).IsFFD ∧
      ∀ {n : ℕ} {R : Set (Fin n → Fin 2 → ℝ)},
        IsBaseDefinable namedScalarLang ℝ R →
        (R ∈ geomConcN (namedScalarGeometry 2 ℝ c) n ↔
          Preserves (AffAut (namedScalarGeometry 2 ℝ c)) R) :=
  exists_real_namedScalarGeometry_faithful_and_not_isFFD (by norm_num)

end RealNonVacuity

end Papers.arxiv_2607_29366
