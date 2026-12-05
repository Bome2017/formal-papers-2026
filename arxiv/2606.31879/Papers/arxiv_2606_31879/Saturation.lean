module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim de Groot, João Marcos, Rodrigo
   Stefanes, "Intuitionistic K is a Bisimulation-Invariant Fragment of Intuitionistic
   First-Order Logic", arXiv:2606.31879 (arXiv:2606.31879v1),
   https://arxiv.org/abs/2606.31879v1, DOI: https://doi.org/10.4204/EPTCS.447.26. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31879.Birelational
public import Papers.arxiv_2606_31879.FilterProduct
public import Papers.arxiv_2606_31879.StandardTranslation
public import Papers.arxiv_2606_31879.UltrafilterStage

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.Finite

/-!
# Countable Saturation of Intuitionistic First-Order Structures and Ultraproducts

This module formalizes Section 6 (`\label{sec:saturation}`, `AiML.tex:997-1252`) of Jim de Groot,
João Marcos, and Rodrigo Stefanes, *"Intuitionistic K is a Bisimulation-Invariant Fragment of
Intuitionistic First-Order Logic"* (`arXiv:2606.31879v1`, EPTCS 447, 2026, pp. 464–483), under
standard Lean axioms:

- Countability of `L[[P]]` over countable `L.Symbols` and countable/finite `P`, and commutation of
  `filterProduct` and `ultraproduct` with `ILStructure.withConstants` (`AiML.tex:1011-1017,
  1120-1126`).
- Positive $\omega$-saturation (`ILStructure.IsPositivelyOmegaSaturatedSet`), consecution
  $\omega$-saturation (`ILStructure.IsOmegaSaturatedSet`), and structure-level $\omega$-saturation
  (`ILStructure.IsOmegaSaturated`, `AiML.tex:1019-1038`).
- Modal saturation of the induced birelational model `M.inducedBirel` of any $\omega$-saturated
  `ILStructure` (`ILStructure.isModallySaturated_inducedBirel`).
- $\omega$-saturation of ultraproducts modulo countably incomplete ultrafilters over countable
  signatures (`ultraproduct_isOmegaSaturated`) and elementary embeddings
  into $\omega$-saturated structures (`exists_elementaryEmbedding_omegaSaturated`).

## Main declarations

- `Papers.arxiv_2606_31879.countable_symbols_withConstants_of_countable`,
  `Papers.arxiv_2606_31879.countable_symbols_withConstants`,
  `Papers.arxiv_2606_31879.filterProduct_withConstants_eq`,
  `Papers.arxiv_2606_31879.ultraproduct_withConstants_eq`
- `Papers.arxiv_2606_31879.ILStructure.IsPositivelyOmegaSaturatedSet`,
  `Papers.arxiv_2606_31879.ILStructure.IsOmegaSaturatedSet`,
  `Papers.arxiv_2606_31879.ILStructure.IsOmegaSaturated`
- `Papers.arxiv_2606_31879.ILStructure.isModallySaturated_inducedBirel`
- `Papers.arxiv_2606_31879.ultraproduct_isOmegaSaturated`,
  `Papers.arxiv_2606_31879.ultrapower_hyperfilter_isOmegaSaturated`,
  `Papers.arxiv_2606_31879.exists_elementaryEmbedding_omegaSaturated`,
  `Papers.arxiv_2606_31879.exists_elementaryEmbedding_modallySaturated_inducedBirel`

## Source correspondence

- `AiML.tex` (`arXiv:2606.31879v1`):
  - Constant expansions (`AiML.tex:1011-1017, 1120-1126`):
    `countable_symbols_withConstants_of_countable`, `countable_symbols_withConstants`,
    `filterProduct_withConstants_eq`, `ultraproduct_withConstants_eq`.
  - Definition (`AiML.tex:1019-1038`): `ILStructure.IsPositivelyOmegaSaturatedSet`,
    `ILStructure.IsOmegaSaturatedSet`, `ILStructure.IsOmegaSaturated`.
  - `\label{prop:ind_sat}` (`AiML.tex:1042-1102`):
    `ILStructure.isPositivelySaturatedSet_relSucc_inducedBirel`,
    `ILStructure.isSaturatedSet_Ici_inducedBirel` (substituting the parameter constant
    $\underline{d}$ for $x$ in $\mathcal{L}_{\{d\}}$ so the witnessing world in ${\uparrow}(w, d)$
    retains individual component $d$),
    `ILStructure.isSaturatedSet_relUpSucc_inducedBirel`,
    `ILStructure.isModallySaturated_inducedBirel`.
  - `\label{prop:ultra-sat}` (`AiML.tex:1109-1243`):
    `ultraproduct_satisfiableIn_singleton_of_finitelySatisfiableIn`,
    `ultraproduct_separableIn_Ici_of_finitelySeparableIn`, `ultraproduct_isOmegaSaturated`.
  - `\label{thm:ultra-embedding}` (`AiML.tex:1001-1004, 1245-1251`):
    `ultrapower_hyperfilter_isOmegaSaturated`, `exists_elementaryEmbedding_omegaSaturated`,
    `exists_elementaryEmbedding_modallySaturated_inducedBirel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31879

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language

attribute [local instance] BirelationalStructure.isBirelationalFrame
universe u v z ι w d p

/-! ### Constant Expansions, Countable Signatures, and Ultraproduct Commutation -/

section ConstantExpansions

private def decodeWithConstantsSymbol {L : Language.{u, v}} {P : Type p} :
    (L[[P]]).Symbols → L.Symbols ⊕ P
  | .inl ⟨l, .inl f₀⟩ => .inl (.inl ⟨l, f₀⟩)
  | .inl ⟨0, .inr a⟩ => .inr a
  | .inl ⟨_ + 1, .inr e⟩ => PEmpty.elim e
  | .inr ⟨l, .inl r₀⟩ => .inl (.inr ⟨l, r₀⟩)
  | .inr ⟨_, .inr e⟩ => Empty.elim e

private def encodeWithConstantsSymbol {L : Language.{u, v}} {P : Type p} :
    L.Symbols ⊕ P → Option ((L[[P]]).Symbols)
  | .inl (.inl ⟨l, f₀⟩) => some (.inl ⟨l, .inl f₀⟩)
  | .inl (.inr ⟨l, r₀⟩) => some (.inr ⟨l, .inl r₀⟩)
  | .inr a => some (.inl ⟨0, .inr a⟩)

private theorem encode_decodeWithConstantsSymbol {L : Language.{u, v}} {P : Type p}
    (s : (L[[P]]).Symbols) :
    encodeWithConstantsSymbol (decodeWithConstantsSymbol s) = some s := by
  rcases s with ⟨l, f⟩ | ⟨l, r⟩
  · cases l with
    | zero => rcases f with _ | _ <;> rfl
    | succ _ =>
      rcases f with _ | e
      · rfl
      · exact PEmpty.elim e
  · rcases r with _ | e
    · rfl
    · exact Empty.elim e

/-- Expanding a countable signature `L` by a countable parameter type `P` preserves countability
of `(L[[P]]).Symbols`. -/
theorem countable_symbols_withConstants_of_countable (L : Language.{u, v}) (P : Type p)
    [Countable L.Symbols] [Countable P] : Countable (L[[P]]).Symbols :=
  (Function.Injective.of_comp (f := encodeWithConstantsSymbol) fun s₁ s₂ h ↦
    Option.some.inj ((encode_decodeWithConstantsSymbol s₁).symm.trans
      (h.trans (encode_decodeWithConstantsSymbol s₂)))).countable

/-- Expanding a countable signature `L` by a finite parameter type `P` preserves countability of
`(L[[P]]).Symbols`. -/
theorem countable_symbols_withConstants (L : Language.{u, v}) (P : Type p)
    [Countable L.Symbols] [Finite P] : Countable (L[[P]]).Symbols :=
  countable_symbols_withConstants_of_countable L P

/-- Constant expansion `(filterProduct F M).withConstants A` over a subset `A` of the reduced
product domain coincides with the filter product of `(M i).withParams (fun a : A ↦ rep a.1 i)`. -/
theorem filterProduct_withConstants_eq {L : Language.{u, v}} {I : Type ι} (F : Filter I)
    {W : I → Type w} [∀ i, PartialOrder (W i)] {D : I → Type d}
    (M : ∀ i, ILStructure L (W i) (D i)) (A : Set (Filter.Product F D)) :
    (filterProduct F M).withConstants A =
      filterProduct F (fun i ↦ (M i).withParams (fun a : A ↦ FilterProd.rep a.1 i)) := by
  have hsub : (fun a : A ↦ FilterProd.mk F (FilterProd.rep a.1)) = Subtype.val :=
    funext fun a ↦ FilterProd.mk_rep a.1
  rw [ILStructure.withConstants_def,
    ← filterProduct_withParams M (fun a : A ↦ FilterProd.rep a.1), hsub]

/-- Constant expansion `(ultraproduct F M).withConstants A` over a subset `A` of the ultraproduct
domain coincides with the ultraproduct of `(M i).withParams (fun a : A ↦ rep a.1 i)`. -/
theorem ultraproduct_withConstants_eq {L : Language.{u, v}} {I : Type ι} (F : Ultrafilter I)
    {W : I → Type w} [∀ i, PartialOrder (W i)] {D : I → Type d}
    (M : ∀ i, ILStructure L (W i) (D i)) (A : Set (Filter.Product (F : Filter I) D)) :
    (ultraproduct F M).withConstants A =
      ultraproduct F (fun i ↦ (M i).withParams (fun a : A ↦ FilterProd.rep a.1 i)) := by
  rw [ultraproduct_def, ultraproduct_def]
  exact filterProduct_withConstants_eq (F : Filter I) M A

end ConstantExpansions

/-! ### Positive $\omega$-Saturation and $\omega$-Saturation of `IL`-Structures -/

namespace ILStructure

section OmegaSaturation

variable {L : Language.{u, v}} {Var : Type z} {W : Type w} [PartialOrder W] {D : Type d}

/-- Domain intersection over a singleton `{w}` equals `M.dom w`. -/
theorem biInter_singleton_dom (M : ILStructure L W D) (w : W) :
    (⋂ u ∈ ({w} : Set W), M.dom u) = M.dom w := Set.biInter_singleton w M.dom

/-- Domain intersection over a principal upset `Set.Ici w` equals `M.dom w`. -/
theorem biInter_Ici_dom (M : ILStructure L W D) (w : W) :
    (⋂ u ∈ Set.Ici w, M.dom u) = M.dom w :=
  Set.Subset.antisymm (fun _ hd ↦ Set.mem_iInter₂.mp hd w le_rfl)
    fun _ hd ↦ Set.mem_iInter₂.mpr fun _ hwu ↦ M.dom_mono hwu hd

private theorem separableIn_empty_iff {M : ILStructure L W D} {U : Set W}
    {Γ : Set (IFOLFormula L Var)} : M.SeparableIn U Γ ∅ ↔ M.SatisfiableIn U Γ := by simp

private theorem finitelySeparableIn_empty_iff {M : ILStructure L W D} {U : Set W}
    {Γ : Set (IFOLFormula L Var)} :
    M.FinitelySeparableIn U Γ ∅ ↔ M.FinitelySatisfiableIn U Γ := by
  rw [finitelySeparableIn_iff, finitelySatisfiableIn_iff]
  refine ⟨fun h Γ' hΓ' hfin ↦ separableIn_empty_iff.mp
    (h hΓ' (Set.empty_subset _) hfin Set.finite_empty), fun h Γ' Δ' hΓ' hΔ' hfin _ ↦ ?_⟩
  have hΔ'eq : Δ' = ∅ := Set.eq_empty_of_subset hΔ' rfl
  subst hΔ'eq; exact separableIn_empty_iff.mpr (h hΓ' hfin)

/-- A world subset `U : Set W` is *positively $\omega$-saturated* in `M` if every one-variable
formula set over a finite parameter subset of `⋂ u ∈ U, M.dom u` that is finitely satisfiable in
`U` is satisfiable in `U`. -/
def IsPositivelyOmegaSaturatedSet (Var : Type z) (M : ILStructure L W D) (U : Set W) : Prop :=
  ∀ ⦃A : Set D⦄, A.Finite → (∀ u ∈ U, A ⊆ M.dom u) →
    ∀ (x : Var) ⦃Γ : Set (IFOLFormula (L[[A]]) Var)⦄,
      (∀ φ ∈ Γ, φ.freeVars ⊆ {x}) →
      (M.withConstants A).FinitelySatisfiableIn U Γ → (M.withConstants A).SatisfiableIn U Γ

/-- Definitional equality for `ILStructure.IsPositivelyOmegaSaturatedSet`. -/
theorem isPositivelyOmegaSaturatedSet_def (Var : Type z) (M : ILStructure L W D) (U : Set W) :
    M.IsPositivelyOmegaSaturatedSet Var U =
      (∀ ⦃A : Set D⦄, A.Finite → (∀ u ∈ U, A ⊆ M.dom u) →
        ∀ (x : Var) ⦃Γ : Set (IFOLFormula (L[[A]]) Var)⦄,
          (∀ φ ∈ Γ, φ.freeVars ⊆ {x}) →
          (M.withConstants A).FinitelySatisfiableIn U Γ →
          (M.withConstants A).SatisfiableIn U Γ) := by rfl

@[simp, grind =]
theorem isPositivelyOmegaSaturatedSet_iff {M : ILStructure L W D} {U : Set W} :
    M.IsPositivelyOmegaSaturatedSet Var U ↔
      ∀ ⦃A : Set D⦄, A.Finite → (∀ u ∈ U, A ⊆ M.dom u) →
        ∀ (x : Var) ⦃Γ : Set (IFOLFormula (L[[A]]) Var)⦄,
          (∀ φ ∈ Γ, φ.freeVars ⊆ {x}) →
          (M.withConstants A).FinitelySatisfiableIn U Γ →
          (M.withConstants A).SatisfiableIn U Γ := by rfl

/-- A world subset `U : Set W` is *$\omega$-saturated* in `M` if every one-variable consecution
over a finite parameter subset of `⋂ u ∈ U, M.dom u` that is finitely separable in `U` is
separable in `U`. -/
def IsOmegaSaturatedSet (Var : Type z) (M : ILStructure L W D) (U : Set W) : Prop :=
  ∀ ⦃A : Set D⦄, A.Finite → (∀ u ∈ U, A ⊆ M.dom u) →
    ∀ (x : Var) ⦃Γ Δ : Set (IFOLFormula (L[[A]]) Var)⦄,
      (∀ φ ∈ Γ, φ.freeVars ⊆ {x}) → (∀ ψ ∈ Δ, ψ.freeVars ⊆ {x}) →
      (M.withConstants A).FinitelySeparableIn U Γ Δ → (M.withConstants A).SeparableIn U Γ Δ

/-- Definitional equality for `ILStructure.IsOmegaSaturatedSet`. -/
theorem isOmegaSaturatedSet_def (Var : Type z) (M : ILStructure L W D) (U : Set W) :
    M.IsOmegaSaturatedSet Var U =
      (∀ ⦃A : Set D⦄, A.Finite → (∀ u ∈ U, A ⊆ M.dom u) →
        ∀ (x : Var) ⦃Γ Δ : Set (IFOLFormula (L[[A]]) Var)⦄,
          (∀ φ ∈ Γ, φ.freeVars ⊆ {x}) → (∀ ψ ∈ Δ, ψ.freeVars ⊆ {x}) →
          (M.withConstants A).FinitelySeparableIn U Γ Δ →
          (M.withConstants A).SeparableIn U Γ Δ) := by rfl

@[simp, grind =]
theorem isOmegaSaturatedSet_iff {M : ILStructure L W D} {U : Set W} :
    M.IsOmegaSaturatedSet Var U ↔
      ∀ ⦃A : Set D⦄, A.Finite → (∀ u ∈ U, A ⊆ M.dom u) →
        ∀ (x : Var) ⦃Γ Δ : Set (IFOLFormula (L[[A]]) Var)⦄,
          (∀ φ ∈ Γ, φ.freeVars ⊆ {x}) → (∀ ψ ∈ Δ, ψ.freeVars ⊆ {x}) →
          (M.withConstants A).FinitelySeparableIn U Γ Δ →
          (M.withConstants A).SeparableIn U Γ Δ := by rfl

/-- Every $\omega$-saturated world subset is positively $\omega$-saturated. -/
theorem IsOmegaSaturatedSet.isPositivelyOmegaSaturatedSet {M : ILStructure L W D} {U : Set W}
    (h : M.IsOmegaSaturatedSet Var U) : M.IsPositivelyOmegaSaturatedSet Var U :=
  fun _ hA hAdom x _ hΓ hfin ↦ separableIn_empty_iff.mp
    (h hA hAdom x hΓ (by simp) (finitelySeparableIn_empty_iff.mpr hfin))

/-- An `ILStructure` `M` is *$\omega$-saturated* if for every world `w : W`, `{w}` is positively
$\omega$-saturated and `Set.Ici w` is $\omega$-saturated. -/
def IsOmegaSaturated (Var : Type z) (M : ILStructure L W D) : Prop :=
  ∀ w : W,
    M.IsPositivelyOmegaSaturatedSet Var ({w} : Set W) ∧ M.IsOmegaSaturatedSet Var (Set.Ici w)

/-- Definitional equality for `ILStructure.IsOmegaSaturated`. -/
theorem isOmegaSaturated_def (Var : Type z) (M : ILStructure L W D) :
    M.IsOmegaSaturated Var =
      (∀ w : W, M.IsPositivelyOmegaSaturatedSet Var ({w} : Set W) ∧
        M.IsOmegaSaturatedSet Var (Set.Ici w)) := by rfl

@[simp, grind =]
theorem isOmegaSaturated_iff {M : ILStructure L W D} :
    M.IsOmegaSaturated Var ↔
      ∀ w : W, M.IsPositivelyOmegaSaturatedSet Var ({w} : Set W) ∧
        M.IsOmegaSaturatedSet Var (Set.Ici w) := by rfl

/-- In an $\omega$-saturated `ILStructure`, every singleton `{w}` is positively
$\omega$-saturated. -/
theorem IsOmegaSaturated.singleton {M : ILStructure L W D} (hM : M.IsOmegaSaturated Var)
    (w : W) : M.IsPositivelyOmegaSaturatedSet Var ({w} : Set W) := (hM w).1

/-- In an $\omega$-saturated `ILStructure`, every principal upset `Set.Ici w` is
$\omega$-saturated. -/
theorem IsOmegaSaturated.Ici {M : ILStructure L W D} (hM : M.IsOmegaSaturated Var)
    (w : W) : M.IsOmegaSaturatedSet Var (Set.Ici w) := (hM w).2

end OmegaSaturation

/-! ### Modal Saturation of Induced Birelational Models -/

section InducedModalSaturation

variable {K : Type u} {Var : Type z} {W : Type w} [PartialOrder W] {D : Type d}

private theorem exists_finite_subset_image_eq {α : Type*} {β : Type*} {f : α → β} {S : Set α}
    {T' : Set β} (hsub : T' ⊆ f '' S) (hfin : T'.Finite) :
    ∃ S' ⊆ S, S'.Finite ∧ f '' S' = T' := by
  classical
  have : Finite T' := hfin
  let g : T' → α := fun y ↦ (hsub y.2).choose
  refine ⟨Set.range g, ?_, Set.finite_range g, Set.ext fun y ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨y, rfl⟩; exact (hsub y.2).choose_spec.1
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact (hsub z.2).choose_spec.2 ▸ z.2
  · exact fun hy ↦ ⟨g ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, (hsub hy).choose_spec.2⟩

private theorem exists_finite_subset_of_subset_insert_image {α : Type*} {β : Type*}
    {r₀ : β} {f : α → β} {S : Set α} {Γ' : Set β}
    (hΓ' : Γ' ⊆ insert r₀ (f '' S)) (hfin : Γ'.Finite) :
    ∃ S' ⊆ S, S'.Finite ∧ ∀ γ ∈ Γ', γ = r₀ ∨ ∃ a ∈ S', f a = γ := by
  obtain ⟨S', hS'sub, hS'fin, hS'img⟩ :=
    exists_finite_subset_image_eq Set.inter_subset_right (hfin.inter_of_left (f '' S))
  refine ⟨S', hS'sub, hS'fin, fun γ hγ ↦ ?_⟩
  rcases hΓ' hγ with rfl | hγS
  · exact Or.inl rfl
  · have hmem : γ ∈ f '' S' := hS'img.symm ▸ ⟨hγ, hγS⟩
    exact Or.inr hmem

private def accSingletonAtom (d : D) (x : Var) :
    IFOLFormula ((kripkeLanguage K)[[({d} : Set D)]]) Var :=
  .atom (((kripkeLanguage K).lhomWithConstants ({d} : Set D)).onRelation (kripkeAccRel K))
    (Fin.cons (.inr ((kripkeLanguage K).con ⟨d, Set.mem_singleton d⟩)) (fun _ ↦ .inl x))

private theorem freeVars_accSingletonAtom_subset (d : D) (x : Var) :
    (accSingletonAtom (K := K) d x).freeVars ⊆ {x} := by
  intro y hy
  simpa only [accSingletonAtom, IFOLFormula.freeVars_atom, Set.mem_iUnion, Fin.exists_fin_two,
    Fin.cons_zero, Fin.cons_one, IFOLFormula.termVars_inr, IFOLFormula.termVars_inl,
    Set.mem_empty_iff_false, false_or] using hy

private theorem forces_withConstants_accSingletonAtom_iff
    (M : ILStructure (kripkeLanguage K) W D) (d : D) (x : Var) (u : W) (ρ : Var → D) :
    (M.withConstants ({d} : Set D)).Forces u ρ (accSingletonAtom (K := K) d x) ↔
      Fin.cons d (fun _ ↦ ρ x) ∈ M.relMap u (kripkeAccRel K) := by
  rw [accSingletonAtom, withConstants_def, forces_atom, withParams_relMap_inl]
  have hts :
      (fun j : Fin 2 ↦
        (M.withParams (Subtype.val : ({d} : Set D) → D)).evalTerm ρ
          (@Fin.cons 1 (fun _ ↦ IFOLTerm ((kripkeLanguage K)[[({d} : Set D)]]) Var)
            (.inr ((kripkeLanguage K).con ⟨d, Set.mem_singleton d⟩)) (fun _ ↦ .inl x) j)) =
        Fin.cons d (fun _ ↦ ρ x) :=
    funext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
  rw [hts]

variable [Nontrivial Var]

private noncomputable def liftST (d : D) (x : Var) (φ : IntModalFormula K) :
    IFOLFormula ((kripkeLanguage K)[[({d} : Set D)]]) Var :=
  (standardTranslation x φ).liftWithParams ({d} : Set D)

private theorem forces_withConstants_liftST_iff (M : ILStructure (kripkeLanguage K) W D)
    (d : D) (x : Var) {u : W} {ρ : Var → D} (hρ : ρ x ∈ M.dom u) (φ : IntModalFormula K) :
    (M.withConstants ({d} : Set D)).Forces u ρ (liftST d x φ) ↔
      M.inducedBirel.Forces ⟨u, ρ x, hρ⟩ φ := by
  rw [liftST, withConstants_def, forces_liftWithParams_iff,
    M.forces_standardTranslation_iff_inducedBirel x hρ φ]

private noncomputable def substSTSingleton (d : D) (x : Var) (φ : IntModalFormula K) :
    IFOLFormula ((kripkeLanguage K)[[({d} : Set D)]]) Var :=
  ((standardTranslation x φ).liftWithParams ({d} : Set D)).substVarToParam x
    ⟨d, Set.mem_singleton d⟩

private theorem freeVars_substSTSingleton_subset (d : D) (x : Var) (φ : IntModalFormula K) :
    (substSTSingleton d x φ).freeVars ⊆ {x} := by
  intro y hy
  have hy' := IFOLFormula.freeVars_substVarToParam_subset x ⟨d, Set.mem_singleton d⟩
    ((standardTranslation x φ).liftWithParams ({d} : Set D)) hy
  rw [IFOLFormula.freeVars_liftWithParams] at hy'
  exact False.elim (hy'.2 (freeVars_standardTranslation_subset x φ hy'.1))

private theorem forces_withConstants_substSTSingleton_iff
    (M : ILStructure (kripkeLanguage K) W D) (d : D) (x : Var)
    {u : W} (hd : d ∈ M.dom u) (ρ : Var → D) (φ : IntModalFormula K) :
    (M.withConstants ({d} : Set D)).Forces u ρ (substSTSingleton d x φ) ↔
      M.inducedBirel.Forces ⟨u, d, hd⟩ φ := by
  rw [substSTSingleton, withConstants_def, forces_substVarToParam_iff, forces_liftWithParams_iff,
    M.forces_eq_forcesAt1_of_freeVars_subset (freeVars_standardTranslation_subset x φ)
      (updateAssign_self ρ x d),
    M.forcesAt1_standardTranslation_iff_inducedBirel hd x φ]

private theorem induced_acc_separableIn_of_saturation
    {M : ILStructure (kripkeLanguage K) W D} {U : Set W} {X : Set (InducedWorld M)} {d : D}
    (hXU_fwd : ∀ q ∈ X, q.world ∈ U ∧
      Fin.cons d (fun _ ↦ q.elem) ∈ M.relMap q.world (kripkeAccRel K))
    (hXU_bwd : ∀ (u : W) (b : D) (hb : b ∈ M.dom u), u ∈ U →
      Fin.cons d (fun _ ↦ b) ∈ M.relMap u (kripkeAccRel K) → (⟨u, b, hb⟩ : InducedWorld M) ∈ X)
    {Φ Ψ : Set (IntModalFormula K)}
    (hsat : ∀ (x : Var),
      let Γ := insert (accSingletonAtom (K := K) d x) (liftST d x '' Φ)
      let Δ := liftST d x '' Ψ
      (∀ γ ∈ Γ, γ.freeVars ⊆ {x}) → (∀ δ ∈ Δ, δ.freeVars ⊆ {x}) →
      (M.withConstants ({d} : Set D)).FinitelySeparableIn U Γ Δ →
      (M.withConstants ({d} : Set D)).SeparableIn U Γ Δ)
    (hfin : M.inducedBirel.FinitelySeparableIn X Φ Ψ) :
    M.inducedBirel.SeparableIn X Φ Ψ := by
  obtain ⟨x, _⟩ := exists_pair_ne Var
  let Γ := insert (accSingletonAtom (K := K) d x) (liftST d x '' Φ)
  let Δ := liftST d x '' Ψ
  have hΓfree : ∀ γ ∈ Γ, γ.freeVars ⊆ {x} := by
    rintro γ (rfl | ⟨φ, -, rfl⟩)
    · exact freeVars_accSingletonAtom_subset d x
    · rw [liftST, IFOLFormula.freeVars_liftWithParams]
      exact freeVars_standardTranslation_subset x φ
  have hΔfree : ∀ δ ∈ Δ, δ.freeVars ⊆ {x} := by
    rintro _ ⟨ψ, -, rfl⟩
    rw [liftST, IFOLFormula.freeVars_liftWithParams]
    exact freeVars_standardTranslation_subset x ψ
  have hfinSep : (M.withConstants ({d} : Set D)).FinitelySeparableIn U Γ Δ := by
    rw [finitelySeparableIn_iff]
    intro Γ' Δ' hΓ' hΔ' hΓ'fin hΔ'fin
    obtain ⟨Φ', hΦ'sub, hΦ'fin, hΓ'decomp⟩ :=
      exists_finite_subset_of_subset_insert_image hΓ' hΓ'fin
    obtain ⟨Ψ', hΨ'sub, hΨ'fin, rfl⟩ := exists_finite_subset_image_eq hΔ' hΔ'fin
    obtain ⟨q, hqX, hsep⟩ := BirelationalStructure.separableIn_iff.mp
      ((BirelationalStructure.finitelySeparableIn_iff_forall_finite.mp hfin)
        Φ' Ψ' hΦ'sub hΨ'sub hΦ'fin hΨ'fin)
    rcases hXU_fwd q hqX with ⟨hqU, hrel⟩
    cases q with | mk v e he =>
    dsimp at hqU hrel
    rcases BirelationalStructure.separates_iff.mp hsep with ⟨hqΦ', hqΨ'⟩
    refine separableIn_iff.mpr ⟨v, hqU, fun _ ↦ e, separates_iff.mpr ⟨fun γ hγ ↦ ?_, ?_⟩⟩
    · rcases hΓ'decomp γ hγ with rfl | ⟨φ, hφΦ', rfl⟩
      · exact (M.forces_withConstants_accSingletonAtom_iff d x v (fun _ ↦ e)).mpr hrel
      · exact (M.forces_withConstants_liftST_iff d x he φ).mpr (hqΦ' φ hφΦ')
    · rintro _ ⟨ψ, hψΨ', rfl⟩ hforce
      exact hqΨ' ψ hψΨ' ((M.forces_withConstants_liftST_iff d x he ψ).mp hforce)
  obtain ⟨u, huU, ρ, hsep⟩ := separableIn_iff.mp (hsat x hΓfree hΔfree hfinSep)
  rcases separates_iff.mp hsep with ⟨hρΓ, hρΔ⟩
  have hrel : Fin.cons d (fun _ ↦ ρ x) ∈ M.relMap u (kripkeAccRel K) :=
    (M.forces_withConstants_accSingletonAtom_iff d x u ρ).mp (hρΓ _ (Set.mem_insert _ _))
  have hb : ρ x ∈ M.dom u := M.relMap_subset_dom u (kripkeAccRel K) hrel 1
  refine BirelationalStructure.separableIn_iff.mpr
    ⟨⟨u, ρ x, hb⟩, hXU_bwd u (ρ x) hb huU hrel,
      BirelationalStructure.separates_iff.mpr ⟨fun φ hφ ↦ ?_, fun ψ hψ hforce ↦ ?_⟩⟩
  · exact (M.forces_withConstants_liftST_iff d x hb φ).mp
      (hρΓ _ (Set.mem_insert_of_mem _ ⟨φ, hφ, rfl⟩))
  · exact hρΔ _ ⟨ψ, hψ, rfl⟩ ((M.forces_withConstants_liftST_iff d x hb ψ).mpr hforce)

/-- In the induced birelational model of an $\omega$-saturated `ILStructure`, every direct
accessibility successor set `M.inducedBirel.relSucc p` is positively saturated. -/
theorem isPositivelySaturatedSet_relSucc_inducedBirel
    {M : ILStructure (kripkeLanguage K) W D} (hM : M.IsOmegaSaturated Var)
    (p : InducedWorld M) :
    M.inducedBirel.IsPositivelySaturatedSet (M.inducedBirel.relSucc p) := by
  rw [BirelationalStructure.isPositivelySaturatedSet_iff]
  cases p with | mk w d hd =>
  have hAdom : ∀ u ∈ ({w} : Set W), ({d} : Set D) ⊆ M.dom u := by
    rintro u rfl; exact Set.singleton_subset_iff.mpr hd
  intro Φ hfin
  have hfinSep : M.inducedBirel.FinitelySeparableIn (M.inducedBirel.relSucc ⟨w, d, hd⟩) Φ ∅ :=
    BirelationalStructure.finitelySatisfiableIn_def M.inducedBirel _ Φ ▸ hfin
  refine BirelationalStructure.satisfiableIn_def M.inducedBirel _ Φ ▸
    induced_acc_separableIn_of_saturation (Var := Var) (U := ({w} : Set W)) (d := d)
      (fun q hq ↦ ?_) (fun u b hb hu hrel ↦ ?_) (fun x hΓ _ hsep ↦ ?_) hfinSep
  · rcases (M.mem_relSucc_inducedBirel_iff (p := ⟨w, d, hd⟩)).mp hq with ⟨hw', hrel⟩
    exact ⟨Set.mem_singleton_iff.mpr hw', hw' ▸ hrel⟩
  · rcases Set.mem_singleton_iff.mp hu with rfl
    exact M.mem_relSucc_inducedBirel_iff.mpr ⟨rfl, hrel⟩
  · rw [Set.image_empty] at hsep ⊢
    exact separableIn_empty_iff.mpr (IsOmegaSaturated.singleton hM w (Set.finite_singleton d)
      hAdom x hΓ (finitelySeparableIn_empty_iff.mp hsep))

/-- In the induced birelational model of an $\omega$-saturated `ILStructure`, every principal
upset `Set.Ici p` is saturated. -/
theorem isSaturatedSet_Ici_inducedBirel
    {M : ILStructure (kripkeLanguage K) W D} (hM : M.IsOmegaSaturated Var)
    (p : InducedWorld M) :
    M.inducedBirel.IsSaturatedSet (Set.Ici p) := by
  rw [BirelationalStructure.isSaturatedSet_iff]
  cases p with | mk w d hd =>
  obtain ⟨x, _⟩ := exists_pair_ne Var
  have hAdom : ∀ u ∈ Set.Ici w, ({d} : Set D) ⊆ M.dom u :=
    fun _ hwu ↦ Set.singleton_subset_iff.mpr (M.dom_mono hwu hd)
  intro Φ Ψ hfin
  let Γ := substSTSingleton d x '' Φ
  let Δ := substSTSingleton d x '' Ψ
  have hΓfree : ∀ γ ∈ Γ, γ.freeVars ⊆ {x} := by
    rintro _ ⟨φ, -, rfl⟩; exact freeVars_substSTSingleton_subset d x φ
  have hΔfree : ∀ δ ∈ Δ, δ.freeVars ⊆ {x} := by
    rintro _ ⟨ψ, -, rfl⟩; exact freeVars_substSTSingleton_subset d x ψ
  have hfinSep : (M.withConstants ({d} : Set D)).FinitelySeparableIn (Set.Ici w) Γ Δ := by
    rw [finitelySeparableIn_iff]
    intro Γ' Δ' hΓ' hΔ' hΓ'fin hΔ'fin
    obtain ⟨Φ', hΦ'sub, hΦ'fin, rfl⟩ := exists_finite_subset_image_eq hΓ' hΓ'fin
    obtain ⟨Ψ', hΨ'sub, hΨ'fin, rfl⟩ := exists_finite_subset_image_eq hΔ' hΔ'fin
    obtain ⟨q, hqv, hsep⟩ := BirelationalStructure.separableIn_iff.mp
      ((BirelationalStructure.finitelySeparableIn_iff_forall_finite.mp hfin)
        Φ' Ψ' hΦ'sub hΨ'sub hΦ'fin hΨ'fin)
    cases q with | mk v d' hd' =>
    rcases InducedWorld.mem_Ici_iff.mp hqv with ⟨hwv, hd_eq⟩
    dsimp at hwv hd_eq; subst hd_eq
    rcases BirelationalStructure.separates_iff.mp hsep with ⟨hqΦ', hqΨ'⟩
    refine separableIn_iff.mpr ⟨v, hwv, fun _ ↦ d, separates_iff.mpr ⟨?_, ?_⟩⟩
    · rintro _ ⟨φ, hφ, rfl⟩
      exact (M.forces_withConstants_substSTSingleton_iff d x hd' (fun _ ↦ d) φ).mpr (hqΦ' φ hφ)
    · rintro _ ⟨ψ, hψ, rfl⟩ hforce
      exact hqΨ' ψ hψ
        ((M.forces_withConstants_substSTSingleton_iff d x hd' (fun _ ↦ d) ψ).mp hforce)
  obtain ⟨u, hwu, ρ, hsep⟩ := separableIn_iff.mp
    (IsOmegaSaturated.Ici hM w (Set.finite_singleton d) hAdom x hΓfree hΔfree hfinSep)
  rcases separates_iff.mp hsep with ⟨hρΓ, hρΔ⟩
  have hdu : d ∈ M.dom u := M.dom_mono hwu hd
  refine BirelationalStructure.separableIn_iff.mpr
    ⟨⟨u, d, hdu⟩, InducedWorld.mem_Ici_iff.mpr ⟨hwu, rfl⟩,
      BirelationalStructure.separates_iff.mpr ⟨fun φ hφ ↦ ?_, fun ψ hψ hforce ↦ ?_⟩⟩
  · exact (M.forces_withConstants_substSTSingleton_iff d x hdu ρ φ).mp (hρΓ _ ⟨φ, hφ, rfl⟩)
  · exact hρΔ _ ⟨ψ, hψ, rfl⟩
      ((M.forces_withConstants_substSTSingleton_iff d x hdu ρ ψ).mpr hforce)

/-- In the induced birelational model of an $\omega$-saturated `ILStructure`, every
upward-composed accessibility successor set `M.inducedBirel.relUpSucc p` is saturated. -/
theorem isSaturatedSet_relUpSucc_inducedBirel
    {M : ILStructure (kripkeLanguage K) W D} (hM : M.IsOmegaSaturated Var)
    (p : InducedWorld M) :
    M.inducedBirel.IsSaturatedSet (M.inducedBirel.relUpSucc p) := by
  rw [BirelationalStructure.isSaturatedSet_iff]
  cases p with | mk w d hd =>
  have hAdom : ∀ u ∈ Set.Ici w, ({d} : Set D) ⊆ M.dom u :=
    fun _ hwu ↦ Set.singleton_subset_iff.mpr (M.dom_mono hwu hd)
  intro Φ Ψ hfin
  exact induced_acc_separableIn_of_saturation (Var := Var) (U := Set.Ici w) (d := d)
    (fun _ hq ↦ (M.mem_relUpSucc_inducedBirel_iff (p := ⟨w, d, hd⟩)).mp hq)
    (fun _ _ _ hu hrel ↦ (M.mem_relUpSucc_inducedBirel_iff (p := ⟨w, d, hd⟩)).mpr ⟨hu, hrel⟩)
    (fun x hΓ hΔ hsep ↦ IsOmegaSaturated.Ici hM w (Set.finite_singleton d) hAdom x hΓ hΔ hsep)
    hfin

/-- Every $\omega$-saturated `ILStructure` induces a modally saturated birelational model. -/
theorem isModallySaturated_inducedBirel
    {M : ILStructure (kripkeLanguage K) W D} (hM : M.IsOmegaSaturated Var) :
    M.inducedBirel.IsModallySaturated :=
  BirelationalStructure.isModallySaturated_iff.mpr fun p ↦
    ⟨isPositivelySaturatedSet_relSucc_inducedBirel hM p,
      isSaturatedSet_Ici_inducedBirel hM p,
      isSaturatedSet_relUpSucc_inducedBirel hM p⟩

end InducedModalSaturation

end ILStructure

/-! ### $\omega$-Saturation of Countably Incomplete Ultraproducts and Elementary Embeddings -/

section UltraproductSaturation

private def enumStageSet {α : Type*} (enum : ℕ → Option α) (S : Set α) (n : ℕ) : Set α :=
  {φ ∈ S | ∃ k ≤ n, enum k = some φ}

private theorem finite_enumStageSet {α : Type*} (enum : ℕ → Option α) (S : Set α) (n : ℕ) :
    (enumStageSet enum S n).Finite := by
  by_cases hne : S.Nonempty
  · obtain ⟨a₀, _⟩ := hne
    refine ((Set.finite_le_nat n).image fun k ↦ (enum k).getD a₀).subset ?_
    rintro φ ⟨_, k, hkn, hk⟩
    exact ⟨k, hkn, by simp [hk]⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
    exact Set.finite_empty.subset fun _ h ↦ h.1

private theorem eventually_separates_of_ultraproduct_separates
    {L : Language.{u, v}} {Var : Type z} {I : Type ι} (F : Ultrafilter I)
    {W : I → Type w} [∀ i, PartialOrder (W i)] {D : I → Type d}
    (M : ∀ i, ILStructure L (W i) (D i)) {β : ∀ i, W i} {ρ : ∀ i, Var → D i}
    {Γ₀ Δ₀ : Set (IFOLFormula L Var)} (hΓ₀ : Γ₀.Finite) (hΔ₀ : Δ₀.Finite)
    (hsep : (ultraproduct F M).Separates (FilterProd.mk (F : Filter I) β)
      (prodAssign (F : Filter I) ρ) Γ₀ Δ₀) :
    {i : I | (M i).Separates (β i) (ρ i) Γ₀ Δ₀} ∈ (F : Filter I) := by
  rcases ILStructure.separates_iff.mp hsep with ⟨hΓ, hΔ⟩
  have hΓF : (⋂ φ ∈ Γ₀, {i : I | (M i).Forces (β i) (ρ i) φ}) ∈ (F : Filter I) :=
    (Filter.biInter_mem hΓ₀).mpr fun φ hφ ↦
      Ultrafilter.mem_coe.mpr ((ultraproduct_forces_iff F M β ρ φ).mp (hΓ φ hφ))
  have hΔF : (⋂ ψ ∈ Δ₀, {i : I | ¬ (M i).Forces (β i) (ρ i) ψ}) ∈ (F : Filter I) :=
    (Filter.biInter_mem hΔ₀).mpr fun ψ hψ ↦
      Ultrafilter.mem_coe.mpr (F.compl_mem_iff_notMem.mpr fun hFψ ↦
        hΔ ψ hψ ((ultraproduct_forces_iff F M β ρ ψ).mpr hFψ))
  refine Filter.mem_of_superset (Filter.inter_mem hΓF hΔF) fun i ⟨hiΓ, hiΔ⟩ ↦ ?_
  exact ILStructure.separates_iff.mpr
    ⟨fun φ hφ ↦ Set.mem_iInter₂.mp hiΓ φ hφ, fun ψ hψ ↦ Set.mem_iInter₂.mp hiΔ ψ hψ⟩

private theorem ultraproduct_separableIn_of_fiberwise
    {L : Language.{u, v}} {Var : Type z} [Countable L.Symbols] [Countable Var]
    {I : Type ι} {F : Ultrafilter I} (hF : IsCountablyIncomplete F)
    {W : I → Type w} [∀ i, PartialOrder (W i)] {D : I → Type d}
    (M : ∀ i, ILStructure L (W i) (D i))
    {U : Set (Filter.Product (F : Filter I) W)}
    {P : ∀ i, W i → Prop} (α : ∀ i, W i) (hα : ∀ i, P i (α i))
    (hU_fwd : ∀ ⦃β : ∀ i, W i⦄, FilterProd.mk (F : Filter I) β ∈ U →
      {i : I | P i (β i)} ∈ (F : Filter I))
    (hU_bwd : ∀ ⦃b : ∀ i, W i⦄, (∀ i, P i (b i)) → FilterProd.mk (F : Filter I) b ∈ U)
    {Γ Δ : Set (IFOLFormula L Var)}
    (hfin : (ultraproduct F M).FinitelySeparableIn U Γ Δ) :
    (ultraproduct F M).SeparableIn U Γ Δ := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Option (IFOLFormula L Var))
  let T : ℕ → Set I := fun n ↦
    {i : I | ∃ (b : W i) (σ : Var → D i),
      P i b ∧ (M i).Separates b σ (enumStageSet enum Γ n) (enumStageSet enum Δ n)}
  have hT : ∀ n : ℕ, T n ∈ F := fun n ↦ by
    obtain ⟨u, huU, σ₀, hsep⟩ := ILStructure.separableIn_iff.mp
      ((ILStructure.finitelySeparableIn_iff.mp hfin) (Set.sep_subset Γ _) (Set.sep_subset Δ _)
        (finite_enumStageSet enum Γ n) (finite_enumStageSet enum Δ n))
    obtain ⟨β, rfl⟩ := FilterProd.surjective_mk (F : Filter I) W u
    obtain ⟨ρ, rfl⟩ := surjective_prodAssign (F : Filter I) σ₀
    have hsepF := eventually_separates_of_ultraproduct_separates F M
      (finite_enumStageSet enum Γ n) (finite_enumStageSet enum Δ n) hsep
    exact Ultrafilter.mem_coe.mp (Filter.mem_of_superset (Filter.inter_mem (hU_fwd huU) hsepF)
      fun i ⟨h₁, h₂⟩ ↦ ⟨β i, ρ i, h₁, h₂⟩)
  obtain ⟨X, hX0, hanti, hXmem, hempty, hXsub⟩ :=
    hF.exists_antitone_iInter_eq_empty_subset hT
  let m : I → ℕ := maxStageOfAntitone X hX0 hanti hempty
  have hm_mem : ∀ i : I, 0 < m i → i ∈ T (m i - 1) := fun i hi ↦ by
    have hmi : i ∈ X (m i) := mem_maxStageOfAntitone hX0 hanti hempty i
    rw [← Nat.sub_add_cancel hi] at hmi; exact hXsub (m i - 1) hmi
  let b : ∀ i, W i := fun i ↦ if hi : 0 < m i then (hm_mem i hi).choose else α i
  let σ : ∀ i, Var → D i := fun i ↦
    if hi : 0 < m i then (hm_mem i hi).choose_spec.choose
    else fun _ ↦ ((M i).dom_nonempty (α i)).some
  have hstage : ∀ (k : ℕ) ⦃i : I⦄, i ∈ X (k + 1) →
      k ≤ m i - 1 ∧ (M i).Separates (b i) (σ i)
        (enumStageSet enum Γ (m i - 1)) (enumStageSet enum Δ (m i - 1)) := by
    intro k i hi
    have hle : k + 1 ≤ m i := le_maxStageOfAntitone_of_mem hX0 hanti hempty hi
    have hpos : 0 < m i := by omega
    refine ⟨by omega, ?_⟩
    dsimp only [b, σ]; split_ifs
    exact (hm_mem i hpos).choose_spec.choose_spec.2
  have hbU : FilterProd.mk (F : Filter I) b ∈ U := hU_bwd fun i ↦ by
    dsimp only [b]; split_ifs with hi
    · exact (hm_mem i hi).choose_spec.choose_spec.1
    · exact hα i
  refine ILStructure.separableIn_iff.mpr
    ⟨FilterProd.mk (F : Filter I) b, hbU, prodAssign (F : Filter I) σ,
      ILStructure.separates_iff.mpr ⟨fun φ hφ ↦ ?_, fun ψ hψ ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := henum (some φ)
    rw [ultraproduct_forces_iff, ← Ultrafilter.mem_coe]
    refine Filter.mem_of_superset (Ultrafilter.mem_coe.mpr (hXmem (k + 1))) fun i hi ↦ ?_
    exact (ILStructure.separates_iff.mp (hstage k hi).2).1 φ ⟨hφ, k, (hstage k hi).1, hk⟩
  · obtain ⟨k, hk⟩ := henum (some ψ)
    rw [ultraproduct_forces_iff, ← F.compl_mem_iff_notMem, ← Ultrafilter.mem_coe]
    refine Filter.mem_of_superset (Ultrafilter.mem_coe.mpr (hXmem (k + 1))) fun i hi ↦ ?_
    exact (ILStructure.separates_iff.mp (hstage k hi).2).2 ψ ⟨hψ, k, (hstage k hi).1, hk⟩

/-- Over a countable signature `L` and countable variable type `Var`, any formula set finitely
satisfiable at a singleton `{w₀}` in `ultraproduct F M` over a countably incomplete ultrafilter
`F` is satisfiable at `{w₀}`. -/
theorem ultraproduct_satisfiableIn_singleton_of_finitelySatisfiableIn
    {L : Language.{u, v}} {Var : Type z} [Countable L.Symbols] [Countable Var]
    {I : Type ι} {F : Ultrafilter I} (hF : IsCountablyIncomplete F)
    {W : I → Type w} [∀ i, PartialOrder (W i)] {D : I → Type d}
    (M : ∀ i, ILStructure L (W i) (D i)) (w₀ : Filter.Product (F : Filter I) W)
    {Γ : Set (IFOLFormula L Var)}
    (hfin : (ultraproduct F M).FinitelySatisfiableIn ({w₀} : Set _) Γ) :
    (ultraproduct F M).SatisfiableIn ({w₀} : Set _) Γ := by
  obtain ⟨α, rfl⟩ := FilterProd.surjective_mk (F : Filter I) W w₀
  exact ILStructure.separableIn_empty_iff.mp <|
    ultraproduct_separableIn_of_fiberwise hF M (P := fun i b ↦ b = α i) α (fun _ ↦ rfl)
      (fun _ h ↦ FilterProd.mk_eq_mk_iff.mp (Set.mem_singleton_iff.mp h))
      (fun _ hb ↦ Set.mem_singleton_iff.mpr (congrArg _ (funext hb)))
      (ILStructure.finitelySeparableIn_empty_iff.mpr hfin)

/-- Over a countable signature `L` and countable variable type `Var`, any consecution finitely
separable in a principal upset `Set.Ici w₀` in `ultraproduct F M` over a countably incomplete
ultrafilter `F` is separable in `Set.Ici w₀`. -/
theorem ultraproduct_separableIn_Ici_of_finitelySeparableIn
    {L : Language.{u, v}} {Var : Type z} [Countable L.Symbols] [Countable Var]
    {I : Type ι} {F : Ultrafilter I} (hF : IsCountablyIncomplete F)
    {W : I → Type w} [∀ i, PartialOrder (W i)] {D : I → Type d}
    (M : ∀ i, ILStructure L (W i) (D i)) (w₀ : Filter.Product (F : Filter I) W)
    {Γ Δ : Set (IFOLFormula L Var)}
    (hfin : (ultraproduct F M).FinitelySeparableIn (Set.Ici w₀) Γ Δ) :
    (ultraproduct F M).SeparableIn (Set.Ici w₀) Γ Δ := by
  obtain ⟨α, rfl⟩ := FilterProd.surjective_mk (F : Filter I) W w₀
  exact ultraproduct_separableIn_of_fiberwise hF M (P := fun i b ↦ α i ≤ b) α (fun _ ↦ le_rfl)
    (fun _ hle ↦ FilterProd.mk_le_mk_iff.mp hle)
    (fun _ hb ↦ FilterProd.mk_le_mk_iff.mpr (Filter.Eventually.of_forall hb)) hfin

/-- Over a countable signature `L` and countable variable type `Var`, the ultraproduct
`ultraproduct F M` modulo any countably incomplete ultrafilter `F` is $\omega$-saturated. -/
theorem ultraproduct_isOmegaSaturated
    {L : Language.{u, v}} {Var : Type z} [Countable L.Symbols] [Countable Var]
    {I : Type ι} {F : Ultrafilter I} (hF : IsCountablyIncomplete F)
    {W : I → Type w} [∀ i, PartialOrder (W i)] {D : I → Type d}
    (M : ∀ i, ILStructure L (W i) (D i)) :
    (ultraproduct F M).IsOmegaSaturated Var := by
  intro w₀; constructor
  · intro A hA _ x Γ _ hfin
    have : Finite A := hA
    have : Countable (L[[A]]).Symbols := countable_symbols_withConstants L A
    rw [ultraproduct_withConstants_eq] at hfin ⊢
    exact ultraproduct_satisfiableIn_singleton_of_finitelySatisfiableIn hF _ w₀ hfin
  · intro A hA _ x Γ Δ _ _ hfin
    have : Finite A := hA
    have : Countable (L[[A]]).Symbols := countable_symbols_withConstants L A
    rw [ultraproduct_withConstants_eq] at hfin ⊢
    exact ultraproduct_separableIn_Ici_of_finitelySeparableIn hF _ w₀ hfin

/-- Over a countable signature `L` and countable variable type `Var`, the ultrapower of any
`ILStructure` modulo `Filter.hyperfilter ℕ` is $\omega$-saturated. -/
theorem ultrapower_hyperfilter_isOmegaSaturated
    {L : Language.{u, v}} {Var : Type z} [Countable L.Symbols] [Countable Var]
    {W : Type w} [PartialOrder W] {D : Type d} (M : ILStructure L W D) :
    (ultrapower (Filter.hyperfilter ℕ) M).IsOmegaSaturated Var := by
  rw [ultrapower_def]
  exact ultraproduct_isOmegaSaturated isCountablyIncomplete_hyperfilter_nat (fun _ : ℕ ↦ M)

/-- Every `ILStructure` over a countable signature `L` and countable variable type `Var` admits an
elementary embedding into an $\omega$-saturated `ILStructure` preserving and reflecting local
world domains. -/
theorem exists_elementaryEmbedding_omegaSaturated
    {L : Language.{u, v}} {Var : Type z} [Countable L.Symbols] [Countable Var]
    {W : Type w} [PartialOrder W] {D : Type d} (M : ILStructure L W D) :
    ∃ (W' : Type w) (_ : PartialOrder W') (D' : Type d)
      (M' : ILStructure L W' D') (e : ElementaryEmbedding Var M M'),
      M'.IsOmegaSaturated Var ∧
        ∀ (u : W) (a : D), e.domMap a ∈ M'.dom (e.worldMap u) ↔ a ∈ M.dom u :=
  ⟨Filter.Product (Filter.hyperfilter ℕ : Filter ℕ) (fun _ : ℕ ↦ W), inferInstance,
    Filter.Product (Filter.hyperfilter ℕ : Filter ℕ) (fun _ : ℕ ↦ D),
    ultrapower (Filter.hyperfilter ℕ) M,
    ultrapowerElementaryEmbedding Var (Filter.hyperfilter ℕ) M,
    ultrapower_hyperfilter_isOmegaSaturated M, fun _ _ ↦ by simp⟩

/-- Every `ILStructure` over `kripkeLanguage K` with countable `K` and countable nontrivial `Var`
admits an elementary embedding into an $\omega$-saturated `ILStructure` whose induced birelational
model is modally saturated. -/
theorem exists_elementaryEmbedding_modallySaturated_inducedBirel
    {K : Type u} {Var : Type z} [Countable K] [Countable Var] [Nontrivial Var]
    {W : Type w} [PartialOrder W] {D : Type d}
    (M : ILStructure (kripkeLanguage K) W D) :
    ∃ (W' : Type w) (_ : PartialOrder W') (D' : Type d)
      (M' : ILStructure (kripkeLanguage K) W' D') (e : ElementaryEmbedding Var M M'),
      M'.IsOmegaSaturated Var ∧ M'.inducedBirel.IsModallySaturated ∧
        ∀ (u : W) (a : D), e.domMap a ∈ M'.dom (e.worldMap u) ↔ a ∈ M.dom u := by
  have : Countable (kripkeLanguage K).Symbols := countable_symbols_kripkeLanguage K
  obtain ⟨W', instW', D', M', e, hsat, hdom⟩ :=
    exists_elementaryEmbedding_omegaSaturated (Var := Var) M
  exact ⟨W', instW', D', M', e, hsat, M'.isModallySaturated_inducedBirel hsat, hdom⟩

end UltraproductSaturation

end Papers.arxiv_2606_31879
