module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Misselbeck-Wessel, Iosif Petrakis,
   "Constructive Stone representations for separated swap and Boolean algebras",
   arXiv:2606.08176, https://arxiv.org/abs/2606.08176. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Papers.arxiv_2606_08176.BooleanInequality
public import Papers.arxiv_2606_08176.SwapCharacters

/-!
# A Stone-Čech Theorem for Swap Algebras of Type (II)

Section 10 of Daniel Misselbeck-Wessel and Iosif Petrakis, *Constructive Stone representations
for separated swap and Boolean algebras* (`arXiv:2606.08176`), formalized under standard Lean
axioms.

## Main declarations

- `sigmaEqv`, `sigmaSetoid`, `sigmaBSet`, `rawSigmaIneq`, `sigmaWitnessesIneq`, `sigmaIneq`,
  `sigmaSetExtIneq`, `SwapAlgebraII.IsCharStrong`: character-induced equality `=_{σA}`, literal
  and extensional character inequalities `≠_{σA}`, unconditional `SetExtIneq` structure, and
  character-strong swap algebras (established for `ℰ^)( (X)`, `σA`, and separated Boolean
  algebras).
- `sigmaSwapAlgebra`, `sigmaUnitHom`, `sigmaUnitPartHom`: the Stone-Čech swap algebra `σA` of
  type `(II)` and canonical unit homomorphism `σ_A : A → σA`.
- `sigmaCharLift`, `sigmaCharDesc`, `swapCharEquivSigma`, `sigmaSwapAlgebra_isSeparated`,
  `sigmaSwapAlgebra_isCharStrong`, `sigmaSwapAlgebra_botX_iff_twoBoolIneq_botX`,
  `sigmaSwapAlgebra_bool2_min`: universal lifting and descent of swap characters, Bishop-set
  equivalence `Â =_{𝕍_0} (σA)^`, separation and character-strength of `σA`, and minimal-logic
  Boolean inequality laws on `σA`.
- `PartSwapHom.IsSigmaDomExt`, `sigmaHomLiftWeak`, `sigmaHomLift`, `sigmaHomDesc`,
  `SigmaPartSwapHom`, `sigmaPartSwapHomEquivSigma`, `partSwapHomEquivSigma`: weak and strong
  universal lifting of partial swap homomorphisms into separated swap algebras and equivalences of
  homomorphism spaces.
- `CharSwapAlgII`, `SepSwapAlgII`, `embSwapFunctor`, `sigmaFunctor`, `sigmaAdjunction`,
  `instReflectiveEmbSwapFunctor`: the reflector functor `σ` left adjoint to the full and faithful
  embedding `Emb`.

## Source correspondence

- Section 10: `\label{thm: sc}` parts (i)–(vi) and the reflector
  functor `σ` left adjoint to `Emb` exhibiting separated swap algebras of type `(II)` as a
  reflective subcategory.

## Formalization Notes

1. Non-emptiness `[Nonempty (SwapChar A)]` is needed for `(swapa_5) : 0 ≠_{σA} 1` on `σA` and for
   `(bool_1) : 0_{σA} ≠_{σA} 1_{σA}` in `\label{thm: sc}`(iv), since `a =_A b → a =_{σA} b`
   preserves equality rather than inequality (`not_sigmaIneq_of_isEmpty`), and `(iv)` uses the
   canonical algebra Booleans `(A.zero, A.one)`.
2. In the proof of `\label{thm: sc}`, the literal formula `rawSigmaIneq` (`b ∈ dom(f)^{≠_A}`) is
   invariant under `=_A` rather than `=_{σA}`, so `Ineq2` over `=_{σA}` can fail on non-separated
   algebras (`exists_not_ineq2_rawSigmaIneq`). Closing the strong-complement disjuncts under
   `=_{σA}` yields `sigmaIneq`, which forms a `SetExtIneq` unconditionally for every `A` and
   coincides with `rawSigmaIneq` on every separated swap algebra and every `SetoidBooleanAlgebra`.
3. In `\label{thm: sc}`(v)–(vi) and the functor `σ`, factoring a partial swap homomorphism
   `h : A ⇀ B` through `σ_A` requires `dom(h)` to be `=_{σA}`-extensional
   (`PartSwapHom.IsSigmaDomExt`, shown non-automatic in
   `exists_partSwapHom_not_factors_through_sigma` when `B` has elements outside all character
   domains, and automatic whenever `A` is separated, `h` is total, or `B` is a separated
   `SetoidBooleanAlgebra`), and upgrading the unique `WeakPartSwapHom` lift `σh` to a strongly
   extensional `PartSwapHom` uses `B.IsCharStrong` (which holds unconditionally for `σA`,
   `ℰ^)( (X)`, and every separated `SetoidBooleanAlgebra`).
-/

@[expose] public section
namespace Papers.arxiv_2606_08176
universe u v w

/-! ### Character-induced equality, inequality, and character-strong swap algebras -/

/-- Character-induced equivalence relation `a =_{σA} b` on a swap algebra `A` of type `(II)`,
holding when every `f ∈ Â` agrees on domain membership and Boolean values at `a` and `b`. -/
def sigmaEqv (A : SwapAlgebraII.{u}) (a b : A) : Prop :=
  ∀ f : SwapChar A, (a ∈ f.dom ↔ b ∈ f.dom) ∧
    (∀ (ha : a ∈ f.dom) (hb : b ∈ f.dom), twoSet.eqv (f.apply a ha) (f.apply b hb))

theorem sigmaEqv_def (A : SwapAlgebraII.{u}) (a b : A) :
    sigmaEqv A a b ↔ ∀ f : SwapChar A, (a ∈ f.dom ↔ b ∈ f.dom) ∧
      (∀ (ha : a ∈ f.dom) (hb : b ∈ f.dom), twoSet.eqv (f.apply a ha) (f.apply b hb)) := Iff.rfl

/-- Reflexivity of `=_{σA}`. -/
@[refl] theorem sigmaEqv_refl (A : SwapAlgebraII.{u}) (a : A) : sigmaEqv A a a :=
  fun f ↦ ⟨Iff.rfl, fun ha _ ↦ twoSet.eqv_refl (f.apply a ha)⟩

/-- Symmetry of `=_{σA}`. -/
@[symm] theorem sigmaEqv_symm {A : SwapAlgebraII.{u}} {a b : A} (h : sigmaEqv A a b) :
    sigmaEqv A b a :=
  fun f ↦ ⟨(h f).1.symm, fun hb ha ↦ twoSet.eqv_symm ((h f).2 ha hb)⟩

/-- Transitivity of `=_{σA}`. -/
theorem sigmaEqv_trans {A : SwapAlgebraII.{u}} {a b c : A}
    (h₁ : sigmaEqv A a b) (h₂ : sigmaEqv A b c) : sigmaEqv A a c :=
  fun f ↦ ⟨(h₁ f).1.trans (h₂ f).1, fun ha hc ↦
    let hb := (h₁ f).1.mp ha
    twoSet.eqv_trans ((h₁ f).2 ha hb) ((h₂ f).2 hb hc)⟩

/-- Setoid on the carrier of `A` determined by `sigmaEqv A`. -/
def sigmaSetoid (A : SwapAlgebraII.{u}) : Setoid A :=
  ⟨sigmaEqv A, ⟨sigmaEqv_refl A, sigmaEqv_symm, sigmaEqv_trans⟩⟩

/-- Bishop set `(A, =_{σA})` underlying the Stone-Čech swap algebra of `A`. -/
abbrev sigmaBSet (A : SwapAlgebraII.{u}) : BSet.{u} := ⟨A, sigmaSetoid A⟩

/-- Every setoid equality `a =_A b` in `A` implies character equality `a =_{σA} b`. -/
theorem eqv_imp_sigmaEqv {A : SwapAlgebraII.{u}} {a b : A} (h : A.eqv a b) : sigmaEqv A a b :=
  fun f ↦ ⟨f.dom.mem_congr h, fun ha hb ↦ f.apply_eqv ha hb h⟩

/-- Characterization of separation: `A` is separated if and only if `a =_{σA} b` implies
`a =_A b` for all `a, b ∈ A`. -/
theorem SwapAlgebraII.isSeparated_iff_sigmaEqv_imp_eqv (A : SwapAlgebraII.{u}) :
    A.IsSeparated ↔ ∀ ⦃a b : A⦄, sigmaEqv A a b → A.eqv a b :=
  ⟨fun hsep _ _ h ↦ hsep fun f ↦ ⟨(h f).1.mp, (h f).1.mpr, (h f).2⟩,
   fun h _ _ hfg ↦ h fun f ↦ ⟨⟨(hfg f).1, (hfg f).2.1⟩, (hfg f).2.2⟩⟩

/-- Unclosed witness predicate `(a ∈ dom(f) ∧ b ∈ dom(f)^{≠_A}) ∨ (b ∈ dom(f) ∧ a ∈ dom(f)^{≠_A})
∨ (a, b ∈ dom(f) ∧ f(a) ≠_{𝔻2} f(b))` for a swap character `f ∈ Â`. -/
def rawSigmaWitnessesIneq (A : SwapAlgebraII.{u}) (f : SwapChar A) (a b : A) : Prop :=
  (a ∈ f.dom ∧ b ∈ strongCompl A.toSetExtIneq f.dom) ∨
    (b ∈ f.dom ∧ a ∈ strongCompl A.toSetExtIneq f.dom) ∨
    (∃ (ha : a ∈ f.dom) (hb : b ∈ f.dom), twoSet.ineq (f.apply a ha) (f.apply b hb))

/-- Existential relation `∃ f ∈ Â, rawSigmaWitnessesIneq A f a b` prior to `=_{σA}`-closure. -/
def rawSigmaIneq (A : SwapAlgebraII.{u}) (a b : A) : Prop :=
  ∃ f : SwapChar A, rawSigmaWitnessesIneq A f a b

/-- Disjointness of `sigmaEqv A` and `rawSigmaWitnessesIneq A f`. -/
theorem rawSigmaWitnessesIneq_irrefl_sigmaEqv {A : SwapAlgebraII.{u}} {f : SwapChar A} {a b : A}
    (heq : sigmaEqv A a b) (hw : rawSigmaWitnessesIneq A f a b) : False := by
  rcases hw with ⟨ha, hb'⟩ | ⟨hb, ha'⟩ | ⟨ha, hb, hne⟩
  · exact A.not_ineq_self b (hb' ((heq f).1.mp ha))
  · exact A.not_ineq_self a (ha' ((heq f).1.mpr hb))
  · exact twoSet.ineq_irrefl_eqv ((heq f).2 ha hb) hne

/-- Symmetry of `rawSigmaWitnessesIneq A f`. -/
theorem rawSigmaWitnessesIneq_symm {A : SwapAlgebraII.{u}} {f : SwapChar A} {a b : A}
    (hw : rawSigmaWitnessesIneq A f a b) : rawSigmaWitnessesIneq A f b a := by
  rcases hw with h₁ | h₂ | ⟨ha, hb, hne⟩
  · exact Or.inr (Or.inl h₁)
  · exact Or.inl h₂
  · exact Or.inr (Or.inr ⟨hb, ha, twoSet.ineq_symm hne⟩)

/-- Every `rawSigmaIneq A a b` implies `A.ineq a b`. -/
theorem rawSigmaIneq_imp_ineq {A : SwapAlgebraII.{u}} {a b : A} (h : rawSigmaIneq A a b) :
    A.ineq a b := by
  rcases h with ⟨f, ⟨ha, hb'⟩ | ⟨hb, ha'⟩ | ⟨ha, hb, hne⟩⟩
  · exact A.ineq_symm (hb' ha)
  · exact ha' hb
  · exact f.str_ext ha hb hne

/-- Symmetric set-with-inequality `(A, =_{σA}, rawSigmaIneq A)` satisfying `Ineq1` and `Ineq4`. -/
def rawSigmaSetIneq (A : SwapAlgebraII.{u}) : SetIneq.{u} where
  toBSet := sigmaBSet A
  ineq := rawSigmaIneq A
  ineq_irrefl_eqv := fun _ _ heq ⟨_, hw⟩ ↦ rawSigmaWitnessesIneq_irrefl_sigmaEqv heq hw
  ineq_symm' := fun _ _ ⟨f, hw⟩ ↦ ⟨f, rawSigmaWitnessesIneq_symm hw⟩

/-- Extensional character-inequality witness relation on `A`: `f ∈ Â` witnesses `a ≠_{σA} b`
when `a ∈ dom(f)` and every `=_{σA}`-representative of `b` lies in `dom(f)^{≠_A}`, symmetrically
with `a` and `b` swapped, or `a, b ∈ dom(f)` with `f(a) ≠_{𝔻2} f(b)`. -/
def sigmaWitnessesIneq (A : SwapAlgebraII.{u}) (f : SwapChar A) (a b : A) : Prop :=
  (a ∈ f.dom ∧ ∀ ⦃b' : A⦄, sigmaEqv A b b' → b' ∈ strongCompl A.toSetExtIneq f.dom) ∨
    (b ∈ f.dom ∧ ∀ ⦃a' : A⦄, sigmaEqv A a a' → a' ∈ strongCompl A.toSetExtIneq f.dom) ∨
    (∃ (ha : a ∈ f.dom) (hb : b ∈ f.dom), twoSet.ineq (f.apply a ha) (f.apply b hb))

/-- Character-induced extensional inequality `a ≠_{σA} b` on a swap algebra `A` of type `(II)`. -/
def sigmaIneq (A : SwapAlgebraII.{u}) (a b : A) : Prop :=
  ∃ f : SwapChar A, sigmaWitnessesIneq A f a b

theorem sigmaIneq_def (A : SwapAlgebraII.{u}) (a b : A) :
    sigmaIneq A a b ↔ ∃ f : SwapChar A, sigmaWitnessesIneq A f a b := Iff.rfl

/-- Every `sigmaWitnessesIneq` witness is a `rawSigmaWitnessesIneq` witness. -/
theorem sigmaWitnessesIneq.to_raw {A : SwapAlgebraII.{u}} {f : SwapChar A} {a b : A}
    (hw : sigmaWitnessesIneq A f a b) : rawSigmaWitnessesIneq A f a b := by
  rcases hw with ⟨ha, hb'⟩ | ⟨hb, ha'⟩ | h₃
  · exact Or.inl ⟨ha, hb' (sigmaEqv_refl A b)⟩
  · exact Or.inr (Or.inl ⟨hb, ha' (sigmaEqv_refl A a)⟩)
  · exact Or.inr (Or.inr h₃)

/-- Implication `sigmaIneq A a b → rawSigmaIneq A a b`. -/
theorem sigmaIneq_imp_rawSigmaIneq {A : SwapAlgebraII.{u}} {a b : A} (h : sigmaIneq A a b) :
    rawSigmaIneq A a b :=
  let ⟨f, hw⟩ := h; ⟨f, hw.to_raw⟩

/-- Disjointness (`Ineq1`) of `=_{σA}` and `sigmaWitnessesIneq A f`. -/
theorem sigmaWitnessesIneq_irrefl_sigmaEqv {A : SwapAlgebraII.{u}} {f : SwapChar A} {a b : A}
    (heq : sigmaEqv A a b) (hw : sigmaWitnessesIneq A f a b) : False :=
  rawSigmaWitnessesIneq_irrefl_sigmaEqv heq hw.to_raw

/-- Symmetry (`Ineq4`) of `sigmaWitnessesIneq A f`. -/
theorem sigmaWitnessesIneq_symm {A : SwapAlgebraII.{u}} {f : SwapChar A} {a b : A}
    (hw : sigmaWitnessesIneq A f a b) : sigmaWitnessesIneq A f b a := by
  rcases hw with h₁ | h₂ | ⟨ha, hb, hne⟩
  · exact Or.inr (Or.inl h₁)
  · exact Or.inl h₂
  · exact Or.inr (Or.inr ⟨hb, ha, twoSet.ineq_symm hne⟩)

/-- Congruence (`Ineq2`) of `sigmaWitnessesIneq A f` under `=_{σA}`. -/
theorem sigmaWitnessesIneq_congr {A : SwapAlgebraII.{u}} {f : SwapChar A} {a a' b b' : A}
    (ha : sigmaEqv A a a') (hb : sigmaEqv A b b') (hw : sigmaWitnessesIneq A f a b) :
    sigmaWitnessesIneq A f a' b' := by
  rcases hw with ⟨hfa, hcb⟩ | ⟨hfb, hca⟩ | ⟨hfa, hfb, hne⟩
  · exact Or.inl ⟨(ha f).1.mp hfa, fun _ hb' ↦ hcb (sigmaEqv_trans hb hb')⟩
  · exact Or.inr (Or.inl ⟨(hb f).1.mp hfb, fun _ ha' ↦ hca (sigmaEqv_trans ha ha')⟩)
  · have hfa' := (ha f).1.mp hfa; have hfb' := (hb f).1.mp hfb
    exact Or.inr (Or.inr ⟨hfa', hfb',
      twoSet.ineq_congr ((ha f).2 hfa hfa') ((hb f).2 hfb hfb') hne⟩)

/-- Unconditional `SetExtIneq` structure `(A, =_{σA}, ≠_{σA})` on any `A : SwapAlgebraII`. -/
def sigmaSetExtIneq (A : SwapAlgebraII.{u}) : SetExtIneq.{u} where
  toBSet := sigmaBSet A
  ineq := sigmaIneq A
  ineq_irrefl_eqv := fun _ _ heq ⟨_, hw⟩ ↦ sigmaWitnessesIneq_irrefl_sigmaEqv heq hw
  ineq_symm' := fun _ _ ⟨f, hw⟩ ↦ ⟨f, sigmaWitnessesIneq_symm hw⟩
  ineq_ext' := fun _ _ _ _ ha hb ⟨f, hw⟩ ↦ ⟨f, sigmaWitnessesIneq_congr ha hb hw⟩

/-- Character inequality `a ≠_{σA} b` implies the underlying inequality `a ≠_A b`. -/
theorem sigmaIneq_imp_ineq {A : SwapAlgebraII.{u}} {a b : A} (h : sigmaIneq A a b) :
    A.ineq a b :=
  rawSigmaIneq_imp_ineq (sigmaIneq_imp_rawSigmaIneq h)

/-- When `SwapChar A` is empty, `≠_{σA}` is empty (`0 ≠_{σA} 1` cannot hold). -/
theorem not_sigmaIneq_of_isEmpty (A : SwapAlgebraII.{u}) [IsEmpty (SwapChar A)] (a b : A) :
    ¬ sigmaIneq A a b :=
  fun ⟨f, _⟩ ↦ isEmptyElim f

/-- On any separated swap algebra `A`, `sigmaWitnessesIneq` coincides with
`rawSigmaWitnessesIneq`. -/
theorem sigmaWitnessesIneq_iff_raw_of_isSeparated {A : SwapAlgebraII.{u}} (hsep : A.IsSeparated)
    (f : SwapChar A) (a b : A) :
    sigmaWitnessesIneq A f a b ↔ rawSigmaWitnessesIneq A f a b :=
  ⟨sigmaWitnessesIneq.to_raw, fun hw ↦ by
    have himp := (A.isSeparated_iff_sigmaEqv_imp_eqv).mp hsep
    rcases hw with ⟨ha, hb⟩ | ⟨hb, ha⟩ | h₃
    · exact Or.inl ⟨ha, fun _ hbb' ↦ (strongCompl A.toSetExtIneq f.dom).mem_of_eqv (himp hbb') hb⟩
    · exact Or.inr (Or.inl ⟨hb,
        fun _ haa' ↦ (strongCompl A.toSetExtIneq f.dom).mem_of_eqv (himp haa') ha⟩)
    · exact Or.inr (Or.inr h₃)⟩

/-- On any separated swap algebra `A`, `sigmaIneq` coincides with `rawSigmaIneq`. -/
theorem sigmaIneq_iff_rawSigmaIneq_of_isSeparated {A : SwapAlgebraII.{u}} (hsep : A.IsSeparated)
    (a b : A) : sigmaIneq A a b ↔ rawSigmaIneq A a b :=
  exists_congr fun f ↦ sigmaWitnessesIneq_iff_raw_of_isSeparated hsep f a b

/-- On any `SetoidBooleanAlgebra`, `sigmaIneq` reduces to Boolean value inequality on total swap
characters and coincides with `rawSigmaIneq`. -/
theorem SetoidBooleanAlgebra.sigmaIneq_iff (B : SetoidBooleanAlgebra.{u}) (a b : B) :
    sigmaIneq B.toSwapAlgebraII a b ↔
      ∃ f : SwapChar B.toSwapAlgebraII, ∃ (ha : a ∈ f.dom) (hb : b ∈ f.dom),
        twoSet.ineq (f.apply a ha) (f.apply b hb) := by
  refine ⟨fun ⟨f, hw⟩ ↦ ?_, fun ⟨f, h₃⟩ ↦ ⟨f, Or.inr (Or.inr h₃)⟩⟩
  rcases hw.to_raw with ⟨_, hb'⟩ | ⟨_, ha'⟩ | h₃
  · exact False.elim (B.not_ineq_self b (hb' (B.mem_swapChar_dom f b)))
  · exact False.elim (B.not_ineq_self a (ha' (B.mem_swapChar_dom f a)))
  · exact ⟨f, h₃⟩

/-- On any `SetoidBooleanAlgebra`, `sigmaIneq` coincides with `rawSigmaIneq`. -/
theorem SetoidBooleanAlgebra.sigmaIneq_iff_rawSigmaIneq (B : SetoidBooleanAlgebra.{u}) (a b : B) :
    sigmaIneq B.toSwapAlgebraII a b ↔ rawSigmaIneq B.toSwapAlgebraII a b := by
  rw [B.sigmaIneq_iff]
  refine ⟨fun ⟨f, h₃⟩ ↦ ⟨f, Or.inr (Or.inr h₃)⟩, fun ⟨f, hw⟩ ↦ ?_⟩
  rcases hw with ⟨_, hb'⟩ | ⟨_, ha'⟩ | h₃
  · exact False.elim (B.not_ineq_self b (hb' (B.mem_swapChar_dom f b)))
  · exact False.elim (B.not_ineq_self a (ha' (B.mem_swapChar_dom f a)))
  · exact ⟨f, h₃⟩

/-- A swap algebra `B` of type `(II)` is character-strong if every `x ≠_B y` is witnessed by swap
characters (`sigmaIneq B x y`). -/
def SwapAlgebraII.IsCharStrong (B : SwapAlgebraII.{u}) : Prop :=
  ∀ ⦃x y : B⦄, B.ineq x y → sigmaIneq B x y

/-- For every inhabited `X : SetExtIneq`, the complemented-subset swap algebra `ℰ^)( (X)` of type
`(II)` is character-strong. -/
theorem complSetSwapAlgebraII_isCharStrong (X : SetExtIneq.{u}) [Nonempty X] :
    (complSetSwapAlgebraII X).IsCharStrong := by
  intro C D hCD
  rw [sigmaIneq_iff_rawSigmaIneq_of_isSeparated (complSetSwapAlgebraII_isSeparated X)]
  rcases (ComplSet.ineq_iff C D).mp hCD with ⟨x₀, ⟨hxC, hxD'⟩ | ⟨hxD, hxC'⟩ | ⟨hxC, hxD, hne⟩⟩
  · exact ⟨pointedSwapChar X x₀, Or.inl ⟨hxC,
      fun E hE ↦ (ComplSet.ineq_iff D E).mpr ⟨x₀, Or.inr (Or.inl ⟨hE, hxD'⟩)⟩⟩⟩
  · exact ⟨pointedSwapChar X x₀, Or.inr (Or.inl ⟨hxD,
      fun E hE ↦ (ComplSet.ineq_iff C E).mpr ⟨x₀, Or.inr (Or.inl ⟨hE, hxC'⟩)⟩⟩)⟩
  · exact ⟨pointedSwapChar X x₀, Or.inr (Or.inr ⟨hxC, hxD, hne⟩)⟩

/-- Every separated `SetoidBooleanAlgebra` is character-strong. -/
theorem SetoidBooleanAlgebra.isCharStrong_of_isSeparated {B : SetoidBooleanAlgebra.{u}}
    (hsep : B.toSwapAlgebraII.IsSeparated) : B.toSwapAlgebraII.IsCharStrong := by
  intro x y hxy
  by_contra hns
  refine B.ineq_irrefl_eqv (hsep fun f ↦ ⟨fun _ ↦ B.mem_swapChar_dom f y,
    fun _ ↦ B.mem_swapChar_dom f x, fun hx hy ↦ ?_⟩) hxy
  rcases twoElem_dichotomy (f.apply x hx) with hx0 | hx1 <;>
    rcases twoElem_dichotomy (f.apply y hy) with hy0 | hy1
  · simp [hx0, hy0]
  · exact False.elim (hns ((B.sigmaIneq_iff x y).mpr ⟨f, hx, hy, by simp [hx0, hy1]⟩))
  · exact False.elim (hns ((B.sigmaIneq_iff x y).mpr ⟨f, hx, hy, by simp [hx1, hy0]⟩))
  · simp [hx1, hy1]

/-! ### Stone-Čech swap algebra `σA` and unit homomorphism `σ_A` -/

section SigmaCongr
variable {A : SwapAlgebraII.{u}}

/-- Congruence of `-` with respect to `=_{σA}`. -/
theorem sigmaEqv_compl_congr {a a' : A} (ha : sigmaEqv A a a') :
    sigmaEqv A (A.compl a) (A.compl a') := fun f ↦ by
  refine ⟨by rw [f.dom_isField.compl_mem_iff, f.dom_isField.compl_mem_iff, (ha f).1],
    fun hca hca' ↦ ?_⟩
  rw [SwapChar.apply_compl, SwapChar.apply_compl, twoSet_eqv_eq]
  exact congrArg twoSwap ((twoSet_eqv_eq _ _).mp ((ha f).2 _ _))

/-- Congruence of `∨` with respect to `=_{σA}`. -/
theorem sigmaEqv_sup_congr {a a' b b' : A} (ha : sigmaEqv A a a') (hb : sigmaEqv A b b') :
    sigmaEqv A (A.sup a b) (A.sup a' b') := fun f ↦ by
  refine ⟨by rw [f.dom_isField.sup_mem_iff, f.dom_isField.sup_mem_iff, (ha f).1, (hb f).1],
    fun hab hab' ↦ ?_⟩
  rw [SwapChar.apply_sup, SwapChar.apply_sup, twoSet_eqv_eq]
  exact congrArg₂ twoSup ((twoSet_eqv_eq _ _).mp ((ha f).2 _ _))
    ((twoSet_eqv_eq _ _).mp ((hb f).2 _ _))

/-- Congruence of `∧` with respect to `=_{σA}`. -/
theorem sigmaEqv_inf_congr {a a' b b' : A} (ha : sigmaEqv A a a') (hb : sigmaEqv A b b') :
    sigmaEqv A (A.inf a b) (A.inf a' b') := fun f ↦ by
  refine ⟨by rw [f.dom_isField.inf_mem_iff, f.dom_isField.inf_mem_iff, (ha f).1, (hb f).1],
    fun hab hab' ↦ ?_⟩
  rw [SwapChar.apply_inf, SwapChar.apply_inf, twoSet_eqv_eq]
  exact congrArg₂ twoInf ((twoSet_eqv_eq _ _).mp ((ha f).2 _ _))
    ((twoSet_eqv_eq _ _).mp ((hb f).2 _ _))

/-- Congruence of `0_-` with respect to `=_{σA}`. -/
theorem sigmaEqv_zeroOf_congr {a a' : A} (ha : sigmaEqv A a a') :
    sigmaEqv A (A.zeroOf a) (A.zeroOf a') := fun f ↦ by
  refine ⟨by rw [f.dom_isField.zeroOf_mem_iff, f.dom_isField.zeroOf_mem_iff, (ha f).1],
    fun h0 h0' ↦ ?_⟩
  rw [SwapChar.apply_zeroOf, SwapChar.apply_zeroOf]

/-- Congruence of `1_-` with respect to `=_{σA}`. -/
theorem sigmaEqv_oneOf_congr {a a' : A} (ha : sigmaEqv A a a') :
    sigmaEqv A (A.oneOf a) (A.oneOf a') := fun f ↦ by
  refine ⟨by rw [f.dom_isField.oneOf_mem_iff, f.dom_isField.oneOf_mem_iff, (ha f).1],
    fun h1 h1' ↦ ?_⟩
  rw [SwapChar.apply_oneOf, SwapChar.apply_oneOf]

end SigmaCongr

/-- The Stone-Čech swap algebra `σA` of type `(II)` associated to `A : SwapAlgebraII` when `Â` is
inhabited, sharing the carrier and operations of `A` with character equality `=_{σA}` and
extensional character inequality `≠_{σA}`. -/
def sigmaSwapAlgebra (A : SwapAlgebraII.{u}) [Nonempty (SwapChar A)] : SwapAlgebraII.{u} where
  toSetExtIneq := sigmaSetExtIneq A
  sup := A.sup
  inf := A.inf
  zero := A.zero
  one := A.one
  compl := A.compl
  zeroOf := A.zeroOf
  oneOf := A.oneOf
  sup_congr := fun _ _ _ _ ha hb ↦ sigmaEqv_sup_congr ha hb
  inf_congr := fun _ _ _ _ ha hb ↦ sigmaEqv_inf_congr ha hb
  compl_congr := fun _ _ ha ↦ sigmaEqv_compl_congr ha
  zeroOf_congr := fun _ _ ha ↦ sigmaEqv_zeroOf_congr ha
  oneOf_congr := fun _ _ ha ↦ sigmaEqv_oneOf_congr ha
  sup_idem := fun a ↦ eqv_imp_sigmaEqv (A.sup_idem a)
  sup_comm := fun a b ↦ eqv_imp_sigmaEqv (A.sup_comm a b)
  sup_assoc := fun a b c ↦ eqv_imp_sigmaEqv (A.sup_assoc a b c)
  sup_inf_left := fun a b c ↦ eqv_imp_sigmaEqv (A.sup_inf_left a b c)
  zero_ineq_one :=
    let ⟨f⟩ := ‹Nonempty (SwapChar A)›
    ⟨f, Or.inr (Or.inr ⟨f.dom_isField.zero_mem, f.dom_isField.one_mem, by simp⟩)⟩
  compl_zero := eqv_imp_sigmaEqv A.compl_zero
  compl_compl := fun a ↦ eqv_imp_sigmaEqv (A.compl_compl a)
  compl_sup := fun a b ↦ eqv_imp_sigmaEqv (A.compl_sup a b)
  sup_compl_self := fun a ↦ eqv_imp_sigmaEqv (A.sup_compl_self a)
  inf_compl_self := fun a ↦ eqv_imp_sigmaEqv (A.inf_compl_self a)
  zero_sup := fun a ↦ eqv_imp_sigmaEqv (A.zero_sup a)
  zeroOf_sup := fun a ↦ eqv_imp_sigmaEqv (A.zeroOf_sup a)
  zeroOf_sup_eq_oneOf_inf := fun a b ↦ eqv_imp_sigmaEqv (A.zeroOf_sup_eq_oneOf_inf a b)

section SigmaSwapAlgebraAPI
variable (A : SwapAlgebraII.{u}) [Nonempty (SwapChar A)]

@[simp] theorem sigmaSwapAlgebra_eqv (a b : sigmaSwapAlgebra A) :
    (sigmaSwapAlgebra A).eqv a b ↔ sigmaEqv A a b := Iff.rfl
@[simp] theorem sigmaSwapAlgebra_ineq (a b : sigmaSwapAlgebra A) :
    (sigmaSwapAlgebra A).ineq a b ↔ sigmaIneq A a b := Iff.rfl
@[simp] theorem sigmaSwapAlgebra_zero : (sigmaSwapAlgebra A).zero = A.zero := rfl
@[simp] theorem sigmaSwapAlgebra_one : (sigmaSwapAlgebra A).one = A.one := rfl
@[simp] theorem sigmaSwapAlgebra_sup (a b : sigmaSwapAlgebra A) :
    (sigmaSwapAlgebra A).sup a b = A.sup a b := rfl
@[simp] theorem sigmaSwapAlgebra_inf (a b : sigmaSwapAlgebra A) :
    (sigmaSwapAlgebra A).inf a b = A.inf a b := rfl
@[simp] theorem sigmaSwapAlgebra_compl (a : sigmaSwapAlgebra A) :
    (sigmaSwapAlgebra A).compl a = A.compl a := rfl
@[simp] theorem sigmaSwapAlgebra_zeroOf (a : sigmaSwapAlgebra A) :
    (sigmaSwapAlgebra A).zeroOf a = A.zeroOf a := rfl
@[simp] theorem sigmaSwapAlgebra_oneOf (a : sigmaSwapAlgebra A) :
    (sigmaSwapAlgebra A).oneOf a = A.oneOf a := rfl

/-- Total unit swap homomorphism `σ_A : A → σA` given by `a ↦ a`. -/
def sigmaUnitHom : TotalSwapHom A (sigmaSwapAlgebra A) where
  toBMap := ⟨fun a ↦ a, fun _ _ h ↦ eqv_imp_sigmaEqv h⟩
  map_one' := sigmaEqv_refl A A.one
  map_compl' := fun a ↦ sigmaEqv_refl A (A.compl a)
  map_sup' := fun a b ↦ sigmaEqv_refl A (A.sup a b)

@[simp] theorem sigmaUnitHom_apply (a : A) : sigmaUnitHom A a = a := rfl

/-- Strongly extensional partial swap homomorphism `(A, σ_A) ∈ (𝑨, σ𝑨)^` induced by `σ_A`. -/
def sigmaUnitPartHom : PartSwapHom A (sigmaSwapAlgebra A) :=
  (sigmaUnitHom A).toPartSwapHom (fun _ _ h ↦ sigmaIneq_imp_ineq h)

@[simp] theorem dom_sigmaUnitPartHom :
    (sigmaUnitPartHom A).dom = ExtSet.univ A.toBSet := rfl
@[simp] theorem sigmaUnitPartHom_apply (a : A) (ha : a ∈ (sigmaUnitPartHom A).dom) :
    (sigmaUnitPartHom A).apply a ha = a := rfl

/-- Image extensional subset `{σ_A(a) | a ∈ S}` in `σA` of an extensional subset `S ⊆ A`. -/
def sigmaImageDom (S : ExtSet A.toBSet) : ExtSet (sigmaSwapAlgebra A).toBSet where
  pred b := ∃ a ∈ S, sigmaEqv A b (sigmaUnitHom A a)
  ext_prop' := fun _ _ hxy ⟨a, ha, hxa⟩ ↦ ⟨a, ha, sigmaEqv_trans (sigmaEqv_symm hxy) hxa⟩

@[simp] theorem mem_sigmaImageDom (S : ExtSet A.toBSet) (b : sigmaSwapAlgebra A) :
    b ∈ sigmaImageDom A S ↔ ∃ a ∈ S, sigmaEqv A b (sigmaUnitHom A a) := Iff.rfl

end SigmaSwapAlgebraAPI

/-! ### Swap character lifting, descent, separation, and Boolean inequality -/

section SwapCharStoneCech
variable (A : SwapAlgebraII.{u}) [Nonempty (SwapChar A)]

/-- Domain `dom(σf)` of the lifted swap character `σf` on `σA`. -/
def sigmaCharDom (f : SwapChar A) : ExtSet (sigmaSwapAlgebra A).toBSet where
  pred a := (a : A) ∈ f.dom
  ext_prop' _ _ hxy hx := (hxy f).1.mp hx

@[simp] theorem mem_sigmaCharDom (f : SwapChar A) (a : sigmaSwapAlgebra A) :
    a ∈ sigmaCharDom A f ↔ (a : A) ∈ f.dom := Iff.rfl

/-- Equality `dom(σf) = {σ_A(a) | a ∈ dom(f)}` in `ℰ(σA)`. -/
theorem sigmaCharDom_eq_sigmaImageDom (f : SwapChar A) :
    sigmaCharDom A f = sigmaImageDom A f.dom :=
  ExtSet.ext fun b ↦ ⟨fun hb ↦ ⟨b, hb, sigmaEqv_refl A b⟩, fun ⟨_, ha, hba⟩ ↦ (hba f).1.mpr ha⟩

/-- Lifted swap character `σf ∈ (σ𝑨)^` associated to `f ∈ Â`. -/
def sigmaCharLift (f : SwapChar A) : SwapChar (sigmaSwapAlgebra A) where
  dom := sigmaCharDom A f
  toBMap := ⟨fun x ↦ f.apply x.1 x.2, fun x y hxy ↦ (hxy f).2 x.2 y.2⟩
  str_ext' := fun x y hne ↦ ⟨f, Or.inr (Or.inr ⟨x.2, y.2, hne⟩)⟩
  dom_isField := ⟨f.dom_isField.one_mem, fun _ ha ↦ f.dom_isField.compl_mem ha,
    fun _ _ ↦ f.dom_isField.sup_mem_iff⟩
  map_one' h1 := f.map_one h1
  map_compl' _ ha hca := f.map_compl ha hca
  map_sup' _ _ ha hb hab := f.map_sup ha hb hab

@[simp] theorem dom_sigmaCharLift (f : SwapChar A) :
    (sigmaCharLift A f).dom = sigmaCharDom A f := rfl
@[simp] theorem sigmaCharLift_apply (f : SwapChar A) (a : sigmaSwapAlgebra A)
    (ha : a ∈ (sigmaCharLift A f).dom) :
    (sigmaCharLift A f).apply a ha = f.apply a ha := rfl

/-- Commutativity `(σf) ∘ σ_A =_{Â} f` for any swap character `f ∈ Â`. -/
theorem sigmaCharLift_comp_unit (f : SwapChar A) :
    PartSwapHom.Eqv ((sigmaCharLift A f).comp (sigmaUnitPartHom A)) f :=
  ⟨⟨fun _ ⟨_, hfa⟩ ↦ hfa, fun _ _ _ ↦ twoSet.eqv_refl _⟩,
   ⟨fun a ha ↦ ⟨A.eqv_refl a, ha⟩, fun _ _ _ ↦ twoSet.eqv_refl _⟩⟩

/-- Uniqueness of `σf ∈ (σ𝑨)^` satisfying `k ∘ σ_A =_{Â} f`. -/
theorem sigmaCharLift_unique {f : SwapChar A} {k : SwapChar (sigmaSwapAlgebra A)}
    (hk : PartSwapHom.Eqv (k.comp (sigmaUnitPartHom A)) f) :
    PartSwapHom.Eqv k (sigmaCharLift A f) := by
  refine (SwapChar.simEqv_iff_eqv k (sigmaCharLift A f)).mp fun a ↦ ⟨?_, ?_, ?_⟩
  · intro ha; exact hk.1.1 ⟨A.eqv_refl a, ha⟩
  · intro ha; exact (hk.2.1 ha).choose_spec
  · intro hak haf
    exact hk.1.2 a ⟨A.eqv_refl a, hak⟩ haf

/-- Existence and uniqueness up to `=_{(σ𝑨)^}` of the lifted swap character `σf`. -/
theorem existsUnique_sigmaCharLift (f : SwapChar A) :
    ∃ k : SwapChar (sigmaSwapAlgebra A),
      PartSwapHom.Eqv (k.comp (sigmaUnitPartHom A)) f ∧
      ∀ k' : SwapChar (sigmaSwapAlgebra A),
        PartSwapHom.Eqv (k'.comp (sigmaUnitPartHom A)) f → PartSwapHom.Eqv k' k :=
  ⟨sigmaCharLift A f, sigmaCharLift_comp_unit A f, fun _ hk' ↦ sigmaCharLift_unique A hk'⟩

/-- Descent map `h ↦ h' := h ∘ σ_A` from `(σ𝑨)^` to `Â`. -/
def sigmaCharDesc (h : SwapChar (sigmaSwapAlgebra A)) : SwapChar A :=
  h.comp (sigmaUnitPartHom A)

@[simp] theorem mem_sigmaCharDesc_dom (h : SwapChar (sigmaSwapAlgebra A)) (a : A) :
    a ∈ (sigmaCharDesc A h).dom ↔ (a : sigmaSwapAlgebra A) ∈ h.dom :=
  ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨A.eqv_refl a, ha⟩⟩

/-- Round-trip identity `σ(h ∘ σ_A) =_{(σ𝑨)^} h` for every `h ∈ (σ𝑨)^`. -/
theorem sigmaCharLift_sigmaCharDesc (h : SwapChar (sigmaSwapAlgebra A)) :
    PartSwapHom.Eqv (sigmaCharLift A (sigmaCharDesc A h)) h :=
  ⟨⟨fun _ ⟨_, ha⟩ ↦ ha, fun _ _ _ ↦ twoSet.eqv_refl _⟩,
   ⟨fun a ha ↦ ⟨A.eqv_refl a, ha⟩, fun _ _ _ ↦ twoSet.eqv_refl _⟩⟩

/-- Round-trip identity `(σf) ∘ σ_A =_{Â} f` for every `f ∈ Â`. -/
theorem sigmaCharDesc_sigmaCharLift (f : SwapChar A) :
    PartSwapHom.Eqv (sigmaCharDesc A (sigmaCharLift A f)) f :=
  sigmaCharLift_comp_unit A f

/-- Existence and uniqueness up to `=_{Â}` of `h' ∈ Â` satisfying `σh' =_{(σ𝑨)^} h`. -/
theorem existsUnique_sigmaCharDesc (h : SwapChar (sigmaSwapAlgebra A)) :
    ∃ f : SwapChar A,
      PartSwapHom.Eqv (sigmaCharLift A f) h ∧
      ∀ f' : SwapChar A, PartSwapHom.Eqv (sigmaCharLift A f') h → PartSwapHom.Eqv f' f := by
  refine ⟨sigmaCharDesc A h, sigmaCharLift_sigmaCharDesc A h, fun f' hf' ↦ ?_⟩
  exact PartSwapHom.eqv_trans (PartSwapHom.eqv_symm (sigmaCharDesc_sigmaCharLift A f'))
    (PartSwapHom.comp_congr hf' (PartSwapHom.eqv_refl (sigmaUnitPartHom A)))

/-- Bishop map `f ↦ σf` from `Â` to `(σ𝑨)^`. -/
def sigmaCharLiftBMap :
    BMap (swapCharSetExtIneq A).toBSet (swapCharSetExtIneq (sigmaSwapAlgebra A)).toBSet where
  toFun := sigmaCharLift A
  map_eqv' := fun _ _ hfg ↦ ⟨⟨hfg.1.1, hfg.1.2⟩, ⟨hfg.2.1, hfg.2.2⟩⟩

/-- Bishop map `h ↦ h ∘ σ_A` from `(σ𝑨)^` to `Â`. -/
def sigmaCharDescBMap :
    BMap (swapCharSetExtIneq (sigmaSwapAlgebra A)).toBSet (swapCharSetExtIneq A).toBSet where
  toFun := sigmaCharDesc A
  map_eqv' := fun _ _ hfg ↦ PartSwapHom.comp_congr hfg (PartSwapHom.eqv_refl (sigmaUnitPartHom A))

/-- Bishop-set equivalence `Â =_{𝕍_0} (σ𝑨)^` between swap characters of `A` and of `σA`. -/
def swapCharEquivSigma :
    BSetEquiv (swapCharSetExtIneq A).toBSet (swapCharSetExtIneq (sigmaSwapAlgebra A)).toBSet where
  toFun := sigmaCharLiftBMap A
  invFun := sigmaCharDescBMap A
  left_inv := sigmaCharDesc_sigmaCharLift A
  right_inv := sigmaCharLift_sigmaCharDesc A

/-- The Stone-Čech swap algebra `σA` is separated. -/
theorem sigmaSwapAlgebra_isSeparated : (sigmaSwapAlgebra A).IsSeparated :=
  fun _ _ h f ↦
    let hf := h (sigmaCharLift A f)
    ⟨⟨hf.1, hf.2.1⟩, hf.2.2⟩

/-- The Stone-Čech swap algebra `σA` is character-strong. -/
theorem sigmaSwapAlgebra_isCharStrong : (sigmaSwapAlgebra A).IsCharStrong := by
  intro x y hxy
  rw [sigmaIneq_iff_rawSigmaIneq_of_isSeparated (sigmaSwapAlgebra_isSeparated A)]
  rcases hxy with ⟨f, ⟨hx, hy'⟩ | ⟨hy, hx'⟩ | ⟨hx, hy, hne⟩⟩
  · exact ⟨sigmaCharLift A f, Or.inl ⟨hx, fun z hz ↦
      ⟨f, Or.inr (Or.inl ⟨hz, fun y' hyy' ↦ hy' hyy'⟩)⟩⟩⟩
  · exact ⟨sigmaCharLift A f, Or.inr (Or.inl ⟨hy, fun z hz ↦
      ⟨f, Or.inr (Or.inl ⟨hz, fun x' hxx' ↦ hx' hxx'⟩)⟩⟩)⟩
  · exact ⟨sigmaCharLift A f, Or.inr (Or.inr ⟨hx, hy, hne⟩)⟩

/-- Minimal-logic equivalence `⊥_{σA} ↔ ⊥_{𝔻2}` of local bottoms without `False.elim`. -/
theorem sigmaSwapAlgebra_botX_iff_twoBoolIneq_botX :
    (sigmaSwapAlgebra A).toBoolIneqSet.botX ↔ twoBoolIneq.botX := by
  constructor
  · intro hbot
    obtain ⟨f⟩ := ‹Nonempty (SwapChar A)›
    have h0 := f.dom_isField.zero_mem
    have h1 := f.dom_isField.one_mem
    exact twoSet.eqv_trans (twoSet.eqv_symm (f.map_zero h0))
      (twoSet.eqv_trans ((hbot f).2 h0 h1) (f.map_one h1))
  · intro hbot2 f
    refine ⟨⟨fun _ ↦ f.dom_isField.one_mem, fun _ ↦ f.dom_isField.zero_mem⟩, fun h0 h1 ↦ ?_⟩
    exact twoSet.eqv_trans (f.map_zero h0)
      (twoSet.eqv_trans hbot2 (twoSet.eqv_symm (f.map_one h1)))

/-- Minimal-logic derivation of `⊥_{σA}` from `a =_{σA} b` and `a ≠_{σA} b` using arbitrary
`(bool_2)` witnesses on `A` and `𝔻2` (avoiding `False.elim`), together with specialization to
`A.toBoolIneqSet.bool2` and `twoBoolIneq.bool2`. -/
theorem sigmaSwapAlgebra_bool2_min
    (hbool2A : ∀ ⦃x y : A⦄, A.eqv x y → A.ineq x y → A.eqv A.zero A.one)
    (hbool2Two : ∀ ⦃u v : TwoElem⦄, twoSet.eqv u v → twoSet.ineq u v → twoBoolIneq.botX)
    {a b : A} (heq : sigmaEqv A a b) (hineq : sigmaIneq A a b) :
    (sigmaSwapAlgebra A).toBoolIneqSet.botX := by
  rcases hineq with ⟨f, ⟨ha, hb'⟩ | ⟨hb, ha'⟩ | ⟨ha, hb, hne⟩⟩
  · exact eqv_imp_sigmaEqv (hbool2A (A.eqv_refl b) (hb' (sigmaEqv_refl A b) ((heq f).1.mp ha)))
  · exact eqv_imp_sigmaEqv (hbool2A (A.eqv_refl a) (ha' (sigmaEqv_refl A a) ((heq f).1.mpr hb)))
  · exact (sigmaSwapAlgebra_botX_iff_twoBoolIneq_botX A).mpr (hbool2Two ((heq f).2 ha hb) hne)

/-- Specialization of `sigmaSwapAlgebra_bool2_min` to `A.toBoolIneqSet.bool2` and
`twoBoolIneq.bool2`. -/
theorem sigmaSwapAlgebra_bool2_of_boolIneq {a b : A}
    (heq : sigmaEqv A a b) (hineq : sigmaIneq A a b) :
    (sigmaSwapAlgebra A).toBoolIneqSet.botX :=
  sigmaSwapAlgebra_bool2_min A A.toBoolIneqSet.bool2 twoBoolIneq.bool2 heq hineq

end SwapCharStoneCech

/-! ### Universal lifting of partial swap homomorphisms into separated swap algebras -/

section WeakCompAPI
variable {A : SwapAlgebraII.{u}} {B : SwapAlgebraII.{v}} {C : SwapAlgebraII.{w}}

/-- Composition `g ∘ h` of weak partial swap homomorphisms. -/
def WeakPartSwapHom.comp (g : WeakPartSwapHom B C) (h : WeakPartSwapHom A B) :
    WeakPartSwapHom A C where
  toPartialMap := g.toPartialMap.comp h.toPartialMap
  dom_isField := by
    refine ⟨⟨h.dom_isField.one_mem,
        g.dom.mem_of_eqv (B.eqv_symm (h.map_one h.dom_isField.one_mem)) g.dom_isField.one_mem⟩,
      fun a ⟨ha, hga⟩ ↦ ?_, fun a b ↦ ⟨fun ⟨hab, hgab⟩ ↦ ?_, fun ⟨⟨ha, hga⟩, ⟨hb, hgb⟩⟩ ↦ ?_⟩⟩
    · have hca := h.dom_isField.compl_mem ha
      exact ⟨hca,
        g.dom.mem_of_eqv (B.eqv_symm (h.map_compl ha hca)) (g.dom_isField.compl_mem hga)⟩
    · obtain ⟨ha, hb⟩ := h.dom_isField.sup_mem_iff.mp hab
      obtain ⟨hga, hgb⟩ := g.dom_isField.sup_mem_iff.mp
        (g.dom.mem_of_eqv (h.map_sup ha hb hab) hgab)
      exact ⟨⟨ha, hga⟩, ⟨hb, hgb⟩⟩
    · have hab := h.dom_isField.sup_mem ha hb
      exact ⟨hab, g.dom.mem_of_eqv (B.eqv_symm (h.map_sup ha hb hab))
        (g.dom_isField.sup_mem hga hgb)⟩
  map_one' h1 :=
    C.eqv_trans (g.apply_eqv h1.choose_spec g.dom_isField.one_mem (h.map_one h1.choose))
      (g.map_one g.dom_isField.one_mem)
  map_compl' a ha hca := by
    have hcB := g.dom_isField.compl_mem ha.choose_spec
    exact C.eqv_trans (g.apply_eqv hca.choose_spec hcB (h.map_compl ha.choose hca.choose))
      (g.map_compl ha.choose_spec hcB)
  map_sup' a b ha hb hab := by
    have hsupB := g.dom_isField.sup_mem ha.choose_spec hb.choose_spec
    exact C.eqv_trans
      (g.apply_eqv hab.choose_spec hsupB (h.map_sup ha.choose hb.choose hab.choose))
      (g.map_sup ha.choose_spec hb.choose_spec hsupB)

@[simp] theorem WeakPartSwapHom.mem_comp_dom (g : WeakPartSwapHom B C)
    (h : WeakPartSwapHom A B) (a : A) :
    a ∈ (g.comp h).dom ↔ ∃ ha : a ∈ h.dom, h.apply a ha ∈ g.dom := Iff.rfl

end WeakCompAPI

section HomStoneCech

/-- Every partial swap homomorphism `h : A ⇀ B` preserves character equality on its domain:
`a =_{σA} b → h(a) =_{σB} h(b)` for `a, b ∈ dom(h)`. -/
theorem PartSwapHom.map_sigmaEqv {A : SwapAlgebraII.{u}} {B : SwapAlgebraII.{v}}
    (h : PartSwapHom A B) {a b : A} (ha : a ∈ h.dom) (hb : b ∈ h.dom)
    (hab : sigmaEqv A a b) : sigmaEqv B (h.apply a ha) (h.apply b hb) := fun g ↦ by
  have hfg := hab (g.comp h)
  exact ⟨⟨fun hga ↦ (hfg.1.mp ⟨ha, hga⟩).choose_spec,
      fun hgb ↦ (hfg.1.mpr ⟨hb, hgb⟩).choose_spec⟩,
    fun hga hgb ↦ hfg.2 ⟨ha, hga⟩ ⟨hb, hgb⟩⟩

/-- A partial swap homomorphism `h : A ⇀ B` has `=_{σA}`-extensional domain if `a =_{σA} b` and
`a ∈ dom(h)` imply `b ∈ dom(h)`. -/
def PartSwapHom.IsSigmaDomExt {A : SwapAlgebraII.{u}} {B : SwapAlgebraII.{v}}
    (h : PartSwapHom A B) : Prop :=
  ∀ ⦃a b : A⦄, sigmaEqv A a b → a ∈ h.dom → b ∈ h.dom

/-- Every total `PartSwapHom` has `=_{σA}`-extensional domain. -/
theorem PartSwapHom.isSigmaDomExt_of_isTotal {A : SwapAlgebraII.{u}} {B : SwapAlgebraII.{v}}
    {h : PartSwapHom A B} (ht : h.toPartialMap.IsTotal) : h.IsSigmaDomExt :=
  fun _ b _ _ ↦ (PartialMap.isTotal_iff h.toPartialMap).mp ht b

/-- When `A` is separated, every `h : PartSwapHom A B` has `=_{σA}`-extensional domain. -/
theorem PartSwapHom.isSigmaDomExt_of_domain_isSeparated {A : SwapAlgebraII.{u}}
    {B : SwapAlgebraII.{v}} (hA : A.IsSeparated) (h : PartSwapHom A B) : h.IsSigmaDomExt :=
  fun _ _ hab ha ↦ h.dom.mem_of_eqv ((A.isSeparated_iff_sigmaEqv_imp_eqv).mp hA hab) ha

/-- When `B` admits a total swap character, every `h : PartSwapHom A B` has `=_{σA}`-extensional
domain. -/
theorem PartSwapHom.isSigmaDomExt_of_exists_total_swapChar {A : SwapAlgebraII.{u}}
    {B : SwapAlgebraII.{v}} (hg : ∃ g : SwapChar B, g.toPartialMap.IsTotal)
    (h : PartSwapHom A B) : h.IsSigmaDomExt := by
  obtain ⟨g, hgt⟩ := hg
  intro a b hab ha
  exact ((hab (g.comp h)).1.mp ⟨ha, (PartialMap.isTotal_iff g.toPartialMap).mp hgt _⟩).choose

/-- Every swap character `f : SwapChar A` has `=_{σA}`-extensional domain. -/
theorem SwapChar.isSigmaDomExt {A : SwapAlgebraII.{u}} (f : SwapChar A) :
    PartSwapHom.IsSigmaDomExt f :=
  fun _ _ hab ha ↦ (hab f).1.mp ha

/-- Every `PartSwapHom` out of a `SetoidBooleanAlgebra` has `=_{σ}`-extensional domain. -/
theorem SetoidBooleanAlgebra.partSwapHom_isSigmaDomExt_left (C : SetoidBooleanAlgebra.{u})
    {B : SwapAlgebraII.{v}} (h : PartSwapHom C.toSwapAlgebraII B) : h.IsSigmaDomExt :=
  PartSwapHom.isSigmaDomExt_of_isTotal (C.eq_univ_of_isFieldOfElems h.dom_isField)

/-- Every `PartSwapHom` into a separated `SetoidBooleanAlgebra` has `=_{σA}`-extensional domain. -/
theorem SetoidBooleanAlgebra.partSwapHom_isSigmaDomExt_right {A : SwapAlgebraII.{u}}
    {C : SetoidBooleanAlgebra.{v}} (hC : C.toSwapAlgebraII.IsSeparated)
    (h : PartSwapHom A C.toSwapAlgebraII) : h.IsSigmaDomExt := by
  obtain ⟨g⟩ := hC.nonempty_swapChar
  exact PartSwapHom.isSigmaDomExt_of_exists_total_swapChar
    ⟨g, (PartialMap.isTotal_iff g.toPartialMap).mpr (C.mem_swapChar_dom g)⟩ h

/-- Closure of `PartSwapHom.IsSigmaDomExt` under composition. -/
theorem PartSwapHom.IsSigmaDomExt.comp {A : SwapAlgebraII.{u}} {B : SwapAlgebraII.{v}}
    {C : SwapAlgebraII.{w}} {g : PartSwapHom B C} {h : PartSwapHom A B}
    (hg : g.IsSigmaDomExt) (hh : h.IsSigmaDomExt) : (g.comp h).IsSigmaDomExt :=
  fun _ _ hab ⟨ha, hga⟩ ↦
    let hb := hh hab ha
    ⟨hb, hg (h.map_sigmaEqv ha hb hab) hga⟩

/-- Invariance of `PartSwapHom.IsSigmaDomExt` under `PartSwapHom.Eqv`. -/
theorem PartSwapHom.IsSigmaDomExt.of_eqv {A : SwapAlgebraII.{u}} {B : SwapAlgebraII.{v}}
    {h h' : PartSwapHom A B} (heqv : PartSwapHom.Eqv h h') (hh : h.IsSigmaDomExt) :
    h'.IsSigmaDomExt :=
  fun _ _ hab ha' ↦ heqv.1.1 (hh hab (heqv.2.1 ha'))

/-- The identity `PartSwapHom.id A` has `=_{σA}`-extensional domain. -/
theorem PartSwapHom.id_isSigmaDomExt (A : SwapAlgebraII.{u}) :
    (PartSwapHom.id A).IsSigmaDomExt :=
  fun _ b _ _ ↦ A.eqv_refl b

/-- The unit `sigmaUnitPartHom A` has `=_{σA}`-extensional domain. -/
theorem sigmaUnitPartHom_isSigmaDomExt (A : SwapAlgebraII.{u}) [Nonempty (SwapChar A)] :
    (sigmaUnitPartHom A).IsSigmaDomExt :=
  fun _ b _ _ ↦ A.eqv_refl b

/-- Necessity of `PartSwapHom.IsSigmaDomExt`: if `k : PartialMap (σA) B` satisfies
`k ∘ σ_A = h`, then `h` has `=_{σA}`-extensional domain. -/
theorem PartSwapHom.isSigmaDomExt_of_comp_sigmaUnit_eqv {A : SwapAlgebraII.{u}}
    [Nonempty (SwapChar A)] {B : SwapAlgebraII.{v}} {h : PartSwapHom A B}
    {k : PartialMap (sigmaSwapAlgebra A).toBSet B.toBSet}
    (hk : PartialMap.Eqv (k.comp (sigmaUnitPartHom A).toPartialMap) h.toPartialMap) :
    h.IsSigmaDomExt :=
  fun _ b hab ha ↦ hk.1.1 ⟨A.eqv_refl b, k.dom.mem_of_eqv hab (hk.2.1 ha).choose_spec⟩

section LiftDefs
variable {A : SwapAlgebraII.{u}} [Nonempty (SwapChar A)] {B : SwapAlgebraII.{v}}

/-- Extensional domain `dom(σh)` in `σA` of a `=_{σA}`-domain-extensional `h : PartSwapHom A B`. -/
def sigmaHomDom (h : PartSwapHom A B) (hdom : h.IsSigmaDomExt) :
    ExtSet (sigmaSwapAlgebra A).toBSet where
  pred a := (a : A) ∈ h.dom
  ext_prop' _ _ hxy hx := hdom hxy hx

@[simp] theorem mem_sigmaHomDom (h : PartSwapHom A B) (hdom : h.IsSigmaDomExt)
    (a : sigmaSwapAlgebra A) : a ∈ sigmaHomDom h hdom ↔ (a : A) ∈ h.dom := Iff.rfl

/-- Equality `dom(σh) = {σ_A(a) | a ∈ dom(h)}` in `ℰ(σA)`. -/
theorem sigmaHomDom_eq_sigmaImageDom (h : PartSwapHom A B) (hdom : h.IsSigmaDomExt) :
    sigmaHomDom h hdom = sigmaImageDom A h.dom :=
  ExtSet.ext fun b ↦ ⟨fun hb ↦ ⟨b, hb, sigmaEqv_refl A b⟩,
    fun ⟨_, ha, hba⟩ ↦ hdom (sigmaEqv_symm hba) ha⟩

/-- Weak partial swap homomorphism lift `σh : σA ⇀ B` into any separated `B : SwapAlgebraII`. -/
def sigmaHomLiftWeak (hB : B.IsSeparated) (h : PartSwapHom A B) (hdom : h.IsSigmaDomExt) :
    WeakPartSwapHom (sigmaSwapAlgebra A) B where
  dom := sigmaHomDom h hdom
  toBMap := ⟨fun x ↦ h.apply x.1 x.2, fun x y hxy ↦
    (B.isSeparated_iff_sigmaEqv_imp_eqv).mp hB (h.map_sigmaEqv x.2 y.2 hxy)⟩
  dom_isField := ⟨h.dom_isField.one_mem, fun _ ha ↦ h.dom_isField.compl_mem ha,
    fun _ _ ↦ h.dom_isField.sup_mem_iff⟩
  map_one' h1 := h.map_one h1
  map_compl' _ ha hca := h.map_compl ha hca
  map_sup' _ _ ha hb hab := h.map_sup ha hb hab

@[simp] theorem dom_sigmaHomLiftWeak (hB : B.IsSeparated) (h : PartSwapHom A B)
    (hdom : h.IsSigmaDomExt) : (sigmaHomLiftWeak hB h hdom).dom = sigmaHomDom h hdom := rfl
@[simp] theorem sigmaHomLiftWeak_apply (hB : B.IsSeparated) (h : PartSwapHom A B)
    (hdom : h.IsSigmaDomExt) (a : sigmaSwapAlgebra A)
    (ha : a ∈ (sigmaHomLiftWeak hB h hdom).dom) :
    (sigmaHomLiftWeak hB h hdom).apply a ha = h.apply a ha := rfl

/-- Commutativity `(σh) ∘ σ_A = h` for `sigmaHomLiftWeak`. -/
theorem sigmaHomLiftWeak_comp_unit (hB : B.IsSeparated) (h : PartSwapHom A B)
    (hdom : h.IsSigmaDomExt) :
    WeakPartSwapHom.Eqv
      ((sigmaHomLiftWeak hB h hdom).comp (sigmaUnitPartHom A).toWeakPartSwapHom)
      h.toWeakPartSwapHom :=
  ⟨⟨fun _ ⟨_, hha⟩ ↦ hha, fun _ _ _ ↦ B.eqv_refl _⟩,
   ⟨fun a ha ↦ ⟨A.eqv_refl a, ha⟩, fun _ _ _ ↦ B.eqv_refl _⟩⟩

/-- Uniqueness up to `WeakPartSwapHom.Eqv` of `sigmaHomLiftWeak`. -/
theorem sigmaHomLiftWeak_unique (hB : B.IsSeparated) {h : PartSwapHom A B}
    (hdom : h.IsSigmaDomExt) {k : WeakPartSwapHom (sigmaSwapAlgebra A) B}
    (hk : WeakPartSwapHom.Eqv (k.comp (sigmaUnitPartHom A).toWeakPartSwapHom)
      h.toWeakPartSwapHom) :
    WeakPartSwapHom.Eqv k (sigmaHomLiftWeak hB h hdom) :=
  ⟨⟨fun a ha ↦ hk.1.1 ⟨A.eqv_refl a, ha⟩,
    fun a hak hah ↦ hk.1.2 a ⟨A.eqv_refl a, hak⟩ hah⟩,
   ⟨fun _ ha ↦ (hk.2.1 ha).choose_spec,
    fun a hah hak ↦ hk.2.2 a hah ⟨A.eqv_refl a, hak⟩⟩⟩

/-- Existence and uniqueness up to `WeakPartSwapHom.Eqv` of the weak partial swap homomorphism
lift `σh : σA ⇀ B` into any separated `B`. -/
theorem existsUnique_sigmaHomLiftWeak (hB : B.IsSeparated) (h : PartSwapHom A B)
    (hdom : h.IsSigmaDomExt) :
    ∃ k : WeakPartSwapHom (sigmaSwapAlgebra A) B,
      WeakPartSwapHom.Eqv (k.comp (sigmaUnitPartHom A).toWeakPartSwapHom) h.toWeakPartSwapHom ∧
      ∀ k' : WeakPartSwapHom (sigmaSwapAlgebra A) B,
        WeakPartSwapHom.Eqv (k'.comp (sigmaUnitPartHom A).toWeakPartSwapHom) h.toWeakPartSwapHom →
        WeakPartSwapHom.Eqv k' k :=
  ⟨sigmaHomLiftWeak hB h hdom, sigmaHomLiftWeak_comp_unit hB h hdom,
   fun _ hk' ↦ sigmaHomLiftWeak_unique hB hdom hk'⟩

/-- Strongly extensional partial swap homomorphism lift `σh ∈ (σ𝑨, 𝑩)^` when `B` is separated and
character-strong. -/
def sigmaHomLift (hB : B.IsSeparated) (hcs : B.IsCharStrong) (h : PartSwapHom A B)
    (hdom : h.IsSigmaDomExt) : PartSwapHom (sigmaSwapAlgebra A) B :=
  (sigmaHomLiftWeak hB h hdom).toPartSwapHom <|
    (PartialMap.isStrExt_iff _).mpr fun a b ha hb hineq ↦ by
      rcases hcs hineq with ⟨g, ⟨hga, hcb⟩ | ⟨hgb, hca⟩ | ⟨hga, hgb, hne⟩⟩
      · refine ⟨g.comp h, Or.inl ⟨⟨ha, hga⟩, fun b' hbb' c ⟨hc, hgc⟩ ↦ ?_⟩⟩
        have hb' : b' ∈ h.dom := hdom hbb' hb
        exact h.str_ext hb' hc (hcb (h.map_sigmaEqv hb hb' hbb') hgc)
      · refine ⟨g.comp h, Or.inr (Or.inl ⟨⟨hb, hgb⟩, fun a' haa' c ⟨hc, hgc⟩ ↦ ?_⟩)⟩
        have ha' : a' ∈ h.dom := hdom haa' ha
        exact h.str_ext ha' hc (hca (h.map_sigmaEqv ha ha' haa') hgc)
      · exact ⟨g.comp h, Or.inr (Or.inr ⟨⟨ha, hga⟩, ⟨hb, hgb⟩, hne⟩)⟩

@[simp] theorem dom_sigmaHomLift (hB : B.IsSeparated) (hcs : B.IsCharStrong)
    (h : PartSwapHom A B) (hdom : h.IsSigmaDomExt) :
    (sigmaHomLift hB hcs h hdom).dom = sigmaHomDom h hdom := rfl
@[simp] theorem sigmaHomLift_apply (hB : B.IsSeparated) (hcs : B.IsCharStrong)
    (h : PartSwapHom A B) (hdom : h.IsSigmaDomExt) (a : sigmaSwapAlgebra A)
    (ha : a ∈ (sigmaHomLift hB hcs h hdom).dom) :
    (sigmaHomLift hB hcs h hdom).apply a ha = h.apply a ha := rfl

/-- Commutativity `(σh) ∘ σ_A =_{(𝑨,𝑩)^} h` for `sigmaHomLift`. -/
theorem sigmaHomLift_comp_unit (hB : B.IsSeparated) (hcs : B.IsCharStrong)
    (h : PartSwapHom A B) (hdom : h.IsSigmaDomExt) :
    PartSwapHom.Eqv ((sigmaHomLift hB hcs h hdom).comp (sigmaUnitPartHom A)) h :=
  sigmaHomLiftWeak_comp_unit hB h hdom

/-- Uniqueness up to `PartSwapHom.Eqv` of `sigmaHomLift`. -/
theorem sigmaHomLift_unique (hB : B.IsSeparated) (hcs : B.IsCharStrong) {h : PartSwapHom A B}
    (hdom : h.IsSigmaDomExt) {k : PartSwapHom (sigmaSwapAlgebra A) B}
    (hk : PartSwapHom.Eqv (k.comp (sigmaUnitPartHom A)) h) :
    PartSwapHom.Eqv k (sigmaHomLift hB hcs h hdom) :=
  sigmaHomLiftWeak_unique hB hdom (k := k.toWeakPartSwapHom) hk

/-- Existence and uniqueness up to `=_{(σ𝑨,𝑩)^}` of the lifted partial swap homomorphism `σh`. -/
theorem existsUnique_sigmaHomLift (hB : B.IsSeparated) (hcs : B.IsCharStrong)
    (h : PartSwapHom A B) (hdom : h.IsSigmaDomExt) :
    ∃ k : PartSwapHom (sigmaSwapAlgebra A) B,
      PartSwapHom.Eqv (k.comp (sigmaUnitPartHom A)) h ∧
      ∀ k' : PartSwapHom (sigmaSwapAlgebra A) B,
        PartSwapHom.Eqv (k'.comp (sigmaUnitPartHom A)) h → PartSwapHom.Eqv k' k :=
  ⟨sigmaHomLift hB hcs h hdom, sigmaHomLift_comp_unit hB hcs h hdom,
   fun _ hk' ↦ sigmaHomLift_unique hB hcs hdom hk'⟩

end LiftDefs

/-- Descent map `k ↦ k ∘ σ_A` from `(σ𝑨, 𝑩)^` to `(𝑨, 𝑩)^`. -/
def sigmaHomDesc (A : SwapAlgebraII.{u}) [Nonempty (SwapChar A)] {B : SwapAlgebraII.{v}}
    (k : PartSwapHom (sigmaSwapAlgebra A) B) : PartSwapHom A B :=
  k.comp (sigmaUnitPartHom A)

/-- Every descended partial swap homomorphism `k ∘ σ_A` has `=_{σA}`-extensional domain. -/
theorem sigmaHomDesc_isSigmaDomExt (A : SwapAlgebraII.{u}) [Nonempty (SwapChar A)]
    {B : SwapAlgebraII.{v}} (k : PartSwapHom (sigmaSwapAlgebra A) B) :
    (sigmaHomDesc A k).IsSigmaDomExt :=
  fun _ b hab ⟨_, ha⟩ ↦ ⟨A.eqv_refl b, k.dom.mem_of_eqv hab ha⟩

/-- Round-trip identity `σ(k ∘ σ_A) =_{(σ𝑨,𝑩)^} k` for every `k ∈ (σ𝑨, 𝑩)^`. -/
theorem sigmaHomLift_sigmaHomDesc {A : SwapAlgebraII.{u}} [Nonempty (SwapChar A)]
    {B : SwapAlgebraII.{v}} (hB : B.IsSeparated) (hcs : B.IsCharStrong)
    (k : PartSwapHom (sigmaSwapAlgebra A) B) :
    PartSwapHom.Eqv
      (sigmaHomLift hB hcs (sigmaHomDesc A k) (sigmaHomDesc_isSigmaDomExt A k)) k :=
  ⟨⟨fun _ ⟨_, ha⟩ ↦ ha, fun _ _ _ ↦ B.eqv_refl _⟩,
   ⟨fun a ha ↦ ⟨A.eqv_refl a, ha⟩, fun _ _ _ ↦ B.eqv_refl _⟩⟩

/-- Existence and uniqueness up to `=_{(𝑨,𝑩)^}` of `h' ∈ (𝑨, 𝑩)^` satisfying
`σh' =_{(σ𝑨,𝑩)^} k`. -/
theorem existsUnique_sigmaHomDesc {A : SwapAlgebraII.{u}} [Nonempty (SwapChar A)]
    {B : SwapAlgebraII.{v}} (hB : B.IsSeparated) (hcs : B.IsCharStrong)
    (k : PartSwapHom (sigmaSwapAlgebra A) B) :
    ∃ h' : {h : PartSwapHom A B // h.IsSigmaDomExt},
      PartSwapHom.Eqv (sigmaHomLift hB hcs h'.1 h'.2) k ∧
      ∀ h'' : {h : PartSwapHom A B // h.IsSigmaDomExt},
        PartSwapHom.Eqv (sigmaHomLift hB hcs h''.1 h''.2) k → PartSwapHom.Eqv h''.1 h'.1 := by
  refine ⟨⟨sigmaHomDesc A k, sigmaHomDesc_isSigmaDomExt A k⟩,
    sigmaHomLift_sigmaHomDesc hB hcs k, fun h'' hh'' ↦ ?_⟩
  exact PartSwapHom.eqv_trans
    (PartSwapHom.eqv_symm (sigmaHomLift_comp_unit hB hcs h''.1 h''.2))
    (PartSwapHom.comp_congr hh'' (PartSwapHom.eqv_refl (sigmaUnitPartHom A)))

/-- Extensional subset of `(𝑨, 𝑩)^` consisting of partial swap homomorphisms with
`=_{σA}`-extensional domain. -/
def sigmaDomPartSwapHomExtSet (A : SwapAlgebraII.{u}) (B : SwapAlgebraII.{v}) :
    ExtSet (PartSwapHom.bset A B) where
  pred h := h.IsSigmaDomExt
  ext_prop' _ _ hfg hf := hf.of_eqv hfg

/-- Type of `=_{σA}`-domain-extensional partial swap homomorphisms `A ⇀ B`. -/
abbrev SigmaPartSwapHom (A : SwapAlgebraII.{u}) (B : SwapAlgebraII.{v}) : Type (max u v) :=
  {h : PartSwapHom A B // h ∈ sigmaDomPartSwapHomExtSet A B}

/-- Bishop set of `=_{σA}`-domain-extensional partial swap homomorphisms `A ⇀ B`. -/
abbrev SigmaPartSwapHom.bset (A : SwapAlgebraII.{u}) (B : SwapAlgebraII.{v}) : BSet.{max u v} :=
  (sigmaDomPartSwapHomExtSet A B).toBSet

/-- Bishop-set equivalence `SigmaPartSwapHom(A, B) =_{𝕍_0} (σ𝑨, 𝑩)^` for any separated,
character-strong `B : SwapAlgebraII`. -/
def sigmaPartSwapHomEquivSigma {A : SwapAlgebraII.{u}} [Nonempty (SwapChar A)]
    {B : SwapAlgebraII.{v}} (hB : B.IsSeparated) (hcs : B.IsCharStrong) :
    BSetEquiv (SigmaPartSwapHom.bset A B) (PartSwapHom.bset (sigmaSwapAlgebra A) B) where
  toFun := ⟨fun h ↦ sigmaHomLift hB hcs h.1 h.2,
    fun _ _ hfg ↦ ⟨⟨hfg.1.1, hfg.1.2⟩, ⟨hfg.2.1, hfg.2.2⟩⟩⟩
  invFun := ⟨fun k ↦ ⟨sigmaHomDesc A k, sigmaHomDesc_isSigmaDomExt A k⟩,
    fun _ _ hfg ↦ PartSwapHom.comp_congr hfg (PartSwapHom.eqv_refl (sigmaUnitPartHom A))⟩
  left_inv h := sigmaHomLift_comp_unit hB hcs h.1 h.2
  right_inv k := sigmaHomLift_sigmaHomDesc hB hcs k

/-- Full Bishop-set equivalence `(𝑨, 𝑩)^ =_{𝕍_0} (σ𝑨, 𝑩)^` whenever every `h ∈ (𝑨, 𝑩)^` has
`=_{σA}`-extensional domain (in particular whenever `A` is separated or Boolean, or `B` admits a
total swap character). -/
def partSwapHomEquivSigma {A : SwapAlgebraII.{u}} [Nonempty (SwapChar A)]
    {B : SwapAlgebraII.{v}} (hB : B.IsSeparated) (hcs : B.IsCharStrong)
    (hdom : ∀ h : PartSwapHom A B, h.IsSigmaDomExt) :
    BSetEquiv (PartSwapHom.bset A B) (PartSwapHom.bset (sigmaSwapAlgebra A) B) where
  toFun := ⟨fun h ↦ sigmaHomLift hB hcs h (hdom h),
    fun _ _ hfg ↦ ⟨⟨hfg.1.1, hfg.1.2⟩, ⟨hfg.2.1, hfg.2.2⟩⟩⟩
  invFun := ⟨fun k ↦ sigmaHomDesc A k,
    fun _ _ hfg ↦ PartSwapHom.comp_congr hfg (PartSwapHom.eqv_refl (sigmaUnitPartHom A))⟩
  left_inv h := sigmaHomLift_comp_unit hB hcs h (hdom h)
  right_inv k := sigmaHomLift_sigmaHomDesc hB hcs k

/-- Unconditional partial swap homomorphism lift `σh : σA ⇀ C` into any separated
`SetoidBooleanAlgebra` `C`. -/
def SetoidBooleanAlgebra.sigmaHomLift {A : SwapAlgebraII.{u}} [Nonempty (SwapChar A)]
    {C : SetoidBooleanAlgebra.{v}} (hC : C.toSwapAlgebraII.IsSeparated)
    (h : PartSwapHom A C.toSwapAlgebraII) :
    PartSwapHom (sigmaSwapAlgebra A) C.toSwapAlgebraII :=
  Papers.arxiv_2606_08176.sigmaHomLift hC (C.isCharStrong_of_isSeparated hC) h
    (SetoidBooleanAlgebra.partSwapHom_isSigmaDomExt_right hC h)

@[simp] theorem SetoidBooleanAlgebra.mem_sigmaHomLift_dom {A : SwapAlgebraII.{u}}
    [Nonempty (SwapChar A)] {C : SetoidBooleanAlgebra.{v}}
    (hC : C.toSwapAlgebraII.IsSeparated) (h : PartSwapHom A C.toSwapAlgebraII)
    (a : sigmaSwapAlgebra A) :
    a ∈ (SetoidBooleanAlgebra.sigmaHomLift hC h).dom ↔ (a : A) ∈ h.dom := Iff.rfl

@[simp] theorem SetoidBooleanAlgebra.sigmaHomLift_apply {A : SwapAlgebraII.{u}}
    [Nonempty (SwapChar A)] {C : SetoidBooleanAlgebra.{v}}
    (hC : C.toSwapAlgebraII.IsSeparated) (h : PartSwapHom A C.toSwapAlgebraII)
    (a : sigmaSwapAlgebra A) (ha : a ∈ (SetoidBooleanAlgebra.sigmaHomLift hC h).dom) :
    (SetoidBooleanAlgebra.sigmaHomLift hC h).apply a ha = h.apply a ha := rfl

/-- Commutativity `(σh) ∘ σ_A = h` and uniqueness for `SetoidBooleanAlgebra.sigmaHomLift`. -/
theorem SetoidBooleanAlgebra.existsUnique_sigmaHomLift {A : SwapAlgebraII.{u}}
    [Nonempty (SwapChar A)] {C : SetoidBooleanAlgebra.{v}}
    (hC : C.toSwapAlgebraII.IsSeparated) (h : PartSwapHom A C.toSwapAlgebraII) :
    PartSwapHom.Eqv ((SetoidBooleanAlgebra.sigmaHomLift hC h).comp (sigmaUnitPartHom A)) h ∧
      ∀ k : PartSwapHom (sigmaSwapAlgebra A) C.toSwapAlgebraII,
        PartSwapHom.Eqv (k.comp (sigmaUnitPartHom A)) h →
        PartSwapHom.Eqv k (SetoidBooleanAlgebra.sigmaHomLift hC h) :=
  ⟨sigmaHomLift_comp_unit hC (C.isCharStrong_of_isSeparated hC) h _,
   fun _ hk ↦ sigmaHomLift_unique hC (C.isCharStrong_of_isSeparated hC) _ hk⟩

/-- Unconditional Bishop-set equivalence `(𝑨, 𝑪)^ =_{𝕍_0} (σ𝑨, 𝑪)^` for any `A : SwapAlgebraII`
with `[Nonempty (SwapChar A)]` and any separated `C : SetoidBooleanAlgebra`. -/
def SetoidBooleanAlgebra.partSwapHomEquivSigma {A : SwapAlgebraII.{u}} [Nonempty (SwapChar A)]
    {C : SetoidBooleanAlgebra.{v}} (hC : C.toSwapAlgebraII.IsSeparated) :
    BSetEquiv (PartSwapHom.bset A C.toSwapAlgebraII)
      (PartSwapHom.bset (sigmaSwapAlgebra A) C.toSwapAlgebraII) :=
  Papers.arxiv_2606_08176.partSwapHomEquivSigma hC (C.isCharStrong_of_isSeparated hC)
    (SetoidBooleanAlgebra.partSwapHom_isSigmaDomExt_right hC)

end HomStoneCech

/-! ### Counterexamples to unguarded `rawSigmaIneq` extensionality and arbitrary partial lifting -/

section Counterexamples

private abbrev unitSEI : SetExtIneq.{0} := SetExtIneq.ofType Unit
private abbrev UnitCS : Type := ComplSet unitSEI.toSetIneq

private def unitEmptyCS : UnitCS :=
  ⟨strongEmpty unitSEI, strongEmpty unitSEI, fun x hx _ _ ↦ False.elim (unitSEI.not_ineq_self x hx)⟩

private def prodUnitSwapAlgebraII (ineq : UnitCS × UnitCS → UnitCS × UnitCS → Prop)
    (hirr : Ineq1 ((complSetSwapAlgebraII unitSEI).toBSet.prod
      (complSetSwapAlgebraII unitSEI).toBSet) ineq)
    (hsym : Ineq4 ((complSetSwapAlgebraII unitSEI).toBSet.prod
      (complSetSwapAlgebraII unitSEI).toBSet) ineq)
    (hext : Ineq2 ((complSetSwapAlgebraII unitSEI).toBSet.prod
      (complSetSwapAlgebraII unitSEI).toBSet) ineq)
    (h01 : ineq (ComplSet.zeroX unitSEI, ComplSet.zeroX unitSEI)
      (ComplSet.oneX unitSEI, ComplSet.oneX unitSEI)) :
    SwapAlgebraII.{0} :=
  let U0 := complSetSwapAlgebraII unitSEI
  { toSetExtIneq := ⟨⟨U0.toBSet.prod U0.toBSet, ineq, hirr, hsym⟩, hext⟩
    sup := fun p q ↦ (U0.sup p.1 q.1, U0.sup p.2 q.2)
    inf := fun p q ↦ (U0.inf p.1 q.1, U0.inf p.2 q.2)
    zero := (U0.zero, U0.zero)
    one := (U0.one, U0.one)
    compl := fun p ↦ (U0.compl p.1, U0.compl p.2)
    zeroOf := fun p ↦ (U0.zeroOf p.1, U0.zeroOf p.2)
    oneOf := fun p ↦ (U0.oneOf p.1, U0.oneOf p.2)
    sup_congr := fun _ _ _ _ hp hq ↦ ⟨U0.sup_congr hp.1 hq.1, U0.sup_congr hp.2 hq.2⟩
    inf_congr := fun _ _ _ _ hp hq ↦ ⟨U0.inf_congr hp.1 hq.1, U0.inf_congr hp.2 hq.2⟩
    compl_congr := fun _ _ hp ↦ ⟨U0.compl_congr hp.1, U0.compl_congr hp.2⟩
    zeroOf_congr := fun _ _ hp ↦ ⟨U0.zeroOf_congr hp.1, U0.zeroOf_congr hp.2⟩
    oneOf_congr := fun _ _ hp ↦ ⟨U0.oneOf_congr hp.1, U0.oneOf_congr hp.2⟩
    sup_idem := fun p ↦ ⟨U0.sup_idem p.1, U0.sup_idem p.2⟩
    sup_comm := fun p q ↦ ⟨U0.sup_comm p.1 q.1, U0.sup_comm p.2 q.2⟩
    sup_assoc := fun p q r ↦ ⟨U0.sup_assoc p.1 q.1 r.1, U0.sup_assoc p.2 q.2 r.2⟩
    sup_inf_left := fun p q r ↦ ⟨U0.sup_inf_left p.1 q.1 r.1, U0.sup_inf_left p.2 q.2 r.2⟩
    zero_ineq_one := h01
    compl_zero := ⟨U0.compl_zero, U0.compl_zero⟩
    compl_compl := fun p ↦ ⟨U0.compl_compl p.1, U0.compl_compl p.2⟩
    compl_sup := fun p q ↦ ⟨U0.compl_sup p.1 q.1, U0.compl_sup p.2 q.2⟩
    sup_compl_self := fun p ↦ ⟨U0.sup_compl_self p.1, U0.sup_compl_self p.2⟩
    inf_compl_self := fun p ↦ ⟨U0.inf_compl_self p.1, U0.inf_compl_self p.2⟩
    zero_sup := fun p ↦ ⟨U0.zero_sup p.1, U0.zero_sup p.2⟩
    zeroOf_sup := fun p ↦ ⟨U0.zeroOf_sup p.1, U0.zeroOf_sup p.2⟩
    zeroOf_sup_eq_oneOf_inf := fun p q ↦
      ⟨U0.zeroOf_sup_eq_oneOf_inf p.1 q.1, U0.zeroOf_sup_eq_oneOf_inf p.2 q.2⟩ }

private theorem unit_not_mem_emptyCS_dom : () ∉ unitEmptyCS.dom := by
  rintro (h | h) <;> exact unitSEI.not_ineq_self () h

private theorem unit_not_mem_oneOf_emptyCS_dom : () ∉ (ComplSet.oneOf unitEmptyCS).dom := by
  rintro (h | h)
  · exact unit_not_mem_emptyCS_dom h
  · exact unitSEI.not_ineq_self () h

private theorem unit_not_mem_zeroOf_emptyCS_dom : () ∉ (ComplSet.zeroOf unitEmptyCS).dom := by
  rintro (h | h)
  · exact unitSEI.not_ineq_self () h
  · exact unit_not_mem_emptyCS_dom h

/-- Concrete swap algebra `A` of type `(II)` with `Nonempty (SwapChar A)` on which the unclosed
relation `rawSigmaIneq A` violates `Ineq2` with respect to `=_{σA}`. -/
theorem exists_not_ineq2_rawSigmaIneq :
    ∃ A : SwapAlgebraII.{0}, Nonempty (SwapChar A) ∧ ¬ Ineq2 (sigmaBSet A) (rawSigmaIneq A) := by
  let U0 := complSetSwapAlgebraII unitSEI
  let ineq2 (p q : UnitCS × UnitCS) : Prop :=
    (() ∈ p.1.dom ∧ () ∈ q.1.dom ∧ U0.ineq p.1 q.1) ∨
      (U0.eqv p.1 unitEmptyCS ∧ U0.eqv p.2 U0.one ∧ () ∈ q.1.dom) ∨
      (U0.eqv q.1 unitEmptyCS ∧ U0.eqv q.2 U0.one ∧ () ∈ p.1.dom)
  have hdom_congr : ∀ {c d : UnitCS}, U0.eqv c d → (() ∈ c.dom ↔ () ∈ d.dom) :=
    fun hcd ↦ by rw [ComplSet.ext_iff_eqv.mpr hcd]
  let A := prodUnitSwapAlgebraII ineq2
    (fun p q hpq hi ↦ by
      rcases hi with ⟨_, _, h1⟩ | ⟨hp1, _, hq1⟩ | ⟨hq1, _, hp1⟩
      · exact U0.ineq_irrefl_eqv hpq.1 h1
      · exact unit_not_mem_emptyCS_dom ((hdom_congr hp1).mp ((hdom_congr hpq.1).mpr hq1))
      · exact unit_not_mem_emptyCS_dom ((hdom_congr hq1).mp ((hdom_congr hpq.1).mp hp1)))
    (fun _ _ hi ↦ by
      rcases hi with ⟨hp, hq, h1⟩ | h2 | h3
      · exact Or.inl ⟨hq, hp, U0.ineq_symm h1⟩
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h3))
    (fun _ _ _ _ hp hq hi ↦ by
      rcases hi with ⟨hp1, hq1, h1⟩ | ⟨hp1, hp2, hq1⟩ | ⟨hq1, hq2, hp1⟩
      · exact Or.inl ⟨(hdom_congr hp.1).mp hp1, (hdom_congr hq.1).mp hq1,
          U0.ineq_congr hp.1 hq.1 h1⟩
      · exact Or.inr (Or.inl ⟨U0.eqv_trans (U0.eqv_symm hp.1) hp1,
          U0.eqv_trans (U0.eqv_symm hp.2) hp2, (hdom_congr hq.1).mp hq1⟩)
      · exact Or.inr (Or.inr ⟨U0.eqv_trans (U0.eqv_symm hq.1) hq1,
          U0.eqv_trans (U0.eqv_symm hq.2) hq2, (hdom_congr hp.1).mp hp1⟩))
    (Or.inl ⟨Or.inr rfl, Or.inl rfl, U0.zero_ineq_one⟩)
  let π₁ : PartSwapHom A U0 :=
    { dom := ⟨fun p ↦ () ∈ p.1.dom, fun _ _ hp h ↦ (hdom_congr hp.1).mp h⟩
      toBMap := ⟨fun x ↦ x.1.1, fun _ _ hp ↦ hp.1⟩
      str_ext' := fun x y h ↦ Or.inl ⟨x.2, y.2, h⟩
      dom_isField := ⟨Or.inl rfl, fun _ h ↦ h.symm, fun p q ↦
        (complSetEvalDom_isFieldOfElems unitSEI ()).sup_mem_iff (a := p.1) (b := q.1)⟩
      map_one' := fun _ ↦ U0.eqv_refl _
      map_compl' := fun _ _ _ ↦ U0.eqv_refl _
      map_sup' := fun _ _ _ _ _ ↦ U0.eqv_refl _ }
  let f₀ : SwapChar A := (pointedSwapChar unitSEI ()).comp π₁
  refine ⟨A, ⟨f₀⟩, fun hineq2 ↦ ?_⟩
  let b : A := (unitEmptyCS, U0.one)
  let b' : A := (unitEmptyCS, unitEmptyCS)
  have hnb : ∀ f : SwapChar A, b ∉ f.dom := fun f hmem ↦ by
    have h1 := f.dom_isField.oneOf_mem hmem
    have h0 := f.dom_isField.zeroOf_mem hmem
    have hne : twoSet.ineq (f.apply (A.oneOf b) h1) (f.apply (A.zeroOf b) h0) := by simp
    rcases f.str_ext h1 h0 hne with ⟨hp, _, _⟩ | ⟨_, _, hq⟩ | ⟨_, _, hp⟩
    · exact unit_not_mem_oneOf_emptyCS_dom hp
    · exact unit_not_mem_zeroOf_emptyCS_dom hq
    · exact unit_not_mem_oneOf_emptyCS_dom hp
  have hnb' : ∀ f : SwapChar A, b' ∉ f.dom := fun f ↦
    f.not_mem_dom_of_eqv_compl_self ⟨ComplSet.ext_iff_eqv.mp rfl, ComplSet.ext_iff_eqv.mp rfl⟩
  have hbb' : sigmaEqv A b b' := fun f ↦
    ⟨⟨fun hb ↦ False.elim (hnb f hb), fun hb' ↦ False.elim (hnb' f hb')⟩,
     fun hb _ ↦ False.elim (hnb f hb)⟩
  have hraw : rawSigmaIneq A A.one b :=
    ⟨f₀, Or.inl ⟨⟨Or.inl rfl, Or.inl rfl⟩, fun _ hz ↦
      Or.inr (Or.inl ⟨U0.eqv_refl _, U0.eqv_refl _, hz.choose⟩)⟩⟩
  rcases hineq2 (sigmaEqv_refl A A.one) hbb' hraw with ⟨g, ⟨_, hb'c⟩ | ⟨hb'g, _⟩ | ⟨_, hb'g, _⟩⟩
  · rcases hb'c g.dom_isField.one_mem with ⟨hp, _, _⟩ | ⟨_, h2, _⟩ | ⟨hq1, _, _⟩
    · exact unit_not_mem_emptyCS_dom hp
    · exact unitSEI.not_ineq_self () (h2.2.1 (rfl : () = ()))
    · exact unit_not_mem_emptyCS_dom (Or.inl (hq1.1.1 (rfl : () = ())))
  · exact hnb' g hb'g
  · exact hnb' g hb'g

/-- Concrete swap algebras `A, B` of type `(II)` (`B` separated and character-strong) and a
strongly extensional `h : PartSwapHom A B` failing `PartSwapHom.IsSigmaDomExt`, hence admitting no
`k : PartialMap (σA) B` with `k ∘ σ_A = h`. -/
theorem exists_partSwapHom_not_factors_through_sigma :
    ∃ (A B : SwapAlgebraII.{0}) (hchar : Nonempty (SwapChar A)) (h : PartSwapHom A B),
      B.IsSeparated ∧ B.IsCharStrong ∧ ¬ h.IsSigmaDomExt ∧
      ¬ ∃ k : PartialMap (@sigmaSwapAlgebra A hchar).toBSet B.toBSet,
        PartialMap.Eqv (k.comp (@sigmaUnitPartHom A hchar).toPartialMap) h.toPartialMap := by
  let U0 := complSetSwapAlgebraII unitSEI
  let A := prodUnitSwapAlgebraII (fun p q ↦ U0.ineq p.1 q.1)
    (fun _ _ hpq hi ↦ U0.ineq_irrefl_eqv hpq.1 hi)
    (fun _ _ hi ↦ U0.ineq_symm hi)
    (fun _ _ _ _ hp hq hi ↦ U0.ineq_congr hp.1 hq.1 hi)
    U0.zero_ineq_one
  have hdom_congr : ∀ {c d : UnitCS}, U0.eqv c d → (() ∈ c.dom ↔ () ∈ d.dom) :=
    fun hcd ↦ by rw [ComplSet.ext_iff_eqv.mpr hcd]
  let π₁ : TotalSwapHom A U0 :=
    ⟨⟨Prod.fst, fun _ _ hp ↦ hp.1⟩, U0.eqv_refl _,
     fun _ ↦ U0.eqv_refl _, fun _ _ ↦ U0.eqv_refl _⟩
  let f₀ : SwapChar A :=
    (pointedSwapChar unitSEI ()).comp (π₁.toPartSwapHom (fun _ _ hi ↦ hi))
  let h : PartSwapHom A U0 :=
    { dom := ⟨fun p ↦ () ∈ p.2.dom, fun _ _ hp hm ↦ (hdom_congr hp.2).mp hm⟩
      toBMap := ⟨fun x ↦ x.1.1, fun _ _ hp ↦ hp.1⟩
      str_ext' := fun _ _ hi ↦ hi
      dom_isField := ⟨Or.inl rfl, fun _ hm ↦ hm.symm, fun p q ↦
        (complSetEvalDom_isFieldOfElems unitSEI ()).sup_mem_iff (a := p.2) (b := q.2)⟩
      map_one' := fun _ ↦ U0.eqv_refl _
      map_compl' := fun _ _ _ ↦ U0.eqv_refl _
      map_sup' := fun _ _ _ _ _ ↦ U0.eqv_refl _ }
  have hchar : Nonempty (SwapChar A) := ⟨f₀⟩
  let b : A := (unitEmptyCS, U0.one)
  let b' : A := (unitEmptyCS, unitEmptyCS)
  have hnb : ∀ f : SwapChar A, b ∉ f.dom := fun f hmem ↦ by
    have h1 := f.dom_isField.oneOf_mem hmem
    have h0 := f.dom_isField.zeroOf_mem hmem
    have hne : twoSet.ineq (f.apply (A.oneOf b) h1) (f.apply (A.zeroOf b) h0) := by simp
    rcases (ComplSet.ineq_iff _ _).mp (f.str_ext (a := A.oneOf b) (b := A.zeroOf b) h1 h0 hne) with
      ⟨⟨⟩, ⟨hp, _⟩ | ⟨hq, _⟩ | ⟨hp, _, _⟩⟩
    · exact unit_not_mem_oneOf_emptyCS_dom hp
    · exact unit_not_mem_zeroOf_emptyCS_dom hq
    · exact unit_not_mem_oneOf_emptyCS_dom hp
  have hnb' : ∀ f : SwapChar A, b' ∉ f.dom := fun f ↦
    f.not_mem_dom_of_eqv_compl_self ⟨ComplSet.ext_iff_eqv.mp rfl, ComplSet.ext_iff_eqv.mp rfl⟩
  have hbb' : sigmaEqv A b b' := fun f ↦
    ⟨⟨fun hb ↦ False.elim (hnb f hb), fun hb' ↦ False.elim (hnb' f hb')⟩,
     fun hb _ ↦ False.elim (hnb f hb)⟩
  have hnot_ext : ¬ h.IsSigmaDomExt := fun hext ↦
    unit_not_mem_emptyCS_dom (hext hbb' (Or.inl (rfl : () = ())))
  exact ⟨A, U0, hchar, h, complSetSwapAlgebraII_isSeparated unitSEI,
    complSetSwapAlgebraII_isCharStrong unitSEI, hnot_ext,
    fun ⟨k, hk⟩ ↦ hnot_ext (@PartSwapHom.isSigmaDomExt_of_comp_sigmaUnit_eqv A hchar _ h k hk)⟩

end Counterexamples

/-! ### Reflector functor `σ` and reflective subcategory of separated swap algebras -/

/-- Quotient hom-type of `=_{σA}`-domain-extensional partial swap homomorphisms modulo
`PartSwapHom.Eqv`. -/
abbrev SigmaPartSwapHomHom (A B : SwapAlgebraII.{u}) : Type u :=
  Quotient (SigmaPartSwapHom.bset A B).setoid

/-- Bundled swap algebra of type `(II)` admitting at least one swap character. -/
structure CharSwapAlgII : Type (u + 1) where
  /-- Underlying swap algebra of type `(II)`. -/
  alg : SwapAlgebraII.{u}
  /-- Inhabitation of the swap character space `Â`. -/
  nonempty_char : Nonempty (SwapChar alg)

attribute [instance] CharSwapAlgII.nonempty_char

/-- Category of swap algebras of type `(II)` with inhabited character space and
`=_{σ}`-domain-extensional partial swap homomorphisms modulo `PartSwapHom.Eqv`. -/
instance instCategoryCharSwapAlgII : CategoryTheory.Category CharSwapAlgII.{u} where
  Hom A B := SigmaPartSwapHomHom A.alg B.alg
  id A := Quotient.mk _ ⟨PartSwapHom.id A.alg, PartSwapHom.id_isSigmaDomExt A.alg⟩
  comp {A _ C} f g :=
    Quotient.liftOn₂ f g
      (fun f₀ g₀ ↦ Quotient.mk (SigmaPartSwapHom.bset A.alg C.alg).setoid
        ⟨g₀.1.comp f₀.1, g₀.2.comp f₀.2⟩)
      (fun _ _ _ _ hf hg ↦ Quotient.sound (PartSwapHom.comp_congr hg hf))
  id_comp f := Quotient.inductionOn f fun f₀ ↦ Quotient.sound (PartSwapHom.comp_id f₀.1)
  comp_id f := Quotient.inductionOn f fun f₀ ↦ Quotient.sound (PartSwapHom.id_comp f₀.1)
  assoc f g h := Quotient.inductionOn₃ f g h fun f₀ g₀ h₀ ↦
    Quotient.sound (PartSwapHom.comp_assoc h₀.1 g₀.1 f₀.1).symm

/-- Bundled separated, character-strong swap algebra of type `(II)`. -/
structure SepSwapAlgII : Type (u + 1) where
  /-- Underlying swap algebra of type `(II)`. -/
  alg : SwapAlgebraII.{u}
  /-- Separation of `alg` by swap characters. -/
  isSeparated : alg.IsSeparated
  /-- Character-strength of the inequality on `alg`. -/
  isCharStrong : alg.IsCharStrong

/-- Every `SepSwapAlgII` admits at least one swap character. -/
instance instNonemptySwapCharSepSwapAlgII (B : SepSwapAlgII.{u}) : Nonempty (SwapChar B.alg) :=
  B.isSeparated.nonempty_swapChar

/-- Complemented subsets `ℰ^)( (X)` of any inhabited `X : SetExtIneq` as an object of
`SepSwapAlgII`. -/
def complSetSepSwapAlgII (X : SetExtIneq.{u}) [Nonempty X] : SepSwapAlgII.{u} :=
  ⟨complSetSwapAlgebraII X, complSetSwapAlgebraII_isSeparated X,
   complSetSwapAlgebraII_isCharStrong X⟩

/-- Any separated `SetoidBooleanAlgebra` packaged as an object of `SepSwapAlgII`. -/
def SetoidBooleanAlgebra.toSepSwapAlgII {B : SetoidBooleanAlgebra.{u}}
    (hsep : B.toSwapAlgebraII.IsSeparated) : SepSwapAlgII.{u} :=
  ⟨B.toSwapAlgebraII, hsep, B.isCharStrong_of_isSeparated hsep⟩

/-- The two-element Boolean carrier `𝔻2` packaged as an object of `SepSwapAlgII`. -/
def twoSepSwapAlgII : SepSwapAlgII.{0} :=
  twoSetoidBooleanAlgebra.toSepSwapAlgII twoSwapAlgebraII_isSeparated

/-- Category `(SepSwapAlg_II, PartSwapHom)` of separated, character-strong swap algebras of type
`(II)` and partial swap homomorphisms modulo `PartSwapHom.Eqv`. -/
instance instCategorySepSwapAlgII : CategoryTheory.Category SepSwapAlgII.{u} where
  Hom A B := PartSwapHomHom A.alg B.alg
  id A := Quotient.mk _ (PartSwapHom.id A.alg)
  comp {A _ C} f g :=
    Quotient.liftOn₂ f g
      (fun f₀ g₀ ↦ Quotient.mk (PartSwapHom.setoid A.alg C.alg) (g₀.comp f₀))
      (fun _ _ _ _ hf hg ↦ Quotient.sound (PartSwapHom.comp_congr hg hf))
  id_comp f := Quotient.inductionOn f fun f₀ ↦ Quotient.sound (PartSwapHom.comp_id f₀)
  comp_id f := Quotient.inductionOn f fun f₀ ↦ Quotient.sound (PartSwapHom.id_comp f₀)
  assoc f g h := Quotient.inductionOn₃ f g h fun f₀ g₀ h₀ ↦
    Quotient.sound (PartSwapHom.comp_assoc h₀ g₀ f₀).symm

/-- Embedding functor `Emb : SepSwapAlgII ⥤ CharSwapAlgII`. -/
def embSwapFunctor : CategoryTheory.Functor SepSwapAlgII.{u} CharSwapAlgII.{u} where
  obj B := ⟨B.alg, B.isSeparated.nonempty_swapChar⟩
  map {A B} f := Quotient.liftOn f
    (fun f₀ ↦ Quotient.mk (SigmaPartSwapHom.bset A.alg B.alg).setoid
      ⟨f₀, PartSwapHom.isSigmaDomExt_of_domain_isSeparated A.isSeparated f₀⟩)
    (fun _ _ hf ↦ Quotient.sound hf)
  map_id _ := rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ ↦ rfl

/-- Fullness of the embedding functor `embSwapFunctor`. -/
instance instFullEmbSwapFunctor : embSwapFunctor.{u}.Full where
  map_surjective f := Quotient.inductionOn f fun f₀ ↦ ⟨Quotient.mk _ f₀.1, rfl⟩

/-- Faithfulness of the embedding functor `embSwapFunctor`. -/
instance instFaithfulEmbSwapFunctor : embSwapFunctor.{u}.Faithful where
  map_injective {A _} f g h := Quotient.inductionOn₂ f g
    (fun f₀ g₀ hq ↦ Quotient.sound <| Quotient.exact (s := (SigmaPartSwapHom.bset _ _).setoid)
      (a := ⟨f₀, PartSwapHom.isSigmaDomExt_of_domain_isSeparated A.isSeparated f₀⟩)
      (b := ⟨g₀, PartSwapHom.isSigmaDomExt_of_domain_isSeparated A.isSeparated g₀⟩) hq) h

/-- Stone-Čech reflector functor `σ : CharSwapAlgII ⥤ SepSwapAlgII` mapping `A ↦ σA` and
`h ↦ σ(σ_B ∘ h)`. -/
def sigmaFunctor : CategoryTheory.Functor CharSwapAlgII.{u} SepSwapAlgII.{u} where
  obj A := ⟨sigmaSwapAlgebra A.alg, sigmaSwapAlgebra_isSeparated A.alg,
    sigmaSwapAlgebra_isCharStrong A.alg⟩
  map {A B} h := Quotient.liftOn h
    (fun h₀ ↦ Quotient.mk (PartSwapHom.setoid (sigmaSwapAlgebra A.alg) (sigmaSwapAlgebra B.alg))
      (sigmaHomLift (sigmaSwapAlgebra_isSeparated B.alg) (sigmaSwapAlgebra_isCharStrong B.alg)
        ((sigmaUnitPartHom B.alg).comp h₀.1)
        ((sigmaUnitPartHom_isSigmaDomExt B.alg).comp h₀.2)))
    (fun _ _ hh ↦ Quotient.sound <|
      let hcomp := PartSwapHom.comp_congr (PartSwapHom.eqv_refl (sigmaUnitPartHom B.alg)) hh
      ⟨⟨hcomp.1.1, hcomp.1.2⟩, ⟨hcomp.2.1, hcomp.2.2⟩⟩)
  map_id A := Quotient.sound <| PartSwapHom.eqv_symm <|
    sigmaHomLift_unique (sigmaSwapAlgebra_isSeparated A.alg) (sigmaSwapAlgebra_isCharStrong A.alg)
      _ (PartSwapHom.eqv_trans (PartSwapHom.id_comp (sigmaUnitPartHom A.alg))
          (PartSwapHom.eqv_symm (PartSwapHom.comp_id (sigmaUnitPartHom A.alg))))
  map_comp {A B C} f g := Quotient.inductionOn₂ f g fun f₀ g₀ ↦ Quotient.sound <| by
    let sepB := sigmaSwapAlgebra_isSeparated B.alg
    let csB := sigmaSwapAlgebra_isCharStrong B.alg
    let sepC := sigmaSwapAlgebra_isSeparated C.alg
    let csC := sigmaSwapAlgebra_isCharStrong C.alg
    let sf := sigmaHomLift sepB csB ((sigmaUnitPartHom B.alg).comp f₀.1)
      ((sigmaUnitPartHom_isSigmaDomExt B.alg).comp f₀.2)
    let sg := sigmaHomLift sepC csC ((sigmaUnitPartHom C.alg).comp g₀.1)
      ((sigmaUnitPartHom_isSigmaDomExt C.alg).comp g₀.2)
    refine PartSwapHom.eqv_symm (sigmaHomLift_unique sepC csC _ ?_)
    refine PartSwapHom.eqv_trans (PartSwapHom.comp_assoc sg sf (sigmaUnitPartHom A.alg)) ?_
    refine PartSwapHom.eqv_trans (PartSwapHom.comp_congr (PartSwapHom.eqv_refl sg)
      (sigmaHomLift_comp_unit sepB csB _ _)) ?_
    refine PartSwapHom.eqv_trans
      (PartSwapHom.eqv_symm (PartSwapHom.comp_assoc sg (sigmaUnitPartHom B.alg) f₀.1)) ?_
    exact PartSwapHom.eqv_trans (PartSwapHom.comp_congr (sigmaHomLift_comp_unit sepC csC _ _)
      (PartSwapHom.eqv_refl f₀.1))
      (PartSwapHom.comp_assoc (sigmaUnitPartHom C.alg) g₀.1 f₀.1)

/-- Natural hom-set bijection `(σA ⟶ B) ≃ (A ⟶ Emb B)` witnessing `σ ⊣ Emb`. -/
def sigmaHomEquiv (A : CharSwapAlgII.{u}) (B : SepSwapAlgII.{u}) :
    (sigmaFunctor.obj A ⟶ B) ≃ (A ⟶ embSwapFunctor.obj B) where
  toFun k := Quotient.liftOn k
    (fun k₀ ↦ Quotient.mk (SigmaPartSwapHom.bset A.alg B.alg).setoid
      ⟨sigmaHomDesc A.alg k₀, sigmaHomDesc_isSigmaDomExt A.alg k₀⟩)
    (fun _ _ hk ↦ Quotient.sound (PartSwapHom.comp_congr hk
      (PartSwapHom.eqv_refl (sigmaUnitPartHom A.alg))))
  invFun h := Quotient.liftOn h
    (fun h₀ ↦ Quotient.mk (PartSwapHom.setoid (sigmaSwapAlgebra A.alg) B.alg)
      (sigmaHomLift B.isSeparated B.isCharStrong h₀.1 h₀.2))
    (fun _ _ hh ↦ Quotient.sound ⟨⟨hh.1.1, hh.1.2⟩, ⟨hh.2.1, hh.2.2⟩⟩)
  left_inv k := Quotient.inductionOn k fun k₀ ↦
    Quotient.sound (sigmaHomLift_sigmaHomDesc B.isSeparated B.isCharStrong k₀)
  right_inv h := Quotient.inductionOn h fun h₀ ↦
    Quotient.sound (sigmaHomLift_comp_unit B.isSeparated B.isCharStrong h₀.1 h₀.2)

/-- Reflector adjunction `σ ⊣ Emb` between `CharSwapAlgII` and `SepSwapAlgII`. -/
noncomputable def sigmaAdjunction : sigmaFunctor.{u} ⊣ embSwapFunctor.{u} :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := sigmaHomEquiv
      homEquiv_naturality_left_symm := fun {A' A B} f g ↦
        Quotient.inductionOn₂ f g fun f₀ g₀ ↦ Quotient.sound <| by
          let sg := sigmaHomLift B.isSeparated B.isCharStrong g₀.1 g₀.2
          let sf := sigmaHomLift (sigmaSwapAlgebra_isSeparated A.alg)
            (sigmaSwapAlgebra_isCharStrong A.alg) ((sigmaUnitPartHom A.alg).comp f₀.1)
            ((sigmaUnitPartHom_isSigmaDomExt A.alg).comp f₀.2)
          refine PartSwapHom.eqv_symm (sigmaHomLift_unique B.isSeparated B.isCharStrong _ ?_)
          refine PartSwapHom.eqv_trans
            (PartSwapHom.comp_assoc sg sf (sigmaUnitPartHom A'.alg)) ?_
          refine PartSwapHom.eqv_trans (PartSwapHom.comp_congr (PartSwapHom.eqv_refl sg)
            (sigmaHomLift_comp_unit (sigmaSwapAlgebra_isSeparated A.alg)
              (sigmaSwapAlgebra_isCharStrong A.alg) _ _)) ?_
          refine PartSwapHom.eqv_trans
            (PartSwapHom.eqv_symm (PartSwapHom.comp_assoc sg (sigmaUnitPartHom A.alg) f₀.1)) ?_
          exact PartSwapHom.comp_congr
            (sigmaHomLift_comp_unit B.isSeparated B.isCharStrong g₀.1 g₀.2)
            (PartSwapHom.eqv_refl f₀.1)
      homEquiv_naturality_right := fun {A B B'} f g ↦
        Quotient.inductionOn₂ f g fun f₀ g₀ ↦
          Quotient.sound (PartSwapHom.comp_assoc g₀ f₀ (sigmaUnitPartHom A.alg)) }

/-- The subcategory `SepSwapAlgII` is reflective in `CharSwapAlgII` via `embSwapFunctor`. -/
noncomputable instance instReflectiveEmbSwapFunctor :
    CategoryTheory.Reflective embSwapFunctor.{u} where
  L := sigmaFunctor.{u}
  adj := sigmaAdjunction.{u}

end Papers.arxiv_2606_08176
