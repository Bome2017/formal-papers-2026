module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Viana Smykalla, Hugo Luiz Mariano,
   "Relating forcing relations", arXiv:2605.26896, https://arxiv.org/abs/2605.26896. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michel Viana Smykalla and Hugo Luiz Mariano,
"Relating forcing relations", arXiv:2605.26896v1 (2026-05-26), https://arxiv.org/abs/2605.26896v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2605.26896/README.md.
-/

public import PaperLib.CategoryTheory.Sites.BeilinsonComparison
public import PaperLib.CategoryTheory.Sites.SupTopology
public import «Papers».arxiv_2605_26896.DenseMorphisms

/-!
# Forcing, Boolean-Valued Models, and Sheaves over Boolean Algebras

Section 4 (`Forcing, Boolean-valued models and sheaves over Boolean algebras`, L703–975) of
Smykalla and Mariano, *Relating forcing relations* (`arXiv:2605.26896`, dated 2026-05-26):

1. **Boolean-valued quotient category objects (`BoolQuotObj`, `IsBVFunction`)**:
   quotient objects `[x]` of `BVSet B` modulo `‖x = x'‖ = ⊤` and internal Boolean-valued
   functions `‖f is a function from x to y‖ = ⊤` (`L707–714`), including congruence under
   Boolean equality (`IsBVFunction.congr`).
2. **Grothendieck topologies, sites, coverages, and Grothendieck toposes (`L734–840`)**:
   the double-negation topology `J_{¬¬}` on a preorder (`mem_doubleNegationTopology_iff`), the
   supremum topology `J_{⋁}` on a complete Heyting algebra / frame (`supTopology`), coverages /
   bases, presheaves, sheaves, and Grothendieck toposes (`IsGrothendieckTopos`, with
   instantiations on `Type w` and `Cᵒᵖ ⥤ Type w`).
3. **Separative posets (`Forcing.IsSeparative`, `equivalenceOfCategoriesSeparative`)**:
   equivalence of `Forcing.IsSeparative` with Definition `separativeposet`
   (`isSeparative_iff_paper`, L844–846), separativity of `B \ {⊥}` (`r = p ⊓ qᶜ`) and Cohen
   forcing (`L849`), and the classical sheaf equivalence `Sh_{¬¬}(P) ≃ Sh_{⋁}(B)` for separative
   posets (`L860–866`).
4. **Beilinson's Lemma, the Comparison Lemma, and Main Sheaf-Forcing Equivalences**:
   finer Grothendieck topologies (`IsFinerTopology`), Beilinson's lemma (`Lemma BeilinsonLemma`,
   L884–909), the Comparison Lemma (`Corolary comparisonlemma`, L913–920),
   `Sh_{¬¬}(P) ≃ Sh_{¬¬}(B \ {⊥})` (`Prop sheavesposetalgebrasem0`, L922–939),
   `Sh_{¬¬}(B \ {⊥}) ≃ Sh_{⋁}(B)` (`Prop sheavesnegationandsup`, L941–966), and the main
   theorem `Sh_{¬¬}(P) ≃ Sh_{⋁}(B)` for an arbitrary forcing poset `P`
   (`Theo HugoMicheltheorem2`, L968–974).

## Main declarations

- `BoolQuotObj`, `BoolQuotObj.mk`, `BoolQuotObj.eq_iff`, `BVSet.bvOpair`, `BVSet.isFunctionVal`,
  `IsBVFunction`, `IsBVFunction.congr`: Boolean-valued quotient objects and morphisms (`L707–714`).
- `doubleNegationTopology`, `mem_doubleNegationTopology_iff`, `IsGrothendieckTopos`,
  `isGrothendieckTopos_types`, `isGrothendieckTopos_presheaf`:
  double-negation topology on preorders and Grothendieck topos examples (`L761–840`).
- `isSeparative_iff_paper`, `isSeparative_subtypeNeBot`, `isSeparative_cohenPoset`,
  `isSeparative_cohenForcing`, `equivalenceOfCategoriesSeparative`: separative posets and
  `Theo equivalenceofcategoriesdensemorphismseparative` (`L844–866`).
- `IsFinerTopology`, `beilinsonLemma`, `comparisonLemma`:
  topology refinement, Beilinson's lemma, and the Comparison Lemma (`L875–920`).
- `sheavesPosetAlgebraNeBot`, `sheavesNegationAndSup`, `sheafDensePosetEquivSupRegularOpen`,
  `hugoMichelTheorem2`, `sheafDenseNatDualEquivSupRegularOpen`:
  `Prop sheavesposetalgebrasem0`, `Prop sheavesnegationandsup`, `Theo HugoMicheltheorem2`, and
  concrete witness on `(ℕ, ≥, 0)` (`L922–974`).

## Source correspondence

- `main.tex` (`arXiv:2605.26896`, Section 4, L703–975):
  - `Set^{(B)}` construction (L707–714): `BoolQuotObj`, `BVSet.bvOpair`, `BVSet.isFunctionVal`,
    `IsBVFunction`, `IsBVFunction.congr`.
  - `Def \ref{Sievedef}` – `Ex` (L734–840): `doubleNegationTopology`,
    `mem_doubleNegationTopology_iff`, `IsGrothendieckTopos`, `isGrothendieckTopos_types`,
    `isGrothendieckTopos_presheaf`.
  - `Def \ref{separativeposet}` & `Theo \ref{equivalenceofcategoriesdensemorphismseparative}`
    (L844–866): `isSeparative_iff_paper`, `isSeparative_subtypeNeBot`, `isSeparative_cohenPoset`,
    `isSeparative_cohenForcing`, `equivalenceOfCategoriesSeparative`.
  - `Def` (L875–877), `Def` (L879–881), `Lemma \ref{BeilinsonLemma}` (L884–909),
    `Corolary \ref{comparisonlemma}` (L913–920): `IsFinerTopology`, `beilinsonLemma`,
    `comparisonLemma`.
  - `Prop \ref{sheavesposetalgebrasem0}` (L922–939): `sheavesPosetAlgebraNeBot`,
    `sheavesPosetRegularOpenNeBot`.
  - `Prop \ref{sheavesnegationandsup}` (L941–966): `sheavesNegationAndSup`.
  - `Theo \ref{HugoMicheltheorem2}` (L968–974): `sheafDensePosetEquivSupRegularOpen`,
    `hugoMichelTheorem2`.
-/

@[expose] public section

namespace Papers.arxiv_2605_26896

open CategoryTheory Category Opposite Limits Forcing

universe w u v

/-! ### 1. Boolean-Valued Quotient Objects `Set^{(B)}` (`L707–714`) -/

section BoolQuot

/-- Setoid on `BVSet.{u, v} B` identifying Boolean-valued sets `x, x'` with `‖x = x'‖ = ⊤`
(`main.tex` L709). -/
def bvSetSetoid (B : Type v) [CompleteBooleanAlgebra B] : Setoid (BVSet.{u, v} B) where
  r x y := BVSet.bvEq x y = ⊤
  iseqv :=
    { refl := fun x ↦ BVSet.bvEq_refl x
      symm := fun h ↦ (BVSet.bvEq_symm _ _).trans h
      trans := fun {x y z} hxy hyz ↦
        top_le_iff.mp (by
          calc
            (⊤ : B) = BVSet.bvEq x y ⊓ BVSet.bvEq y z := by rw [hxy, hyz, top_inf_eq]
            _ ≤ BVSet.bvEq x z := BVSet.bvEq_trans x y z) }

/-- Objects of the quotient category `Set^{(B)}` (`main.tex` L709): equivalence classes `[x]` of
`x ∈ V^B` modulo `‖x = x'‖ = ⊤`. -/
abbrev BoolQuotObj (B : Type v) [CompleteBooleanAlgebra B] : Type (max (u + 1) v) :=
  Quotient (bvSetSetoid.{u, v} B)

variable {B : Type v} [CompleteBooleanAlgebra B]

namespace BoolQuotObj

/-- Quotient class `[x]` of a Boolean-valued set `x : BVSet.{u, v} B`. -/
def mk (x : BVSet.{u, v} B) : BoolQuotObj.{u, v} B :=
  Quotient.mk (bvSetSetoid.{u, v} B) x

/-- Two classes `[x]` and `[y]` in `Set^{(B)}` coincide iff `‖x = y‖ = ⊤`. -/
@[simp, grind =]
theorem eq_iff {x y : BVSet.{u, v} B} :
    mk x = mk y ↔ BVSet.bvEq x y = ⊤ :=
  Quotient.eq'

end BoolQuotObj

/-- Kuratowski ordered pair `⟨a, b⟩ = {{a}, {a, b}}` in `BVSet.{u, v} B`. -/
noncomputable def BVSet.bvOpair (a b : BVSet.{u, v} B) : BVSet.{u, v} B :=
  BVSet.pair (BVSet.singleton a) (BVSet.pair a b)

/-- Boolean truth value in `B` that `f : BVSet.{u, v} B` is a function with domain `x` and
range contained in `y` (`main.tex` L710). -/
noncomputable def BVSet.isFunctionVal (f x y : BVSet.{u, v} B) : B :=
  (⨅ z : BVSet.{u, v} B, BVSet.bvMem z f ⇨
      ⨆ a : BVSet.{u, v} B, ⨆ b : BVSet.{u, v} B,
        BVSet.bvEq z (BVSet.bvOpair a b) ⊓ BVSet.bvMem a x ⊓ BVSet.bvMem b y) ⊓
    (⨅ a : BVSet.{u, v} B, ⨅ b₁ : BVSet.{u, v} B, ⨅ b₂ : BVSet.{u, v} B,
      (BVSet.bvMem (BVSet.bvOpair a b₁) f ⊓ BVSet.bvMem (BVSet.bvOpair a b₂) f) ⇨
        BVSet.bvEq b₁ b₂) ⊓
    (⨅ a : BVSet.{u, v} B, BVSet.bvMem a x ⇨
      ⨆ b : BVSet.{u, v} B, BVSet.bvMem b y ⊓ BVSet.bvMem (BVSet.bvOpair a b) f)

/-- Predicate `‖f is a function with domain x and range contained in y‖ = ⊤` (`main.tex` L710). -/
def IsBVFunction (f x y : BVSet.{u, v} B) : Prop :=
  BVSet.isFunctionVal f x y = ⊤

/-- Definitional unfolding of `IsBVFunction`. -/
theorem isBVFunction_def (f x y : BVSet.{u, v} B) :
    IsBVFunction f x y = (BVSet.isFunctionVal f x y = ⊤) :=
  rfl

/-- Unpacking equivalence for `IsBVFunction`. -/
@[simp, grind =]
theorem isBVFunction_iff {f x y : BVSet.{u, v} B} :
    IsBVFunction f x y ↔ BVSet.isFunctionVal f x y = ⊤ :=
  Iff.rfl

private lemma bvMem_le_of_bvEq_right
    {u w w' : BVSet.{u, v} B} (h : BVSet.bvEq w w' = ⊤) :
    BVSet.bvMem u w ≤ BVSet.bvMem u w' := by
  calc
    BVSet.bvMem u w = BVSet.bvEq w w' ⊓ BVSet.bvMem u w := by rw [h, top_inf_eq]
    _ ≤ BVSet.bvMem u w' := BVSet.bvMem_congr_right u w w'

private lemma isFunctionVal_le_of_bvEq
    {f f' x x' y y' : BVSet.{u, v} B}
    (hf : BVSet.bvEq f f' = ⊤) (hx : BVSet.bvEq x x' = ⊤) (hy : BVSet.bvEq y y' = ⊤) :
    BVSet.isFunctionVal f x y ≤ BVSet.isFunctionVal f' x' y' := by
  have hf_symm : BVSet.bvEq f' f = ⊤ := (BVSet.bvEq_symm f' f).trans hf
  have hx_symm : BVSet.bvEq x' x = ⊤ := (BVSet.bvEq_symm x' x).trans hx
  refine inf_le_inf (inf_le_inf ?_ ?_) ?_
  · refine iInf_mono fun z ↦ himp_le_himp (bvMem_le_of_bvEq_right hf_symm) ?_
    refine iSup_mono fun a ↦ iSup_mono fun b ↦ ?_
    exact inf_le_inf (inf_le_inf le_rfl (bvMem_le_of_bvEq_right hx))
      (bvMem_le_of_bvEq_right hy)
  · refine iInf_mono fun a ↦ iInf_mono fun b₁ ↦ iInf_mono fun b₂ ↦ ?_
    exact himp_le_himp
      (inf_le_inf (bvMem_le_of_bvEq_right hf_symm) (bvMem_le_of_bvEq_right hf_symm)) le_rfl
  · refine iInf_mono fun a ↦ himp_le_himp (bvMem_le_of_bvEq_right hx_symm) ?_
    refine iSup_mono fun b ↦ ?_
    exact inf_le_inf (bvMem_le_of_bvEq_right hy) (bvMem_le_of_bvEq_right hf)

/-- Well-definedness of `IsBVFunction` on equivalence classes in `Set^{(B)}`: if `‖f = f'‖ = ⊤`,
`‖x = x'‖ = ⊤`, and `‖y = y'‖ = ⊤`, then `IsBVFunction f x y ↔ IsBVFunction f' x' y'`. -/
theorem IsBVFunction.congr
    {f f' x x' y y' : BVSet.{u, v} B}
    (hf : BVSet.bvEq f f' = ⊤) (hx : BVSet.bvEq x x' = ⊤) (hy : BVSet.bvEq y y' = ⊤) :
    IsBVFunction f x y ↔ IsBVFunction f' x' y' := by
  have hf' : BVSet.bvEq f' f = ⊤ := (BVSet.bvEq_symm f' f).trans hf
  have hx' : BVSet.bvEq x' x = ⊤ := (BVSet.bvEq_symm x' x).trans hx
  have hy' : BVSet.bvEq y' y = ⊤ := (BVSet.bvEq_symm y' y).trans hy
  exact ⟨fun h ↦ top_le_iff.mp (h ▸ isFunctionVal_le_of_bvEq hf hx hy),
    fun h ↦ top_le_iff.mp (h ▸ isFunctionVal_le_of_bvEq hf' hx' hy')⟩

/-- The empty `BVSet` represents the empty function `∅ → ∅` in `Set^{(B)}`. -/
theorem isBVFunction_empty :
    IsBVFunction (BVSet.empty : BVSet.{u, v} B) BVSet.empty BVSet.empty := by
  rw [isBVFunction_iff, BVSet.isFunctionVal]
  refine le_antisymm le_top (le_inf (le_inf ?_ ?_) ?_)
  · refine le_iInf fun z ↦ ?_
    simp [BVSet.bvMem_empty]
  · refine le_iInf fun a ↦ le_iInf fun b₁ ↦ le_iInf fun b₂ ↦ ?_
    simp [BVSet.bvMem_empty, himp_eq]
  · refine le_iInf fun a ↦ ?_
    simp [BVSet.bvMem_empty]

end BoolQuot

/-! ### 2. Sites, Double-Negation & Sup Topologies, and Grothendieck Toposes (`L734–840`) -/

section Toposes

/-- The double-negation (dense) Grothendieck topology `J_{¬¬}` on a preorder `P`
(`Example` L761–766). -/
def doubleNegationTopology (P : Type u) [Preorder P] : GrothendieckTopology P :=
  GrothendieckTopology.dense

/-- Characterization of covering sieves in `doubleNegationTopology P`: a sieve `S` on `p` covers
`p` iff for every `r ≤ p`, there exists `q ≤ r` with `(q ≤ p) ∈ S` (`Example` L761–766). -/
theorem mem_doubleNegationTopology_iff {P : Type u} [Preorder P] {p : P} (S : Sieve p) :
    S ∈ doubleNegationTopology P p ↔
      ∀ r : P, ∀ hrp : r ≤ p, ∃ (q : P) (hqr : q ≤ r), S (homOfLE (hqr.trans hrp)) := by
  change S ∈ (GrothendieckTopology.dense : GrothendieckTopology P) p ↔ _
  rw [GrothendieckTopology.dense_covering]
  constructor
  · intro hS r hrp
    obtain ⟨q, hqr, hSq⟩ := hS (homOfLE hrp)
    exact ⟨q, hqr.le, hSq⟩
  · intro h Y f
    obtain ⟨q, hqr, hSq⟩ := h Y f.le
    exact ⟨q, homOfLE hqr, hSq⟩

/-- A category `ℰ` is a **Grothendieck topos** (`Def` L829–831) if it is equivalent to the
category of `Type w`-valued sheaves `Sheaf J (Type w)` on some small site `(C, J)`. -/
def IsGrothendieckTopos.{u₀, w₀} (ℰ : Type*) [Category ℰ] : Prop :=
  ∃ (C : Type u₀) (_ : SmallCategory C) (J : GrothendieckTopology C),
    Nonempty (ℰ ≌ Sheaf J (Type w₀))

/-- Definitional unfolding of `IsGrothendieckTopos`. -/
theorem isGrothendieckTopos_def (ℰ : Type*) [Category ℰ] :
    IsGrothendieckTopos.{u, w} ℰ =
      (∃ (C : Type u) (_ : SmallCategory C) (J : GrothendieckTopology C),
        Nonempty (ℰ ≌ Sheaf J (Type w))) :=
  rfl

/-- Unpacking equivalence for `IsGrothendieckTopos`. -/
@[grind =]
theorem isGrothendieckTopos_iff (ℰ : Type*) [Category ℰ] :
    IsGrothendieckTopos.{u, w} ℰ ↔
      ∃ (C : Type u) (_ : SmallCategory C) (J : GrothendieckTopology C),
        Nonempty (ℰ ≌ Sheaf J (Type w)) :=
  Iff.rfl

/-- Equivalence between presheaves `Cᵒᵖ ⥤ Type w₀` and sheaves for the trivial topology `⊥`. -/
private def presheafEquivSheafBot.{u₀, w₀} (C : Type u₀) [Category C] :
    (Cᵒᵖ ⥤ Type w₀) ≌ Sheaf (⊥ : GrothendieckTopology C) (Type w₀) where
  functor :=
    { obj := fun F ↦ ⟨F, Presheaf.isSheaf_bot F⟩
      map := fun η ↦ ⟨η⟩ }
  inverse := sheafToPresheaf (⊥ : GrothendieckTopology C) (Type w₀)
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- **Example (`L839`, item 2)**: for any small category `C`, the presheaf category
`Ĉ = Cᵒᵖ ⥤ Type w` is a Grothendieck topos (realized by the trivial topology `⊥` on `C`). -/
theorem isGrothendieckTopos_presheaf (C : Type u) [SmallCategory C] :
    IsGrothendieckTopos.{u, w} (Cᵒᵖ ⥤ Type w) :=
  ⟨C, inferInstance, ⊥, ⟨presheafEquivSheafBot.{u, w} C⟩⟩

/-- Equivalence between presheaves on `PUnit.{u₀ + 1}` and `Type w₀`. -/
private def punitPresheafEquivTypes.{u₀, w₀} : (PUnit.{u₀ + 1}ᵒᵖ ⥤ Type w₀) ≌ Type w₀ where
  functor := (evaluation PUnit.{u₀ + 1}ᵒᵖ (Type w₀)).obj (op PUnit.unit)
  inverse := (Functor.const PUnit.{u₀ + 1}ᵒᵖ)
  unitIso := NatIso.ofComponents (fun F ↦ NatIso.ofComponents
    (fun ⟨⟨⟩⟩ ↦ Iso.refl _) (fun {X Y} f ↦ by
      rcases X with ⟨⟨⟩⟩; rcases Y with ⟨⟨⟩⟩
      have hf : f = 𝟙 _ := Subsingleton.elim _ _
      subst hf; simp)) (fun {F G} η ↦ by ext ⟨⟨⟩⟩; simp)
  counitIso := Iso.refl _
  functor_unitIso_comp X := by simp

/-- **Example (`L837`, item 1)**: the category of sets `Type w` (`Sets`) is a Grothendieck
topos (realized by the trivial topology `⊥` on the terminal category `PUnit.{u + 1}`). -/
theorem isGrothendieckTopos_types :
    IsGrothendieckTopos.{u, w} (Type w) :=
  ⟨PUnit.{u + 1}, inferInstance, ⊥,
    ⟨punitPresheafEquivTypes.{u, w}.symm.trans (presheafEquivSheafBot.{u, w} PUnit.{u + 1})⟩⟩

end Toposes

/-! ### 3. Separative Posets and Classical Separative Equivalence (`L844–866`) -/

section Separative

/-- Equivalence of `Forcing.IsSeparative P` with Definition `separativeposet` (`L844–846`):
whenever `¬ (p ≤ q)`, there exists `r ≤ p` such that no `s ≤ r` satisfies `s ≤ q`. -/
theorem isSeparative_iff_paper (P : Type*) [Preorder P] :
    Forcing.IsSeparative P ↔ ∀ p q : P, ¬ (p ≤ q) → ∃ r ≤ p, ∀ s ≤ r, ¬ (s ≤ q) := by
  rw [Forcing.isSeparative_iff]
  constructor
  · intro h p q hpq
    obtain ⟨r, hrp, hinc⟩ := h hpq
    exact ⟨r, hrp, fun s hsr hsq ↦ hinc ⟨s, hsr, hsq⟩⟩
  · intro h p q hpq
    obtain ⟨r, hrq, hno⟩ := h q p hpq
    exact ⟨r, hrq, fun ⟨s, hsr, hsp⟩ ↦ hno s hsr hsp⟩

/-- **Example (`L849`, item 2)**: for any Boolean algebra `B`, the nonzero elements `B \ {⊥}`
form a separative poset (`r = p ⊓ qᶜ`). -/
theorem isSeparative_subtypeNeBot (B : Type*) [BooleanAlgebra B] :
    Forcing.IsSeparative {b : B // b ≠ ⊥} := by
  rw [isSeparative_iff_paper]
  intro p q hpq
  have hr_ne : p.1 ⊓ q.1ᶜ ≠ ⊥ := by
    intro hbot
    exact hpq (sdiff_eq_bot_iff.mp (sdiff_eq.trans hbot))
  refine ⟨⟨p.1 ⊓ q.1ᶜ, hr_ne⟩, inf_le_left, fun s hsr hsq ↦ ?_⟩
  have hs_le : s.1 ≤ p.1 ⊓ q.1ᶜ := hsr
  have hs_bot : s.1 ≤ ⊥ := by
    calc
      s.1 ≤ q.1 ⊓ q.1ᶜ := le_inf hsq (hs_le.trans inf_le_right)
      _ = ⊥ := inf_compl_eq_bot
  exact s.2 (le_bot_iff.mp hs_bot)

/-- **Example (`L849`, item 1)**: Cohen forcing `Forcing.CohenPoset I` (`Add(ℵ₀, I × ℕ, Bool)`)
is a separative poset. -/
theorem isSeparative_cohenPoset (I : Type u) :
    Forcing.IsSeparative (Forcing.CohenPoset I) :=
  Forcing.isSeparative_addPoset le_rfl

/-- **Example (`L849`, item 1)**: Cohen forcing `CohenForcing κ` (`Example Cohenforcingdef`,
L109–113) is a separative poset. -/
theorem isSeparative_cohenForcing (κ : Cardinal.{u}) :
    Forcing.IsSeparative (CohenForcing κ) :=
  Forcing.isSeparative_addPoset le_rfl

end Separative

/-! ### 4. Topology Refinement, Beilinson's Lemma, and Comparison Lemma (`L875–920`) -/

section Comparison

/-- A Grothendieck topology `J` on `C` is **finer** than `K` (`Def` L875–877) when
`J(X) ⊆ K(X)` for every object `X : C` (`J ≤ K` in Mathlib). -/
def IsFinerTopology {C : Type u} [Category C] (J K : GrothendieckTopology C) : Prop :=
  J ≤ K

/-- Definitional unfolding of `IsFinerTopology`. -/
theorem isFinerTopology_def {C : Type u} [Category C] (J K : GrothendieckTopology C) :
    IsFinerTopology J K = (∀ X : C, J X ⊆ K X) :=
  rfl

/-- Unpacking equivalence for `IsFinerTopology`. -/
@[simp, grind =]
theorem isFinerTopology_iff {C : Type u} [Category C] {J K : GrothendieckTopology C} :
    IsFinerTopology J K ↔ ∀ X : C, J X ⊆ K X :=
  Iff.rfl

/-- **Beilinson's Lemma (`Lemma \ref{BeilinsonLemma}`, L884–909)**: if `F : C ⥤ D` is faithful
and satisfies Beilinson's covering-refinement property `F.HasBeilinsonProperty J`, then
(1) `S ∈ F.inducedTopology J X ↔ S.functorPushforward F ∈ J (F.obj X)`, and
(2) precomposition with `F` induces `Sheaf (F.inducedTopology J) (Type w) ≌ Sheaf J (Type w)`. -/
theorem beilinsonLemma {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (F : C ⥤ D) (J : GrothendieckTopology D) [F.Faithful] (hB : F.HasBeilinsonProperty J)
    [UnivLE.{u, w}] :
    (∀ (X : C) (S : Sieve X),
      S ∈ F.inducedTopology J X ↔ S.functorPushforward F ∈ J (F.obj X)) ∧
    Nonempty (Sheaf (F.inducedTopology J) (Type w) ≌ Sheaf J (Type w)) :=
  ⟨fun _ S ↦ F.mem_inducedTopology_iff_of_hasBeilinsonProperty J hB S,
    ⟨(F.sheafEquivInducedTopologyOfHasBeilinsonPropertyTypes J hB).symm⟩⟩

/-- **Comparison Lemma (`Corolary \ref{comparisonlemma}`, L913–920)**: if `F : C ⥤ D` is full,
faithful, and `J`-cover-dense, then precomposition with `F` induces
`Sheaf (F.inducedTopology J) (Type w) ≌ Sheaf J (Type w)`. -/
theorem comparisonLemma {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (F : C ⥤ D) (J : GrothendieckTopology D) [F.Full] [F.Faithful] [F.IsCoverDense J]
    [UnivLE.{u, w}] :
    (∀ (X : C) (S : Sieve X),
      S ∈ F.inducedTopology J X ↔ S.functorPushforward F ∈ J (F.obj X)) ∧
    Nonempty (Sheaf (F.inducedTopology J) (Type w) ≌ Sheaf J (Type w)) :=
  beilinsonLemma F J (F.hasBeilinsonProperty_of_full_of_isCoverDense J)

end Comparison

/-! ### 5. Main Sheaf-Forcing Equivalences (`Prop sheavesposetalgebrasem0` –
`Theo HugoMicheltheorem2`) -/

section MainEquiv

/-- **Proposition `sheavesposetalgebrasem0` (`L922–939`)**: for any forcing poset `P` and its
complete Boolean algebra `B := TopologicalRegularOpen P` of regular open sets, Beilinson's lemma
along the canonical dense morphism `P → B \ {⊥}` yields an equivalence of sheaf categories
`Sh_{¬¬}(P) ≃ Sh_{¬¬}(B \ {⊥})`. -/
noncomputable def sheavesPosetAlgebraNeBot (P : Type u) [Preorder P] [OrderTop P] [UnivLE.{u, w}] :
    Sheaf (doubleNegationTopology P) (Type w) ≌
      Sheaf (doubleNegationTopology {b : TopologicalRegularOpen P // b ≠ ⊥}) (Type w) :=
  let _ : Nonempty P := ⟨⊤⟩
  let _ := instOrderTopSubtypeNeBot (TopologicalRegularOpen P)
  let hi := isDenseMorphism_toNonzeroTopologicalRegularOpen P
  hi.mono.sheafDenseEquivOfDenseMorphismTypes
    (fun _ _ h ↦ hi.compat.mp h)
    (fun q ↦ let ⟨_, hle, p, hp⟩ := hi.dense_range q; ⟨p, hp.trans_le hle⟩)

/-- Variant of **Proposition `sheavesposetalgebrasem0` (`L922–939`)** stated on the order-theoretic
regular open completion `Forcing.RegularOpenAlgebra P`. -/
noncomputable def sheavesPosetRegularOpenNeBot (P : Type u) [Preorder P] [OrderTop P]
    [UnivLE.{u, w}] :
    Sheaf (doubleNegationTopology P) (Type w) ≌
      Sheaf (doubleNegationTopology {b : Forcing.RegularOpenAlgebra P // b ≠ ⊥}) (Type w) :=
  let _ := instOrderTopSubtypeNeBot (Forcing.RegularOpenAlgebra P)
  let hi := isDenseMorphism_toNonzeroRegularOpen P
  hi.mono.sheafDenseEquivOfDenseMorphismTypes
    (fun _ _ h ↦ hi.compat.mp h)
    (fun q ↦ let ⟨_, hle, p, hp⟩ := hi.dense_range q; ⟨p, hp.trans_le hle⟩)

/-- **Proposition `sheavesnegationandsup` (`L941–966`)**: for any complete Boolean algebra `B`,
the Comparison Lemma along the inclusion `B \ {⊥} ⥤ B` yields an equivalence of sheaf
categories `Sh_{¬¬}(B \ {⊥}) ≃ Sh_{⋁}(B)`. -/
noncomputable def sheavesNegationAndSup (B : Type u) [CompleteBooleanAlgebra B] [UnivLE.{u, w}] :
    Sheaf (doubleNegationTopology {b : B // b ≠ ⊥}) (Type w) ≌
      Sheaf (GrothendieckTopology.supTopology B) (Type w) :=
  GrothendieckTopology.sheafDenseEquivSupTopologyTypes B

/-- **Theorem `HugoMicheltheorem2` (`L968–974`, explicit equivalence)**: for any forcing poset `P`
and `B := TopologicalRegularOpen P`, composing `sheavesPosetAlgebraNeBot` and
`sheavesNegationAndSup` gives `Sh_{¬¬}(P) ≃ Sh_{⋁}(B)`. -/
noncomputable def sheafDensePosetEquivSupRegularOpen (P : Type u) [Preorder P] [OrderTop P]
    [UnivLE.{u, w}] :
    Sheaf (doubleNegationTopology P) (Type w) ≌
      Sheaf (GrothendieckTopology.supTopology (TopologicalRegularOpen P)) (Type w) :=
  (sheavesPosetAlgebraNeBot P).trans (sheavesNegationAndSup (TopologicalRegularOpen P))

/-- **Theorem `HugoMicheltheorem2` (`L968–974`)**: for every forcing poset `P`, there exists a
complete Boolean algebra `B` such that `Sh_{¬¬}(P) ≃ Sh_{⋁}(B)`. -/
theorem hugoMichelTheorem2 (P : Type u) [Preorder P] [OrderTop P] [UnivLE.{u, w}] :
    ∃ (B : Type u) (_ : CompleteBooleanAlgebra B),
      Nonempty (Sheaf (doubleNegationTopology P) (Type w) ≌
        Sheaf (GrothendieckTopology.supTopology B) (Type w)) :=
  ⟨TopologicalRegularOpen P, inferInstance, ⟨sheafDensePosetEquivSupRegularOpen P⟩⟩

/-- **Theorem `equivalenceofcategoriesdensemorphismseparative` (`L860–866`)**: for every
separative forcing poset `P`, the canonical full and faithful dense embedding `P ⥤ RO(P) \ {⊥}`
satisfies the Comparison Lemma (`comparisonLemma`), yielding a complete Boolean algebra `B` such
that `Sh_{¬¬}(P) ≃ Sh_{⋁}(B)`. -/
theorem equivalenceOfCategoriesSeparative (P : Type u) [Preorder P] [OrderTop P]
    [Forcing.IsSeparative P] [UnivLE.{u, w}] :
    ∃ (B : Type u) (_ : CompleteBooleanAlgebra B),
      Nonempty (Sheaf (doubleNegationTopology P) (Type w) ≌
        Sheaf (GrothendieckTopology.supTopology B) (Type w)) := by
  let B := Forcing.RegularOpenAlgebra P
  let _ := instOrderTopSubtypeNeBot B
  let hi := isDenseMorphism_toNonzeroRegularOpen P
  let F : P ⥤ {b : B // b ≠ ⊥} := hi.mono.functor
  have hcompat : ∀ ⦃p₁ p₂ : P⦄,
      (∃ q : {b : B // b ≠ ⊥}, q ≤ toNonzeroRegularOpen p₁ ∧ q ≤ toNonzeroRegularOpen p₂) →
        ∃ r : P, r ≤ p₁ ∧ r ≤ p₂ :=
    fun _ _ h ↦ hi.compat.mp h
  have hdense : ∀ q : {b : B // b ≠ ⊥}, ∃ p : P, toNonzeroRegularOpen p ≤ q :=
    fun q ↦ let ⟨_, hle, p, hp⟩ := hi.dense_range q; ⟨p, hp.trans_le hle⟩
  have hBeil := hi.mono.hasBeilinsonProperty_dense hcompat hdense
  have _ : F.Full :=
    { map_surjective := fun {p q} f ↦
        ⟨homOfLE
          ((Forcing.forall_toRegularOpen_le_imp_iff_isSeparative.mpr
            ‹Forcing.IsSeparative P›) q p f.le), rfl⟩ }
  have _ : F.IsCoverDense (doubleNegationTopology {b : B // b ≠ ⊥}) :=
    hBeil.isCoverDense F _
  obtain ⟨_, ⟨e₁⟩⟩ := comparisonLemma F (doubleNegationTopology {b : B // b ≠ ⊥})
  have hind : F.inducedTopology (doubleNegationTopology {b : B // b ≠ ⊥}) =
      doubleNegationTopology P :=
    hi.mono.inducedTopology_dense_eq_dense hcompat hdense
  have e₁' : Sheaf (doubleNegationTopology P) (Type w) ≌
      Sheaf (doubleNegationTopology {b : B // b ≠ ⊥}) (Type w) :=
    hind ▸ e₁
  exact ⟨B, inferInstance, ⟨e₁'.trans (sheavesNegationAndSup B)⟩⟩

/-- Concrete intended-domain witness for `hugoMichelTheorem2` on Example 1.2's forcing poset
`(ℕ, ≥, 0)` (`NatDualForcing`, which is non-separative yet satisfies `Sh_{¬¬}(P) ≃ Sh_{⋁}(B)`).
-/
noncomputable def sheafDenseNatDualEquivSupRegularOpen :
    Sheaf (doubleNegationTopology NatDualForcing) (Type 0) ≌
      Sheaf (GrothendieckTopology.supTopology (TopologicalRegularOpen NatDualForcing)) (Type 0) :=
  sheafDensePosetEquivSupRegularOpen NatDualForcing

end MainEquiv

end Papers.arxiv_2605_26896
