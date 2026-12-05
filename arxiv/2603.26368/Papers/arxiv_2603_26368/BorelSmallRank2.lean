module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26368.BorelSingletonReduction
public import PaperLib.RepresentationTheory.CharacterTable.Constituents
import Mathlib.CategoryTheory.Preadditive.Schur
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.Table
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.RepresentationTheory.Induction.LinearCharacter
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Small-Rank Helpers and Functor Morphing Classification for $B_2(\mathbb{F}_q)$ (`n = 2`)

Reusable small-rank automorphism/Clifford-theory infrastructure and the `n = 2` classification of
Section 5.2 (lines 788–791) of Ehud Meir, *The Image of Functor Morphing* (`arXiv:2603.26368v1`)
under standard Lean axioms:
1. Representation transport and induction helpers: `simpleClasses_congr_mulEquiv`,
   `simpleClasses_congr_mulEquiv_repr_iso`, `simpleClasses_congr_mulEquiv_symm_repr_iso`,
   `simpleClasses_subsingleton`, `simple_indFDRep_ofLinearCharacter_of_stab_le`,
   `classOf_indFDRep_ofLinearCharacter_eq`, and `not_trivial_action_indFDRep_ofLinearCharacter`.
2. Interval-biproduct automorphism blocks and small-rank groups: `biprodElem`, `biprodScalar`,
   `singleIntervalAutMulEquiv`, `singleInterval_simple_equiv`, `disjointTwoIntervalAutMulEquiv`,
   and `triTwoIntervalAutMulEquiv`.
3. **Case `n = 2` (lines 790–791)**: `n2_no_singleton_classification`, `n2_F01_no_singletons`,
   `n2_F01_all_simple_isFunctorMorphing`, `n2_F01_simple_equiv`, and
   `n2_zero_singleton_union_equiv`.

## Source correspondence
* `arXiv:2603.26368v1`, Section 5.2 (`The groups B_n(𝔽_q)`, lines 788–791).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject MonoidalCategory

universe u v

/-! ### 1. Representation transport, induction, and interval-biproduct block helpers -/

section SmallRankHelpers

/-- Transport of simple isomorphism classes along a group isomorphism `e : G ≃* H`. -/
noncomputable def simpleClasses_congr_mulEquiv (K : Type v) [Field K] {G H : Type*}
    [Monoid G] [Monoid H] (e : G ≃* H) :
    TauCeti.SimpleClasses (FDRep K H) ≃ TauCeti.SimpleClasses (FDRep K G) :=
  TauCeti.SimpleClasses.equiv (Action.resEquiv (FGModuleCat K) e)

theorem simpleClasses_congr_mulEquiv_repr_iso (K : Type v) [Field K] {G H : Type*}
    [Monoid G] [Monoid H] (e : G ≃* H) (S : TauCeti.SimpleClasses (FDRep K H)) :
    Nonempty ((simpleClasses_congr_mulEquiv K e S).repr ≅
      (Action.res (FGModuleCat K) e.toMonoidHom).obj S.repr) :=
  ⟨TauCeti.SimpleClasses.equivApplyReprIso (Action.resEquiv (FGModuleCat K) e) S⟩

theorem simpleClasses_congr_mulEquiv_symm_repr_iso (K : Type v) [Field K] {G H : Type*}
    [Monoid G] [Monoid H] (e : G ≃* H) (S : TauCeti.SimpleClasses (FDRep K G)) :
    Nonempty (((simpleClasses_congr_mulEquiv K e).symm S).repr ≅
      (Action.res (FGModuleCat K) e.symm.toMonoidHom).obj S.repr) := by
  let T := (simpleClasses_congr_mulEquiv K e).symm S
  have h1 : simpleClasses_congr_mulEquiv K e T = S :=
    (simpleClasses_congr_mulEquiv K e).apply_symm_apply S
  obtain ⟨iso1⟩ := simpleClasses_congr_mulEquiv_repr_iso K e T
  let iso2 : S.repr ≅ (Action.res (FGModuleCat K) e.toMonoidHom).obj T.repr :=
    eqToIso (congrArg TauCeti.SimpleClasses.repr h1.symm) ≪≫ iso1
  have hid : (Action.res (FGModuleCat K) e.symm.toMonoidHom).obj
      ((Action.res (FGModuleCat K) e.toMonoidHom).obj T.repr) = T.repr := by
    change (Action.res (FGModuleCat K) e.toMonoidHom ⋙
      Action.res (FGModuleCat K) e.symm.toMonoidHom).obj T.repr = T.repr
    rw [← MonoidHom.actionRes_comp, show e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id H
      from MonoidHom.ext fun x ↦ e.apply_symm_apply x, MonoidHom.actionRes_id]
    rfl
  exact ⟨eqToIso hid.symm ≪≫
    (Action.res (FGModuleCat K) e.symm.toMonoidHom).mapIso iso2.symm⟩

/-- Every simple representation of a subsingleton finite group is isomorphic to the trivial
representation, so `SimpleClasses (FDRep K G)` is subsingleton. -/
theorem simpleClasses_subsingleton (K : Type v) [Field K] [CharZero K]
    {G : Type*} [Group G] [Finite G] [Subsingleton G] :
    Subsingleton (TauCeti.SimpleClasses (FDRep K G)) := by
  refine ⟨fun S₁ S₂ ↦ ?_⟩
  have heq1 : ∀ S : TauCeti.SimpleClasses (FDRep K G),
      S = TauCeti.SimpleClasses.classOf (𝟙_ (FDRep K G)) := fun S ↦ by
    have htriv : ∀ g : G, S.repr.ρ g = LinearMap.id := fun g ↦ by
      rw [Subsingleton.elim g 1, map_one, Module.End.one_eq_id]
    have hnt : Nontrivial S.repr := (FDRep.isIrreducible_of_simple S.repr).nontrivial
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : S.repr)
    let L : Subrepresentation S.repr.ρ :=
      { toSubmodule := Submodule.span K {v₀}
        apply_mem_toSubmodule := fun g _ hx ↦ by rw [htriv g, LinearMap.id_apply]; exact hx }
    have hLbot : L ≠ ⊥ := fun hbot ↦ hv₀ <| by
      have hvL : v₀ ∈ L.toSubmodule := Submodule.subset_span (Set.mem_singleton v₀)
      rwa [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hvL
    have hLtop : L = ⊤ :=
      ((FDRep.isIrreducible_of_simple S.repr).eq_bot_or_eq_top L).resolve_left hLbot
    have hfin1 : Module.finrank K S.repr = 1 := by
      have htop : (⊤ : Submodule K S.repr) = Submodule.span K {v₀} := by
        simpa [L] using congrArg Subrepresentation.toSubmodule hLtop.symm
      rw [← finrank_top K S.repr, htop]
      exact finrank_span_singleton hv₀
    have hchar : S.repr.character = (𝟙_ (FDRep K G)).character := funext fun g ↦ by
      change LinearMap.trace K S.repr (S.repr.ρ g) = (𝟙_ (FDRep K G)).character g
      rw [htriv g, LinearMap.trace_id, hfin1, Nat.cast_one, FDRep.char_tensorUnit, Pi.one_apply]
    obtain ⟨e⟩ := FDRep.nonempty_iso_of_character_eq S.repr (𝟙_ (FDRep K G)) hchar
    rw [← TauCeti.SimpleClasses.classOf_repr S,
      TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact ⟨e⟩
  exact (heq1 S₁).trans (heq1 S₂).symm

/-- Subsingleton of automorphisms of the empty interval biproduct (`l = 0`). -/
theorem aut_intervalBiprod_zero_subsingleton (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ) :
    Subsingleton (Aut (intervalBiprod Fq n (Fin.elim0 : Fin 0 → Fin n) Fin.elim0
      (fun t ↦ Fin.elim0 t))) :=
  ⟨fun _ _ ↦ Aut.ext <| Iso.ext <| intervalBiprod_hom_ext' fun t ↦ Fin.elim0 t⟩

/-- Every simple representation of `Aut 0` arises by functor morphing. -/
theorem isFunctorMorphing_intervalBiprod_zero (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    (U : FDRep K (Aut (intervalBiprod Fq n (Fin.elim0 : Fin 0 → Fin n) Fin.elim0
      (fun t ↦ Fin.elim0 t)))) [Simple U] :
    IsFunctorMorphing K (borelMod Fq n)
      (intervalBiprod Fq n (Fin.elim0 : Fin 0 → Fin n) Fin.elim0 (fun t ↦ Fin.elim0 t)) U := by
  rw [proposition_5_5_rep_criterion_nontrivial _ (fun x ↦ Fin.elim0 x)
    (fun x ↦ Fin.elim0 x) U]
  intro i; exact Fin.elim0 i

/-- Elementary matrix-block endomorphism `π_i ≫ intervalHom h c ≫ ι_j` of `intervalBiprod`. -/
noncomputable def biprodElem {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} {hab : ∀ t : Fin l, a t ≤ b t} {i j : Fin l}
    (h : a i ≤ a j ∧ a j ≤ b i ∧ b i ≤ b j) (c : Fq) :
    intervalBiprod Fq n a b hab ⟶ intervalBiprod Fq n a b hab :=
  intervalBiprodπ Fq a b hab i ≫ intervalHom Fq n (hab i) (hab j) h c ≫
    intervalBiprodι Fq a b hab j

/-- Scalar coordinate extracted from `(i, j)` matrix block `ι_i ≫ η ≫ π_j` of `intervalBiprod`. -/
noncomputable def biprodScalar {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} {hab : ∀ t : Fin l, a t ≤ b t} {i j : Fin l}
    (h : a i ≤ a j ∧ a j ≤ b i ∧ b i ≤ b j)
    (η : intervalBiprod Fq n a b hab ⟶ intervalBiprod Fq n a b hab) : Fq :=
  (intervalHomEquiv Fq n (hab i) (hab j) h).symm
    (intervalBiprodι Fq a b hab i ≫ η ≫ intervalBiprodπ Fq a b hab j)

@[simp] theorem biprodElem_zero {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} {hab : ∀ t : Fin l, a t ≤ b t} {i j : Fin l}
    (h : a i ≤ a j ∧ a j ≤ b i ∧ b i ≤ b j) :
    biprodElem (Fq := Fq) (hab := hab) h 0 = 0 := by
  dsimp only [biprodElem]
  rw [intervalHom_zero, zero_comp, comp_zero]

@[simp] theorem biprodElem_add {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} {hab : ∀ t : Fin l, a t ≤ b t} {i j : Fin l}
    (h : a i ≤ a j ∧ a j ≤ b i ∧ b i ≤ b j) (c₁ c₂ : Fq) :
    biprodElem (Fq := Fq) (hab := hab) h (c₁ + c₂) =
      biprodElem (Fq := Fq) (hab := hab) h c₁ + biprodElem (Fq := Fq) (hab := hab) h c₂ := by
  dsimp only [biprodElem]
  rw [intervalHom_add, Preadditive.add_comp, Preadditive.comp_add]

theorem biprodElem_comp_of_ne {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} {hab : ∀ t : Fin l, a t ≤ b t} {i₁ j₁ i₂ j₂ : Fin l}
    (h₁ : a i₁ ≤ a j₁ ∧ a j₁ ≤ b i₁ ∧ b i₁ ≤ b j₁)
    (h₂ : a i₂ ≤ a j₂ ∧ a j₂ ≤ b i₂ ∧ b i₂ ≤ b j₂)
    (hne : j₁ ≠ i₂) (c₁ c₂ : Fq) :
    biprodElem (Fq := Fq) (hab := hab) h₁ c₁ ≫ biprodElem (Fq := Fq) (hab := hab) h₂ c₂ = 0 := by
  dsimp only [biprodElem]
  simp only [Category.assoc]
  rw [← Category.assoc (intervalBiprodι Fq a b hab j₁), intervalBiprodι_π_ne Fq a b hab hne,
    zero_comp, comp_zero, comp_zero]

theorem biprodElem_comp_eq {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} {hab : ∀ t : Fin l, a t ≤ b t} {i₁ j₁ j₂ : Fin l}
    (h₁ : a i₁ ≤ a j₁ ∧ a j₁ ≤ b i₁ ∧ b i₁ ≤ b j₁)
    (h₂ : a j₁ ≤ a j₂ ∧ a j₂ ≤ b j₁ ∧ b j₁ ≤ b j₂)
    (h₁₂ : a i₁ ≤ a j₂ ∧ a j₂ ≤ b i₁ ∧ b i₁ ≤ b j₂) (c₁ c₂ : Fq) :
    biprodElem (Fq := Fq) (hab := hab) h₁ c₁ ≫ biprodElem (Fq := Fq) (hab := hab) h₂ c₂ =
      biprodElem (Fq := Fq) (hab := hab) h₁₂ (c₁ * c₂) := by
  dsimp only [biprodElem]
  simp only [Category.assoc]
  rw [← Category.assoc (intervalBiprodι Fq a b hab j₁), intervalBiprodι_π_self, Category.id_comp,
    ← Category.assoc _ (intervalHom _ _ _ _ _ c₂), intervalHom_comp_eq_of_mem _ _ _ h₁ h₂ h₁₂]

theorem biprodElem_comp_zero_of_not {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} {hab : ∀ t : Fin l, a t ≤ b t} {i₁ j₁ j₂ : Fin l}
    (h₁ : a i₁ ≤ a j₁ ∧ a j₁ ≤ b i₁ ∧ b i₁ ≤ b j₁)
    (h₂ : a j₁ ≤ a j₂ ∧ a j₂ ≤ b j₁ ∧ b j₁ ≤ b j₂)
    (hnot : ¬ (a i₁ ≤ a j₂ ∧ a j₂ ≤ b i₁ ∧ b i₁ ≤ b j₂)) (c₁ c₂ : Fq) :
    biprodElem (Fq := Fq) (hab := hab) h₁ c₁ ≫ biprodElem (Fq := Fq) (hab := hab) h₂ c₂ = 0 := by
  dsimp only [biprodElem]
  simp only [Category.assoc]
  rw [← Category.assoc (intervalBiprodι Fq a b hab j₁), intervalBiprodι_π_self, Category.id_comp,
    ← Category.assoc _ (intervalHom _ _ _ _ _ c₂),
    intervalHom_comp_eq_zero_of_not _ _ _ _ _ hnot, zero_comp, comp_zero]

theorem ι_biprodElem_π_same {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} {hab : ∀ t : Fin l, a t ≤ b t} {i j : Fin l}
    (h : a i ≤ a j ∧ a j ≤ b i ∧ b i ≤ b j) (c : Fq) :
    intervalBiprodι Fq a b hab i ≫ biprodElem (Fq := Fq) (hab := hab) h c ≫
        intervalBiprodπ Fq a b hab j =
      intervalHom Fq n (hab i) (hab j) h c := by
  dsimp only [biprodElem]
  rw [Category.assoc, Category.assoc, intervalBiprodι_π_self, Category.comp_id,
    ← Category.assoc, intervalBiprodι_π_self, Category.id_comp]

theorem ι_biprodElem_π_ne_left {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} {hab : ∀ t : Fin l, a t ≤ b t} {i j r s : Fin l}
    (h : a i ≤ a j ∧ a j ≤ b i ∧ b i ≤ b j) (hri : r ≠ i) (c : Fq) :
    intervalBiprodι Fq a b hab r ≫ biprodElem (Fq := Fq) (hab := hab) h c ≫
      intervalBiprodπ Fq a b hab s = 0 := by
  dsimp only [biprodElem]
  rw [← Category.assoc, ← Category.assoc, intervalBiprodι_π_ne Fq a b hab hri, zero_comp,
    zero_comp]

theorem ι_biprodElem_π_ne_right {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} {hab : ∀ t : Fin l, a t ≤ b t} {i j r s : Fin l}
    (h : a i ≤ a j ∧ a j ≤ b i ∧ b i ≤ b j) (hjs : j ≠ s) (c : Fq) :
    intervalBiprodι Fq a b hab r ≫ biprodElem (Fq := Fq) (hab := hab) h c ≫
      intervalBiprodπ Fq a b hab s = 0 := by
  dsimp only [biprodElem]
  rw [Category.assoc, Category.assoc, intervalBiprodι_π_ne Fq a b hab hjs, comp_zero, comp_zero,
    comp_zero]

theorem intervalHom_eq_biprodScalar {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} {hab : ∀ t : Fin l, a t ≤ b t} {i j : Fin l}
    (h : a i ≤ a j ∧ a j ≤ b i ∧ b i ≤ b j)
    (η : intervalBiprod Fq n a b hab ⟶ intervalBiprod Fq n a b hab) :
    intervalHom Fq n (hab i) (hab j) h (biprodScalar h η) =
      intervalBiprodι Fq a b hab i ≫ η ≫ intervalBiprodπ Fq a b hab j := by
  dsimp only [biprodScalar]
  rw [← intervalHomEquiv_apply]
  exact (intervalHomEquiv Fq n (hab i) (hab j) h).apply_symm_apply _

theorem biprodScalar_intervalHom {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} {hab : ∀ t : Fin l, a t ≤ b t} {i j : Fin l}
    (h : a i ≤ a j ∧ a j ≤ b i ∧ b i ≤ b j)
    {η : intervalBiprod Fq n a b hab ⟶ intervalBiprod Fq n a b hab} {c : Fq}
    (hEq : intervalBiprodι Fq a b hab i ≫ η ≫ intervalBiprodπ Fq a b hab j =
      intervalHom Fq n (hab i) (hab j) h c) :
    biprodScalar h η = c := by
  dsimp only [biprodScalar]
  rw [hEq, ← intervalHomEquiv_apply, AddEquiv.symm_apply_apply]

/-- Automorphism group of a single interval functor `intervalBiprod Fq n a b hab` (`l = 1`):
`Aut (F_{a 0, b 0}) ≃* Fqˣ`. -/
noncomputable def singleIntervalAutMulEquiv (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    (a b : Fin 1 → Fin n) (hab : ∀ t : Fin 1, a t ≤ b t) :
    Aut (intervalBiprod Fq n a b hab) ≃* Fqˣ :=
  let iso1 : intervalBiprod Fq n a b hab ≅ intervalFunctor Fq n (a 0) (b 0) (hab 0) :=
    { hom := intervalBiprodπ Fq a b hab 0
      inv := intervalBiprodι Fq a b hab 0
      hom_inv_id := by
        rw [← intervalBiprod_total Fq a b hab, Fin.sum_univ_one]
      inv_hom_id := intervalBiprodι_π_self Fq a b hab 0 }
  let eAut : Aut (intervalBiprod Fq n a b hab) ≃*
      Aut (intervalFunctor Fq n (a 0) (b 0) (hab 0)) :=
    { toFun := fun φ ↦ Aut.of (iso1.symm.trans (φ.asIso.trans iso1))
      invFun := fun ψ ↦ Aut.of (iso1.trans (ψ.asIso.trans iso1.symm))
      left_inv := fun φ ↦ Aut.ext <| Iso.ext <| by
        change iso1.hom ≫ (iso1.inv ≫ φ.asIso.hom ≫ iso1.hom) ≫ iso1.inv = φ.asIso.hom
        rw [← Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      right_inv := fun ψ ↦ Aut.ext <| Iso.ext <| by
        change iso1.inv ≫ (iso1.hom ≫ ψ.asIso.hom ≫ iso1.inv) ≫ iso1.hom = ψ.asIso.hom
        rw [← Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
      map_mul' := fun φ₁ φ₂ ↦ Aut.ext <| Iso.ext <| by
        change iso1.inv ≫ (φ₂.asIso.hom ≫ φ₁.asIso.hom) ≫ iso1.hom =
          (iso1.inv ≫ φ₂.asIso.hom ≫ iso1.hom) ≫ (iso1.inv ≫ φ₁.asIso.hom ≫ iso1.hom)
        simp only [Category.assoc, Iso.hom_inv_id_assoc] }
  eAut.trans (intervalAutMulEquiv Fq n (hab 0))

/-- For a non-singleton interval (`a 0 < b 0`), every simple representation of
`Aut (F_{a 0, b 0})` arises by functor morphing, yielding
`{ U // IsFunctorMorphing ... U.repr } ≃ SimpleClasses (FDRep K Fqˣ)`. -/
noncomputable def singleInterval_simple_equiv (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    (a b : Fin 1 → Fin n) (hab : ∀ t : Fin 1, a t ≤ b t) (hlt : a 0 < b 0)
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    { U : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq n a b hab))) //
      IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a b hab) U.repr } ≃
      TauCeti.SimpleClasses (FDRep K Fqˣ) :=
  let hAll (U : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq n a b hab)))) :
      IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a b hab) U.repr := by
    rw [proposition_5_5_rep_criterion_nontrivial hab (fun _ _ _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ ↦ Subsingleton.elim _ _) U.repr]
    intro i j hbj
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    exact absurd hbj.symm (ne_of_lt hlt)
  (Equiv.subtypeUnivEquiv hAll).trans
    (simpleClasses_congr_mulEquiv K (singleIntervalAutMulEquiv Fq n a b hab)).symm

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Automorphism group of two mutually Hom-orthogonal intervals `F_{a₀,b₀} ⊕ F_{a₁,b₁}` (`l = 2`):
`Aut (F_{a₀,b₀} ⊕ F_{a₁,b₁}) ≃* Fqˣ × Fqˣ`. -/
noncomputable def disjointTwoIntervalAutMulEquiv (Fq : Type u) [Field Fq] [Finite Fq] {n : ℕ}
    (a b : Fin 2 → Fin n) (hab : ∀ t : Fin 2, a t ≤ b t)
    (hnot01 : ¬ (a 0 ≤ a 1 ∧ a 1 ≤ b 0 ∧ b 0 ≤ b 1))
    (hnot10 : ¬ (a 1 ≤ a 0 ∧ a 0 ≤ b 1 ∧ b 1 ≤ b 0)) :
    Aut (intervalBiprod Fq n a b hab) ≃* Fqˣ × Fqˣ := by
  let F := intervalBiprod Fq n a b hab
  let h00 : a 0 ≤ a 0 ∧ a 0 ≤ b 0 ∧ b 0 ≤ b 0 := ⟨le_rfl, hab 0, le_rfl⟩
  let h11 : a 1 ≤ a 1 ∧ a 1 ≤ b 1 ∧ b 1 ≤ b 1 := ⟨le_rfl, hab 1, le_rfl⟩
  let c₀ (η : F ⟶ F) : Fq := biprodScalar h00 η
  let c₁ (η : F ⟶ F) : Fq := biprodScalar h11 η
  have hη_off01 (η : F ⟶ F) :
      intervalBiprodι Fq a b hab 0 ≫ η ≫ intervalBiprodπ Fq a b hab 1 = 0 :=
    @Subsingleton.elim _ (intervalHom_subsingleton_of_not Fq n (hab 0) (hab 1) hnot01) _ 0
  have hη_off10 (η : F ⟶ F) :
      intervalBiprodι Fq a b hab 1 ≫ η ≫ intervalBiprodπ Fq a b hab 0 = 0 :=
    @Subsingleton.elim _ (intervalHom_subsingleton_of_not Fq n (hab 1) (hab 0) hnot10) _ 0
  let mkHom (u₀ u₁ : Fq) : F ⟶ F :=
    biprodElem h00 u₀ + biprodElem h11 u₁
  have hmkHom_comp (u₀ u₁ v₀ v₁ : Fq) :
      mkHom u₀ u₁ ≫ mkHom v₀ v₁ = mkHom (u₀ * v₀) (u₁ * v₁) := by
    dsimp only [mkHom]
    simp only [Preadditive.comp_add, Preadditive.add_comp]
    rw [biprodElem_comp_eq h00 h00 h00,
      biprodElem_comp_of_ne h00 h11 (by decide),
      biprodElem_comp_of_ne h11 h00 (by decide),
      biprodElem_comp_eq h11 h11 h11, add_zero, zero_add]
  have hmkHom_one : mkHom 1 1 = 𝟙 F := by
    simp only [mkHom, biprodElem, intervalHom_one_self, Category.id_comp]
    rw [← intervalBiprod_total Fq a b hab, Fin.sum_univ_two]
  have hc_mk (u₀ u₁ : Fq) : c₀ (mkHom u₀ u₁) = u₀ ∧ c₁ (mkHom u₀ u₁) = u₁ := by
    refine ⟨biprodScalar_intervalHom h00 ?_, biprodScalar_intervalHom h11 ?_⟩
    · simp only [mkHom, Preadditive.comp_add, Preadditive.add_comp]
      rw [ι_biprodElem_π_same h00, ι_biprodElem_π_ne_left h11 (by decide), add_zero]
    · simp only [mkHom, Preadditive.comp_add, Preadditive.add_comp]
      rw [ι_biprodElem_π_ne_left h00 (by decide), ι_biprodElem_π_same h11, zero_add]
  have hmk_eq (η : F ⟶ F) : mkHom (c₀ η) (c₁ η) = η := by
    apply intervalBiprod_hom_ext'; intro i
    apply intervalBiprod_hom_ext; intro j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · simp only [mkHom, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      rw [ι_biprodElem_π_same h00, ι_biprodElem_π_ne_left h11 (by decide), add_zero]
      exact intervalHom_eq_biprodScalar h00 η
    · simp only [mkHom, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      rw [ι_biprodElem_π_ne_right h00 (by decide), ι_biprodElem_π_ne_left h11 (by decide),
        add_zero, hη_off01 η]
    · simp only [mkHom, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      rw [ι_biprodElem_π_ne_left h00 (by decide), ι_biprodElem_π_ne_right h11 (by decide),
        add_zero, hη_off10 η]
    · simp only [mkHom, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      rw [ι_biprodElem_π_ne_left h00 (by decide), ι_biprodElem_π_same h11, zero_add]
      exact intervalHom_eq_biprodScalar h11 η
  have hcomp_eq (η₁ η₂ : F ⟶ F) :
      c₀ (η₂ ≫ η₁) = c₀ η₁ * c₀ η₂ ∧ c₁ (η₂ ≫ η₁) = c₁ η₁ * c₁ η₂ := by
    have heq : η₂ ≫ η₁ = mkHom (c₀ η₁ * c₀ η₂) (c₁ η₁ * c₁ η₂) := by
      conv_lhs => rw [← hmk_eq η₁, ← hmk_eq η₂, hmkHom_comp, mul_comm (c₀ η₂), mul_comm (c₁ η₂)]
    rw [heq]
    exact hc_mk _ _
  have hid_eq : c₀ (𝟙 F) = 1 ∧ c₁ (𝟙 F) = 1 := by
    rw [← hmkHom_one]
    exact hc_mk 1 1
  refine
    { toFun := fun φ ↦
        (⟨c₀ φ.asIso.hom, c₀ φ.asIso.inv,
            by rw [← (hcomp_eq φ.asIso.hom φ.asIso.inv).1, φ.asIso.inv_hom_id, hid_eq.1],
            by rw [← (hcomp_eq φ.asIso.inv φ.asIso.hom).1, φ.asIso.hom_inv_id, hid_eq.1]⟩,
         ⟨c₁ φ.asIso.hom, c₁ φ.asIso.inv,
            by rw [← (hcomp_eq φ.asIso.hom φ.asIso.inv).2, φ.asIso.inv_hom_id, hid_eq.2],
            by rw [← (hcomp_eq φ.asIso.inv φ.asIso.hom).2, φ.asIso.hom_inv_id, hid_eq.2]⟩)
      invFun := fun ⟨u₀, u₁⟩ ↦ Aut.of
        { hom := mkHom u₀.1 u₁.1
          inv := mkHom u₀⁻¹.1 u₁⁻¹.1
          hom_inv_id := by rw [hmkHom_comp, u₀.mul_inv, u₁.mul_inv, hmkHom_one]
          inv_hom_id := by rw [hmkHom_comp, u₀.inv_mul, u₁.inv_mul, hmkHom_one] }
      left_inv := fun φ ↦ Aut.ext <| Iso.ext <| hmk_eq φ.asIso.hom
      right_inv := fun ⟨u₀, u₁⟩ ↦ Prod.ext
        (Units.ext (hc_mk u₀.1 u₁.1).1) (Units.ext (hc_mk u₀.1 u₁.1).2)
      map_mul' := fun φ₁ φ₂ ↦ Prod.ext
        (Units.ext (hcomp_eq φ₁.asIso.hom φ₂.asIso.hom).1)
        (Units.ext (hcomp_eq φ₁.asIso.hom φ₂.asIso.hom).2) }

private def upper2Mat {Fq : Type u} [Zero Fq] (d x c : Fq) : Matrix (Fin 2) (Fin 2) Fq :=
  Matrix.of (fun i j ↦ match i, j with
    | 0, 0 => d
    | 0, 1 => x
    | 1, 0 => 0
    | 1, 1 => c)

/-- Automorphism group of two upper-triangular intervals `F_{a₀,b₀} ⊕ F_{a₁,b₁}` (`l = 2` with
`Hom(F₀, F₁) ≃ Fq` and `Hom(F₁, F₀) = 0`):
`Aut (F_{a₀,b₀} ⊕ F_{a₁,b₁}) ≃* TauCeti.upperTriangularGroup (Fin 2) Fq`. -/
noncomputable def triTwoIntervalAutMulEquiv (Fq : Type u) [Field Fq] [Finite Fq] {n : ℕ}
    (a b : Fin 2 → Fin n) (hab : ∀ t : Fin 2, a t ≤ b t)
    (h01 : a 0 ≤ a 1 ∧ a 1 ≤ b 0 ∧ b 0 ≤ b 1)
    (hnot10 : ¬ (a 1 ≤ a 0 ∧ a 0 ≤ b 1 ∧ b 1 ≤ b 0)) :
    Aut (intervalBiprod Fq n a b hab) ≃* TauCeti.upperTriangularGroup (Fin 2) Fq := by
  let F := intervalBiprod Fq n a b hab
  let h00 : a 0 ≤ a 0 ∧ a 0 ≤ b 0 ∧ b 0 ≤ b 0 := ⟨le_rfl, hab 0, le_rfl⟩
  let h11 : a 1 ≤ a 1 ∧ a 1 ≤ b 1 ∧ b 1 ≤ b 1 := ⟨le_rfl, hab 1, le_rfl⟩
  let d₀ (η : F ⟶ F) : Fq := biprodScalar h00 η
  let d₁ (η : F ⟶ F) : Fq := biprodScalar h11 η
  let x₀₁ (η : F ⟶ F) : Fq := biprodScalar h01 η
  have hη_off10 (η : F ⟶ F) :
      intervalBiprodι Fq a b hab 1 ≫ η ≫ intervalBiprodπ Fq a b hab 0 = 0 :=
    @Subsingleton.elim _ (intervalHom_subsingleton_of_not Fq n (hab 1) (hab 0) hnot10) _ 0
  let mat (η : F ⟶ F) : Matrix (Fin 2) (Fin 2) Fq := upper2Mat (d₁ η) (x₀₁ η) (d₀ η)
  let mkHom (d x c : Fq) : F ⟶ F :=
    biprodElem h11 d + biprodElem h01 x + biprodElem h00 c
  have hmkHom_comp (d₁' x₁ c₁ d₂ x₂ c₂ : Fq) :
      mkHom d₂ x₂ c₂ ≫ mkHom d₁' x₁ c₁ =
        mkHom (d₁' * d₂) (d₁' * x₂ + x₁ * c₂) (c₁ * c₂) := by
    dsimp only [mkHom]
    simp only [Preadditive.comp_add, Preadditive.add_comp]
    rw [biprodElem_comp_eq h11 h11 h11,
      biprodElem_comp_of_ne h11 h01 (by decide),
      biprodElem_comp_of_ne h11 h00 (by decide),
      biprodElem_comp_eq h01 h11 h01,
      biprodElem_comp_of_ne h01 h01 (by decide),
      biprodElem_comp_of_ne h01 h00 (by decide),
      biprodElem_comp_of_ne h00 h11 (by decide),
      biprodElem_comp_eq h00 h01 h01,
      biprodElem_comp_eq h00 h00 h00]
    simp only [zero_add, add_zero, add_assoc]
    rw [mul_comm d₂ d₁', mul_comm x₂ d₁', mul_comm c₂ x₁, mul_comm c₂ c₁]
    have hadd : biprodElem (Fq := Fq) (hab := hab) h01 (d₁' * x₂) +
        (biprodElem (Fq := Fq) (hab := hab) h01 (x₁ * c₂) +
          biprodElem (Fq := Fq) (hab := hab) h00 (c₁ * c₂)) =
        biprodElem (Fq := Fq) (hab := hab) h01 (d₁' * x₂ + x₁ * c₂) +
          biprodElem (Fq := Fq) (hab := hab) h00 (c₁ * c₂) := by
      rw [← add_assoc, ← biprodElem_add]
    exact congrArg (biprodElem (Fq := Fq) (hab := hab) h11 (d₁' * d₂) + ·) hadd
  have hmkHom_one : mkHom 1 0 1 = 𝟙 F := by
    dsimp only [mkHom]
    rw [biprodElem_zero, add_zero]
    simp only [biprodElem, intervalHom_one_self, Category.id_comp]
    rw [← intervalBiprod_total Fq a b hab, Fin.sum_univ_two, add_comm]
  have hscalar_mk (d x c : Fq) :
      d₁ (mkHom d x c) = d ∧ x₀₁ (mkHom d x c) = x ∧ d₀ (mkHom d x c) = c := by
    refine ⟨biprodScalar_intervalHom h11 ?_, biprodScalar_intervalHom h01 ?_,
      biprodScalar_intervalHom h00 ?_⟩
    · simp only [mkHom, Preadditive.comp_add, Preadditive.add_comp]
      rw [ι_biprodElem_π_same h11, ι_biprodElem_π_ne_left h01 (by decide),
        ι_biprodElem_π_ne_left h00 (by decide), add_zero, add_zero]
    · simp only [mkHom, Preadditive.comp_add, Preadditive.add_comp]
      rw [ι_biprodElem_π_ne_left h11 (by decide), ι_biprodElem_π_same h01,
        ι_biprodElem_π_ne_right h00 (by decide), zero_add, add_zero]
    · simp only [mkHom, Preadditive.comp_add, Preadditive.add_comp]
      rw [ι_biprodElem_π_ne_left h11 (by decide), ι_biprodElem_π_ne_right h01 (by decide),
        ι_biprodElem_π_same h00, zero_add, zero_add]
  have hmk_eq (η : F ⟶ F) : mkHom (d₁ η) (x₀₁ η) (d₀ η) = η := by
    apply intervalBiprod_hom_ext'; intro i
    apply intervalBiprod_hom_ext; intro j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · simp only [mkHom, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      rw [ι_biprodElem_π_ne_left h11 (by decide), ι_biprodElem_π_ne_right h01 (by decide),
        ι_biprodElem_π_same h00, zero_add, zero_add]
      exact intervalHom_eq_biprodScalar h00 η
    · simp only [mkHom, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      rw [ι_biprodElem_π_ne_left h11 (by decide), ι_biprodElem_π_same h01,
        ι_biprodElem_π_ne_right h00 (by decide), zero_add, add_zero]
      exact intervalHom_eq_biprodScalar h01 η
    · simp only [mkHom, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      rw [ι_biprodElem_π_ne_right h11 (by decide), ι_biprodElem_π_ne_left h01 (by decide),
        ι_biprodElem_π_ne_left h00 (by decide), add_zero, add_zero, hη_off10 η]
    · simp only [mkHom, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      rw [ι_biprodElem_π_same h11, ι_biprodElem_π_ne_left h01 (by decide),
        ι_biprodElem_π_ne_left h00 (by decide), add_zero, add_zero]
      exact intervalHom_eq_biprodScalar h11 η
  have hmat_comp (η₁ η₂ : F ⟶ F) : mat (η₂ ≫ η₁) = mat η₁ * mat η₂ := by
    have heq : η₂ ≫ η₁ = mkHom (d₁ η₁ * d₁ η₂) (d₁ η₁ * x₀₁ η₂ + x₀₁ η₁ * d₀ η₂)
        (d₀ η₁ * d₀ η₂) := by
      conv_lhs => rw [← hmk_eq η₁, ← hmk_eq η₂, hmkHom_comp]
    have hs := heq ▸ hscalar_mk (d₁ η₁ * d₁ η₂) (d₁ η₁ * x₀₁ η₂ + x₀₁ η₁ * d₀ η₂) (d₀ η₁ * d₀ η₂)
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [mat, upper2Mat, Matrix.mul_apply, Fin.sum_univ_two, hs.1, hs.2.1, hs.2.2]
  have hmat_id : mat (𝟙 F) = 1 := by
    have hs := hmkHom_one.symm ▸ hscalar_mk 1 0 1
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [mat, upper2Mat, hs.1, hs.2.1, hs.2.2]
  refine
    { toFun := fun φ ↦
        ⟨⟨mat φ.asIso.hom, mat φ.asIso.inv,
            by rw [← hmat_comp, φ.asIso.inv_hom_id, hmat_id],
            by rw [← hmat_comp, φ.asIso.hom_inv_id, hmat_id]⟩,
          TauCeti.UpperTriangularGroup.mem_iff.mpr fun i j hij ↦ by
            have hij0 : i = 1 ∧ j = 0 := by
              fin_cases i <;> fin_cases j <;>
                first | exact absurd hij (by decide) | exact ⟨rfl, rfl⟩
            rw [hij0.1, hij0.2]; rfl⟩
      invFun := fun B ↦ Aut.of
        { hom := mkHom (B.1.1 0 0) (B.1.1 0 1) (B.1.1 1 1)
          inv := mkHom (B⁻¹.1.1 0 0) (B⁻¹.1.1 0 1) (B⁻¹.1.1 1 1)
          hom_inv_id := by
            have hmul : (B⁻¹).1.1 * B.1.1 = 1 := by
              change (B⁻¹ * B).1.1 = (1 : TauCeti.upperTriangularGroup (Fin 2) Fq).1.1
              rw [inv_mul_cancel]
            have hB10 : B.1.1 1 0 = 0 :=
              TauCeti.UpperTriangularGroup.isUpperTriangular B (by decide : (0 : Fin 2) < 1)
            have hBi10 : (B⁻¹).1.1 1 0 = 0 :=
              TauCeti.UpperTriangularGroup.isUpperTriangular B⁻¹ (by decide : (0 : Fin 2) < 1)
            have h00 : (B⁻¹).1.1 0 0 * B.1.1 0 0 = 1 := by
              have h := congrFun (congrFun hmul 0) 0
              rw [Matrix.mul_apply, Fin.sum_univ_two, hB10, mul_zero, add_zero] at h
              exact h
            have h11 : (B⁻¹).1.1 1 1 * B.1.1 1 1 = 1 := by
              have h := congrFun (congrFun hmul 1) 1
              rw [Matrix.mul_apply, Fin.sum_univ_two, hBi10, zero_mul, zero_add] at h
              exact h
            have h01 : (B⁻¹).1.1 0 0 * B.1.1 0 1 + (B⁻¹).1.1 0 1 * B.1.1 1 1 = 0 := by
              have h := congrFun (congrFun hmul 0) 1
              rw [Matrix.mul_apply, Fin.sum_univ_two] at h
              exact h
            rw [hmkHom_comp, h00, h01, h11, hmkHom_one]
          inv_hom_id := by
            have hmul : B.1.1 * (B⁻¹).1.1 = 1 := by
              change (B * B⁻¹).1.1 = (1 : TauCeti.upperTriangularGroup (Fin 2) Fq).1.1
              rw [mul_inv_cancel]
            have hB10 : B.1.1 1 0 = 0 :=
              TauCeti.UpperTriangularGroup.isUpperTriangular B (by decide : (0 : Fin 2) < 1)
            have hBi10 : (B⁻¹).1.1 1 0 = 0 :=
              TauCeti.UpperTriangularGroup.isUpperTriangular B⁻¹ (by decide : (0 : Fin 2) < 1)
            have h00 : B.1.1 0 0 * (B⁻¹).1.1 0 0 = 1 := by
              have h := congrFun (congrFun hmul 0) 0
              rw [Matrix.mul_apply, Fin.sum_univ_two, hBi10, mul_zero, add_zero] at h
              exact h
            have h11 : B.1.1 1 1 * (B⁻¹).1.1 1 1 = 1 := by
              have h := congrFun (congrFun hmul 1) 1
              rw [Matrix.mul_apply, Fin.sum_univ_two, hB10, zero_mul, zero_add] at h
              exact h
            have h01 : B.1.1 0 0 * (B⁻¹).1.1 0 1 + B.1.1 0 1 * (B⁻¹).1.1 1 1 = 0 := by
              have h := congrFun (congrFun hmul 0) 1
              rw [Matrix.mul_apply, Fin.sum_univ_two] at h
              exact h
            rw [hmkHom_comp, h00, h01, h11, hmkHom_one] }
      left_inv := fun φ ↦ Aut.ext <| Iso.ext <| hmk_eq φ.asIso.hom
      right_inv := fun B ↦ Subtype.ext <| Units.ext <| by
        change mat (mkHom (B.1.1 0 0) (B.1.1 0 1) (B.1.1 1 1)) = B.1.1
        have hs := hscalar_mk (B.1.1 0 0) (B.1.1 0 1) (B.1.1 1 1)
        have hB10 : B.1.1 1 0 = 0 :=
          TauCeti.UpperTriangularGroup.isUpperTriangular B (by decide : (0 : Fin 2) < 1)
        ext i j
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp [mat, upper2Mat, hs.1, hs.2.1, hs.2.2, hB10]
      map_mul' := fun φ₁ φ₂ ↦ Subtype.ext <| Units.ext <| hmat_comp φ₁.asIso.hom φ₂.asIso.hom }

theorem triTwoIntervalAutMulEquiv_apply_00 {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    (a b : Fin 2 → Fin n) (hab : ∀ t : Fin 2, a t ≤ b t)
    (h01 : a 0 ≤ a 1 ∧ a 1 ≤ b 0 ∧ b 0 ≤ b 1)
    (hnot10 : ¬ (a 1 ≤ a 0 ∧ a 0 ≤ b 1 ∧ b 1 ≤ b 0))
    (φ : Aut (intervalBiprod Fq n a b hab)) :
    (triTwoIntervalAutMulEquiv Fq a b hab h01 hnot10 φ).1.1 0 0 =
      biprodScalar ⟨le_rfl, hab 1, le_rfl⟩ φ.asIso.hom := by
  rfl

theorem triTwoIntervalAutMulEquiv_apply_01 {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    (a b : Fin 2 → Fin n) (hab : ∀ t : Fin 2, a t ≤ b t)
    (h01 : a 0 ≤ a 1 ∧ a 1 ≤ b 0 ∧ b 0 ≤ b 1)
    (hnot10 : ¬ (a 1 ≤ a 0 ∧ a 0 ≤ b 1 ∧ b 1 ≤ b 0))
    (φ : Aut (intervalBiprod Fq n a b hab)) :
    (triTwoIntervalAutMulEquiv Fq a b hab h01 hnot10 φ).1.1 0 1 =
      biprodScalar h01 φ.asIso.hom := by
  rfl

theorem triTwoIntervalAutMulEquiv_apply_11 {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    (a b : Fin 2 → Fin n) (hab : ∀ t : Fin 2, a t ≤ b t)
    (h01 : a 0 ≤ a 1 ∧ a 1 ≤ b 0 ∧ b 0 ≤ b 1)
    (hnot10 : ¬ (a 1 ≤ a 0 ∧ a 0 ≤ b 1 ∧ b 1 ≤ b 0))
    (φ : Aut (intervalBiprod Fq n a b hab)) :
    (triTwoIntervalAutMulEquiv Fq a b hab h01 hnot10 φ).1.1 1 1 =
      biprodScalar ⟨le_rfl, hab 0, le_rfl⟩ φ.asIso.hom := by
  rfl

/-- Every linear character on a normal subgroup `H ⊴ G` whose inertia stabilizer equals `H` induces
a `Simple` `FDRep K G`. -/
theorem simple_indFDRep_ofLinearCharacter_of_stab_le {K : Type v} [Field K] [CharZero K]
    [IsAlgClosed K] {G : Type u} [Group G] [Finite G] {H : Subgroup G} [H.Normal]
    (lam : H →* Kˣ) (hstab : ∀ g : G, TauCeti.conjLinearChar g lam = lam → g ∈ H) :
    Simple (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) lam)) := by
  let _ := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (ne_of_gt Nat.card_pos))
  have hmem := (TauCeti.indFDRep_ofLinearCharacter_mem_irreducibleCharacters_iff lam).mpr hstab
  obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq K hmem
  have heq : (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) lam)).character =
      (FDRep.of (TauCeti.irreducibleRepresentation K i)).character := by
    rw [hi.symm, FDRep.character_of, TauCeti.character_irreducibleRepresentation]
  obtain ⟨e⟩ := FDRep.nonempty_iso_of_character_eq _ _ heq
  have : Simple (FDRep.of (TauCeti.irreducibleRepresentation K i)) :=
    @FDRep.simple_of_isIrreducible _ _ _ _ (FDRep.of (TauCeti.irreducibleRepresentation K i))
      (inferInstance : (TauCeti.irreducibleRepresentation K i).IsIrreducible)
  exact Simple.of_iso e

/-- If a simple `G`-representation `U` contains a nonzero `H`-eigenvector of character `lam`, then
`classOf (indFDRep (ofLinearCharacter lam)) = classOf U`. -/
theorem classOf_indFDRep_ofLinearCharacter_eq {K : Type v} [Field K]
    {G : Type u} [Group G] [Finite G] {H : Subgroup G} (lam : H →* Kˣ)
    (U : FDRep K G) [Simple U]
    [Simple (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) lam))]
    {v : U} (hv0 : v ≠ 0) (hv : ∀ h : H, U.ρ h v = (lam h : K) • v) :
    TauCeti.SimpleClasses.classOf (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) lam)) =
      TauCeti.SimpleClasses.classOf U := by
  have hf₀ : ∃ f₀ : FDRep.ofLinearCharacter (k := K) lam ⟶ Subgroup.resFDRep H U, f₀ ≠ 0 := by
    rw [FDRep.ofLinearCharacter_def]
    let l : FDRep.of (Representation.ofLinearCharacter (k := K) lam) →ₗ[K]
        Subgroup.resFDRep H U :=
      LinearMap.toSpanSingleton K U v
    let f₀ : FDRep.of (Representation.ofLinearCharacter (k := K) lam) ⟶ Subgroup.resFDRep H U :=
      fdRepOfLinearMap l fun h c ↦ by
        change (LinearMap.toSpanSingleton K U v)
            ((Representation.ofLinearCharacter (k := K) lam) h c) =
          U.ρ h ((LinearMap.toSpanSingleton K U v) c)
        rw [Representation.ofLinearCharacter_apply, LinearMap.toSpanSingleton_apply,
          LinearMap.toSpanSingleton_apply, map_smul, hv h, smul_smul, mul_comm c (lam h : K)]
    refine ⟨f₀, fun h0 ↦ hv0 ?_⟩
    have h1 := congrArg (fun f ↦ fdRepHomLinearMap f (1 : K)) h0
    rw [fdRepHomLinearMap_zero, LinearMap.zero_apply] at h1
    dsimp only [f₀] at h1
    rw [fdRepHomLinearMap_fdRepOfLinearMap] at h1
    change (LinearMap.toSpanSingleton K U v) (1 : K) = 0 at h1
    rwa [LinearMap.toSpanSingleton_apply, one_smul] at h1
  obtain ⟨f₀, hf₀_ne⟩ := hf₀
  let φ : TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) lam) ⟶ U :=
    (FDRep.indResFDRepHomEquiv (FDRep.ofLinearCharacter (k := K) lam) U).symm f₀
  have hφ_ne : φ ≠ 0 := fun h0 ↦ hf₀_ne <| by
    have h := congrArg (FDRep.indResFDRepHomEquiv (FDRep.ofLinearCharacter (k := K) lam) U) h0
    dsimp only [φ] at h
    rw [LinearEquiv.apply_symm_apply, map_zero] at h
    exact h
  have : IsIso φ := isIso_of_hom_simple hφ_ne
  exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨asIso φ⟩

/-- If `γ ∈ H` satisfies `lam γ ≠ 1`, then `γ` acts nontrivially on
`indFDRep (ofLinearCharacter lam)`. -/
theorem not_trivial_action_indFDRep_ofLinearCharacter {K : Type v} [Field K]
    {G : Type u} [Group G] [Finite G] {H : Subgroup G} (lam : H →* Kˣ)
    {γ : G} (hγ : γ ∈ H) (hlam : lam ⟨γ, hγ⟩ ≠ 1) :
    ¬ ∀ v : TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) lam),
        (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) lam)).ρ γ v = v := by
  let W := TauCeti.indFDRep (FDRep.ofLinearCharacter (k := K) lam)
  let f₁ : FDRep.ofLinearCharacter (k := K) lam ⟶ Subgroup.resFDRep H W :=
    FDRep.indResFDRepHomEquiv (FDRep.ofLinearCharacter (k := K) lam) W (𝟙 W)
  have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ by
    have h1 : (𝟙 W : W ⟶ W) = 0 :=
      (FDRep.indResFDRepHomEquiv (FDRep.ofLinearCharacter (k := K) lam) W).injective
        (h0.trans (map_zero _).symm)
    have hfin : 0 < Module.finrank K W := by
      rw [TauCeti.finrank_indFDRep_ofLinearCharacter]
      exact Subgroup.index_pos
    have : Nontrivial W := Module.finrank_pos_iff.mp hfin
    obtain ⟨x, hx⟩ := exists_ne (0 : W)
    have h2 := congrArg (fun ψ : W ⟶ W ↦ fdRepHomLinearMap ψ x) h1
    rw [fdRepHomLinearMap_id, LinearMap.id_apply, fdRepHomLinearMap_zero, LinearMap.zero_apply]
      at h2
    exact hx h2
  have hres : ∃ w : W, w ≠ 0 ∧ W.ρ γ w = (lam ⟨γ, hγ⟩ : K) • w := by
    let f₂ : FDRep.of (Representation.ofLinearCharacter (k := K) lam) ⟶ Subgroup.resFDRep H W :=
      eqToHom (FDRep.ofLinearCharacter_def (k := K) lam).symm ≫ f₁
    have hf₂_ne : f₂ ≠ 0 := fun h0 ↦ hf₁_ne <| by
      have h := congrArg (eqToHom (FDRep.ofLinearCharacter_def (k := K) lam) ≫ ·) h0
      simpa [f₂] using h
    let w : W := fdRepHomLinearMap f₂ (1 : K)
    have hw0 : w ≠ 0 := fun hw ↦ hf₂_ne <| fdRep_hom_ext <| LinearMap.ext fun c ↦ by
      have hc : c = c • (1 : K) := by simp
      rw [fdRepHomLinearMap_zero, LinearMap.zero_apply, hc, map_smul]
      change c • w = 0
      rw [hw, smul_zero]
    refine ⟨w, hw0, ?_⟩
    have hcomm := (fdRepHomLinearMap_comm f₂ ⟨γ, hγ⟩ (1 : K)).symm
    rw [show (FDRep.of (Representation.ofLinearCharacter (k := K) lam)).ρ ⟨γ, hγ⟩ (1 : K) =
        (lam ⟨γ, hγ⟩ : K) • (1 : K) by
      change (Representation.ofLinearCharacter (k := K) lam ⟨γ, hγ⟩) 1 = _
      rw [Representation.ofLinearCharacter_apply, mul_one, smul_eq_mul, mul_one], map_smul] at hcomm
    exact hcomm
  obtain ⟨w, hw0, hgw⟩ := hres
  intro htriv
  have h1 := htriv w
  rw [hgw] at h1
  have h2 : ((lam ⟨γ, hγ⟩ : K) - 1) • w = 0 := by rw [sub_smul, h1, one_smul, sub_self]
  exact hlam (Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hw0)))

/-- Action of a group element preserves nonzeroness in any representation. -/
theorem fdRep_ρ_ne_zero {K : Type v} [Field K] {G : Type*} [Group G]
    (X : FDRep K G) (g : G) {v : X} (hv : v ≠ 0) : X.ρ g v ≠ 0 := fun h0 ↦ hv <| by
  have h := congrArg (X.ρ g⁻¹) h0
  have hid : X.ρ g⁻¹ (X.ρ g v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    rfl
  rwa [hid, map_zero] at h

/-- Nontriviality of a group element's action transfers across `simpleClasses_congr_mulEquiv`
and `SimpleClasses.classOf`. -/
theorem not_trivial_action_congr_classOf {K : Type v} [Field K]
    {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (W : FDRep K H) [Simple W] {γ : G} {w : H} (hγ : e γ = w)
    (hnt : ¬ ∀ v : W, W.ρ w v = v) :
    ¬ ∀ v : (simpleClasses_congr_mulEquiv K e (TauCeti.SimpleClasses.classOf W)).repr,
      (simpleClasses_congr_mulEquiv K e (TauCeti.SimpleClasses.classOf W)).repr.ρ γ v = v := by
  obtain ⟨iso⟩ := simpleClasses_congr_mulEquiv_repr_iso K e (TauCeti.SimpleClasses.classOf W)
  let isoW := TauCeti.SimpleClasses.classOfReprIso W
  let isoRes : (Action.res (FGModuleCat K) e.toMonoidHom).obj
        (TauCeti.SimpleClasses.classOf W).repr ≅
      (Action.res (FGModuleCat K) e.toMonoidHom).obj W :=
    (Action.res (FGModuleCat K) e.toMonoidHom).mapIso isoW
  let totalIso := iso ≪≫ isoRes
  intro htriv
  apply hnt
  intro v
  let v_res : (Action.res (FGModuleCat K) e.toMonoidHom).obj W := v
  let v' := fdRepHomLinearMap totalIso.inv v_res
  have h0 := htriv v'
  have hcomm := fdRepHomLinearMap_comm totalIso.hom γ v'
  have hid : fdRepHomLinearMap totalIso.hom v' = v_res := by
    dsimp only [v']
    rw [← LinearMap.comp_apply, ← fdRepHomLinearMap_comp, totalIso.inv_hom_id,
      fdRepHomLinearMap_id, LinearMap.id_apply]
  rw [h0, hid] at hcomm
  change v = W.ρ (e γ) v at hcomm
  rw [hγ] at hcomm
  exact hcomm.symm

/-- If `U` is a simple `G`-representation on which a normal subgroup `P` acts nontrivially, then
any `H`-representation `S ≅ Res_{e.symm} U` cannot have a nonzero vector fixed by `e '' P`. -/
theorem false_of_normal_res_fixed {K : Type v} [Field K]
    {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (U : FDRep K G) [Simple U] (S : FDRep K H)
    (isoS : S ≅ (Action.res (FGModuleCat K) e.symm.toMonoidHom).obj U)
    (P : Subgroup G) [P.Normal]
    (hP_crit : ¬ ∀ γ ∈ P, ∀ v : U, U.ρ γ v = v)
    {v₀ : S} (hv₀ : v₀ ≠ 0) (hfix : ∀ γ ∈ P, S.ρ (e γ) v₀ = v₀) : False := by
  let Winv : Subrepresentation U.ρ :=
    { toSubmodule := Representation.invariants (U.ρ.comp P.subtype)
      apply_mem_toSubmodule := fun g v hv ⟨γ, hγ⟩ ↦ by
        have hconj : g⁻¹ * γ * g ∈ P := (inferInstance : P.Normal).conj_mem' γ hγ g
        have heq : γ * g = g * (g⁻¹ * γ * g) := by group
        have hinv := hv ⟨g⁻¹ * γ * g, hconj⟩
        change U.ρ (g⁻¹ * γ * g) v = v at hinv
        change U.ρ γ (U.ρ g v) = U.ρ g v
        rw [← mul_apply_eq_comp, ← map_mul, heq, map_mul, mul_apply_eq_comp, hinv] }
  let U_res := (Action.res (FGModuleCat K) e.symm.toMonoidHom).obj U
  let v₀_res : U_res := fdRepHomLinearMap isoS.hom v₀
  let v₀' : U := v₀_res
  have hv₀' : v₀' ≠ 0 := fun h0 ↦ hv₀ <| by
    have h0_res : v₀_res = 0 := h0
    have h1 := congrArg (fdRepHomLinearMap isoS.inv) h0_res
    have hid : fdRepHomLinearMap isoS.inv v₀_res = v₀ := by
      dsimp only [v₀_res]
      rw [← LinearMap.comp_apply, ← fdRepHomLinearMap_comp, isoS.hom_inv_id,
        fdRepHomLinearMap_id, LinearMap.id_apply]
    rwa [hid, map_zero] at h1
  have hv₀'_mem : v₀' ∈ Winv.toSubmodule := fun ⟨γ, hγ⟩ ↦ by
    have hcomm := fdRepHomLinearMap_comm isoS.hom (e γ) v₀
    change fdRepHomLinearMap isoS.hom (S.ρ (e γ) v₀) = U.ρ (e.symm (e γ)) v₀' at hcomm
    rw [hfix γ hγ, e.symm_apply_apply] at hcomm
    exact hcomm.symm
  have hWbot : Winv ≠ ⊥ := fun hbot ↦ hv₀' <| by
    rwa [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hv₀'_mem
  have hWtop : Winv = ⊤ :=
    ((FDRep.isIrreducible_of_simple U).eq_bot_or_eq_top Winv).resolve_left hWbot
  exact hP_crit fun γ hγ v ↦ by
    have hvW : v ∈ Winv.toSubmodule := by rw [hWtop]; trivial
    exact hvW ⟨γ, hγ⟩

end SmallRankHelpers

/-! ### 2. Case `n = 2` (arXiv:2603.26368v1 lines 790–791) -/

section Rank2

/-- **Classification for `n = 2` (lines 790–791)**: any collection of non-singleton intervals
`a t < b t` in `Fin 2` with injective endpoints is either empty (`l = 0`, functor `0`) or equals
`F_{0,1}` (`l = 1`, `a = 0`, `b = 1`). -/
theorem n2_no_singleton_classification {l : ℕ} (a b : Fin l → Fin 2)
    (hlt : ∀ t : Fin l, a t < b t) (ha : Function.Injective a) (_hb : Function.Injective b) :
    l = 0 ∨ (l = 1 ∧ a = (fun _ ↦ 0) ∧ b = (fun _ ↦ 1)) := by
  have hab (t : Fin l) : a t = 0 ∧ b t = 1 := by
    have h := hlt t
    have ha' : (a t).1 < 2 := (a t).2
    have hb' : (b t).1 < 2 := (b t).2
    have hlt' : (a t).1 < (b t).1 := h
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  rcases l with _ | _ | k
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, funext fun t ↦ (hab t).1, funext fun t ↦ (hab t).2⟩
  · exfalso
    have h01 : a 0 = a 1 := (hab 0).1.trans (hab 1).1.symm
    have heq : (0 : Fin (k + 2)) = 1 := ha h01
    have hval := congrArg Fin.val heq
    simp at hval

/-- No singleton summands can be added to `F_{0,1}` in `Fin 2`. -/
theorem n2_F01_no_singletons :
    IsEmpty { s : Fin 2 // s ∉ Set.range (fun _ : Fin 1 ↦ (0 : Fin 2)) ∧
      s ∉ Set.range (fun _ : Fin 1 ↦ (1 : Fin 2)) } :=
  ⟨fun ⟨s, hs0, hs1⟩ ↦ by
    fin_cases s
    · exact hs0 ⟨0, rfl⟩
    · exact hs1 ⟨0, rfl⟩⟩

/-- Every simple representation of `Aut (F_{0,1})` arises by functor morphing from `B_2(Fq)`. -/
theorem n2_F01_all_simple_isFunctorMorphing (Fq : Type u) [Field Fq] [Finite Fq]
    {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    (U : FDRep K (Aut (intervalBiprod Fq 2 (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)
      (fun _ ↦ by decide)))) [Simple U] :
    IsFunctorMorphing K (borelMod Fq 2)
      (intervalBiprod Fq 2 (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1) (fun _ ↦ by decide)) U := by
  rw [proposition_5_5_rep_criterion_nontrivial _ (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ ↦ Subsingleton.elim _ _) U]
  intro i j hbj
  exact absurd hbj (by decide)

/-- `Irr^{M,fm}(Aut(F_{0,1})) ≃ Irr(Fqˣ)` (`n = 2`, line 790). -/
noncomputable def n2_F01_simple_equiv (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    { U : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq 2
        (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1) (fun _ ↦ by decide)))) //
      IsFunctorMorphing K (borelMod Fq 2)
        (intervalBiprod Fq 2 (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1) (fun _ ↦ by decide))
        U.repr } ≃
      TauCeti.SimpleClasses (FDRep K Fqˣ) :=
  singleInterval_simple_equiv Fq 2 _ _ (fun _ ↦ by decide) (by decide) K

/-- **`n = 2` singleton union around the `0` functor (line 791, cf. `[CMO4]` §6)**:
`⊔_{T ⊆ Fin 2} Irr^{M,fm}(Aut(⨁_{c ∈ T} F_{c,c})) ≃ Irr((Fqˣ)^2)`. -/
noncomputable def n2_zero_singleton_union_equiv (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    (Σ T : SingletonSupport (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0,
      { U : TauCeti.SimpleClasses (FDRep K (Aut (singletonSupportFunctor Fq 2
          Fin.elim0 Fin.elim0 (fun t ↦ Fin.elim0 t) T))) //
        IsFunctorMorphing K (borelMod Fq 2)
          (singletonSupportFunctor Fq 2 Fin.elim0 Fin.elim0 (fun t ↦ Fin.elim0 t) T)
          U.repr }) ≃
      TauCeti.SimpleClasses (FDRep K (Fin 2 → Fqˣ)) := by
  let h0 := corollary_5_7_union_equiv Fq 2
    (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0 (fun t ↦ Fin.elim0 t) K
  let _ : Subsingleton (Aut (intervalBiprod Fq 2 (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0
      (fun t ↦ Fin.elim0 t))) := aut_intervalBiprod_zero_subsingleton Fq 2
  let _ : Subsingleton (TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq 2
      (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0 (fun t ↦ Fin.elim0 t))))) :=
    simpleClasses_subsingleton K
  let _ : Unique (TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq 2
      (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0 (fun t ↦ Fin.elim0 t))))) :=
    { default := TauCeti.SimpleClasses.classOf (𝟙_ (FDRep K _))
      uniq := fun S ↦ Subsingleton.elim S _ }
  let _ : Unique { U' : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq 2
        (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0 (fun t ↦ Fin.elim0 t)))) //
      IsFunctorMorphing K (borelMod Fq 2)
        (intervalBiprod Fq 2 Fin.elim0 Fin.elim0 (fun t ↦ Fin.elim0 t)) U'.repr } :=
    { default := ⟨default, isFunctorMorphing_intervalBiprod_zero Fq 2 _⟩
      uniq := fun ⟨U', _⟩ ↦ Subtype.ext (Subsingleton.elim U' _) }
  let eIdx : { s : Fin 2 // s ∉ Set.range (Fin.elim0 : Fin 0 → Fin 2) ∧
      s ∉ Set.range (Fin.elim0 : Fin 0 → Fin 2) } ≃ Fin 2 :=
    { toFun := Subtype.val
      invFun := fun s ↦ ⟨s, by simp, by simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eGrp : ({ s : Fin 2 // s ∉ Set.range (Fin.elim0 : Fin 0 → Fin 2) ∧
        s ∉ Set.range (Fin.elim0 : Fin 0 → Fin 2) } → Fqˣ) ≃* (Fin 2 → Fqˣ) :=
    { toEquiv := Equiv.piCongrLeft (fun _ ↦ Fqˣ) eIdx
      map_mul' := fun _ _ ↦ rfl }
  exact h0.trans ((Equiv.uniqueProd _ _).trans (simpleClasses_congr_mulEquiv K eGrp.symm))

end Rank2

end Papers.arxiv_2603_26368
