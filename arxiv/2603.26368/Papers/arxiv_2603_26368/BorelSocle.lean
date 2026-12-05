module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Tensor.External
public import Papers.arxiv_2603_26368.BorelDecomposition
public import Papers.arxiv_2603_26368.MainTheorem
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import PaperLib.RepresentationTheory.FDRep.Semisimple
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.Algebra.Group.Conj.Prod
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.LinearCharacter
import TauCeti.RepresentationTheory.Irreducible

/-!
# Borel Interval Biproduct Socle, Presentations, and Lemma 5.2

Infrastructure and first criterion for Section 5.2 (lines 713–721) of Ehud Meir,
*The Image of Functor Morphing* (`arXiv:2603.26368v1`) under standard Lean axioms:
1. Finite-biproduct preservation `homFunctorBiproductIso`, `IsProjectiveCover.biproduct`, and
   `IsMinimalPresentation.biproduct`.
2. Minimal presentation and socle of `intervalBiprod Fq n a b hab`, atom classification
   `eq_borelIntervalSocle_of_isAtom`, and **Lemma 5.2** (`lemma_5_2_multiplicity`,
   `isFunctorMorphing_injective_right`).
3. Finite-field additive-character pigeonhole (`exists_addChar_factor`,
   `exists_addChar_factor_prod`), eigenvector/invariant utilities, and elementary endomorphisms
   `borelElemEnd` for the left-endpoint and parabolic-structure proofs.

## Source correspondence
* `arXiv:2603.26368v1`, Section 5.2 (`The groups B_n(𝔽_q)`, lines 713–721, 731–738).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject MonoidalCategory

universe w u v

/-! ### 1. Finite-biproduct presentations, direct summands, socle, and Lemma 5.2 -/

section FiniteBiproductPresentations

variable {R : Type u} [Ring R] {κ : Type w} [Finite κ]
  (M_fam : κ → ModuleCat.{u} R) [∀ i, Finite (M_fam i)]

/-- Finite-biproduct preservation `homFunctor (⨁ X) ≅ ⨁ (homFunctor ∘ X)`. -/
noncomputable def homFunctorBiproductIso {α : Type*} [Finite α]
    (X : α → AddSpan M_fam) :
    homFunctor M_fam (⨁ X) ≅ ⨁ fun t ↦ homFunctor M_fam (X t) where
  hom := biproduct.lift fun t ↦ homMap M_fam (biproduct.ι X t)
  inv := biproduct.desc fun t ↦ homMap M_fam (biproduct.π X t)
  hom_inv_id := by
    classical
    let _ := Fintype.ofFinite α
    calc (biproduct.lift fun t ↦ homMap M_fam (biproduct.ι X t)) ≫
          (biproduct.desc fun t ↦ homMap M_fam (biproduct.π X t))
        = (biproduct.lift fun t ↦ homMap M_fam (biproduct.ι X t)) ≫
            (∑ t : α, biproduct.π (fun s ↦ homFunctor M_fam (X s)) t ≫
              biproduct.ι (fun s ↦ homFunctor M_fam (X s)) t) ≫
            (biproduct.desc fun t ↦ homMap M_fam (biproduct.π X t)) := by
          rw [biproduct.total, Category.id_comp]
      _ = ∑ t : α, homMap M_fam (biproduct.ι X t) ≫ homMap M_fam (biproduct.π X t) := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [Category.assoc, biproduct.ι_desc]
          rw [← Category.assoc, biproduct.lift_π]
      _ = homMap M_fam (∑ t : α, biproduct.π X t ≫ biproduct.ι X t) := by
          simp_rw [← homMap_comp]
          symm
          induction (Finset.univ : Finset α) using Finset.induction_on with
          | empty => simp [homMap_zero]
          | insert a s ha ih => simp [Finset.sum_insert ha, homMap_add, ih]
      _ = 𝟙 (homFunctor M_fam (⨁ X)) := by rw [biproduct.total, homMap_id]
  inv_hom_id := by
    apply biproduct.hom_ext'; intro s
    apply biproduct.hom_ext; intro t
    simp only [Category.assoc, biproduct.lift_π, Category.comp_id]
    rw [← Category.assoc, biproduct.ι_desc, ← homMap_comp]
    by_cases hst : t = s
    · subst hst; rw [biproduct.ι_π_self, homMap_id, biproduct.ι_π_self]
    · rw [biproduct.ι_π_ne _ hst, homMap_zero, biproduct.ι_π_ne _ (Ne.symm hst)]

@[simp] theorem homFunctorBiproductIso_hom_π {α : Type*} [Finite α]
    (X : α → AddSpan M_fam) (t : α) :
    (homFunctorBiproductIso M_fam X).hom ≫ biproduct.π _ t = homMap M_fam (biproduct.ι X t) :=
  biproduct.lift_π _ t

@[simp] theorem ι_homFunctorBiproductIso_inv {α : Type*} [Finite α]
    (X : α → AddSpan M_fam) (t : α) :
    biproduct.ι _ t ≫ (homFunctorBiproductIso M_fam X).inv = homMap M_fam (biproduct.π X t) :=
  biproduct.ι_desc _ t

variable {M_fam}

private lemma epi_biproduct_map {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
    {α : Type*} [Finite α] {f g : α → C} (p : ∀ t, f t ⟶ g t) [∀ t, Epi (p t)] :
    Epi (biproduct.map p) :=
  ⟨fun {Z} a b hab ↦ by
    apply biproduct.hom_ext'; intro t
    have h := congrArg (biproduct.ι f t ≫ ·) hab
    rw [← Category.assoc, ← Category.assoc, biproduct.ι_map, Category.assoc, Category.assoc] at h
    exact (cancel_epi (p t)).mp h⟩

/-- Finite biproduct of projective covers is a projective cover. -/
theorem IsProjectiveCover.biproduct {α : Type*} [Finite α] {X : α → AddSpan M_fam}
    {F : α → AddFunctorCat M_fam} {p : ∀ t, homFunctor M_fam (X t) ⟶ F t}
    (hp : ∀ t, IsProjectiveCover (p t)) :
    IsProjectiveCover ((homFunctorBiproductIso M_fam X).hom ≫ biproduct.map p) := by
  classical
  let _ := Fintype.ofFinite α
  have hp' (t : α) := (isProjectiveCover_def (p t)).mp (hp t)
  have hEpi : ∀ t, Epi (p t) := fun t ↦ (hp' t).1
  have : Epi (biproduct.map p) := epi_biproduct_map p
  let pAll := (homFunctorBiproductIso M_fam X).hom ≫ biproduct.map p
  have hP (t : α) : homMap M_fam (biproduct.ι X t) ≫ p t = pAll ≫ biproduct.π F t := by
    rw [← homFunctorBiproductIso_hom_π M_fam X t]
    dsimp only [pAll]; rw [Category.assoc, Category.assoc, biproduct.map_π]
  rw [isProjectiveCover_iff_jacobsonRadical]
  refine ⟨inferInstance, fun ψ hψ0 ↦ ?_⟩
  have hRad (s : α) : biproduct.ι X s ≫ ψ ∈ TauCeti.jacobsonRadical (X s) (⨁ X) := by
    rw [TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right]; intro g
    refine (hp' s).2 (𝟙 (X s) - (biproduct.ι X s ≫ ψ) ≫ g) ?_
    have hz : homMap M_fam ((biproduct.ι X s ≫ ψ) ≫ g) ≫ p s = 0 := by
      rw [homMap_comp, homMap_comp, Category.assoc, Category.assoc, hP s,
        ← Category.assoc (homMap M_fam ψ), hψ0, zero_comp, comp_zero]
    rw [homMap_sub, homMap_id, Preadditive.sub_comp, Category.id_comp, hz, sub_zero]
  rw [show ψ = ∑ s : α, biproduct.π X s ≫ (biproduct.ι X s ≫ ψ) by
    conv_lhs => rw [← Category.id_comp ψ, ← biproduct.total, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [Category.assoc]]
  exact sum_mem fun s _ ↦ TauCeti.comp_mem_jacobsonRadical_left _ (hRad s)

/-- Finite biproduct of minimal presentations is a minimal presentation. -/
theorem IsMinimalPresentation.biproduct {α : Type*} [Finite α] {X Y : α → AddSpan M_fam}
    {F : α → AddFunctorCat M_fam} {f : ∀ t, X t ⟶ Y t}
    {p : ∀ t, homFunctor M_fam (X t) ⟶ F t}
    (hMin : ∀ t, IsMinimalPresentation (f t) (p t)) :
    IsMinimalPresentation (biproduct.map f)
      ((homFunctorBiproductIso M_fam X).hom ≫ biproduct.map p) := by
  classical
  let _ := Fintype.ofFinite α
  have hMin' (t : α) := (isMinimalPresentation_def (f t) (p t)).mp (hMin t)
  have hPres' (t : α) := (isPresentation_def (f t) (p t)).mp (hMin' t).1
  let pAll := (homFunctorBiproductIso M_fam X).hom ≫ biproduct.map p
  have hpCov : IsProjectiveCover pAll := IsProjectiveCover.biproduct fun t ↦ (hMin' t).2.1
  have : Epi pAll := ((isProjectiveCover_def pAll).mp hpCov).1
  have hP (t : α) : homMap M_fam (biproduct.ι X t) ≫ p t = pAll ≫ biproduct.π F t := by
    rw [← homFunctorBiproductIso_hom_π M_fam X t]
    dsimp only [pAll]; rw [Category.assoc, Category.assoc, biproduct.map_π]
  rw [isMinimalPresentation_def]
  refine ⟨(isPresentation_def _ _).mpr ⟨inferInstance, fun N φ ↦ ?_⟩, hpCov, fun ψ hψ ↦ ?_⟩
  · have hzero : pAll.hom.app N φ = 0 ↔ ∀ t, (p t).hom.app N (biproduct.ι X t ≫ φ) = 0 := by
      refine ⟨fun h0 t ↦ ?_, fun ht ↦ ?_⟩
      · have ht' : (p t).hom.app N (biproduct.ι X t ≫ φ) =
            (biproduct.π F t).hom.app N (pAll.hom.app N φ) :=
          congrArg (fun η : homFunctor M_fam (⨁ X) ⟶ F t ↦ η.hom.app N φ) (hP t)
        rw [ht', h0, map_zero]
      · let w := pAll.hom.app N φ
        have hcomp (t : α) : (biproduct.π F t).hom.app N w = 0 := by
          change (pAll ≫ biproduct.π F t).hom.app N φ = 0; rw [← hP t]; exact ht t
        have htot := congrArg (fun η : ⨁ F ⟶ ⨁ F ↦ η.hom.app N w) (biproduct.total (f := F)).symm
        rw [AddFunctorCat.hom_id_app_apply, hom_sum_app_apply] at htot
        change w = 0
        rw [htot]
        exact Finset.sum_eq_zero fun t _ ↦ by
          rw [AddFunctorCat.hom_comp_app_apply, hcomp t, map_zero]
    rw [hzero]
    simp_rw [(hPres' _).2 N _]
    refine ⟨fun h ↦ ⟨biproduct.desc fun t ↦ (h t).choose, by
        apply biproduct.hom_ext'; intro t
        rw [← Category.assoc, biproduct.ι_map, Category.assoc, biproduct.ι_desc]
        exact (h t).choose_spec⟩,
      fun ⟨ρ, hρ⟩ t ↦ ⟨biproduct.ι Y t ≫ ρ, by
        rw [← Category.assoc, ← biproduct.ι_map, Category.assoc, hρ]⟩⟩
  · let δ := 𝟙 (⨁ Y) - ψ
    have hδ0 : biproduct.map f ≫ δ = 0 := by simp [δ, Preadditive.comp_sub, hψ]
    have hRad (t : α) : biproduct.ι Y t ≫ δ ∈ TauCeti.jacobsonRadical (Y t) (⨁ Y) := by
      rw [TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right]; intro g
      refine (hMin' t).2.2 (𝟙 (Y t) - (biproduct.ι Y t ≫ δ) ≫ g) ?_
      have hf : f t ≫ (biproduct.ι Y t ≫ δ) = 0 := by
        rw [← Category.assoc, ← biproduct.ι_map, Category.assoc, hδ0, comp_zero]
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hf, zero_comp, sub_zero]
    have hδRad : δ ∈ TauCeti.jacobsonRadical (⨁ Y) (⨁ Y) := by
      rw [show δ = ∑ t : α, biproduct.π Y t ≫ (biproduct.ι Y t ≫ δ) by
        conv_lhs => rw [← Category.id_comp δ, ← biproduct.total, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [Category.assoc]]
      exact sum_mem fun t _ ↦ TauCeti.comp_mem_jacobsonRadical_left _ (hRad t)
    simpa [δ] using (TauCeti.mem_jacobsonRadical_iff_isIso_id_sub_comp_right.mp hδRad) (𝟙 _)

end FiniteBiproductPresentations

section Lemma52AndSocle

private lemma intervalBiprod_eq (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ) {l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) :
    intervalBiprod Fq n a b hab =
      ⨁ fun t : Fin l ↦ intervalFunctor Fq n (a t) (b t) (hab t) :=
  intervalBiprod_def Fq n a b hab

/-- Inclusion of summand `t` into `intervalBiprod Fq n a b hab`. -/
noncomputable def intervalBiprodι (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) (t : Fin l) :
    intervalFunctor Fq n (a t) (b t) (hab t) ⟶ intervalBiprod Fq n a b hab :=
  biproduct.ι (fun s : Fin l ↦ intervalFunctor Fq n (a s) (b s) (hab s)) t ≫
    eqToHom (intervalBiprod_eq Fq n a b hab).symm

/-- Projection from `intervalBiprod Fq n a b hab` onto summand `t`. -/
noncomputable def intervalBiprodπ (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) (t : Fin l) :
    intervalBiprod Fq n a b hab ⟶ intervalFunctor Fq n (a t) (b t) (hab t) :=
  eqToHom (intervalBiprod_eq Fq n a b hab) ≫
    biproduct.π (fun s : Fin l ↦ intervalFunctor Fq n (a s) (b s) (hab s)) t

@[simp] theorem intervalBiprodι_π_self (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) (t : Fin l) :
    intervalBiprodι Fq a b hab t ≫ intervalBiprodπ Fq a b hab t =
      𝟙 (intervalFunctor Fq n (a t) (b t) (hab t)) := by
  dsimp only [intervalBiprodι, intervalBiprodπ]
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, biproduct.ι_π_self]

theorem intervalBiprodι_π_ne (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) {s t : Fin l} (hst : s ≠ t) :
    intervalBiprodι Fq a b hab s ≫ intervalBiprodπ Fq a b hab t = 0 := by
  dsimp only [intervalBiprodι, intervalBiprodπ]
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, biproduct.ι_π_ne _ hst]

theorem intervalBiprod_total (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) :
    ∑ t : Fin l, intervalBiprodπ Fq a b hab t ≫ intervalBiprodι Fq a b hab t =
      𝟙 (intervalBiprod Fq n a b hab) := by
  have hsum : (∑ t : Fin l, intervalBiprodπ Fq a b hab t ≫ intervalBiprodι Fq a b hab t) =
      eqToHom (intervalBiprod_eq Fq n a b hab) ≫
        (∑ t : Fin l, biproduct.π (fun s : Fin l ↦ intervalFunctor Fq n (a s) (b s) (hab s)) t ≫
          biproduct.ι (fun s : Fin l ↦ intervalFunctor Fq n (a s) (b s) (hab s)) t) ≫
        eqToHom (intervalBiprod_eq Fq n a b hab).symm := by
    simp only [intervalBiprodπ, intervalBiprodι, Preadditive.comp_sum, Preadditive.sum_comp,
      Category.assoc]
  rw [hsum, biproduct.total, Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem intervalBiprod_hom_ext {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} {hab : ∀ t : Fin l, a t ≤ b t} {G : BorelFunctorCat Fq n}
    {f g : G ⟶ intervalBiprod Fq n a b hab}
    (h : ∀ t : Fin l, f ≫ intervalBiprodπ Fq a b hab t = g ≫ intervalBiprodπ Fq a b hab t) :
    f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← intervalBiprod_total Fq a b hab,
    Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [← Category.assoc, h t, Category.assoc]

theorem intervalBiprod_hom_ext' {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} {hab : ∀ t : Fin l, a t ≤ b t} {G : BorelFunctorCat Fq n}
    {f g : intervalBiprod Fq n a b hab ⟶ G}
    (h : ∀ t : Fin l, intervalBiprodι Fq a b hab t ≫ f = intervalBiprodι Fq a b hab t ≫ g) :
    f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← intervalBiprod_total Fq a b hab,
    Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [Category.assoc, h t, ← Category.assoc]

instance instMonoIntervalBiprodι (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) (t : Fin l) :
    Mono (intervalBiprodι Fq a b hab t) :=
  ⟨fun {Z} f g h ↦ by
    have h' := congrArg (· ≫ intervalBiprodπ Fq a b hab t) h
    simpa [Category.assoc] using h'⟩

private lemma mult_biproduct_fin {R : Type u} [Ring R] {κ : Type w} [Finite κ]
    (M_fam : κ → ModuleCat.{u} R) [∀ i, Finite (M_fam i)] (hIndec : ∀ i, Indecomposable (M_fam i))
    (hNonIso : Pairwise fun i j ↦ IsEmpty (M_fam i ≅ M_fam j))
    {m : ℕ} (X : Fin m → AddSpan M_fam) (k : κ) :
    (⨁ X).mult k = ∑ t : Fin m, (X t).mult k := by
  induction m with
  | zero =>
    have hZ1 : IsZero (⨁ X) := TauCeti.isZero_biproduct_of_isEmpty X
    have hZ2 : IsZero (AddSpan.ofMult M_fam (fun _ ↦ 0)) :=
      (IsZero.iff_id_eq_zero _).mpr <| AddSpan.hom_ext <| LinearMap.ext fun _ ↦
        funext fun _ ↦ funext fun r ↦ Fin.elim0 (by simpa using r)
    have heq : (⨁ X) = AddSpan.ofMult M_fam (fun _ ↦ 0) :=
      (nonempty_iso_iff_eq (M_fam := M_fam) hIndec hNonIso).mp
        ⟨hZ1.iso hZ2⟩
    simp [heq]
  | succ m ih =>
    let X' : Option (Fin m) → AddSpan M_fam := fun o ↦ Option.elim o (X 0) (fun t ↦ X t.succ)
    let eIdx : Fin (m + 1) ≃ Option (Fin m) :=
      { toFun := Fin.cases none some
        invFun := fun o ↦ Option.elim o 0 Fin.succ
        left_inv := fun j ↦ by cases j using Fin.cases <;> rfl
        right_inv := fun o ↦ by cases o <;> rfl }
    have eSplit : (X 0).add (⨁ fun t : Fin m ↦ X t.succ) ≅ ⨁ X :=
      (biprodAddIso (X 0) _).symm ≪≫ (TauCeti.biproductOptionIso X').symm ≪≫
        biproduct.whiskerEquiv eIdx.symm (fun o ↦ eqToIso (by cases o <;> rfl))
    have heq := (nonempty_iso_iff_eq (M_fam := M_fam) hIndec hNonIso).mp ⟨eSplit⟩
    rw [← heq]
    change (X 0).mult k + (⨁ fun t : Fin m ↦ X t.succ).mult k = ∑ t : Fin (m + 1), (X t).mult k
    rw [ih, Fin.sum_univ_succ]

/-- Krull–Schmidt additivity of multiplicities over arbitrary finite biproducts. -/
theorem addSpan_biproduct_mult {R : Type u} [Ring R] {κ : Type w} [Finite κ]
    (M_fam : κ → ModuleCat.{u} R) [∀ i, Finite (M_fam i)] (hIndec : ∀ i, Indecomposable (M_fam i))
    (hNonIso : Pairwise fun i j ↦ IsEmpty (M_fam i ≅ M_fam j))
    {α : Type*} [Fintype α] (X : α → AddSpan M_fam) (k : κ) :
    (⨁ X).mult k = ∑ t : α, (X t).mult k := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  have heq : (⨁ fun t : Fin (Fintype.card α) ↦ X (e t)) = ⨁ X :=
    (nonempty_iso_iff_eq (M_fam := M_fam) hIndec hNonIso).mp
      ⟨biproduct.whiskerEquiv (f := fun t ↦ X (e t)) (g := X) e (fun _ ↦ Iso.refl _)⟩
  rw [← heq, mult_biproduct_fin M_fam hIndec hNonIso]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- Projective-cover morphism for `intervalBiprod Fq n a b hab`. -/
noncomputable def intervalProjBiprod (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {l : ℕ} (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) :
    homFunctor (borelColMod Fq n) (⨁ fun t : Fin l ↦ borelSingle Fq n (b t)) ⟶
      intervalBiprod Fq n a b hab :=
  (homFunctorBiproductIso (borelColMod Fq n) fun t ↦ borelSingle Fq n (b t)).hom ≫
    biproduct.map (fun t : Fin l ↦ intervalProj Fq n (a t) (b t) (hab t)) ≫
    eqToHom (intervalBiprod_eq Fq n a b hab).symm

/-- Minimal presentation of `intervalBiprod Fq n a b hab`. -/
theorem isMinimalPresentation_intervalBiprod (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {l : ℕ} (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) :
    IsMinimalPresentation
      (biproduct.map fun t : Fin l ↦ predHom Fq n (a t) (b t) (hab t))
      (intervalProjBiprod Fq n a b hab) := by
  have hMin := (isMinimalPresentation_def _ _).mp <| IsMinimalPresentation.biproduct fun t ↦
    isMinimalPresentation_intervalFunctor Fq n (a t) (b t) (hab t)
  have hPres := (isPresentation_def _ _).mp hMin.1
  have hCov := (isProjectiveCover_def _).mp hMin.2.1
  let p₀ := (homFunctorBiproductIso (borelColMod Fq n) fun t ↦ borelSingle Fq n (b t)).hom ≫
    biproduct.map (fun t : Fin l ↦ intervalProj Fq n (a t) (b t) (hab t))
  let e := eqToIso (intervalBiprod_eq Fq n a b hab).symm
  have hp : intervalProjBiprod Fq n a b hab = p₀ ≫ e.hom := by
    rw [intervalProjBiprod, Category.assoc]; rfl
  rw [hp, isMinimalPresentation_def]
  have := hPres.1
  refine ⟨(isPresentation_def _ _).mpr ⟨epi_comp _ e.hom, fun N φ ↦ ?_⟩,
    (isProjectiveCover_def _).mpr ⟨epi_comp _ e.hom, fun φ hφ ↦ hCov.2 φ ?_⟩, hMin.2.2⟩
  · have hinj := ((AddFunctorCat.isIso_iff_bijective_app e.hom).mp inferInstance N).1
    have heq : (p₀ ≫ e.hom).hom.app N φ = 0 ↔ p₀.hom.app N φ = 0 := by
      change e.hom.hom.app N (p₀.hom.app N φ) = 0 ↔ p₀.hom.app N φ = 0
      exact ⟨fun h ↦ hinj (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩
    exact heq.trans (hPres.2 N φ)
  · rw [← cancel_mono e.hom, Category.assoc]
    exact hφ

/-- Projective cover object of `intervalBiprod Fq n a b hab`. -/
theorem projCoverObj_intervalBiprod_eq (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {l : ℕ} (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) :
    projCoverObj (borelColMod Fq n) (borelColMod_indecomposable Fq n)
        (intervalBiprod Fq n a b hab) =
      ⨁ fun t : Fin l ↦ borelSingle Fq n (b t) :=
  (nonempty_iso_iff_eq (borelColMod Fq n) (borelColMod_indecomposable Fq n)
    (borelColMod_nonIso Fq n)).mp <|
    (isProjectiveCover_projCover (borelColMod Fq n) (borelColMod_indecomposable Fq n)
      (intervalBiprod Fq n a b hab)).exists_iso
      ((isMinimalPresentation_def _ _).mp
        (isMinimalPresentation_intervalBiprod Fq n a b hab)).2.1

theorem mult_borelSingle_eq_ite {Fq : Type u} [Field Fq] {n : ℕ}
    (j k : Fin n) : (borelSingle Fq n j).mult k = if j = k then 1 else 0 := by
  by_cases h : k = j
  · subst h; simp
  · rw [mult_singleObj_of_ne _ h, ite_eq_right_iff.mpr fun hjk ↦ absurd hjk.symm h]

/-- `⨁_t M_{b_t}` is a direct summand of `borelMod Fq n` iff `b` is injective. -/
theorem isDirectSummand_projCoverObj_intervalBiprod_iff (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {l : ℕ} (b : Fin l → Fin n) :
    IsDirectSummand (⨁ fun t : Fin l ↦ borelSingle Fq n (b t)) (borelMod Fq n) ↔
      Function.Injective b := by
  classical
  rw [isDirectSummand_iff_mult_le (borelColMod Fq n) (borelColMod_indecomposable Fq n)
    (borelColMod_nonIso Fq n)]
  have hmult (k : Fin n) :
      (⨁ fun t : Fin l ↦ borelSingle Fq n (b t)).mult k =
        (Finset.univ.filter fun t : Fin l ↦ b t = k).card := by
    rw [addSpan_biproduct_mult _ (borelColMod_indecomposable Fq n) (borelColMod_nonIso Fq n),
      Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_congr rfl fun t _ ↦ mult_borelSingle_eq_ite (b t) k
  refine ⟨fun hle s t hst ↦ ?_, fun hinj k ↦ ?_⟩
  · have hle' := hle (b s)
    rw [hmult, mult_basicGen] at hle'
    by_contra hne
    have htwo : 2 ≤ (Finset.univ.filter fun r : Fin l ↦ b r = b s).card :=
      Finset.one_lt_card.mpr
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
         t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst.symm⟩, hne⟩
    exact absurd (hle'.trans_lt htwo) (lt_irrefl _)
  · rw [hmult, mult_basicGen]
    exact Finset.card_le_one.mpr fun s hs t ht ↦
      hinj ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm)

theorem isDirectSummand_of_not_subsingleton_topSubrep
    {R : Type u} [Ring R] {κ : Type w} [Finite κ]
    {M_fam : κ → ModuleCat.{u} R} [∀ i, Finite (M_fam i)]
    (hIndec : ∀ i, Indecomposable (M_fam i)) (K : Type v) [Field K] [CharZero K]
    {M X Y : AddSpan M_fam} {F : AddFunctorCat M_fam}
    {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F} (hMin : IsMinimalPresentation f p)
    {V : FDRep K (Aut M)} [Simple V]
    (hns : ¬ Subsingleton (topSubrep K M F ⟶ V)) :
    IsDirectSummand X M := by
  by_contra hNotDS
  have hRed : IsMRedundant M F := (isMRedundant_iff_not_isDirectSummand hIndec hMin M).mpr hNotDS
  have hMinV := (not_subsingleton_hom_topSubrep_iff_minimal (K := K) M F V).mp hns
  obtain ⟨φ, hφne⟩ := @exists_ne _ (not_subsingleton_iff_nontrivial.mp hMinV.1) 0
  apply hφne
  refine linearizeRep_hom_ext fun v ↦ ?_
  obtain ⟨G, hGlt, hvG⟩ := (isMRedundant_def M F).mp hRed v
  have hSub := hMinV.2 G.toFunctor (AddSubfunctor.isStrictSubquotient_toFunctor_of_lt_top hGlt)
  have h0 : linearizeMap K M G.ι ≫ φ = 0 := @Subsingleton.elim _ hSub _ _
  have hv := congrArg (fun η : linearizeRep K G.toFunctor M ⟶ V ↦
    fdRepHomLinearMap η (basisVec K G.toFunctor M ⟨v, hvG⟩)) h0
  have hbm := linearizeMap_basisVec K M G.ι ⟨v, hvG⟩
  rw [fdRepHomLinearMap_comp, LinearMap.comp_apply, hbm, G.ι_app_apply,
    fdRepHomLinearMap_zero, LinearMap.zero_apply] at hv
  rw [fdRepHomLinearMap_zero, LinearMap.zero_apply]
  exact hv

/-- **Lemma 5.2 (multiplicity form, lines 715–717)**: if `U` arises from functor morphing from
`borelMod Fq n`, where `F = ⨁_{i ≤ j} F_{ij}^{x_{ij}}`, then every `x_{ij} ≤ 1` and for each `j`
at most one `i ≤ j` satisfies `x_{ij} = 1`. -/
theorem lemma_5_2_multiplicity (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    (x : { p : Fin n × Fin n // p.1 ≤ p.2 } → ℕ)
    (K : Type v) [Field K] [CharZero K]
    (U : FDRep K (Aut (⨁ fun p : { p : Fin n × Fin n // p.1 ≤ p.2 } ↦
      ⨁ fun _ : Fin (x p) ↦ intervalFunctor Fq n p.1.1 p.1.2 p.2)))
    (hFM : IsFunctorMorphing K (borelMod Fq n) _ U) :
    (∀ p, x p ≤ 1) ∧
      (∀ (j i₁ i₂ : Fin n) (h₁ : i₁ ≤ j) (h₂ : i₂ ≤ j),
        x ⟨(i₁, j), h₁⟩ = 1 → x ⟨(i₂, j), h₂⟩ = 1 → i₁ = i₂) := by
  classical
  let P := { p : Fin n × Fin n // p.1 ≤ p.2 }
  let X := ⨁ fun p : P ↦ ⨁ fun _ : Fin (x p) ↦ borelSingle Fq n p.1.2
  have hMin : IsMinimalPresentation
      (biproduct.map fun p : P ↦ biproduct.map fun _ : Fin (x p) ↦ predHom Fq n p.1.1 p.1.2 p.2)
      ((homFunctorBiproductIso (borelColMod Fq n) _).hom ≫ biproduct.map fun p : P ↦
        (homFunctorBiproductIso (borelColMod Fq n) _).hom ≫
          biproduct.map fun _ : Fin (x p) ↦ intervalProj Fq n p.1.1 p.1.2 p.2) :=
    IsMinimalPresentation.biproduct fun p ↦ IsMinimalPresentation.biproduct fun _ ↦
      isMinimalPresentation_intervalFunctor Fq n p.1.1 p.1.2 p.2
  obtain ⟨V, _, hns, -⟩ := hFM
  have hDS : IsDirectSummand X (borelMod Fq n) :=
    isDirectSummand_of_not_subsingleton_topSubrep (borelColMod_indecomposable Fq n) K hMin hns
  have hle := (isDirectSummand_iff_mult_le (borelColMod Fq n) (borelColMod_indecomposable Fq n)
    (borelColMod_nonIso Fq n) X (borelMod Fq n)).mp hDS
  have hmult (j : Fin n) : X.mult j = ∑ p : P, if p.1.2 = j then x p else 0 := by
    rw [addSpan_biproduct_mult _ (borelColMod_indecomposable Fq n) (borelColMod_nonIso Fq n)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [addSpan_biproduct_mult _ (borelColMod_indecomposable Fq n) (borelColMod_nonIso Fq n)]
    simp only [mult_borelSingle_eq_ite, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  have hsum (j : Fin n) : (∑ p : P, if p.1.2 = j then x p else 0) ≤ 1 := by
    simpa [hmult j] using hle j
  refine ⟨fun p ↦ ?_, fun j i₁ i₂ h₁ h₂ hx₁ hx₂ ↦ ?_⟩
  · have hs := Finset.single_le_sum (f := fun q : P ↦ if q.1.2 = p.1.2 then x q else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
    simp only [↓reduceIte] at hs
    exact hs.trans (hsum p.1.2)
  · by_contra hne
    let p₁ : P := ⟨(i₁, j), h₁⟩
    let p₂ : P := ⟨(i₂, j), h₂⟩
    have hpne : p₁ ≠ p₂ := fun h ↦ hne (congrArg (fun q : P ↦ q.1.1) h)
    have h2 : 2 ≤ ∑ p : P, if p.1.2 = j then x p else 0 := by
      have hpair := Finset.add_le_sum (f := fun p : P ↦ if p.1.2 = j then x p else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p₁) (Finset.mem_univ p₂) hpne
      simp only [p₁, p₂, hx₁, hx₂, ↓reduceIte] at hpair
      exact hpair
    exact absurd (h2.trans (hsum j)) (by omega)

/-- **Lemma 5.2 (endpoint form, lines 715–718)**: if `U` arises by functor morphing on
`intervalBiprod Fq n a b hab`, then `b` is injective. -/
theorem isFunctorMorphing_injective_right {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {l : ℕ} {a b : Fin l → Fin n} {hab : ∀ t : Fin l, a t ≤ b t}
    {K : Type v} [Field K] [CharZero K]
    {U : FDRep K (Aut (intervalBiprod Fq n a b hab))}
    (hFM : IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a b hab) U) :
    Function.Injective b := by
  obtain ⟨V, _, hns, -⟩ := hFM
  exact (isDirectSummand_projCoverObj_intervalBiprod_iff Fq n b).mp
    (isDirectSummand_of_not_subsingleton_topSubrep (borelColMod_indecomposable Fq n) K
      (isMinimalPresentation_intervalBiprod Fq n a b hab) hns)

theorem borel_decomposition_of_injective_right {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {l : ℕ} {b : Fin l → Fin n} (hb : Function.Injective b) :
    ∃ (Z : BorelAddSpan Fq n),
      Nonempty (borelMod Fq n ≅ (⨁ fun t : Fin l ↦ borelSingle Fq n (b t)) ⊞ Z) ∧
      ∀ k : Fin n, Z.mult k = if k ∈ Set.range b then 0 else 1 := by
  classical
  let X := ⨁ fun t : Fin l ↦ borelSingle Fq n (b t)
  have hXle : X.mult ≤ (borelMod Fq n).mult :=
    (isDirectSummand_iff_mult_le (borelColMod Fq n) (borelColMod_indecomposable Fq n)
      (borelColMod_nonIso Fq n) X (borelMod Fq n)).mp
      ((isDirectSummand_projCoverObj_intervalBiprod_iff Fq n b).mpr hb)
  let Z := AddSpan.ofMult (borelColMod Fq n) (fun k ↦ (borelMod Fq n).mult k - X.mult k)
  have hM : X.add Z = borelMod Fq n :=
    AddSpan.ext (funext fun k ↦ Nat.add_sub_of_le (hXle k))
  let eM : borelMod Fq n ≅ X ⊞ Z := (biprodAddIso X Z ≪≫ eqToIso hM).symm
  refine ⟨Z, ⟨eM⟩, fun k ↦ ?_⟩
  have hXmult : X.mult k = if k ∈ Set.range b then 1 else 0 := by
    rw [addSpan_biproduct_mult _ (borelColMod_indecomposable Fq n) (borelColMod_nonIso Fq n)]
    simp_rw [mult_borelSingle_eq_ite]
    split_ifs with h
    · obtain ⟨t₀, rfl⟩ := h
      rw [Finset.sum_eq_single t₀]
      · simp
      · intro t _ ht; exact ite_eq_right_iff.mpr fun heq ↦ absurd (hb heq) ht
      · intro ht; exact absurd (Finset.mem_univ t₀) ht
    · refine Finset.sum_eq_zero fun t _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd ⟨t, heq⟩ h
  rw [AddSpan.mult_ofMult, mult_basicGen, hXmult]; split_ifs <;> rfl

private lemma map_range_eq {R : Type u} [Ring R] {κ : Type w} {M_fam : κ → ModuleCat.{u} R}
    {F₁ F₂ F₃ : AddFunctorCat M_fam} (η₁ : F₁ ⟶ F₂) (η₂ : F₂ ⟶ F₃) :
    AddSubfunctor.map η₂ (AddSubfunctor.range η₁) = AddSubfunctor.range (η₁ ≫ η₂) := by
  ext N z
  simp only [AddSubfunctor.mem_map, AddSubfunctor.mem_range, AddFunctorCat.hom_comp_app_apply]
  exact ⟨fun ⟨_, ⟨x, hx⟩, hxy⟩ ↦ ⟨x, hx ▸ hxy⟩, fun ⟨x, hx⟩ ↦ ⟨_, ⟨x, rfl⟩, hx⟩⟩

private lemma map_socle_le {R : Type u} [Ring R] {κ : Type w} {M_fam : κ → ModuleCat.{u} R}
    {F G : AddFunctorCat M_fam} (e : F ≅ G) :
    AddSubfunctor.map e.hom (socle F) ≤ socle G := by
  rw [socle_eq_sSup_atoms, (AddSubfunctor.gc_map_comap e.hom).l_sSup]
  refine iSup₂_le fun A hA ↦ ?_
  have : Simple A.toFunctor := (AddSubfunctor.isAtom_iff_simple_toFunctor A).mp hA
  have hRange : AddSubfunctor.range (A.ι ≫ e.hom) = AddSubfunctor.map e.hom A := by
    rw [← map_range_eq, A.range_ι]
  have hSimp : Simple (AddSubfunctor.map e.hom A).toFunctor :=
    Simple.of_iso ((AddSubfunctor.rangeIsoOfMono (A.ι ≫ e.hom) ≪≫
      eqToIso (congrArg AddSubfunctor.toFunctor hRange)).symm)
  rw [socle_def]
  exact le_sSup hSimp

private lemma map_socle_eq {R : Type u} [Ring R] {κ : Type w} {M_fam : κ → ModuleCat.{u} R}
    {F G : AddFunctorCat M_fam} (e : F ≅ G) :
    AddSubfunctor.map e.hom (socle F) = socle G := by
  refine le_antisymm (map_socle_le e) ?_
  have hinv := (AddSubfunctor.gc_map_comap e.hom).monotone_l (map_socle_le e.symm)
  rwa [← AddSubfunctor.map_comp, Iso.symm_hom, Iso.inv_hom_id, AddSubfunctor.map_id] at hinv

/-- Socle of a finite biproduct in `AddFunctorCat`: `socle (⨁ F) = ⨆ t, map (ι t) (socle (F t))`.
-/
theorem socle_biproduct {R : Type u} [Ring R] {κ : Type w}
    {M_fam : κ → ModuleCat.{u} R}
    {α : Type*} [Finite α] (F : α → AddFunctorCat M_fam) :
    socle (⨁ F) = ⨆ t : α, AddSubfunctor.map (biproduct.ι F t) (socle (F t)) := by
  classical
  let _ := Fintype.ofFinite α
  refine le_antisymm ?_ (iSup_le fun t ↦ ?_)
  · rw [socle_eq_sSup_atoms]
    refine sSup_le fun A hA ↦ ?_
    have : Simple A.toFunctor := (AddSubfunctor.isAtom_iff_simple_toFunctor A).mp hA
    have hπ (t : α) (N : AddSpan M_fam) (x : (⨁ F).1.obj N) (hx : x ∈ A.obj N) :
        (biproduct.π F t).hom.app N x ∈ (socle (F t)).obj N := by
      by_cases h0 : A.ι ≫ biproduct.π F t = 0
      · have hcomp : (A.ι ≫ biproduct.π F t).hom.app N ⟨x, hx⟩ = 0 := by rw [h0]; rfl
        change (biproduct.π F t).hom.app N x = 0 at hcomp
        rw [hcomp]; exact ((socle (F t)).obj N).zero_mem
      · have : Mono (A.ι ≫ biproduct.π F t) := CategoryTheory.mono_of_ne_zero_from_simple h0
        have hSimp : Simple (AddSubfunctor.range (A.ι ≫ biproduct.π F t)).toFunctor :=
          Simple.of_iso (AddSubfunctor.rangeIsoOfMono (A.ι ≫ biproduct.π F t)).symm
        have hle : AddSubfunctor.range (A.ι ≫ biproduct.π F t) ≤ socle (F t) := by
          rw [socle_def]; exact le_sSup hSimp
        exact hle N (AddSubfunctor.mem_range.mpr ⟨(⟨x, hx⟩ : A.obj N), rfl⟩)
    intro N x hx
    have htot := congrArg (fun η : ⨁ F ⟶ ⨁ F ↦ η.hom.app N x) (biproduct.total (f := F)).symm
    rw [AddFunctorCat.hom_id_app_apply, hom_sum_app_apply] at htot
    rw [htot]
    refine sum_mem fun t _ ↦ ?_
    exact (le_iSup (fun s ↦ AddSubfunctor.map (biproduct.ι F s) (socle (F s))) t) N
      (AddSubfunctor.mem_map.mpr ⟨_, hπ t N x hx, rfl⟩)
  · have hMap : (AddSubfunctor.map (biproduct.ι F t) (socle (F t))).toFunctor ≅
        (socle (F t)).toFunctor := by
      let H := socle (F t)
      have hRange : AddSubfunctor.range (H.ι ≫ biproduct.ι F t) =
          AddSubfunctor.map (biproduct.ι F t) H := by
        rw [← map_range_eq, H.range_ι]
      exact (AddSubfunctor.rangeIsoOfMono (H.ι ≫ biproduct.ι F t) ≪≫
        eqToIso (congrArg AddSubfunctor.toFunctor hRange)).symm
    exact le_socle_of_isSemisimpleFunctor ((isSemisimpleFunctor_socle (F t)).of_iso hMap.symm)

/-- The `t`-th socle summand `G_t ≅ F_{a_t, a_t}` inside `intervalBiprod Fq n a b hab`. -/
noncomputable def borelIntervalSocle (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {l : ℕ} (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) (t : Fin l) :
    AddSubfunctor (intervalBiprod Fq n a b hab) :=
  AddSubfunctor.range (intervalSocleHom Fq n (hab t) ≫ intervalBiprodι Fq a b hab t)

/-- Definitional equation for `borelIntervalSocle`. -/
theorem borelIntervalSocle_def (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {l : ℕ} (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) (t : Fin l) :
    borelIntervalSocle Fq n a b hab t =
      AddSubfunctor.range (intervalSocleHom Fq n (hab t) ≫ intervalBiprodι Fq a b hab t) := by
  dsimp only [borelIntervalSocle]

private lemma borelIntervalSocle_eq_map (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {l : ℕ} (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) (t : Fin l) :
    borelIntervalSocle Fq n a b hab t =
      AddSubfunctor.map (intervalBiprodι Fq a b hab t)
        (socle (intervalFunctor Fq n (a t) (b t) (hab t))) := by
  rw [socle_intervalFunctor_eq_range, map_range_eq, borelIntervalSocle]

/-- Canonical isomorphism `(borelIntervalSocle Fq n a b hab t).toFunctor ≅ F_{a_t, a_t}`. -/
noncomputable def borelIntervalSocleIso (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {l : ℕ} (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) (t : Fin l) :
    (borelIntervalSocle Fq n a b hab t).toFunctor ≅
      intervalFunctor Fq n (a t) (a t) le_rfl :=
  (AddSubfunctor.rangeIsoOfMono
    (intervalSocleHom Fq n (hab t) ≫ intervalBiprodι Fq a b hab t)).symm

theorem isAtom_borelIntervalSocle (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {l : ℕ} (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) (t : Fin l) :
    IsAtom (borelIntervalSocle Fq n a b hab t) := by
  rw [AddSubfunctor.isAtom_iff_simple_toFunctor]
  have := simple_intervalFunctor_diag Fq n (a t)
  exact Simple.of_iso (borelIntervalSocleIso Fq n a b hab t)

theorem iSupIndep_borelIntervalSocle (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {l : ℕ} (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) :
    iSupIndep (borelIntervalSocle Fq n a b hab) := by
  intro t
  rw [disjoint_iff_inf_le]
  intro N x ⟨hx₁, hx₂⟩
  rw [AddSubfunctor.bot_obj, AddSubgroup.mem_bot]
  obtain ⟨y, hy⟩ := AddSubfunctor.mem_range.mp hx₁
  have hpi : (intervalBiprodπ Fq a b hab t).hom.app N x = 0 := by
    let P : AddSubfunctor (intervalBiprod Fq n a b hab) :=
      AddSubfunctor.ker (intervalBiprodπ Fq a b hab t)
    have hle : (⨆ s ≠ t, borelIntervalSocle Fq n a b hab s) ≤ P :=
      iSup₂_le fun s hst M z hz ↦ by
        obtain ⟨u, rfl⟩ := AddSubfunctor.mem_range.mp hz
        rw [AddSubfunctor.mem_ker, ← AddFunctorCat.hom_comp_app_apply, Category.assoc,
          intervalBiprodι_π_ne Fq a b hab hst, comp_zero, AddFunctorCat.hom_zero_app_apply]
    exact AddSubfunctor.mem_ker.mp (hle N hx₂)
  rw [← hy, ← AddFunctorCat.hom_comp_app_apply, Category.assoc, intervalBiprodι_π_self,
    Category.comp_id] at hpi
  have hy0 : y = 0 := ((AddFunctorCat.mono_iff_injective_app (intervalSocleHom Fq n (hab t))).mp
    inferInstance N) (hpi.trans (map_zero _).symm)
  rw [← hy, hy0, map_zero]

theorem socle_intervalBiprod_eq_iSup (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {l : ℕ} (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) :
    socle (intervalBiprod Fq n a b hab) = ⨆ t : Fin l, borelIntervalSocle Fq n a b hab t := by
  let e := eqToIso (intervalBiprod_eq Fq n a b hab).symm
  rw [← map_socle_eq e, socle_biproduct, (AddSubfunctor.gc_map_comap e.hom).l_iSup]
  refine iSup_congr fun t ↦ ?_
  rw [← AddSubfunctor.map_comp, borelIntervalSocle_eq_map]
  rfl

/-- Canonical isomorphism from `S.toFunctor` for `S = ⨆ t ∈ T, borelIntervalSocle Fq n a b hab t`
to `⨁ t : T, F_{a t, a t}`. -/
noncomputable def borelIntervalSocleSubIso (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {l : ℕ} (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t)
    (T : Finset (Fin l)) {S : AddSubfunctor (intervalBiprod Fq n a b hab)}
    (hS : S = ⨆ t ∈ T, borelIntervalSocle Fq n a b hab t) :
    S.toFunctor ≅ ⨁ fun t : T ↦ intervalFunctor Fq n (a t.1) (a t.1) le_rfl := by
  classical
  let eIdx : Fin T.card ≃ T := T.equivFin.symm
  have hleS (j : Fin T.card) : borelIntervalSocle Fq n a b hab (eIdx j).1 ≤ S := by
    rw [hS]; exact le_biSup _ (eIdx j).2
  let G : Fin T.card → AddSubfunctor S.toFunctor := fun j ↦
    AddSubfunctor.comap S.ι (borelIntervalSocle Fq n a b hab (eIdx j).1)
  have hGmap (j : Fin T.card) :
      AddSubfunctor.map S.ι (G j) = borelIntervalSocle Fq n a b hab (eIdx j).1 := by
    ext N y
    simp only [AddSubfunctor.mem_map, AddSubfunctor.mem_comap, G]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx,
      fun hy ↦ ⟨⟨y, hleS j N hy⟩, hy, rfl⟩⟩
  have hInd : iSupIndep G := fun j ↦ by
    rw [disjoint_iff_inf_le]
    intro N z ⟨hz₁, hz₂⟩
    have hdisj := iSupIndep_borelIntervalSocle Fq n a b hab (eIdx j).1
    have hz1' : S.ι.hom.app N z ∈ (borelIntervalSocle Fq n a b hab (eIdx j).1).obj N := by
      rw [← hGmap j]; exact AddSubfunctor.mem_map.mpr ⟨z, hz₁, rfl⟩
    have hz2' : S.ι.hom.app N z ∈
        (⨆ s ≠ (eIdx j).1, borelIntervalSocle Fq n a b hab s).obj N := by
      have hsub : AddSubfunctor.map S.ι (⨆ k ≠ j, G k) ≤
          ⨆ s ≠ (eIdx j).1, borelIntervalSocle Fq n a b hab s := by
        rw [(AddSubfunctor.gc_map_comap S.ι).l_iSup]
        refine iSup_le fun k ↦ ?_
        rw [(AddSubfunctor.gc_map_comap S.ι).l_iSup]
        exact iSup_le fun hkj ↦ by
          have hne : (eIdx k).1 ≠ (eIdx j).1 := fun h ↦ hkj (eIdx.injective (Subtype.ext h))
          rw [hGmap k]
          exact le_iSup₂ (f := fun r _ ↦ borelIntervalSocle Fq n a b hab r) (eIdx k).1 hne
      exact hsub N (AddSubfunctor.mem_map.mpr ⟨z, hz₂, rfl⟩)
    have hbot := hdisj.le_bot N ⟨hz1', hz2'⟩
    rw [AddSubfunctor.bot_obj, AddSubgroup.mem_bot] at hbot
    rw [AddSubfunctor.bot_obj, AddSubgroup.mem_bot]
    exact ((AddFunctorCat.mono_iff_injective_app S.ι).mp inferInstance N)
      (hbot.trans (map_zero _).symm)
  have hSup : ⨆ j : Fin T.card, G j = ⊤ := by
    have hmapSup : AddSubfunctor.map S.ι (⨆ j : Fin T.card, G j) = S := by
      rw [(AddSubfunctor.gc_map_comap S.ι).l_iSup]
      simp_rw [hGmap]
      rw [hS]
      exact le_antisymm (iSup_le fun j ↦ le_biSup _ (eIdx j).2)
        (iSup₂_le fun t ht ↦ le_iSup_of_le (eIdx.symm ⟨t, ht⟩) (by simp))
    ext N x
    simp only [AddSubfunctor.top_obj, AddSubgroup.mem_top, iff_true]
    have hxS : S.ι.hom.app N x ∈ (AddSubfunctor.map S.ι (⨆ j : Fin T.card, G j)).obj N := by
      rw [hmapSup]; exact x.2
    obtain ⟨y, hy, hyx⟩ := AddSubfunctor.mem_map.mp hxS
    have hyx' := ((AddFunctorCat.mono_iff_injective_app S.ι).mp inferInstance N) hyx
    exact hyx' ▸ hy
  have hComp (j : Fin T.card) :
      (G j).toFunctor ≅ intervalFunctor Fq n (a (eIdx j).1) (a (eIdx j).1) le_rfl := by
    have hRange : AddSubfunctor.range ((G j).ι ≫ S.ι) =
        borelIntervalSocle Fq n a b hab (eIdx j).1 := by
      rw [← map_range_eq, (G j).range_ι, hGmap j]
    exact AddSubfunctor.rangeIsoOfMono ((G j).ι ≫ S.ι) ≪≫
      eqToIso (congrArg AddSubfunctor.toFunctor hRange) ≪≫
      borelIntervalSocleIso Fq n a b hab (eIdx j).1
  exact (biproductIsoOfiSupIndep G hInd hSup).symm ≪≫ biproduct.mapIso hComp ≪≫
    biproduct.whiskerEquiv
      (f := fun j : Fin T.card ↦ intervalFunctor Fq n (a (eIdx j).1) (a (eIdx j).1) le_rfl)
      (g := fun t : T ↦ intervalFunctor Fq n (a t.1) (a t.1) le_rfl) eIdx (fun _ ↦ Iso.refl _)

/-- Canonical isomorphism `(socle (intervalBiprod Fq n a b hab)).toFunctor ≅ ⨁_t F_{a_t, a_t}`. -/
noncomputable def socleIntervalBiprodIso (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    {l : ℕ} (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) :
    (socle (intervalBiprod Fq n a b hab)).toFunctor ≅
      ⨁ fun t : Fin l ↦ intervalFunctor Fq n (a t) (a t) le_rfl :=
  borelIntervalSocleSubIso Fq n a b hab Finset.univ (by
    rw [socle_intervalBiprod_eq_iSup]
    exact le_antisymm (iSup_le fun t ↦ le_biSup _ (Finset.mem_univ t))
      (iSup₂_le fun t _ ↦ le_iSup _ t)) ≪≫
    biproduct.whiskerEquiv
      (f := fun t : (Finset.univ : Finset (Fin l)) ↦ intervalFunctor Fq n (a t.1) (a t.1) le_rfl)
      (g := fun t : Fin l ↦ intervalFunctor Fq n (a t) (a t) le_rfl)
      (Equiv.subtypeUnivEquiv Finset.mem_univ) (fun _ ↦ Iso.refl _)

/-- When `a` is injective, every atom of `AddSubfunctor (intervalBiprod ...)` is one of `G_t`. -/
theorem eq_borelIntervalSocle_of_isAtom {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {l : ℕ} {a b : Fin l → Fin n} (hab : ∀ t : Fin l, a t ≤ b t)
    (ha : Function.Injective a) {A : AddSubfunctor (intervalBiprod Fq n a b hab)}
    (hA : IsAtom A) : ∃ t : Fin l, A = borelIntervalSocle Fq n a b hab t := by
  have : Simple A.toFunctor := (AddSubfunctor.isAtom_iff_simple_toFunctor A).mp hA
  have hEx : ∃ t : Fin l, A.ι ≫ intervalBiprodπ Fq a b hab t ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : A.ι = 0 := intervalBiprod_hom_ext fun t ↦ by rw [hall t, zero_comp]
    exact hA.1 (eq_bot_iff.mpr fun N x hx ↦ AddSubgroup.mem_bot.mpr <| by
      let x' : A.toFunctor.1.obj N := (⟨x, hx⟩ : A.obj N)
      have h := congrArg (fun η : A.toFunctor ⟶ intervalBiprod Fq n a b hab ↦ η.hom.app N x') h0
      rw [A.ι_app_apply, AddFunctorCat.hom_zero_app_apply] at h
      exact h)
  obtain ⟨t₀, ht₀⟩ := hEx
  have hSocEq : ∀ {t : Fin l}, A.ι ≫ intervalBiprodπ Fq a b hab t ≠ 0 →
      AddSubfunctor.range (A.ι ≫ intervalBiprodπ Fq a b hab t) =
        socle (intervalFunctor Fq n (a t) (b t) (hab t)) := fun {t} ht ↦ by
    have : Mono (A.ι ≫ intervalBiprodπ Fq a b hab t) :=
      CategoryTheory.mono_of_ne_zero_from_simple ht
    have hSimp : Simple (AddSubfunctor.range (A.ι ≫ intervalBiprodπ Fq a b hab t)).toFunctor :=
      Simple.of_iso (AddSubfunctor.rangeIsoOfMono _).symm
    have hAt : IsAtom (socle (intervalFunctor Fq n (a t) (b t) (hab t))) := by
      rw [AddSubfunctor.isAtom_iff_simple_toFunctor]
      have := simple_intervalFunctor_diag Fq n (a t)
      exact Simple.of_iso (socleIntervalIso Fq n (hab t))
    have hle : AddSubfunctor.range (A.ι ≫ intervalBiprodπ Fq a b hab t) ≤
        socle (intervalFunctor Fq n (a t) (b t) (hab t)) := by
      rw [socle_def]; exact le_sSup hSimp
    exact (hAt.le_iff.mp hle).resolve_left
      ((AddSubfunctor.isAtom_iff_simple_toFunctor _).mpr hSimp).1
  have hEq0 := hSocEq ht₀
  have : Mono (A.ι ≫ intervalBiprodπ Fq a b hab t₀) :=
    CategoryTheory.mono_of_ne_zero_from_simple ht₀
  have hAIso : A.toFunctor ≅ intervalFunctor Fq n (a t₀) (a t₀) le_rfl :=
    AddSubfunctor.rangeIsoOfMono (A.ι ≫ intervalBiprodπ Fq a b hab t₀) ≪≫
      eqToIso (congrArg AddSubfunctor.toFunctor hEq0) ≪≫ socleIntervalIso Fq n (hab t₀)
  have hpi0 (t : Fin l) (htt₀ : t ≠ t₀) : A.ι ≫ intervalBiprodπ Fq a b hab t = 0 := by
    by_contra hne
    have : Mono (A.ι ≫ intervalBiprodπ Fq a b hab t) :=
      CategoryTheory.mono_of_ne_zero_from_simple hne
    have eIso : intervalFunctor Fq n (a t₀) (a t₀) le_rfl ≅
        intervalFunctor Fq n (a t) (a t) le_rfl :=
      hAIso.symm ≪≫ AddSubfunctor.rangeIsoOfMono (A.ι ≫ intervalBiprodπ Fq a b hab t) ≪≫
        eqToIso (congrArg AddSubfunctor.toFunctor (hSocEq hne)) ≪≫ socleIntervalIso Fq n (hab t)
    exact htt₀ (ha ((nonempty_intervalFunctor_iso_iff Fq n le_rfl le_rfl).mp ⟨eIso⟩).1).symm
  have hAle : A ≤ borelIntervalSocle Fq n a b hab t₀ := fun N x hx ↦ by
    have htot := congrArg (fun η : intervalBiprod Fq n a b hab ⟶ intervalBiprod Fq n a b hab ↦
      η.hom.app N x) (intervalBiprod_total Fq a b hab).symm
    rw [AddFunctorCat.hom_id_app_apply, hom_sum_app_apply, Finset.sum_eq_single t₀] at htot
    · have hmem : (intervalBiprodπ Fq a b hab t₀).hom.app N x ∈
          (socle (intervalFunctor Fq n (a t₀) (b t₀) (hab t₀))).obj N := by
        rw [← hEq0]; exact AddSubfunctor.mem_range.mpr ⟨(⟨x, hx⟩ : A.obj N), rfl⟩
      rw [socle_intervalFunctor_eq_range] at hmem
      obtain ⟨y, hy⟩ := AddSubfunctor.mem_range.mp hmem
      exact AddSubfunctor.mem_range.mpr ⟨y, by
        change (intervalBiprodι Fq a b hab t₀).hom.app N
          ((intervalSocleHom Fq n (hab t₀)).hom.app N y) = x
        rw [hy, ← AddFunctorCat.hom_comp_app_apply, ← htot]⟩
    · intro t _ htt₀
      have h0 : (intervalBiprodπ Fq a b hab t).hom.app N x = 0 :=
        congrArg (fun η : A.toFunctor ⟶ intervalFunctor Fq n (a t) (b t) (hab t) ↦
          η.hom.app N ⟨x, hx⟩) (hpi0 t htt₀)
      rw [AddFunctorCat.hom_comp_app_apply, h0, map_zero]
    · intro ht; exact absurd (Finset.mem_univ t₀) ht
  exact ⟨t₀, ((isAtom_borelIntervalSocle Fq n a b hab t₀).le_iff.mp hAle).resolve_left hA.1⟩

end Lemma52AndSocle

/-! ### 2. Additive-character pigeonhole and Lemma 5.3 (`a_i ≠ a_j`) -/

section Lemma53

theorem exists_nontrivial_char_of_nontrivial (K : Type v) [Field K] [CharZero K]
    [IsAlgClosed K] (A : Type*) [CommGroup A] [Finite A] (hgt : 1 < Nat.card A) :
    ∃ ζ : A →* Kˣ, ζ ≠ 1 := by
  classical
  let _ := Fintype.ofFinite A
  let _ : Fintype (TauCeti.SimpleClasses (FDRep K A)) := Fintype.ofFinite _
  have hInjConj : Function.Injective (ConjClasses.mk : A → ConjClasses A) := fun x y h ↦ by
    obtain ⟨u, hu⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp h
    simpa [mul_comm] using hu
  have h1lt : 1 < Nat.card (TauCeti.SimpleClasses (FDRep K A)) := by
    rw [FDRep.card_simpleClasses_eq_card_conjClasses]
    exact hgt.trans_le (Nat.card_le_card_of_injective _ hInjConj)
  let c₁ := TauCeti.SimpleClasses.classOf (𝟙_ (FDRep K A))
  obtain ⟨S, hSc⟩ := Fintype.exists_ne_of_one_lt_card
    (by rwa [← Nat.card_eq_fintype_card]) c₁
  have hcomm (g h : A) : Commute (S.repr.ρ g) (S.repr.ρ h) := by
    change S.repr.ρ g * S.repr.ρ h = S.repr.ρ h * S.repr.ρ g
    rw [← map_mul, mul_comm, map_mul]
  obtain ⟨ζ, hζ⟩ := FDRep.exists_character_eq_of_commute S.repr hcomm
  have hchar : S.repr.character = (FDRep.ofLinearCharacter ζ).character := by
    ext g; rw [hζ, FDRep.char_ofLinearCharacter]
  obtain ⟨e⟩ := FDRep.nonempty_iso_of_character_eq S.repr (FDRep.ofLinearCharacter ζ) hchar
  refine ⟨ζ, fun h1 ↦ hSc ?_⟩
  subst h1
  have hchar1 : (FDRep.ofLinearCharacter (1 : A →* Kˣ)).character = (𝟙_ (FDRep K A)).character := by
    ext g; simp [FDRep.char_ofLinearCharacter]
  obtain ⟨e1⟩ := FDRep.nonempty_iso_of_character_eq
    (FDRep.ofLinearCharacter (1 : A →* Kˣ)) (𝟙_ (FDRep K A)) hchar1
  exact ((TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso S.repr (𝟙_ (FDRep K A))).mpr
    ⟨e ≪≫ e1⟩ |>.symm.trans (TauCeti.SimpleClasses.classOf_repr S)).symm

theorem exists_addChar_factor {Fq : Type u} [Field Fq] [Finite Fq]
    {K : Type v} [Field K]
    (ζ : Multiplicative Fq →* Kˣ) (hζ : ζ ≠ 1) (χ : Multiplicative Fq →* Kˣ) :
    ∃ x : Fq, ∀ a : Fq, χ (Multiplicative.ofAdd a) = ζ (Multiplicative.ofAdd (x * a)) := by
  classical
  let _ := Fintype.ofFinite Fq
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fq, ζ (Multiplicative.ofAdd a₀) ≠ 1 := by
    by_contra h; push Not at h
    exact hζ (MonoidHom.ext fun a ↦ h a.toAdd)
  let Φ (x : Fq) : Multiplicative Fq →* Kˣ :=
    { toFun := fun a ↦ ζ (Multiplicative.ofAdd (x * a.toAdd))
      map_one' := by simp
      map_mul' := fun a b ↦ by simp only [toAdd_mul, mul_add, ofAdd_add, map_mul] }
  have hΦ_inj : Function.Injective Φ := fun x₁ x₂ h ↦ by
    by_contra hne
    have hval := congrArg (fun f : Multiplicative Fq →* Kˣ ↦
      f (Multiplicative.ofAdd ((x₁ - x₂)⁻¹ * a₀))) h
    dsimp only [Φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at hval
    have hm : x₁ * ((x₁ - x₂)⁻¹ * a₀) - x₂ * ((x₁ - x₂)⁻¹ * a₀) = a₀ := by
      rw [← sub_mul, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_mul]
    have h1 : ζ (Multiplicative.ofAdd a₀) = 1 := by
      rw [← hm, sub_eq_add_neg, ofAdd_add, map_mul, ofAdd_neg, map_inv, hval, mul_inv_cancel]
    exact ha₀ h1
  by_contra hNotMem; push Not at hNotMem
  let Ψ : Option Fq → (Multiplicative Fq →* Kˣ) := fun o ↦ Option.elim o χ Φ
  have hΨ_inj : Function.Injective Ψ := fun o₁ o₂ h ↦ by
    cases o₁ with
    | none => cases o₂ with
      | none => rfl
      | some x =>
        obtain ⟨a, ha⟩ := hNotMem x
        have h' := congrArg (fun f : Multiplicative Fq →* Kˣ ↦ f (Multiplicative.ofAdd a)) h
        dsimp only [Ψ, Φ, Option.elim_none, Option.elim_some,
          MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at h'
        exact absurd h' ha
    | some x => cases o₂ with
      | none =>
        obtain ⟨a, ha⟩ := hNotMem x
        have h' := congrArg (fun f : Multiplicative Fq →* Kˣ ↦ f (Multiplicative.ofAdd a)) h
        dsimp only [Ψ, Φ, Option.elim_none, Option.elim_some,
          MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at h'
        exact absurd h'.symm ha
      | some y => exact congrArg some (hΦ_inj h)
  let F : Option Fq → (Multiplicative Fq →* K) := fun o ↦ (Units.coeHom K).comp (Ψ o)
  have hF_inj : Function.Injective F := fun o₁ o₂ h ↦ hΨ_inj <| MonoidHom.ext fun a ↦
    Units.ext (congrArg (fun f : Multiplicative Fq →* K ↦ f a) h)
  have hLI : LinearIndependent K (fun o : Option Fq ↦ ⇑(F o)) :=
    (linearIndependent_monoidHom (Multiplicative Fq) K).comp F hF_inj
  have hcard := hLI.fintype_card_le_finrank
  rw [Fintype.card_option, Module.finrank_fintype_fun_eq_card, Fintype.card_multiplicative] at hcard
  omega

theorem exists_addChar_factor_prod {Fq : Type u} [Field Fq] [Finite Fq]
    {K : Type v} [Field K]
    (ζ : Multiplicative Fq →* Kˣ) (hζ : ζ ≠ 1) (χ : Multiplicative (Fq × Fq) →* Kˣ) :
    ∃ x y : Fq, ∀ z w : Fq,
      χ (Multiplicative.ofAdd (z, w)) = ζ (Multiplicative.ofAdd (x * z + y * w)) := by
  let χ₁ : Multiplicative Fq →* Kˣ :=
    { toFun := fun z ↦ χ (Multiplicative.ofAdd (z.toAdd, 0))
      map_one' := by simp only [toAdd_one, Prod.mk_zero_zero, ofAdd_zero, map_one]
      map_mul' := fun a b ↦ by
        simp only [toAdd_mul, ← map_mul, ← ofAdd_add, Prod.mk_add_mk, add_zero] }
  let χ₂ : Multiplicative Fq →* Kˣ :=
    { toFun := fun w ↦ χ (Multiplicative.ofAdd (0, w.toAdd))
      map_one' := by simp only [toAdd_one, Prod.mk_zero_zero, ofAdd_zero, map_one]
      map_mul' := fun a b ↦ by
        simp only [toAdd_mul, ← map_mul, ← ofAdd_add, Prod.mk_add_mk, zero_add] }
  obtain ⟨x, hx⟩ := exists_addChar_factor ζ hζ χ₁
  obtain ⟨y, hy⟩ := exists_addChar_factor ζ hζ χ₂
  refine ⟨x, y, fun z w ↦ ?_⟩
  rw [show (z, w) = (z, (0 : Fq)) + ((0 : Fq), w) by ext <;> simp, ofAdd_add, map_mul]
  change χ₁ (Multiplicative.ofAdd z) * χ₂ (Multiplicative.ofAdd w) = _
  rw [hx z, hy w, ← map_mul, ← ofAdd_add]

theorem intervalBiprod_hom_to_diag_of_notMem {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {l : ℕ} {a b : Fin l → Fin n} (hab : ∀ t : Fin l, a t ≤ b t) {a₀ : Fin n}
    (hnot : ∀ t : Fin l, b t ≠ a₀)
    (η : intervalBiprod Fq n a b hab ⟶ intervalFunctor Fq n a₀ a₀ le_rfl) : η = 0 := by
  refine intervalBiprod_hom_ext' fun t ↦ ?_
  rw [comp_zero]
  have hsub : ¬ (a t ≤ a₀ ∧ a₀ ≤ b t ∧ b t ≤ a₀) := fun ⟨_, h1, h2⟩ ↦
    hnot t (le_antisymm h2 h1)
  exact @Subsingleton.elim _ (intervalHom_subsingleton_of_not Fq n (hab t) le_rfl hsub) _ 0

theorem intervalBiprod_hom_to_diag {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {l : ℕ} {a b : Fin l → Fin n} (hab : ∀ t : Fin l, a t ≤ b t) (hb : Function.Injective b)
    {k : Fin l} {a₀ : Fin n} (hbk : b k = a₀)
    (η : intervalBiprod Fq n a b hab ⟶ intervalFunctor Fq n a₀ a₀ le_rfl) :
    ∃ c : Fq, η = intervalBiprodπ Fq a b hab k ≫
      intervalHom Fq n (hab k) le_rfl ⟨hbk ▸ hab k, hbk.ge, hbk.le⟩ c := by
  have hk0 : a k ≤ a₀ ∧ a₀ ≤ b k ∧ b k ≤ a₀ := ⟨hbk ▸ hab k, hbk.ge, hbk.le⟩
  obtain ⟨c, hc⟩ := (intervalHomEquiv Fq n (hab k) le_rfl hk0).surjective
    (intervalBiprodι Fq a b hab k ≫ η)
  refine ⟨c, intervalBiprod_hom_ext' fun t ↦ ?_⟩
  by_cases ht : t = k
  · subst ht
    rw [← Category.assoc, intervalBiprodι_π_self, Category.id_comp, ← hc, intervalHomEquiv_apply]
  · have hnot : ¬ (a t ≤ a₀ ∧ a₀ ≤ b t ∧ b t ≤ a₀) := fun ⟨_, h1, h2⟩ ↦
      ht (hb ((le_antisymm h2 h1).trans hbk.symm))
    have h0L : intervalBiprodι Fq a b hab t ≫ η = 0 :=
      @Subsingleton.elim _ (intervalHom_subsingleton_of_not Fq n (hab t) le_rfl hnot) _ 0
    rw [h0L, ← Category.assoc, intervalBiprodι_π_ne Fq a b hab ht, zero_comp]

theorem exists_linearChar_eigenvector {K : Type v} [Field K] [IsAlgClosed K]
    {G A : Type*} [Group G] [CommGroup A] (φ : A →* G) (U : FDRep K G) [Simple U] :
    ∃ (v₀ : U) (χ : A →* Kˣ), v₀ ≠ 0 ∧ ∀ g : A, U.ρ (φ g) v₀ = (χ g : K) • v₀ := by
  have : Nontrivial U := (FDRep.isIrreducible_of_simple U).nontrivial
  obtain ⟨σ, hσne, hσIrr⟩ := Representation.exists_isIrreducible_subrepresentation (U.ρ.comp φ)
  have hnt : Nontrivial σ.toSubmodule := by
    rw [Submodule.nontrivial_iff_ne_bot]
    exact fun hbot ↦ hσne (Subrepresentation.toSubmodule_injective hbot)
  choose c hc using fun g : A ↦ hσIrr.exists_forall_apply_eq_smul (σ.toRepresentation g)
    fun h v ↦ by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]
  obtain ⟨v, hv⟩ := exists_ne (0 : σ.toSubmodule)
  have hmul (g h : A) : c (g * h) = c g * c h := smul_left_injective K hv <| by
    change c (g * h) • v = (c g * c h) • v
    have hgh := hc (g * h) v
    rw [map_mul, mul_apply_eq_comp, hc h v, map_smul, hc g v, smul_smul] at hgh
    rw [← hgh, mul_comm]
  have hone : c 1 = 1 := smul_left_injective K hv <| by
    change c 1 • v = (1 : K) • v
    have h1 := hc 1 v
    simp only [map_one, Module.End.one_eq_id, LinearMap.id_apply, one_smul] at h1 ⊢
    exact h1.symm
  let χ : A →* Kˣ := MonoidHom.toHomUnits { toFun := c, map_one' := hone, map_mul' := hmul }
  refine ⟨v.1, χ, fun hv0 ↦ hv (Subtype.ext hv0), fun g ↦ congrArg Subtype.val (hc g v)⟩

theorem not_subsingleton_invariants_eq_bot {K : Type v} [Field K] {G : Type*} [Group G]
    (H : Subgroup G) (U : FDRep K G) (v : U) (hv : v ≠ 0)
    (hinv : ∀ γ ∈ H, U.ρ γ v = v) :
    ¬ Subsingleton (𝟙_ (FDRep K H) ⟶ Subgroup.resFDRep H U) := by
  intro hSub
  let V := Subgroup.resFDRep H U
  have hv' : v ∈ Representation.invariants V.ρ := fun ⟨γ, hγ⟩ ↦ hinv γ hγ
  let φ : 𝟙_ (FDRep K H) ⟶ V := (fdRepHomOneEquivInvariants V).symm ⟨v, hv'⟩
  have h0 : φ = 0 := Subsingleton.elim φ 0
  have h1 := congrArg (fun ψ : 𝟙_ (FDRep K H) ⟶ V ↦ fdRepHomLinearMap ψ (1 : K)) h0
  rw [fdRepHomOneEquivInvariants_symm_one, fdRepHomLinearMap_zero, LinearMap.zero_apply] at h1
  exact hv h1

theorem isSemisimpleFunctor_of_le_socle {R : Type u} [Ring R] {κ : Type w} [Finite κ]
    {M_fam : κ → ModuleCat.{u} R} {F : AddFunctorCat M_fam} {G : AddSubfunctor F}
    (hG : G ≤ socle F) :
    IsSemisimpleFunctor G.toFunctor := by
  let G' : AddSubfunctor (socle F).toFunctor := AddSubfunctor.comap (socle F).ι G
  have hRange : AddSubfunctor.range (G'.ι ≫ (socle F).ι) = G := by
    ext N x
    simp only [AddSubfunctor.mem_range, AddFunctorCat.hom_comp_app_apply]
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ AddSubfunctor.mem_comap.mp z.2,
      fun hx ↦ ⟨⟨⟨x, hG N hx⟩, AddSubfunctor.mem_comap.mpr hx⟩, rfl⟩⟩
  exact ((isSemisimpleFunctor_socle F).toFunctor G').of_iso
    (AddSubfunctor.rangeIsoOfMono (G'.ι ≫ (socle F).ι) ≪≫
      eqToIso (congrArg AddSubfunctor.toFunctor hRange))

theorem isProjectiveCover_comp_iso {R : Type u} [Ring R] {κ : Type w} [Finite κ]
    {M_fam : κ → ModuleCat.{u} R} [∀ i, Finite (M_fam i)]
    {X : AddSpan M_fam} {F G : AddFunctorCat M_fam} {p : homFunctor M_fam X ⟶ F}
    (hp : IsProjectiveCover p) (e : F ≅ G) : IsProjectiveCover (p ≫ e.hom) := by
  rw [isProjectiveCover_def] at hp ⊢
  have := hp.1
  refine ⟨epi_comp p e.hom, fun φ hφ ↦ hp.2 φ ?_⟩
  rw [← cancel_mono e.hom, Category.assoc, hφ]

theorem not_isDirectSummand_borelSingle_of_zero {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {Z : BorelAddSpan Fq n} {a₀ : Fin n} (hZ : Z.mult a₀ = 0) :
    ¬ IsDirectSummand (borelSingle Fq n a₀) Z := by
  intro hDS
  have hle := (isDirectSummand_iff_mult_le (borelColMod Fq n) (borelColMod_indecomposable Fq n)
    (borelColMod_nonIso Fq n) _ Z).mp hDS a₀
  change (borelSingle Fq n a₀).mult a₀ ≤ Z.mult a₀ at hle
  rw [mult_singleObj_self, hZ] at hle
  omega

theorem not_isDirectSummand_borelSingle_biprod {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {Z : BorelAddSpan Fq n} (hZ : ∀ k : Fin n, Z.mult k ≤ 1) (a₀ : Fin n) :
    ¬ IsDirectSummand (borelSingle Fq n a₀ ⊞ borelSingle Fq n a₀) Z := by
  intro hDS
  have hle := (isDirectSummand_iff_mult_le (borelColMod Fq n) (borelColMod_indecomposable Fq n)
    (borelColMod_nonIso Fq n) _ Z).mp hDS a₀
  have heq := (nonempty_iso_iff_eq (borelColMod Fq n) (borelColMod_indecomposable Fq n)
    (borelColMod_nonIso Fq n)).mp ⟨biprodAddIso (borelSingle Fq n a₀) (borelSingle Fq n a₀)⟩
  change (borelSingle Fq n a₀ ⊞ borelSingle Fq n a₀).mult a₀ ≤ Z.mult a₀ at hle
  rw [heq, AddSpan.mult_add, Pi.add_apply, mult_singleObj_self] at hle
  have := hZ a₀
  omega

/-- Elementary endomorphism `F_k -> F_i` inside `intervalBiprod` when `b k = a i`. -/
noncomputable def borelElemEnd (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) {k i : Fin l} (hki : b k = a i)
    (c : Fq) : intervalBiprod Fq n a b hab ⟶ intervalBiprod Fq n a b hab :=
  intervalBiprodπ Fq a b hab k ≫
    intervalHom Fq n (hab k) (hab i) ⟨hki ▸ hab k, hki.ge, hki ▸ hab i⟩ c ≫
    intervalBiprodι Fq a b hab i

/-- Definitional equation for `borelElemEnd`. -/
theorem borelElemEnd_def (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) {k i : Fin l} (hki : b k = a i)
    (c : Fq) :
    borelElemEnd Fq a b hab hki c =
      intervalBiprodπ Fq a b hab k ≫
        intervalHom Fq n (hab k) (hab i) ⟨hki ▸ hab k, hki.ge, hki ▸ hab i⟩ c ≫
        intervalBiprodι Fq a b hab i := by
  dsimp only [borelElemEnd]

@[simp] theorem borelElemEnd_zero (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) {k i : Fin l} (hki : b k = a i) :
    borelElemEnd Fq a b hab hki (0 : Fq) = 0 := by
  rw [borelElemEnd, ← intervalHomEquiv_apply (hab k) (hab i), map_zero, zero_comp, comp_zero]

theorem borelElemEnd_add (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) {k i : Fin l} (hki : b k = a i)
    (c₁ c₂ : Fq) :
    borelElemEnd Fq a b hab hki (c₁ + c₂) =
      borelElemEnd Fq a b hab hki c₁ + borelElemEnd Fq a b hab hki c₂ := by
  simp [borelElemEnd, Preadditive.add_comp, Preadditive.comp_add]

theorem borelElemEnd_comp_same (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) {i : Fin l} (hii : b i = a i)
    (c₁ c₂ : Fq) :
    borelElemEnd Fq a b hab hii c₁ ≫ borelElemEnd Fq a b hab hii c₂ =
      borelElemEnd Fq a b hab hii (c₁ * c₂) := by
  dsimp only [borelElemEnd]
  simp only [Category.assoc]
  rw [← Category.assoc (intervalBiprodι Fq a b hab i), intervalBiprodι_π_self, Category.id_comp,
    ← Category.assoc _ (intervalHom _ _ _ _ _ c₂), intervalHom_comp_eq_of_mem]

theorem borelElemEnd_comp_of_ne (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) {k₁ i₁ k₂ i₂ : Fin l}
    (hk₁ : b k₁ = a i₁) (hk₂ : b k₂ = a i₂) (hne : i₁ ≠ k₂) (c₁ c₂ : Fq) :
    borelElemEnd Fq a b hab hk₁ c₁ ≫ borelElemEnd Fq a b hab hk₂ c₂ = 0 := by
  dsimp only [borelElemEnd]
  simp only [Category.assoc]
  rw [← Category.assoc (intervalBiprodι Fq a b hab i₁), intervalBiprodι_π_ne Fq a b hab hne,
    zero_comp, comp_zero, comp_zero]

theorem borelElemEnd_eq_comp_socle (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) {k i : Fin l} (hki : b k = a i)
    (c : Fq) :
    borelElemEnd Fq a b hab hki c =
      (intervalBiprodπ Fq a b hab k ≫
        intervalHom Fq n (hab k) le_rfl ⟨hki ▸ hab k, hki.ge, hki.le⟩ c) ≫
      (intervalSocleHom Fq n (hab i) ≫ intervalBiprodι Fq a b hab i) := by
  dsimp only [borelElemEnd]
  rw [intervalSocleHom_def]
  simp only [Category.assoc]
  congr 1; rw [← Category.assoc, intervalHom_comp_eq_of_mem, mul_one]

theorem borelElemEnd_injective (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) {k i : Fin l} (hki : b k = a i) :
    Function.Injective (borelElemEnd Fq a b hab hki) := fun c₁ c₂ h ↦ by
  have hcomp (c : Fq) : intervalBiprodι Fq a b hab k ≫ borelElemEnd Fq a b hab hki c ≫
      intervalBiprodπ Fq a b hab i =
      intervalHom Fq n (hab k) (hab i) ⟨hki ▸ hab k, hki.ge, hki ▸ hab i⟩ c := by
    dsimp only [borelElemEnd]
    rw [Category.assoc, Category.assoc, intervalBiprodι_π_self, Category.comp_id,
      ← Category.assoc, intervalBiprodι_π_self, Category.id_comp]
  have h1 : intervalBiprodι Fq a b hab k ≫ borelElemEnd Fq a b hab hki c₁ ≫
      intervalBiprodπ Fq a b hab i =
      intervalBiprodι Fq a b hab k ≫ borelElemEnd Fq a b hab hki c₂ ≫
      intervalBiprodπ Fq a b hab i := by rw [h]
  rw [hcomp c₁, hcomp c₂] at h1
  have h2 := congrArg (fun η : intervalFunctor Fq n (a k) (b k) (hab k) ⟶
      intervalFunctor Fq n (a i) (b i) (hab i) ↦
    (intervalHomEquiv Fq n (hab k) (hab i) ⟨hki ▸ hab k, hki.ge, hki ▸ hab i⟩).symm η) h1
  simpa [← intervalHomEquiv_apply] using h2

theorem range_borelElemEnd_le (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) {k i : Fin l} (hki : b k = a i)
    (c : Fq) :
    AddSubfunctor.range (borelElemEnd Fq a b hab hki c) ≤
      borelIntervalSocle Fq n a b hab i := by
  rw [borelElemEnd_eq_comp_socle, ← map_range_eq, borelIntervalSocle]
  exact (AddSubfunctor.gc_map_comap _).monotone_l le_top

theorem exists_borelElemEnd_of_mem_parabolic (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) (hb : Function.Injective b)
    {k i : Fin l} (hki : b k = a i) {φ : Aut (intervalBiprod Fq n a b hab)}
    (hφ : φ ∈ parabolicSubgroup (borelIntervalSocle Fq n a b hab i)) :
    ∃ c : Fq, φ.asIso.hom - 𝟙 _ = borelElemEnd Fq a b hab hki c := by
  let m := intervalSocleHom Fq n (hab i) ≫ intervalBiprodι Fq a b hab i
  have : Mono m := mono_comp _ _
  let G := AddSubfunctor.range m
  have hG : G = borelIntervalSocle Fq n a b hab i := rfl
  have hle : AddSubfunctor.range (φ.asIso.hom - 𝟙 (intervalBiprod Fq n a b hab)) ≤ G :=
    hG ▸ hφ
  let θ := G.lift (φ.asIso.hom - 𝟙 (intervalBiprod Fq n a b hab)) hle ≫
    (AddSubfunctor.rangeIsoOfMono m).inv
  obtain ⟨c, hc⟩ := intervalBiprod_hom_to_diag hab hb hki θ
  refine ⟨c, ?_⟩
  rw [borelElemEnd_eq_comp_socle, ← hc]
  change φ.asIso.hom - 𝟙 (intervalBiprod Fq n a b hab) = θ ≫ m
  have hm : (AddSubfunctor.rangeIsoOfMono m).inv ≫ m = G.ι := by
    rw [Iso.inv_comp_eq]; exact (AddSubfunctor.rangeIsoOfMono_hom_ι m).symm
  dsimp only [θ]
  rw [Category.assoc, hm, G.lift_ι]

end Lemma53

end Papers.arxiv_2603_26368
