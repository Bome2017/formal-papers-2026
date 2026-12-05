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
public import Papers.arxiv_2603_26368.BorelSingletonParabolic
import TauCeti.CategoryTheory.Action.Restriction
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.External.Basic
import TauCeti.RepresentationTheory.FDRep.Basic

/-!
# Singleton Summand Reduction for Borel Functor Morphing (Corollaries 5.6–5.7)

Complete formalization of Section 5.2 (lines 772–787) of Ehud Meir,
*The Image of Functor Morphing* (`arXiv:2603.26368v1`) under standard Lean axioms:
1. `isFunctorMorphing_congr_iso`, `piMonoidHomEquiv`, and `simpleClassesCommGroupEquiv`.
2. **Corollary 5.6 (`corollary_5_6_simple_decomposes`, `corollary_5_6_singleton_reduction`)**:
   unique external-tensor decomposition of simple representations of `Aut (F' ⊕ S)` and exact
   functor-morphing criterion (`IsFunctorMorphing F' V' ∧ ∀ j, ψ j ≠ 1`).
3. **Corollary 5.7 (`corollary_5_7_union_equiv`)**: bijection (valid for all `q ≥ 2`, matching
   `T = ∅` at `q = 2` with the trivial character) between the disjoint union over singleton
   subsets `T ⊆ [n] \ (range a' ∪ range b')` of functor-morphing simple classes of
   `Aut (F' ⊕ ⨁_{c ∈ T} F_{c,c})` and `Irr^{M,fm}(Aut F') × Irr((S_rem → Fqˣ))`.

## Source correspondence
* `arXiv:2603.26368v1`, Section 5.2 (`The groups B_n(𝔽_q)`, lines 772–787).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject MonoidalCategory

universe u v

/-! ### 1. Representation transport and abelian characters -/

section Helpers

/-- `IsFunctorMorphing` depends only on the isomorphism class of `U` in `FDRep K (Aut F)`. -/
theorem isFunctorMorphing_congr_iso {R : Type u} [Ring R] {ι : Type*} [Finite ι]
    {M_fam : ι → ModuleCat.{u} R} [∀ i, Finite (M_fam i)]
    {K : Type v} [Field K] [CharZero K] {M : AddSpan M_fam} {F : AddFunctorCat M_fam}
    {U₁ U₂ : FDRep K (Aut F)} (e : U₁ ≅ U₂) :
    IsFunctorMorphing K M F U₁ ↔ IsFunctorMorphing K M F U₂ :=
  ⟨fun ⟨V, hV, hns, ⟨i⟩⟩ ↦ ⟨V, hV, hns, ⟨e.symm ≪≫ i⟩⟩,
   fun ⟨V, hV, hns, ⟨i⟩⟩ ↦ ⟨V, hV, hns, ⟨e ≪≫ i⟩⟩⟩

/-- Canonical equivalence between `((ι → G) →* Kˣ)` and `(ι → (G →* Kˣ))` for a finite index
type `ι`. -/
def piMonoidHomEquiv {K : Type v} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Type*) [CommGroup G] : ((ι → G) →* Kˣ) ≃ (ι → (G →* Kˣ)) where
  toFun χ i :=
    { toFun := fun g ↦ χ (Pi.mulSingle i g)
      map_one' := by simp only [Pi.mulSingle_one, map_one]
      map_mul' := fun g₁ g₂ ↦ by rw [Pi.mulSingle_mul, map_mul] }
  invFun f :=
    { toFun := fun g ↦ ∏ i : ι, f i (g i)
      map_one' := by simp only [Pi.one_apply, map_one, Finset.prod_const_one]
      map_mul' := fun g₁ g₂ ↦ by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib] }
  left_inv χ := MonoidHom.ext fun g ↦ by
    have hg : g = ∏ i : ι, Pi.mulSingle i (g i) := by
      funext j
      rw [Finset.prod_apply, Finset.prod_eq_single j]
      · simp only [Pi.mulSingle_eq_same]
      · intro i _ hij; simp only [Pi.mulSingle_eq_of_ne hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    change (∏ i : ι, χ (Pi.mulSingle i (g i))) = χ g
    rw [← map_prod, ← hg]
  right_inv f := funext fun i ↦ MonoidHom.ext fun g ↦ by
    change (∏ j : ι, f j ((Pi.mulSingle i g : ι → G) j)) = f i g
    rw [Finset.prod_eq_single i]
    · simp only [Pi.mulSingle_eq_same]
    · intro j _ hji; simp only [Pi.mulSingle_eq_of_ne hji, map_one]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private noncomputable def commGroupChar {K : Type v} [Field K] [IsAlgClosed K]
    {A : Type*} [CommGroup A] (S : TauCeti.SimpleClasses (FDRep K A)) : A →* Kˣ :=
  (FDRep.exists_character_eq_of_commute S.repr fun g h ↦ by
    change S.repr.ρ g * S.repr.ρ h = S.repr.ρ h * S.repr.ρ g
    rw [← map_mul, ← map_mul, mul_comm]).choose

private lemma commGroupChar_spec {K : Type v} [Field K] [IsAlgClosed K]
    {A : Type*} [CommGroup A] (S : TauCeti.SimpleClasses (FDRep K A)) (g : A) :
    S.repr.character g = (commGroupChar S g : K) :=
  congrFun (FDRep.exists_character_eq_of_commute S.repr fun x y ↦ by
    change S.repr.ρ x * S.repr.ρ y = S.repr.ρ y * S.repr.ρ x
    rw [← map_mul, ← map_mul, mul_comm]).choose_spec g

/-- Bijection between simple classes of a finite commutative group `A` over an algebraically closed
field `K` and linear characters `A →* Kˣ`. -/
noncomputable def simpleClassesCommGroupEquiv (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (A : Type*) [CommGroup A] [Finite A] :
    TauCeti.SimpleClasses (FDRep K A) ≃ (A →* Kˣ) where
  toFun := commGroupChar
  invFun χ := TauCeti.SimpleClasses.classOf (FDRep.ofLinearCharacter χ)
  left_inv S := by
    let χ := commGroupChar S
    have hch : S.repr.character = (FDRep.ofLinearCharacter (k := K) χ).character :=
      funext fun g ↦ (commGroupChar_spec S g).trans (FDRep.char_ofLinearCharacter χ g).symm
    obtain ⟨e⟩ := FDRep.nonempty_iso_of_character_eq S.repr (FDRep.ofLinearCharacter (k := K) χ) hch
    change TauCeti.SimpleClasses.classOf (FDRep.ofLinearCharacter (k := K) χ) = S
    rw [← TauCeti.SimpleClasses.classOf_repr S, TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact ⟨e.symm⟩
  right_inv χ := by
    let S := TauCeti.SimpleClasses.classOf (FDRep.ofLinearCharacter (k := K) χ)
    have hch : S.repr.character = (FDRep.ofLinearCharacter (k := K) χ).character :=
      FDRep.char_iso (TauCeti.SimpleClasses.classOfReprIso (FDRep.ofLinearCharacter (k := K) χ))
    exact MonoidHom.ext fun g ↦ Units.ext <|
      (commGroupChar_spec S g).symm.trans (by rw [congrFun hch g, FDRep.char_ofLinearCharacter])

private lemma simple_actionRes_of_mulEquiv {K : Type v} [Field K] {G H : Type*} [Monoid G]
    [Monoid H] (e : G ≃* H) (X : FDRep K H) [Simple X] :
    Simple ((Action.res (FGModuleCat K) e.toMonoidHom).obj X) :=
  CategoryTheory.simple_obj (Action.resEquiv (FGModuleCat K) e).functor X

private lemma simple_externalTensor {K : Type v} [Field K] [IsAlgClosed K] {G H : Type*}
    [Monoid G] [Monoid H] (V : FDRep K G) (W : FDRep K H) [Simple V] [Simple W] :
    Simple (V.externalTensor W) :=
  @FDRep.simple_of_isIrreducible _ _ _ _ (V.externalTensor W)
    (Representation.isIrreducible_externalTensor V.ρ W.ρ
      (FDRep.isIrreducible_of_simple V) (FDRep.isIrreducible_of_simple W))

private noncomputable def externalTensorIso {K : Type v} [CommRing K] {G H : Type*}
    [Monoid G] [Monoid H] {V₁ V₂ : FDRep K G} {W₁ W₂ : FDRep K H}
    (eV : V₁ ≅ V₂) (eW : W₁ ≅ W₂) :
    V₁.externalTensor W₁ ≅ V₂.externalTensor W₂ where
  hom := FDRep.externalTensorMap eV.hom eW.hom
  inv := FDRep.externalTensorMap eV.inv eW.inv
  hom_inv_id := by
    rw [← FDRep.externalTensorMap_comp, eV.hom_inv_id, eW.hom_inv_id, FDRep.externalTensorMap_id]
  inv_hom_id := by
    rw [← FDRep.externalTensorMap_comp, eV.inv_hom_id, eW.inv_hom_id, FDRep.externalTensorMap_id]

end Helpers

/-! ### 2. Corollary 5.6: External Tensor Decomposition and Singleton Reduction -/

section Corollary56

/-- **Corollary 5.6 (external tensor decomposition, lines 773–778)**: every simple representation
`U` of `Aut (singletonExtFunctor Fq n a' b' hab' c)` is uniquely isomorphic to the external tensor
product of a simple `V'` of `Aut F'` and a `Fin r`-tuple of characters `ψ_j : Fqˣ →* Kˣ`. -/
theorem corollary_5_6_simple_decomposes {Fq : Type u} [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n)
    (hc : Function.Injective c)
    (hdisj : ∀ (i : Fin k) (j : Fin r), c j ≠ a' i ∧ c j ≠ b' i)
    {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    (U : FDRep K (Aut (singletonExtFunctor Fq n a' b' hab' c))) [Simple U] :
    ∃! p : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq n a' b' hab'))) ×
        (Fin r → (Fqˣ →* Kˣ)),
      Nonempty (U ≅ (Action.res (FGModuleCat K)
        (borelSingletonSplitMulEquiv a' b' hab' c hc hdisj).toMonoidHom).obj
          (p.1.repr.externalTensor
            (FDRep.ofLinearCharacter ((piMonoidHomEquiv Fqˣ).symm p.2)))) := by
  classical
  let e := borelSingletonSplitMulEquiv (Fq := Fq) a' b' hab' c hc hdisj
  let resF := Action.res (FGModuleCat K) e.toMonoidHom
  let resB := Action.res (FGModuleCat K) e.symm.toMonoidHom
  have hidB (X : FDRep K (Aut (singletonExtFunctor Fq n a' b' hab' c))) :
      resF.obj (resB.obj X) ≅ X :=
    eqToIso (by
      change (Action.res (FGModuleCat K) e.symm.toMonoidHom ⋙
          Action.res (FGModuleCat K) e.toMonoidHom).obj X = X
      rw [← MonoidHom.actionRes_comp, show e.symm.toMonoidHom.comp e.toMonoidHom =
        MonoidHom.id _ from MonoidHom.ext fun x ↦ e.symm_apply_apply x,
        MonoidHom.actionRes_id]
      rfl)
  have hidF (Y : FDRep K (Aut (intervalBiprod Fq n a' b' hab') × (Fin r → Fqˣ))) :
      resB.obj (resF.obj Y) ≅ Y :=
    eqToIso (by
      change (Action.res (FGModuleCat K) e.toMonoidHom ⋙
          Action.res (FGModuleCat K) e.symm.toMonoidHom).obj Y = Y
      rw [← MonoidHom.actionRes_comp, show e.toMonoidHom.comp e.symm.toMonoidHom =
        MonoidHom.id _ from MonoidHom.ext fun x ↦ e.apply_symm_apply x,
        MonoidHom.actionRes_id]
      rfl)
  let _ : Fintype (Aut (intervalBiprod Fq n a' b' hab')) := Fintype.ofFinite _
  let _ : Fintype (Fin r → Fqˣ) := Fintype.ofFinite _
  let _ : Invertible (Nat.card (Aut (intervalBiprod Fq n a' b' hab')) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (ne_of_gt Nat.card_pos))
  let _ : Invertible (Nat.card (Fin r → Fqˣ) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (ne_of_gt Nat.card_pos))
  let U' := resB.obj U
  have hU' : Simple U' := simple_actionRes_of_mulEquiv e.symm U
  obtain ⟨V, W, hV, hW, ⟨iVW⟩, hUniq⟩ := FDRep.externalTensor_classification U'
  let S := TauCeti.SimpleClasses.classOf V
  let χ : (Fin r → Fqˣ) →* Kˣ := simpleClassesCommGroupEquiv K (Fin r → Fqˣ)
    (TauCeti.SimpleClasses.classOf W)
  let ψ := piMonoidHomEquiv Fqˣ χ
  have hW_iso : W ≅ FDRep.ofLinearCharacter ((piMonoidHomEquiv Fqˣ).symm ψ) := by
    rw [Equiv.symm_apply_apply]
    have hcl : TauCeti.SimpleClasses.classOf W =
        TauCeti.SimpleClasses.classOf (FDRep.ofLinearCharacter (k := K) χ) := by
      change TauCeti.SimpleClasses.classOf W = (simpleClassesCommGroupEquiv K _).symm χ
      simp only [χ, Equiv.symm_apply_apply]
    exact ((TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso W
      (FDRep.ofLinearCharacter (k := K) χ)).mp hcl).some
  have hV_iso : V ≅ S.repr := (TauCeti.SimpleClasses.classOfReprIso V).symm
  have hExt : V.externalTensor W ≅
      S.repr.externalTensor (FDRep.ofLinearCharacter ((piMonoidHomEquiv Fqˣ).symm ψ)) :=
    externalTensorIso hV_iso hW_iso
  refine ⟨⟨S, ψ⟩, ⟨(hidB U).symm ≪≫ resF.mapIso (iVW ≪≫ hExt)⟩, fun ⟨S', ψ'⟩ ⟨j⟩ ↦ ?_⟩
  have hj' : Nonempty (U' ≅
      FDRep.of (Representation.externalTensor S'.repr.ρ
        (FDRep.ofLinearCharacter ((piMonoidHomEquiv Fqˣ).symm ψ')).ρ)) :=
    ⟨(hidF U').symm ≪≫ resB.mapIso (hidB U ≪≫ j) ≪≫ hidF _⟩
  obtain ⟨hSS', hWW'⟩ := hUniq S'.repr
    (FDRep.ofLinearCharacter ((piMonoidHomEquiv Fqˣ).symm ψ')) inferInstance inferInstance hj'
  have hS_eq : S = S' := by
    rw [show S = TauCeti.SimpleClasses.classOf V from rfl,
      ← TauCeti.SimpleClasses.classOf_repr S', TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact hSS'
  have hψ_eq : ψ = ψ' := by
    have hch : Nonempty (FDRep.ofLinearCharacter ((piMonoidHomEquiv Fqˣ).symm ψ) ≅
        FDRep.ofLinearCharacter ((piMonoidHomEquiv Fqˣ).symm ψ')) :=
      ⟨hW_iso.symm ≪≫ hWW'.some⟩
    rw [FDRep.nonempty_iso_ofLinearCharacter_iff] at hch
    exact (piMonoidHomEquiv Fqˣ).symm.injective hch
  exact (Prod.ext hS_eq hψ_eq).symm

/-- **Corollary 5.6 (functor morphing reduction across singleton summands, lines 776–778)**:
a simple external tensor representation `V' ⊠ ψ` of `Aut (F' ⊕ ⨁_{j : Fin r} F_{c_j, c_j})`
arises by functor morphing from `borelMod Fq n` iff `V'` arises by functor morphing from `F'`
and every character `ψ j : Fqˣ →* Kˣ` is nontrivial. -/
theorem corollary_5_6_singleton_reduction {Fq : Type u} [Field Fq] [Finite Fq] {n k r : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (c : Fin r → Fin n)
    (hc : Function.Injective c)
    (hdisj : ∀ (i : Fin k) (j : Fin r), c j ≠ a' i ∧ c j ≠ b' i)
    {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    (V' : FDRep K (Aut (intervalBiprod Fq n a' b' hab'))) [Simple V']
    (ψ : Fin r → (Fqˣ →* Kˣ)) :
    IsFunctorMorphing K (borelMod Fq n) (singletonExtFunctor Fq n a' b' hab' c)
        ((Action.res (FGModuleCat K)
          (borelSingletonSplitMulEquiv a' b' hab' c hc hdisj).toMonoidHom).obj
            (V'.externalTensor
              (FDRep.ofLinearCharacter ((piMonoidHomEquiv Fqˣ).symm ψ)))) ↔
      IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a' b' hab') V' ∧
        ∀ j : Fin r, ψ j ≠ 1 := by
  let a := singletonExtLeft a' c
  let b := singletonExtRight b' c
  let hab := singletonExtLE hab' c
  let F := singletonExtFunctor Fq n a' b' hab' c
  let e := borelSingletonSplitMulEquiv (Fq := Fq) a' b' hab' c hc hdisj
  let χ : (Fin r → Fqˣ) →* Kˣ := (piMonoidHomEquiv Fqˣ).symm ψ
  rw [FDRep.ofLinearCharacter_def]
  let W : FDRep K (Fin r → Fqˣ) := FDRep.of (Representation.ofLinearCharacter χ)
  let U := (Action.res (FGModuleCat K) e.toMonoidHom).obj (V'.externalTensor W)
  have hW_simple : Simple W :=
    @FDRep.simple_of_isIrreducible _ _ _ _ W (Representation.isIrreducible_ofLinearCharacter χ)
  have hVW_simple : Simple (V'.externalTensor W) := simple_externalTensor V' W
  have : Simple U := simple_actionRes_of_mulEquiv e (V'.externalTensor W)
  have hact (g : Aut F) (v : V') (w : W) :
      ((FDRep.ρ U) g) (v ⊗ₜ[K] w) = (V'.ρ (e g).1 v) ⊗ₜ[K] (W.ρ (e g).2 w) := by
    change (Representation.externalTensor V'.ρ W.ρ (e g)) (v ⊗ₜ[K] w) = _
    exact Representation.externalTensor_apply_tmul V'.ρ W.ρ (e g) v w
  have hW_act (h : Fin r → Fqˣ) (w : W) :
      W.ρ h w = (((∏ j : Fin r, ψ j (h j) : Kˣ) : K) • w) := by
    change (Representation.ofLinearCharacter χ h : K →ₗ[K] K) w = _
    rw [Representation.ofLinearCharacter_apply]
    rfl
  by_cases hab_inj : Function.Injective a' ∧ Function.Injective b'
  · have ha : Function.Injective a :=
      injective_singletonExtLeft hab_inj.1 hc (fun i j ↦ (hdisj i j).1)
    have hb : Function.Injective b :=
      injective_singletonExtRight hab_inj.2 hc (fun i j ↦ (hdisj i j).2)
    rw [proposition_5_5_rep_criterion_nontrivial hab ha hb U,
      proposition_5_5_rep_criterion_nontrivial hab' hab_inj.1 hab_inj.2 V']
    have hV_nt : Nontrivial V' := (FDRep.isIrreducible_of_simple V').nontrivial
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V')
    let w₁ : W := (1 : K)
    let f₀ : (TensorProduct K V' W) →ₗ[K] V' := (TensorProduct.rid K V').toLinearMap
    constructor
    · intro h
      refine ⟨fun i l hbl htriv ↦ ?_, fun j hj1 ↦ ?_⟩
      · apply h (Fin.castAdd r i) (Fin.castAdd r l)
          (by simp only [singletonExtRight_castAdd, singletonExtLeft_castAdd, hbl])
        intro φ hφ u
        obtain ⟨hφ1, hφ2⟩ := (parabolic_castAdd_iff hab' hc hdisj i φ).mp hφ
        have hfix : ((FDRep.ρ U) φ : TensorProduct K V' W →ₗ[K] TensorProduct K V' W) =
            LinearMap.id :=
          TensorProduct.ext' fun v w ↦ by
            change ((FDRep.ρ U) φ) (v ⊗ₜ[K] w) = LinearMap.id (v ⊗ₜ[K] w)
            rw [hact, htriv (e φ).1 hφ1 v, hW_act, hφ2]
            simp only [Pi.one_apply, map_one, Finset.prod_const_one, Units.val_one, one_smul]
            rfl
        exact LinearMap.congr_fun hfix u
      · apply h (Fin.natAdd k j) (Fin.natAdd k j)
          (by rw [singletonExtRight_natAdd, singletonExtLeft_natAdd])
        intro φ hφ u
        obtain ⟨hφ1, hφ2⟩ := (parabolic_natAdd_iff hab' hc hdisj j φ).mp hφ
        have hfix : ((FDRep.ρ U) φ : TensorProduct K V' W →ₗ[K] TensorProduct K V' W) =
            LinearMap.id :=
          TensorProduct.ext' fun v w ↦ by
            have hprod : ∏ j' : Fin r, ψ j' ((e φ).2 j') = 1 :=
              Finset.prod_eq_one fun j' _ ↦ by
                by_cases hjj : j' = j
                · subst hjj; rw [hj1, MonoidHom.one_apply]
                · rw [hφ2 j' hjj, map_one]
            change ((FDRep.ρ U) φ) (v ⊗ₜ[K] w) = v ⊗ₜ[K] w
            rw [hact, hφ1, map_one, Module.End.one_eq_id, LinearMap.id_apply,
              hW_act, hprod, Units.val_one, one_smul]
        exact LinearMap.congr_fun hfix u
    · intro ⟨hFM', hψ⟩ i j hbj htriv
      induction i using Fin.addCases with
      | left i₀ =>
        induction j using Fin.addCases with
        | left l₀ =>
          have hbl : b' l₀ = a' i₀ := by
            simpa only [a, b, singletonExtRight_castAdd, singletonExtLeft_castAdd] using hbj
          refine hFM' i₀ l₀ hbl fun φ' hφ' v ↦ ?_
          let φ := e.symm (φ', 1)
          have hφ : φ ∈ parabolicSubgroup (borelIntervalSocle Fq n a b hab (Fin.castAdd r i₀)) :=
            (parabolic_castAdd_iff hab' hc hdisj i₀ φ).mpr
              ⟨by dsimp only [φ]; rw [e.apply_symm_apply]; exact hφ',
               by dsimp only [φ]; rw [e.apply_symm_apply]⟩
          have h0 := htriv φ hφ (v ⊗ₜ[K] w₁)
          rw [hact, hW_act] at h0
          have he1 : (e φ).1 = φ' := by dsimp only [φ]; rw [e.apply_symm_apply]
          have he2 : (e φ).2 = 1 := by dsimp only [φ]; rw [e.apply_symm_apply]
          rw [he1, he2] at h0
          simp only [Pi.one_apply, map_one, Finset.prod_const_one, Units.val_one, one_smul] at h0
          have h1 := congrArg f₀ h0
          change (TensorProduct.rid K V') ((V'.ρ φ' v) ⊗ₜ[K] (1 : K)) =
            (TensorProduct.rid K V') (v ⊗ₜ[K] (1 : K)) at h1
          simpa only [TensorProduct.rid_tmul, one_smul] using h1
        | right j₀ =>
          simp only [singletonExtRight_natAdd, singletonExtLeft_castAdd] at hbj
          exact absurd hbj (hdisj i₀ j₀).1
      | right j₀ =>
        induction j using Fin.addCases with
        | left l₀ =>
          simp only [singletonExtRight_castAdd, singletonExtLeft_natAdd] at hbj
          exact absurd hbj.symm (hdisj l₀ j₀).2
        | right l₀ =>
          have hj0l0 : j₀ = l₀ := by
            simp only [singletonExtRight_natAdd, singletonExtLeft_natAdd] at hbj
            exact hc hbj.symm
          subst hj0l0
          obtain ⟨u, hu⟩ : ∃ u : Fqˣ, ψ j₀ u ≠ 1 := by
            by_contra h1; push Not at h1; exact hψ j₀ (MonoidHom.ext h1)
          let g₀ : Fin r → Fqˣ := Pi.mulSingle j₀ u
          let φ := e.symm (1, g₀)
          have hφ : φ ∈ parabolicSubgroup (borelIntervalSocle Fq n a b hab (Fin.natAdd k j₀)) :=
            (parabolic_natAdd_iff hab' hc hdisj j₀ φ).mpr
              ⟨by dsimp only [φ]; rw [e.apply_symm_apply],
               fun j' hj' ↦ by
                 dsimp only [φ]; rw [e.apply_symm_apply]
                 simp only [g₀, Pi.mulSingle_eq_of_ne hj']⟩
          have h0 := htriv φ hφ (v₀ ⊗ₜ[K] w₁)
          rw [hact, hW_act] at h0
          have he1 : (e φ).1 = 1 := by dsimp only [φ]; rw [e.apply_symm_apply]
          have he2 : (e φ).2 = g₀ := by dsimp only [φ]; rw [e.apply_symm_apply]
          rw [he1, he2, map_one, Module.End.one_eq_id, LinearMap.id_apply] at h0
          have hprod : ∏ j' : Fin r, ψ j' (g₀ j') = ψ j₀ u := by
            rw [Finset.prod_eq_single j₀]
            · simp only [g₀, Pi.mulSingle_eq_same]
            · intro j' _ hj'; simp only [g₀, Pi.mulSingle_eq_of_ne hj', map_one]
            · intro hk; exact absurd (Finset.mem_univ j₀) hk
          rw [hprod, TensorProduct.tmul_smul] at h0
          have h1 := congrArg f₀ h0
          rw [map_smul] at h1
          have hfid : f₀ (v₀ ⊗ₜ[K] w₁) = v₀ := by
            change (TensorProduct.rid K V') (v₀ ⊗ₜ[K] (1 : K)) = v₀
            simp only [TensorProduct.rid_tmul, one_smul]
          rw [hfid] at h1
          have h2 : (((ψ j₀ u : Kˣ) : K) - 1) • v₀ = 0 := by
            rw [sub_smul, h1, one_smul, sub_self]
          exact hu (Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv₀)))
  · refine iff_of_false (fun hFM ↦ hab_inj ?_) (fun ⟨hFM', _⟩ ↦ hab_inj ?_)
    · obtain ⟨ha, hb⟩ := injective_left_of_isFunctorMorphing hFM
      exact ⟨fun i₁ i₂ h ↦ Fin.castAdd_inj.mp (ha (by
          rw [singletonExtLeft_castAdd, singletonExtLeft_castAdd, h])),
        fun i₁ i₂ h ↦ Fin.castAdd_inj.mp (hb (by
          rw [singletonExtRight_castAdd, singletonExtRight_castAdd, h]))⟩
    · exact injective_left_of_isFunctorMorphing hFM'

end Corollary56

/-! ### 3. Corollary 5.7: Disjoint-Union Equivalence Over Singleton Subsets -/

section Corollary57

/-- Subsets `T ⊆ Fin n` disjoint from both `range a'` and `range b'`. -/
abbrev SingletonSupport {n k : ℕ} (a' b' : Fin k → Fin n) : Type :=
  { T : Finset (Fin n) // ∀ x ∈ T, x ∉ Set.range a' ∧ x ∉ Set.range b' }

/-- Functor `F' ⊕ ⨁_{x ∈ T} F_{x,x}` indexed by `T : SingletonSupport a' b'`. -/
noncomputable def singletonSupportFunctor (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ) {k : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (T : SingletonSupport a' b') :
    BorelFunctorCat Fq n :=
  singletonExtFunctor Fq n a' b' hab' (T.1.orderEmbOfFin rfl)

private lemma singletonSupport_disj {n k : ℕ} (a' b' : Fin k → Fin n)
    (T : SingletonSupport a' b') (i : Fin k) (j : Fin T.1.card) :
    T.1.orderEmbOfFin rfl j ≠ a' i ∧ T.1.orderEmbOfFin rfl j ≠ b' i :=
  ⟨fun h ↦ (T.2 _ (Finset.orderEmbOfFin_mem T.1 rfl j)).1 ⟨i, h.symm⟩,
   fun h ↦ (T.2 _ (Finset.orderEmbOfFin_mem T.1 rfl j)).2 ⟨i, h.symm⟩⟩

private theorem singletonSupport_simple_decomposes {Fq : Type u} [Field Fq] [Finite Fq]
    {n k : ℕ} (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i)
    (T : SingletonSupport a' b')
    {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    (U : FDRep K (Aut (singletonSupportFunctor Fq n a' b' hab' T))) [Simple U] :
    ∃! p : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq n a' b' hab'))) ×
        (Fin T.1.card → (Fqˣ →* Kˣ)),
      Nonempty (U ≅ (Action.res (FGModuleCat K)
        (borelSingletonSplitMulEquiv a' b' hab' (T.1.orderEmbOfFin rfl)
          (T.1.orderEmbOfFin rfl).injective (singletonSupport_disj a' b' T)).toMonoidHom).obj
          (p.1.repr.externalTensor
            (FDRep.ofLinearCharacter ((piMonoidHomEquiv Fqˣ).symm p.2)))) :=
  @corollary_5_6_simple_decomposes Fq _ _ n k T.1.card a' b' hab' (T.1.orderEmbOfFin rfl)
    (T.1.orderEmbOfFin rfl).injective (singletonSupport_disj a' b' T) K _ _ _ U ‹Simple U›

private theorem singletonSupport_singleton_reduction {Fq : Type u} [Field Fq] [Finite Fq]
    {n k : ℕ} (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i)
    (T : SingletonSupport a' b')
    {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    (V' : FDRep K (Aut (intervalBiprod Fq n a' b' hab'))) [Simple V']
    (ψ : Fin T.1.card → (Fqˣ →* Kˣ)) :
    IsFunctorMorphing K (borelMod Fq n) (singletonSupportFunctor Fq n a' b' hab' T)
        ((Action.res (FGModuleCat K)
          (borelSingletonSplitMulEquiv a' b' hab' (T.1.orderEmbOfFin rfl)
            (T.1.orderEmbOfFin rfl).injective
            (singletonSupport_disj a' b' T)).toMonoidHom).obj
            (V'.externalTensor
              (FDRep.ofLinearCharacter ((piMonoidHomEquiv Fqˣ).symm ψ)))) ↔
      IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a' b' hab') V' ∧
        ∀ j : Fin T.1.card, ψ j ≠ 1 :=
  corollary_5_6_singleton_reduction a' b' hab' (T.1.orderEmbOfFin rfl)
    (T.1.orderEmbOfFin rfl).injective (singletonSupport_disj a' b' T) V' ψ

private noncomputable def mkSingletonExtRep {Fq : Type u} [Field Fq] [Finite Fq] {n k : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (T : SingletonSupport a' b')
    {K : Type v} [Field K]
    (U' : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq n a' b' hab'))))
    (ψ : Fin T.1.card → (Fqˣ →* Kˣ)) :
    FDRep K (Aut (singletonSupportFunctor Fq n a' b' hab' T)) :=
  (Action.res (FGModuleCat K)
    (borelSingletonSplitMulEquiv a' b' hab' (T.1.orderEmbOfFin rfl)
      (T.1.orderEmbOfFin rfl).injective (singletonSupport_disj a' b' T)).toMonoidHom).obj
    (U'.repr.externalTensor (FDRep.ofLinearCharacter ((piMonoidHomEquiv Fqˣ).symm ψ)))

private lemma simple_mkSingletonExtRep {Fq : Type u} [Field Fq] [Finite Fq] {n k : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i) (T : SingletonSupport a' b')
    {K : Type v} [Field K] [IsAlgClosed K]
    (U' : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq n a' b' hab'))))
    (ψ : Fin T.1.card → (Fqˣ →* Kˣ)) :
    Simple (mkSingletonExtRep a' b' hab' T U' ψ) := by
  let _ := simple_externalTensor U'.repr (FDRep.ofLinearCharacter (k := K)
    ((piMonoidHomEquiv Fqˣ).symm ψ))
  exact simple_actionRes_of_mulEquiv
    (borelSingletonSplitMulEquiv a' b' hab' (T.1.orderEmbOfFin rfl)
      (T.1.orderEmbOfFin rfl).injective (singletonSupport_disj a' b' T)) _

private lemma orderEmbOfFin_eq_of_eq {n : ℕ} {s₁ s₂ : Finset (Fin n)} (h : s₁ = s₂)
    (j : Fin s₁.card) :
    s₁.orderEmbOfFin rfl j = s₂.orderEmbOfFin rfl (Fin.cast (congrArg Finset.card h) j) := by
  subst h
  rfl

private lemma singleton_sigma_eq_of_eq {Fq : Type u} [Field Fq] [Finite Fq] {n k : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i)
    {K : Type v} [Field K] [CharZero K]
    {T₁ T₂ : SingletonSupport a' b'}
    (U' : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq n a' b' hab'))))
    (ψ₁ : Fin T₁.1.card → (Fqˣ →* Kˣ))
    [inst₁ : Simple (mkSingletonExtRep a' b' hab' T₁ U' ψ₁)]
    {hU₁ : IsFunctorMorphing K (borelMod Fq n) (singletonSupportFunctor Fq n a' b' hab' T₁)
      (TauCeti.SimpleClasses.classOf (mkSingletonExtRep a' b' hab' T₁ U' ψ₁)).repr}
    (U₂ : TauCeti.SimpleClasses (FDRep K (Aut (singletonSupportFunctor Fq n a' b' hab' T₂))))
    {hU₂ : IsFunctorMorphing K (borelMod Fq n) (singletonSupportFunctor Fq n a' b' hab' T₂)
      U₂.repr}
    (hT : T₁ = T₂)
    (ψ₂ : Fin T₂.1.card → (Fqˣ →* Kˣ))
    (hψ : ∀ j : Fin T₁.1.card,
      ψ₁ j = ψ₂ (Fin.cast (congrArg (fun S : SingletonSupport a' b' ↦ S.1.card) hT) j))
    (hiso : Nonempty (U₂.repr ≅ mkSingletonExtRep a' b' hab' T₂ U' ψ₂)) :
    (⟨T₁, ⟨TauCeti.SimpleClasses.classOf (mkSingletonExtRep a' b' hab' T₁ U' ψ₁), hU₁⟩⟩ :
      Σ T : SingletonSupport a' b',
        { U : TauCeti.SimpleClasses
            (FDRep K (Aut (singletonSupportFunctor Fq n a' b' hab' T))) //
          IsFunctorMorphing K (borelMod Fq n)
            (singletonSupportFunctor Fq n a' b' hab' T) U.repr }) =
    ⟨T₂, ⟨U₂, hU₂⟩⟩ := by
  subst hT
  have hψ_eq : ψ₁ = ψ₂ := funext hψ
  subst hψ_eq
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  change TauCeti.SimpleClasses.classOf (mkSingletonExtRep a' b' hab' T₁ U' ψ₁) = U₂
  rw [← TauCeti.SimpleClasses.classOf_repr U₂, TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]
  exact ⟨hiso.some.symm⟩

private abbrev SingletonRem {n k : ℕ} (a' b' : Fin k → Fin n) : Type :=
  { s : Fin n // s ∉ Set.range a' ∧ s ∉ Set.range b' }

private noncomputable def sremCharEquiv (Fq : Type u) [Field Fq] [Finite Fq]
    {n k : ℕ} (a' b' : Fin k → Fin n)
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    TauCeti.SimpleClasses (FDRep K (SingletonRem a' b' → Fqˣ)) ≃
      (SingletonRem a' b' → (Fqˣ →* Kˣ)) :=
  let _ := Classical.decEq (SingletonRem a' b')
  (simpleClassesCommGroupEquiv K (SingletonRem a' b' → Fqˣ)).trans (piMonoidHomEquiv Fqˣ)

private noncomputable def mkSupportOfPsi {Fq : Type u} [Field Fq] {n k : ℕ}
    (a' b' : Fin k → Fin n) {K : Type v} [Field K]
    (ψAll : SingletonRem a' b' → (Fqˣ →* Kˣ)) : SingletonSupport a' b' := by
  classical
  exact ⟨Finset.univ.filter fun x ↦
    ∃ hx : x ∉ Set.range a' ∧ x ∉ Set.range b', ψAll ⟨x, hx⟩ ≠ 1,
    fun _ hx ↦ (Finset.mem_filter.mp hx).2.1⟩

private lemma mem_mkSupportOfPsi_iff {Fq : Type u} [Field Fq] {n k : ℕ}
    (a' b' : Fin k → Fin n) {K : Type v} [Field K]
    (ψAll : SingletonRem a' b' → (Fqˣ →* Kˣ)) (x : Fin n) :
    x ∈ (mkSupportOfPsi a' b' ψAll).1 ↔
      ∃ hx : x ∉ Set.range a' ∧ x ∉ Set.range b', ψAll ⟨x, hx⟩ ≠ 1 := by
  classical
  change x ∈ Finset.univ.filter (fun x ↦
    ∃ hx : x ∉ Set.range a' ∧ x ∉ Set.range b', ψAll ⟨x, hx⟩ ≠ 1) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable def mkPsiTOfSupport {Fq : Type u} [Field Fq] {n k : ℕ}
    (a' b' : Fin k → Fin n) (T : SingletonSupport a' b') {K : Type v} [Field K]
    (ψAll : SingletonRem a' b' → (Fqˣ →* Kˣ)) : Fin T.1.card → (Fqˣ →* Kˣ) := fun j ↦
  ψAll ⟨T.1.orderEmbOfFin rfl j, T.2 _ (Finset.orderEmbOfFin_mem T.1 rfl j)⟩

private noncomputable def extendPsiOfSupport {Fq : Type u} [Field Fq] {n k : ℕ}
    (a' b' : Fin k → Fin n) (T : SingletonSupport a' b') {K : Type v} [Field K]
    (ψ : Fin T.1.card → (Fqˣ →* Kˣ)) : SingletonRem a' b' → (Fqˣ →* Kˣ) := by
  classical
  exact fun s ↦ if hs : s.1 ∈ T.1 then ψ ((T.1.orderIsoOfFin rfl).symm ⟨s.1, hs⟩) else 1

private lemma extendPsiOfSupport_apply {Fq : Type u} [Field Fq] {n k : ℕ}
    (a' b' : Fin k → Fin n) (T : SingletonSupport a' b') {K : Type v} [Field K]
    (ψ : Fin T.1.card → (Fqˣ →* Kˣ)) (s : SingletonRem a' b') :
    extendPsiOfSupport a' b' T ψ s =
      by
        classical
        exact if hs : s.1 ∈ T.1 then ψ ((T.1.orderIsoOfFin rfl).symm ⟨s.1, hs⟩) else 1 := by
  classical
  rfl

private noncomputable def unionToFun (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ) {k : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i)
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    (Σ T : SingletonSupport a' b',
      { U : TauCeti.SimpleClasses
          (FDRep K (Aut (singletonSupportFunctor Fq n a' b' hab' T))) //
        IsFunctorMorphing K (borelMod Fq n)
          (singletonSupportFunctor Fq n a' b' hab' T) U.repr }) →
      { U' : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq n a' b' hab'))) //
        IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a' b' hab') U'.repr } ×
      TauCeti.SimpleClasses (FDRep K (SingletonRem a' b' → Fqˣ))
  | ⟨T, ⟨U, hU⟩⟩ =>
    let dec := (singletonSupport_simple_decomposes a' b' hab' T U.repr).choose
    let hdec := (singletonSupport_simple_decomposes a' b' hab' T U.repr).choose_spec.1
    have hFM' : IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a' b' hab')
        dec.1.repr := by
      have h' := hdec.some
      rw [isFunctorMorphing_congr_iso h', singletonSupport_singleton_reduction] at hU
      exact hU.1
    (⟨dec.1, hFM'⟩, (sremCharEquiv Fq a' b' K).symm (extendPsiOfSupport a' b' T dec.2))

private noncomputable def unionInvFun (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ) {k : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i)
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    { U' : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq n a' b' hab'))) //
        IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a' b' hab') U'.repr } ×
      TauCeti.SimpleClasses (FDRep K (SingletonRem a' b' → Fqˣ)) →
    (Σ T : SingletonSupport a' b',
      { U : TauCeti.SimpleClasses
          (FDRep K (Aut (singletonSupportFunctor Fq n a' b' hab' T))) //
        IsFunctorMorphing K (borelMod Fq n)
          (singletonSupportFunctor Fq n a' b' hab' T) U.repr })
  | ⟨⟨U', hU'⟩, C⟩ =>
    let ψAll := sremCharEquiv Fq a' b' K C
    let T := mkSupportOfPsi a' b' ψAll
    let ψT := mkPsiTOfSupport a' b' T ψAll
    have hψT : ∀ j : Fin T.1.card, ψT j ≠ 1 := fun j ↦ by
      have hm := (mem_mkSupportOfPsi_iff a' b' ψAll (T.1.orderEmbOfFin rfl j)).mp
        (Finset.orderEmbOfFin_mem T.1 rfl j)
      exact hm.2
    let M := mkSingletonExtRep a' b' hab' T U' ψT
    let _ := simple_mkSingletonExtRep a' b' hab' T U' ψT
    ⟨T, ⟨TauCeti.SimpleClasses.classOf M, by
      rw [isFunctorMorphing_congr_iso (TauCeti.SimpleClasses.classOfReprIso M)]
      dsimp only [M, mkSingletonExtRep]
      rw [singletonSupport_singleton_reduction]
      exact ⟨hU', hψT⟩⟩⟩

private theorem union_left_inv (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ) {k : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i)
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (x : Σ T : SingletonSupport a' b',
      { U : TauCeti.SimpleClasses
          (FDRep K (Aut (singletonSupportFunctor Fq n a' b' hab' T))) //
        IsFunctorMorphing K (borelMod Fq n)
          (singletonSupportFunctor Fq n a' b' hab' T) U.repr }) :
    unionInvFun Fq n a' b' hab' K (unionToFun Fq n a' b' hab' K x) = x := by
  classical
  rcases x with ⟨T, ⟨U, hU⟩⟩
  dsimp only [unionToFun, unionInvFun]
  set dec := (singletonSupport_simple_decomposes a' b' hab' T U.repr).choose
  have hdec := (singletonSupport_simple_decomposes a' b' hab' T U.repr).choose_spec
  have hFM' : IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a' b' hab')
      dec.1.repr ∧ ∀ j : Fin T.1.card, dec.2 j ≠ 1 := by
    have := hdec.1.some
    rwa [isFunctorMorphing_congr_iso this, singletonSupport_singleton_reduction] at hU
  have heq : sremCharEquiv Fq a' b' K
      ((sremCharEquiv Fq a' b' K).symm (extendPsiOfSupport a' b' T dec.2)) =
      extendPsiOfSupport a' b' T dec.2 := Equiv.apply_symm_apply _ _
  set T₁ := mkSupportOfPsi a' b' (sremCharEquiv Fq a' b' K
      ((sremCharEquiv Fq a' b' K).symm (extendPsiOfSupport a' b' T dec.2)))
  have hT_eq : T₁.1 = T.1 := by
    ext x
    rw [mem_mkSupportOfPsi_iff, heq]
    constructor
    · rintro ⟨hx, hne⟩
      by_contra hxT
      rw [extendPsiOfSupport_apply, dite_eq_right (fun h ↦ absurd h hxT)] at hne
      exact hne rfl
    · intro hxT
      refine ⟨T.2 x hxT, ?_⟩
      rw [extendPsiOfSupport_apply, dite_eq_left hxT]
      exact hFM'.2 _
  have hT_sub : T₁ = T := Subtype.ext hT_eq
  let _ := simple_mkSingletonExtRep a' b' hab' T₁ dec.1
    (mkPsiTOfSupport a' b' T₁ (sremCharEquiv Fq a' b' K
      ((sremCharEquiv Fq a' b' K).symm (extendPsiOfSupport a' b' T dec.2))))
  refine singleton_sigma_eq_of_eq a' b' hab' dec.1 _ U hT_sub dec.2 (fun j ↦ ?_) hdec.1
  dsimp only [mkPsiTOfSupport]
  have hmem_eq : T₁.1.orderEmbOfFin rfl j =
      T.1.orderEmbOfFin rfl (Fin.cast (congrArg Finset.card hT_eq) j) :=
    orderEmbOfFin_eq_of_eq hT_eq j
  have hxT : T₁.1.orderEmbOfFin rfl j ∈ T.1 := by
    rw [hmem_eq]
    exact Finset.orderEmbOfFin_mem T.1 rfl _
  rw [congrFun heq _, extendPsiOfSupport_apply, dite_eq_left hxT]
  have hsub_eq : (⟨T₁.1.orderEmbOfFin rfl j, hxT⟩ : T.1) =
      T.1.orderIsoOfFin rfl (Fin.cast (congrArg Finset.card hT_eq) j) :=
    Subtype.ext hmem_eq
  rw [hsub_eq, (T.1.orderIsoOfFin rfl).symm_apply_apply]

private theorem union_right_inv (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ) {k : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i)
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (y : { U' : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq n a' b' hab'))) //
        IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a' b' hab') U'.repr } ×
      TauCeti.SimpleClasses (FDRep K (SingletonRem a' b' → Fqˣ))) :
    unionToFun Fq n a' b' hab' K (unionInvFun Fq n a' b' hab' K y) = y := by
  classical
  rcases y with ⟨⟨U', hU'⟩, C⟩
  dsimp only [unionInvFun, unionToFun]
  let ψAll := sremCharEquiv Fq a' b' K C
  let T := mkSupportOfPsi a' b' ψAll
  let ψT := mkPsiTOfSupport a' b' T ψAll
  let M := mkSingletonExtRep a' b' hab' T U' ψT
  let _ := simple_mkSingletonExtRep a' b' hab' T U' ψT
  let U := TauCeti.SimpleClasses.classOf M
  have hdec_uniq : (singletonSupport_simple_decomposes a' b' hab' T U.repr).choose = (U', ψT) :=
    ((singletonSupport_simple_decomposes a' b' hab' T U.repr).choose_spec.2
      (U', ψT) ⟨TauCeti.SimpleClasses.classOfReprIso M⟩).symm
  refine Prod.ext (Subtype.ext ?_) ?_
  · exact congrArg Prod.fst hdec_uniq
  · have h2 : (singletonSupport_simple_decomposes a' b' hab' T U.repr).choose.2 = ψT :=
      congrArg Prod.snd hdec_uniq
    have hext : extendPsiOfSupport a' b' T
        (singletonSupport_simple_decomposes a' b' hab' T U.repr).choose.2 = ψAll := by
      rw [h2]
      funext s
      rw [extendPsiOfSupport_apply]
      split_ifs with hs
      · dsimp only [ψT, mkPsiTOfSupport]
        have hc_eq : T.1.orderEmbOfFin rfl ((T.1.orderIsoOfFin rfl).symm ⟨s.1, hs⟩) = s.1 :=
          congrArg Subtype.val ((T.1.orderIsoOfFin rfl).apply_symm_apply ⟨s.1, hs⟩)
        exact congrArg (fun x : SingletonRem a' b' ↦ ψAll x) (Subtype.ext hc_eq)
      · by_contra hne
        exact hs ((mem_mkSupportOfPsi_iff a' b' ψAll s.1).mpr ⟨s.2, fun h ↦ hne h.symm⟩)
    change (sremCharEquiv Fq a' b' K).symm (extendPsiOfSupport a' b' T _) = C
    rw [hext]
    exact (sremCharEquiv Fq a' b' K).symm_apply_apply C

/-- **Corollary 5.7 (lines 781–786, valid for all `q ≥ 2`)**:
`Σ T, Irr^{M,fm}(Aut (F' ⊕ ⨁_{c ∈ T} F_{c,c})) ≃ Irr^{M,fm}(Aut F') × Irr((S_rem → Fqˣ))`,
where `S_rem = {s : Fin n // s ∉ range a' ∧ s ∉ range b'}`. At `q = 2` both sides collapse to
`T = ∅` paired with the trivial character. -/
noncomputable def corollary_5_7_union_equiv (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ) {k : ℕ}
    (a' b' : Fin k → Fin n) (hab' : ∀ i : Fin k, a' i ≤ b' i)
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    (Σ T : SingletonSupport a' b',
      { U : TauCeti.SimpleClasses
          (FDRep K (Aut (singletonSupportFunctor Fq n a' b' hab' T))) //
        IsFunctorMorphing K (borelMod Fq n)
          (singletonSupportFunctor Fq n a' b' hab' T) U.repr }) ≃
      { U' : TauCeti.SimpleClasses (FDRep K (Aut (intervalBiprod Fq n a' b' hab'))) //
        IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a' b' hab') U'.repr } ×
      TauCeti.SimpleClasses
        (FDRep K ({ s : Fin n // s ∉ Set.range a' ∧ s ∉ Set.range b' } → Fqˣ)) where
  toFun := unionToFun Fq n a' b' hab' K
  invFun := unionInvFun Fq n a' b' hab' K
  left_inv := union_left_inv Fq n a' b' hab' K
  right_inv := union_right_inv Fq n a' b' hab' K

end Corollary57

end Papers.arxiv_2603_26368
