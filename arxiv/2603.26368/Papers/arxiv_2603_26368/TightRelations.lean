module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26368.TopSubrepresentation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.RingTheory.Artinian.Module
import TauCeti.CategoryTheory.Preadditive.Schur
import TauCeti.CategoryTheory.Semisimple.DualBasis
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RingTheory.KrullSchmidt.Cancellation

/-!
# Functor Morphing, `F`-Tight Relations, and Alternating Coefficients

1. Def. 2.3 (`morphedMultiplicityRep`, `morphedRep`, `IsFunctorMorphing`), kernel criterion
   (`isFunctorMorphing_iff_ker_phiMap_le`), and Remark 2.4 (`Action.res` self-morphing).
2. `sndSubfunctor`, Lemma 3.14 (`split_of_graphSubfunctor_le`, `graphSupSndIso`), Def. 3.12
   (`barHomSpanOp`, `barIrredundantHomOp`), Prop. 3.13, Lemma 3.15, and Lemma 3.17.
3. Section 4: Lemma 4.1 (`graphSubfunctor_le_iff_range_sub_le`), `altCoeff`, and Lemma 4.2.

## Source correspondence
* `arXiv:2603.26368v1`, Sec. 1 (Lemma 1.1), Sec. 2.1 (Theorem B, Def. 2.3, Remark 2.4),
  Sec. 3 (Def. 3.12, Prop. 3.13, Lemmas 3.14, 3.15, 3.17), and Sec. 4 (Lemmas 4.1–4.2).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject MonoidalCategory

universe w u v

private lemma end_of_sum {C : Type*} [Category* C] [Preadditive C] {X : C} {α : Type*}
    (s : Finset α) (g : α → (X ⟶ X)) : End.of (∑ a ∈ s, g a) = ∑ a ∈ s, End.of (g a) :=
  End.ext (by simp [End.sum_asHom])

section BiprodHelpers

variable {R : Type u} [Ring R] {ι : Type w} {M_fam : ι → ModuleCat.{u} R}

private lemma biprodObjAddEquiv_map_app {A B C D : AddFunctorCat M_fam} (f : A ⟶ B) (g : C ⟶ D)
    (N : AddSpan M_fam) (w : (A ⊞ C).1.obj N) :
    biprodObjAddEquiv B D N ((biprod.map f g).hom.app N w) =
      (f.hom.app N (biprodObjAddEquiv A C N w).1,
        g.hom.app N (biprodObjAddEquiv A C N w).2) := by
  rw [biprodObjAddEquiv_apply, biprodObjAddEquiv_apply, ← AddFunctorCat.hom_comp_app_apply,
    ← AddFunctorCat.hom_comp_app_apply, biprod.map_fst, biprod.map_snd]; rfl

private lemma biprod_desc_symm_app {A B C : AddFunctorCat M_fam} (i₁ : A ⟶ C) (i₂ : B ⟶ C)
    (N : AddSpan M_fam) (x : A.1.obj N) (y : B.1.obj N) :
    (biprod.desc i₁ i₂).hom.app N ((biprodObjAddEquiv A B N).symm (x, y)) =
      i₁.hom.app N x + i₂.hom.app N y := by
  rw [biprodObjAddEquiv_symm_apply, map_add, ← AddFunctorCat.hom_comp_app_apply,
    ← AddFunctorCat.hom_comp_app_apply, biprod.inl_desc, biprod.inr_desc]

end BiprodHelpers

/-! ### 1. Definition 2.3 (Functor Morphing), Theorem B (Simplicity), and Remark 2.4 -/

section FunctorMorphing

variable {R : Type u} [Ring R] {ι : Type w} [Finite ι]
  {M_fam : ι → ModuleCat.{u} R} [∀ i, Finite (M_fam i)]

private def homObjToEnd (M : AddSpan M_fam) (h : (homFunctor M_fam M).1.obj M) : M ⟶ M := h
private def endToHomObj (M : AddSpan M_fam) (h : M ⟶ M) : (homFunctor M_fam M).1.obj M := h

private noncomputable def homFunctorRegHom (K : Type v) [Field K] (M : AddSpan M_fam)
    (V : FDRep K (Aut M)) (v₀ : V) : linearizeRep K (homFunctor M_fam M) M ⟶ V := by
  classical
  exact linearizeRepDesc
    (fun h ↦ if hg : ∃ g : Aut M, g.asIso.hom = homObjToEnd M h then V.ρ hg.choose v₀ else 0)
    fun x h ↦ by
      let h' : M ⟶ M := homObjToEnd M h
      have hact : homObjToEnd M ((homFunctor M_fam M).1.map x.asIso.hom h) = h' ≫ x.asIso.hom :=
        homFunctor_obj_map_apply M_fam x.asIso.hom h'
      change (if hg₁ : ∃ g : Aut M, g.asIso.hom = homObjToEnd M
          ((homFunctor M_fam M).1.map x.asIso.hom h) then V.ρ hg₁.choose v₀ else 0) =
        V.ρ x (if hg₂ : ∃ g : Aut M, g.asIso.hom = h' then V.ρ hg₂.choose v₀ else 0)
      rw [hact]
      by_cases h₁ : ∃ g : Aut M, g.asIso.hom = h' ≫ x.asIso.hom <;>
        by_cases h₂ : ∃ g : Aut M, g.asIso.hom = h' <;> simp only [h₁, h₂, ↓reduceDIte]
      · rw [show h₁.choose = x * h₂.choose from Aut.ext (Iso.ext (by
          rw [aut_mul_asIso_hom, h₂.choose_spec, h₁.choose_spec])), map_mul, mul_apply_eq_comp]
      · exact absurd ⟨x⁻¹ * h₁.choose, by rw [aut_mul_asIso_hom, h₁.choose_spec,
          aut_inv_asIso_hom, Category.assoc, x.asIso.hom_inv_id, Category.comp_id]⟩ h₂
      · exact absurd ⟨x * h₂.choose, by rw [aut_mul_asIso_hom, h₂.choose_spec]⟩ h₁
      · rw [map_zero]

private lemma homFunctorRegHom_aut_basisVec (K : Type v) [Field K] (M : AddSpan M_fam)
    (V : FDRep K (Aut M)) (v₀ : V) (g : Aut M) :
    fdRepHomLinearMap (homFunctorRegHom K M V v₀)
        (basisVec K (homFunctor M_fam M) M (endToHomObj M g.asIso.hom)) = V.ρ g v₀ := by
  classical
  unfold homFunctorRegHom; rw [linearizeRepDesc_basisVec]
  have hex : ∃ g' : Aut M, g'.asIso.hom = homObjToEnd M (endToHomObj M g.asIso.hom) := ⟨g, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex),
    show hex.choose = g from Aut.ext (Iso.ext hex.choose_spec)]

private lemma homFunctorRegHom_not_aut_basisVec (K : Type v) [Field K] (M : AddSpan M_fam)
    (V : FDRep K (Aut M)) (v₀ : V) {h : (homFunctor M_fam M).1.obj M}
    (hnot : ¬ ∃ g : Aut M, g.asIso.hom = homObjToEnd M h) :
    fdRepHomLinearMap (homFunctorRegHom K M V v₀) (basisVec K (homFunctor M_fam M) M h) = 0 := by
  classical
  unfold homFunctorRegHom; rw [linearizeRepDesc_basisVec, dite_eq_right_of_eq_false (eq_false hnot)]

/-- Multiplicity space `U_V = Hom_{Aut M}(V, topSubrep K M F)` as a left `FDRep K (Aut F)` via
postcomposition `α • f = f ≫ (phiMap K M F (of α)).asHom`. -/
@[expose] noncomputable def morphedMultiplicityRep (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) (V : FDRep K (Aut M)) : FDRep K (Aut F) :=
  FDRep.of ({
    toFun := fun α ↦
      { toFun := fun f ↦ f ≫ (phiMap K M F (MonoidAlgebra.of K (Aut F) α)).asHom
        map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
        map_smul' := fun _ _ ↦ Linear.smul_comp _ _ _ _ _ _ }
    map_one' := LinearMap.ext fun _ ↦ by simp
    map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
      rw [MonoidHom.map_mul, map_mul, End.mul_asHom, mul_apply_eq_comp]; dsimp
      rw [Category.assoc] } :
    Representation K (Aut F) (V ⟶ topSubrep K M F))

/-- **Definition 2.3 (Morphed representation `U_V^*`)**: `Aut F`-representation on
`Hom_{Aut M}(topSubrep K M F, V)` given by `α • ψ = (phiMap K M F (of α⁻¹)).asHom ≫ ψ`. -/
@[expose] noncomputable def morphedRep (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) (V : FDRep K (Aut M)) : FDRep K (Aut F) :=
  FDRep.of ({
    toFun := fun α ↦
      { toFun := fun ψ ↦ (phiMap K M F (MonoidAlgebra.of K (Aut F) α⁻¹)).asHom ≫ ψ
        map_add' := fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun _ _ ↦ Linear.comp_smul _ _ _ _ _ _ }
    map_one' := LinearMap.ext fun _ ↦ by simp
    map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
      rw [mul_inv_rev, MonoidHom.map_mul, map_mul, End.mul_asHom, mul_apply_eq_comp]; dsimp
      rw [Category.assoc] } :
    Representation K (Aut F) (topSubrep K M F ⟶ V))

/-- Canonical antipode `K[G] →ₐ[K] K[G]ᵐᵒᵖ` sending `[g] ↦ op [g⁻¹]`. -/
@[expose] noncomputable def groupAlgebraAntipode (K : Type v) [Field K] (G : Type*) [Group G] :
    MonoidAlgebra K G →ₐ[K] (MonoidAlgebra K G)ᵐᵒᵖ :=
  MonoidAlgebra.lift K (MonoidAlgebra K G)ᵐᵒᵖ G ({
    toFun := fun g ↦ MulOpposite.op (MonoidAlgebra.of K G g⁻¹)
    map_one' := by rw [inv_one, MonoidHom.map_one, MulOpposite.op_one]
    map_mul' := fun _ _ ↦ by rw [mul_inv_rev, MonoidHom.map_mul, MulOpposite.op_mul] } :
    G →* (MonoidAlgebra K G)ᵐᵒᵖ)

theorem groupAlgebraAntipode_of (K : Type v) [Field K] {G : Type*} [Group G] (g : G) :
    (groupAlgebraAntipode K G (MonoidAlgebra.of K G g)).unop = MonoidAlgebra.of K G g⁻¹ := by
  simp [groupAlgebraAntipode]

@[simp] theorem groupAlgebraAntipode_single_one (K : Type v) [Field K] {G : Type*} [Group G]
    (g : G) : (groupAlgebraAntipode K G (MonoidAlgebra.single g (1 : K))).unop =
      MonoidAlgebra.single g⁻¹ (1 : K) := by
  rw [← MonoidAlgebra.of_apply, ← MonoidAlgebra.of_apply, groupAlgebraAntipode_of]

theorem morphedRep_asAlgebraHom_antipode (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) (V : FDRep K (Aut M)) (r : MonoidAlgebra K (Aut F))
    (ψ : morphedRep K M F V) :
    Representation.asAlgebraHom (morphedRep K M F V).ρ
        (groupAlgebraAntipode K (Aut F) r).unop ψ = (phiMap K M F r).asHom ≫ ψ := by
  let ψ' : topSubrep K M F ⟶ V := ψ; change _ = (phiMap K M F r).asHom ≫ ψ'
  induction r using MonoidAlgebra.induction_on with
  | of _ => rw [groupAlgebraAntipode_of, Representation.asAlgebraHom_of]; rfl
  | add _ _ ha hb => rw [map_add, MulOpposite.unop_add, map_add, LinearMap.add_apply, ha, hb,
      map_add, End.add_asHom, Preadditive.add_comp]; rfl
  | smul _ _ ha => rw [map_smul, MulOpposite.unop_smul, map_smul, LinearMap.smul_apply, ha,
      map_smul, End.smul_asHom, Linear.smul_comp]; rfl

/-- Canonical `Aut F`-equivariant isomorphism identifying `morphedRep K M F V` with the dual
`Representation.dual` of `morphedMultiplicityRep K M F V` when `K` is algebraically closed. -/
noncomputable def morphedRepDualIso (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) (V : FDRep K (Aut M)) [Simple V] :
    morphedRep K M F V ≅ FDRep.of (Representation.dual (morphedMultiplicityRep K M F V).ρ) :=
  let _ := TauCeti.isPerfPair_homPairing (k := K) V (topSubrep K M F)
  LinearEquiv.toFDRepIso (TauCeti.homPairing K V (topSubrep K M F)).flip.toPerfPair
    fun _ _ ↦ LinearMap.ext fun f ↦ (TauCeti.homPairing_comp f _ _).symm

/-- **Theorem B (Simplicity)**: whenever `V` appears in `topSubrep K M F`, `morphedRep K M F V`
is a simple object of `FDRep K (Aut F)`. -/
theorem simple_morphedRep (hIndec : ∀ i, Indecomposable (M_fam i)) (K : Type v) [Field K]
    [CharZero K] [IsAlgClosed K] (M : AddSpan M_fam) (F : AddFunctorCat M_fam)
    (V : FDRep K (Aut M)) [Simple V] (hne : ¬ Subsingleton (topSubrep K M F ⟶ V)) :
    Simple (morphedRep K M F V) := by
  classical
  have : Nontrivial (morphedRep K M F V) := not_subsingleton_iff_nontrivial.mp hne
  rw [FDRep.simple_iff_isIrreducible]
  refine Representation.isIrreducible_of_asAlgebraHom_surjective (morphedRep K M F V).ρ fun T ↦ ?_
  let W := topSubrep K M F; let b := Module.finBasis K (V ⟶ W); let T' : Module.End K (W ⟶ V) := T
  let f : W ⟶ W := ∑ i, ∑ j, (b.homDual.repr (T' (b.homDual j)) i) • (b.homDual i ≫ b j)
  obtain ⟨r, hr⟩ := phiMap_surjective hIndec K M F (End.of f)
  refine ⟨(groupAlgebraAntipode K (Aut F) r).unop, LinearMap.ext fun ψ ↦ ?_⟩
  let ψ' : W ⟶ V := ψ; rw [morphedRep_asAlgebraHom_antipode K M F V r ψ, hr]
  change f ≫ ψ' = T' ψ'; rw [← b.homDual.sum_repr ψ', Preadditive.comp_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Linear.comp_smul, map_smul]; congr 1
  change (∑ i, ∑ j, (b.homDual.repr (T' (b.homDual j)) i) • (b.homDual i ≫ b j)) ≫
    b.homDual k = T' (b.homDual k)
  rw [Preadditive.sum_comp]
  have hsum i : (∑ j, (b.homDual.repr (T' (b.homDual j)) i) • (b.homDual i ≫ b j)) ≫
      b.homDual k = (b.homDual.repr (T' (b.homDual k)) i) • b.homDual i := by
    rw [Preadditive.sum_comp, Finset.sum_eq_single k]
    · simp [Category.assoc, Linear.smul_comp]
    · intro j _ hjk; simp [Category.assoc, Linear.smul_comp, b.apply_comp_homDual j k, hjk]
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  rw [Finset.sum_congr rfl (fun i _ ↦ hsum i), Module.Basis.sum_repr]

/-- **Definition 2.3**: a simple `U : FDRep K (Aut F)` arises by **functor morphing** from `M`
if `U ≅ morphedRep K M F V` for some simple `V : FDRep K (Aut M)` appearing in `topSubrep K M F`.
-/
@[expose] def IsFunctorMorphing (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) (U : FDRep K (Aut F)) : Prop :=
  ∃ (V : FDRep K (Aut M)), Simple V ∧ ¬ Subsingleton (topSubrep K M F ⟶ V) ∧
    Nonempty (U ≅ morphedRep K M F V)

theorem isFunctorMorphing_def (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) (U : FDRep K (Aut F)) :
    IsFunctorMorphing K M F U ↔ ∃ (V : FDRep K (Aut M)), Simple V ∧
      ¬ Subsingleton (topSubrep K M F ⟶ V) ∧ Nonempty (U ≅ morphedRep K M F V) := Iff.rfl

private lemma asAlgebraHom_fdRep_iso_apply {K : Type v} [Field K] {G : Type*} [Group G]
    {A B : FDRep K G} (e : A ≅ B) (s : MonoidAlgebra K G) (a : A) :
    e.hom.hom.hom (Representation.asAlgebraHom A.ρ s a) =
      Representation.asAlgebraHom B.ρ s (e.hom.hom.hom a) := by
  induction s using MonoidAlgebra.induction_on with
  | of g =>
    rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
    exact LinearMap.congr_fun (FDRep.hom_hom_hom_comm e.hom g) a
  | add _ _ ha hb => simp only [map_add, LinearMap.add_apply] at ha hb ⊢; rw [ha, hb]
  | smul _ _ ha => simp only [map_smul, LinearMap.smul_apply] at ha ⊢; rw [ha]

/-- Criterion for `IsFunctorMorphing K M F U`: a simple `U : FDRep K (Aut F)` arises by functor
morphing from `M` iff `RingHom.ker (phiMap K M F)` annihilates `U` (via the antipode). -/
theorem isFunctorMorphing_iff_ker_phiMap_le (hIndec : ∀ i, Indecomposable (M_fam i))
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) (U : FDRep K (Aut F)) [Simple U] :
    IsFunctorMorphing K M F U ↔
      ∀ r ∈ RingHom.ker (phiMap K M F),
        Representation.asAlgebraHom U.ρ (groupAlgebraAntipode K (Aut F) r).unop = 0 := by
  classical
  refine ⟨fun ⟨V, _, _, ⟨e⟩⟩ r hr ↦ LinearMap.ext fun u ↦ ?_, fun hker ↦ ?_⟩
  · have h0 : Representation.asAlgebraHom (morphedRep K M F V).ρ
        (groupAlgebraAntipode K (Aut F) r).unop (e.hom.hom.hom u) = 0 := by
      rw [morphedRep_asAlgebraHom_antipode, RingHom.mem_ker.mp hr, End.zero_asHom]; exact zero_comp
    exact (FDRep.isoToLinearEquiv e).injective
      ((asAlgebraHom_fdRep_iso_apply e _ u).trans (h0.trans (map_zero _).symm))
  · have := ((FDRep.simple_iff_isIrreducible U).mp inferInstance).nontrivial
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U); have hsurj := phiMap_surjective hIndec K M F
    let liftPhi e := (hsurj e).choose
    have hliftPhi e : phiMap K M F (liftPhi e) = e := (hsurj e).choose_spec
    have hwell r₁ r₂ (h12 : phiMap K M F r₁ = phiMap K M F r₂) :
        Representation.asAlgebraHom U.ρ (groupAlgebraAntipode K (Aut F) r₁).unop u₀ =
        Representation.asAlgebraHom U.ρ (groupAlgebraAntipode K (Aut F) r₂).unop u₀ :=
      sub_eq_zero.mp <| by
        simpa [map_sub] using congrArg (fun l : Module.End K U ↦ l u₀)
          (hker (r₁ - r₂) (RingHom.mem_ker.mpr (by rw [map_sub, h12, sub_self])))
    let Ψ : End (topSubrep K M F) →ₗ[K] U :=
      { toFun := fun e ↦
          Representation.asAlgebraHom U.ρ (groupAlgebraAntipode K (Aut F) (liftPhi e)).unop u₀
        map_add' := fun e₁ e₂ ↦ by rw [hwell _ (liftPhi e₁ + liftPhi e₂) (by simp [hliftPhi]),
          map_add, MulOpposite.unop_add, map_add, LinearMap.add_apply]
        map_smul' := fun c e ↦ by rw [hwell _ (c • liftPhi e) (by simp [hliftPhi]),
          map_smul, MulOpposite.unop_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
    have hΨ1 : Ψ 1 = u₀ := by dsimp [Ψ]; rw [hwell _ 1 (by simp [hliftPhi])]; simp
    let _ : Fintype (TauCeti.SimpleClasses (FDRep K (Aut M))) := Fintype.ofFinite _
    let b (S : TauCeti.SimpleClasses (FDRep K (Aut M))) :=
      Module.finBasis K (S.repr ⟶ topSubrep K M F)
    have hId : (∑ S, ∑ i, End.of ((b S).homDual i ≫ b S i)) = 1 := End.ext <| by
      simpa [End.sum_asHom, End.one_asHom] using
        TauCeti.sum_sum_homDual_comp_eq_id (k := K) (topSubrep K M F) b
    have hcomp : ∑ S, ∑ i, Ψ (End.of ((b S).homDual i ≫ b S i)) = u₀ := by
      rw [← hΨ1, ← hId, map_sum]; simp only [map_sum]
    obtain ⟨S, -, hSne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hcomp.symm ▸ hu₀)
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSne
    have hnsS : ¬ Subsingleton (topSubrep K M F ⟶ S.repr) := fun _ ↦ hi₀ <| by
      rw [Subsingleton.elim ((b S).homDual i₀) 0, zero_comp, End.of_zero, map_zero]
    let l' : morphedRep K M F S.repr →ₗ[K] U :=
      ({ toFun := fun ψ ↦ Ψ (End.of (ψ ≫ b S i₀))
         map_add' := fun _ _ ↦ by rw [Preadditive.add_comp, End.of_add, map_add]
         map_smul' := fun _ _ ↦ by
           rw [Linear.smul_comp, End.of_smul, map_smul, RingHom.id_apply] } :
        (topSubrep K M F ⟶ S.repr) →ₗ[K] U)
    let Fmor : morphedRep K M F S.repr ⟶ U :=
      fdRepOfLinearMap l' fun α (ψ : topSubrep K M F ⟶ S.repr) ↦ by
        let e := End.of (ψ ≫ b S i₀)
        change Ψ (e * phiMap K M F (MonoidAlgebra.of K (Aut F) α⁻¹)) = U.ρ α (Ψ e); dsimp [Ψ]
        rw [hwell _ (liftPhi e * MonoidAlgebra.of K (Aut F) α⁻¹) (by simp [hliftPhi]), map_mul,
          MulOpposite.unop_mul, groupAlgebraAntipode_of, inv_inv, map_mul, mul_apply_eq_comp,
          Representation.asAlgebraHom_of]
    have hFmor_ne : Fmor ≠ 0 := fun h0 ↦ hi₀ <| by
      have h0' : fdRepHomLinearMap Fmor ((b S).homDual i₀) = 0 := by
        rw [h0, fdRepHomLinearMap_zero]; rfl
      exact (LinearMap.congr_fun (fdRepHomLinearMap_fdRepOfLinearMap l' _) _).symm.trans h0'
    have := simple_morphedRep hIndec K M F S.repr hnsS; have := isIso_of_hom_simple hFmor_ne
    exact ⟨S.repr, inferInstance, hnsS, ⟨(asIso Fmor).symm⟩⟩

private def homEquivEnd (M : AddSpan M_fam) (η : homFunctor M_fam M ⟶ homFunctor M_fam M) :
    M ⟶ M := homFunctorHomEquiv M_fam M (homFunctor M_fam M) η

private lemma homMap_homEquivEnd (M : AddSpan M_fam)
    (η : homFunctor M_fam M ⟶ homFunctor M_fam M) : homMap M_fam (homEquivEnd M η) = η := by
  apply (homFunctorHomEquiv M_fam M (homFunctor M_fam M)).injective
  rw [homFunctorHomEquiv_apply, homMap_app_apply, Category.comp_id]; rfl

/-- Canonical group isomorphism `Aut M ≃* Aut (homFunctor M_fam M)` sending `g` to
`homMap M_fam g.asIso.inv`. -/
def homFunctorAutMulEquiv (M : AddSpan M_fam) : Aut M ≃* Aut (homFunctor M_fam M) where
  toFun g := Aut.of (Iso.mk (homMap M_fam g.asIso.inv) (homMap M_fam g.asIso.hom)
    (by rw [← homMap_comp, Iso.hom_inv_id, homMap_id])
    (by rw [← homMap_comp, Iso.inv_hom_id, homMap_id]))
  invFun α := Aut.of (Iso.mk (homEquivEnd M α.asIso.inv) (homEquivEnd M α.asIso.hom)
    (homMap_injective M_fam (by simp [homMap_comp, homMap_homEquivEnd, homMap_id]))
    (homMap_injective M_fam (by simp [homMap_comp, homMap_homEquivEnd, homMap_id])))
  left_inv g := Aut.ext (Iso.ext (by
    change homFunctorHomEquiv M_fam M (homFunctor M_fam M) (homMap M_fam g.asIso.hom) = g.asIso.hom
    rw [homFunctorHomEquiv_apply, homMap_app_apply, Category.comp_id]))
  right_inv α := Aut.ext (Iso.ext (homMap_homEquivEnd M α.asIso.hom))
  map_mul' g₁ g₂ := Aut.ext (Iso.ext (by
    change homMap M_fam (g₁ * g₂).asIso.inv = homMap M_fam g₂.asIso.inv ≫ homMap M_fam g₁.asIso.inv
    rw [← aut_inv_asIso_hom, mul_inv_rev, aut_mul_asIso_hom, aut_inv_asIso_hom,
      aut_inv_asIso_hom, homMap_comp]))

private lemma aut_exists_of_homMap_range_eq_top (M : AddSpan M_fam) (f : M ⟶ M)
    (htop : AddSubfunctor.range (homMap M_fam f) = ⊤) : ∃ g : Aut M, g.asIso.hom = f := by
  have : Epi (homMap M_fam f) := (AddSubfunctor.range_eq_top_iff _).mp htop
  let g0 := homEquivEnd M (Projective.factorThru (𝟙 (homFunctor M_fam M)) (homMap M_fam f))
  have hhg : f ≫ g0 = 𝟙 M := homMap_injective M_fam <| by
    rw [homMap_comp, homMap_id, homMap_homEquivEnd, Projective.factorThru_comp]
  have hinj : Function.Injective (AddSpan.toLinearMap f) := fun _ _ hx ↦ by
    simpa only [← LinearMap.comp_apply, ← AddSpan.toLinearMap_comp, hhg,
      AddSpan.toLinearMap_id, LinearMap.id_apply] using congrArg (AddSpan.toLinearMap g0) hx
  let eh := LinearEquiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  exact ⟨Aut.of (Iso.mk f (AddSpan.ofLinearMap eh.symm.toLinearMap) (AddSpan.hom_ext
    (LinearMap.ext eh.left_inv)) (AddSpan.hom_ext (LinearMap.ext eh.right_inv))), rfl⟩

/-- **Remark 2.4(2)**: for `F = homFunctor M_fam M`, a simple `V : FDRep K (Aut M)` appearing in
`topSubrep K M F` functor-morphs to itself (`res (morphedRep K M (homFunctor M_fam M) V) ≅ V`). -/
theorem remark2_4_res_morphedRep_homFunctor_iso (hIndec : ∀ i, Indecomposable (M_fam i))
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] (M : AddSpan M_fam)
    (V : FDRep K (Aut M)) [Simple V]
    (hne : ¬ Subsingleton (topSubrep K M (homFunctor M_fam M) ⟶ V)) :
    Nonempty ((Action.res (FGModuleCat K) (homFunctorAutMulEquiv M).toMonoidHom).obj
      (morphedRep K M (homFunctor M_fam M) V) ≅ V) := by
  classical
  let F₀ := homFunctor M_fam M
  let Res := (Action.res (FGModuleCat K) (homFunctorAutMulEquiv M).toMonoidHom).obj
    (morphedRep K M F₀ V)
  have hReg (c₁ c₂ : K) (v₁ v₂ : V) : homFunctorRegHom K M V (c₁ • v₁ + c₂ • v₂) =
      c₁ • homFunctorRegHom K M V v₁ + c₂ • homFunctorRegHom K M V v₂ :=
    linearizeRep_hom_ext fun h ↦ by
      rw [fdRepHomLinearMap_add, fdRepHomLinearMap_smul, fdRepHomLinearMap_smul,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
      by_cases hg : ∃ g : Aut M, g.asIso.hom = homObjToEnd M h
      · obtain ⟨g, hg⟩ := hg; rw [show h = endToHomObj M g.asIso.hom from hg.symm]
        simp only [homFunctorRegHom_aut_basisVec, map_add, map_smul]
      · simp only [homFunctorRegHom_not_aut_basisVec K M V _ hg, smul_zero, add_zero]
  let toMor' : V →ₗ[K] Res :=
    { toFun := fun v₀ ↦ topSubrepIncl K M F₀ ≫ homFunctorRegHom K M V v₀
      map_add' := fun v₁ v₂ ↦ by
        have h := hReg 1 1 v₁ v₂; simp only [one_smul] at h
        exact (congrArg (topSubrepIncl K M F₀ ≫ ·) h).trans (Preadditive.comp_add _ _ _ _ _ _)
      map_smul' := fun c v₀ ↦ by
        have h := hReg c 0 v₀ 0; simp only [zero_smul, add_zero] at h
        exact (congrArg (topSubrepIncl K M F₀ ≫ ·) h).trans (Linear.comp_smul _ _ _ _ _ _) }
  let j : V ⟶ Res := fdRepOfLinearMap toMor' fun x v₀ ↦ by
    change topSubrepIncl K M F₀ ≫ homFunctorRegHom K M V (V.ρ x v₀) =
      (phiMap K M F₀ (MonoidAlgebra.of K (Aut F₀) (homFunctorAutMulEquiv M x)⁻¹)).asHom ≫
        (topSubrepIncl K M F₀ ≫ homFunctorRegHom K M V v₀)
    rw [phiMap_of, ← Category.assoc, ← topSubrepIncl_comp_eq_thetaMap_comp_topSubrepIncl,
      Category.assoc]
    congr 1; refine linearizeRep_hom_ext fun h ↦ ?_
    rw [fdRepHomLinearMap_comp, LinearMap.comp_apply,
      show fdRepHomLinearMap (autFunctorHom K F₀ M (homFunctorAutMulEquiv M x)⁻¹)
        (basisVec K F₀ M h) = basisVec K F₀ M (endToHomObj M (x.asIso.hom ≫ homObjToEnd M h))
        from by rw [autFunctorHom_basisVec]; rfl]
    by_cases hg : ∃ g : Aut M, g.asIso.hom = homObjToEnd M h
    · obtain ⟨g, hg⟩ := hg
      have heq : endToHomObj M (x.asIso.hom ≫ homObjToEnd M h) =
          endToHomObj M (g * x).asIso.hom := by rw [← hg, aut_mul_asIso_hom]
      rw [heq, homFunctorRegHom_aut_basisVec, ← show endToHomObj M g.asIso.hom = h from hg ▸ rfl,
        homFunctorRegHom_aut_basisVec, map_mul, mul_apply_eq_comp]
    · have hg' : ¬ ∃ g' : Aut M, g'.asIso.hom =
          homObjToEnd M (endToHomObj M (x.asIso.hom ≫ homObjToEnd M h)) := fun ⟨g', hg'⟩ ↦ hg
        ⟨g' * x⁻¹, by rw [aut_mul_asIso_hom, show g'.asIso.hom = x.asIso.hom ≫ homObjToEnd M h
          from hg', aut_inv_asIso_hom, ← Category.assoc, x.asIso.inv_hom_id, Category.id_comp]⟩
      rw [homFunctorRegHom_not_aut_basisVec _ _ _ _ hg,
        homFunctorRegHom_not_aut_basisVec _ _ _ _ hg']
  obtain ⟨ψ, hψ⟩ := @exists_ne _ (not_subsingleton_iff_nontrivial.mp hne) 0
  let ψ' := topSubrepProj K M F₀ ≫ ψ; let idM := endToHomObj M (1 : Aut M).asIso.hom
  have hj_eq : toMor' (fdRepHomLinearMap ψ' (basisVec K F₀ M idM)) = ψ := by
    have hψ'_eq : homFunctorRegHom K M V (fdRepHomLinearMap ψ' (basisVec K F₀ M idM)) = ψ' := by
      refine linearizeRep_hom_ext fun h ↦ ?_
      by_cases hg : ∃ g : Aut M, g.asIso.hom = homObjToEnd M h
      · obtain ⟨g, hg⟩ := hg
        rw [← show endToHomObj M g.asIso.hom = h from hg ▸ rfl, homFunctorRegHom_aut_basisVec]
        have hact : basisVec K F₀ M (endToHomObj M g.asIso.hom) =
            (linearizeRep K F₀ M).ρ g (basisVec K F₀ M idM) := by
          rw [linearizeRep_ρ_basisVec]; exact congrArg (basisVec K _ M) (by
            change endToHomObj M g.asIso.hom = endToHomObj M ((1 : Aut M).asIso.hom ≫ g.asIso.hom)
            rw [aut_one_asIso_hom, Category.id_comp])
        rw [hact, fdRepHomLinearMap_comm]
      · rw [homFunctorRegHom_not_aut_basisVec _ _ _ _ hg]
        let K₀ := AddSubfunctor.range (homMap M_fam (homObjToEnd M h))
        have hK₀ : K₀ < ⊤ :=
          lt_top_iff_ne_top.mpr fun ht ↦ hg (aut_exists_of_homMap_range_eq_top M _ ht)
        have hhK₀ : h ∈ K₀.obj M := AddSubfunctor.mem_range.mpr ⟨idM, by
          change homObjToEnd M h ≫ (1 : Aut M).asIso.hom = h
          rw [aut_one_asIso_hom, Category.comp_id]; rfl⟩
        have hzero := hom_linearizeRep_topSubrep_eq_zero K M
          (AddSubfunctor.isStrictSubquotient_toFunctor_of_lt_top hK₀) (linearizeMap K M K₀.ι ≫
            topSubrepProj K M F₀)
        have hp0 : fdRepHomLinearMap (topSubrepProj K M F₀) (basisVec K F₀ M h) = 0 := by
          let h' : K₀.toFunctor.1.obj M := (⟨h, hhK₀⟩ : K₀.obj M)
          rw [← show K₀.ι.hom.app M h' = h from K₀.ι_app_apply M _,
            ← linearizeMap_basisVec K M K₀.ι h', ← LinearMap.comp_apply,
            ← fdRepHomLinearMap_comp, hzero, fdRepHomLinearMap_zero, LinearMap.zero_apply]
        change 0 = fdRepHomLinearMap (topSubrepProj K M _ ≫ ψ) (basisVec K _ M h)
        rw [fdRepHomLinearMap_comp, LinearMap.comp_apply, hp0, map_zero]
    change topSubrepIncl K M F₀ ≫ homFunctorRegHom K M V _ = ψ
    rw [hψ'_eq, ← Category.assoc, topSubrepIncl_comp_topSubrepProj, Category.id_comp]
  have hj_ne : j ≠ 0 := fun h0 ↦ hψ <| hj_eq.symm.trans <| by
    have hj0 : fdRepHomLinearMap j (fdRepHomLinearMap ψ' (basisVec K _ M idM)) = 0 := by simp [h0]
    exact (LinearMap.congr_fun (fdRepHomLinearMap_fdRepOfLinearMap toMor' _) _).symm.trans hj0
  have := simple_morphedRep hIndec K M F₀ V hne
  have : Simple Res := (FDRep.simple_iff_isIrreducible Res).mpr
    ((MulEquiv.isIrreducible_comp_equiv_iff (homFunctorAutMulEquiv M) _).mpr
      ((FDRep.simple_iff_isIrreducible (morphedRep K M F₀ V)).mp inferInstance))
  have := isIso_of_hom_simple hj_ne; exact ⟨(asIso j).symm⟩

end FunctorMorphing

/-! ### 2. Definition 3.12, Proposition 3.13, and Lemmas 3.14, 3.15, 3.17 -/

section SndSplitting

variable {R : Type u} [Ring R] {ι : Type w} {M_fam : ι → ModuleCat.{u} R}

/-- Second-summand embedding `0 ⊕ G : AddSubfunctor (F ⊞ F)` for `G : AddSubfunctor F`. -/
@[expose] noncomputable def sndSubfunctor {F : AddFunctorCat M_fam} (G : AddSubfunctor F) :
    AddSubfunctor (F ⊞ F) := AddSubfunctor.map biprod.inr G

@[simp] theorem mem_sndSubfunctor_iff {F : AddFunctorCat M_fam} (G : AddSubfunctor F)
    (N : AddSpan M_fam) (w : (F ⊞ F).1.obj N) : w ∈ (sndSubfunctor G).obj N ↔
      (biprodObjAddEquiv F F N w).1 = 0 ∧ (biprodObjAddEquiv F F N w).2 ∈ G.obj N := by
  rw [sndSubfunctor, AddSubfunctor.mem_map]
  exact ⟨fun ⟨_, hy, hyw⟩ ↦ hyw ▸ by simp [hy],
    fun ⟨h1, h2⟩ ↦ ⟨_, h2, (biprodObjAddEquiv F F N).injective (by simp [Prod.ext_iff, h1])⟩⟩

theorem mem_sndSubfunctor_symm_iff {F : AddFunctorCat M_fam} (G : AddSubfunctor F)
    (N : AddSpan M_fam) (v v' : F.1.obj N) : (biprodObjAddEquiv F F N).symm (v, v') ∈
      (sndSubfunctor G).obj N ↔ v = 0 ∧ v' ∈ G.obj N := by simp [mem_sndSubfunctor_iff]

/-- Canonical isomorphism `G.toFunctor ≅ (sndSubfunctor G).toFunctor`. -/
noncomputable def sndSubfunctorToFunctorIso {F : AddFunctorCat M_fam} (G : AddSubfunctor F) :
    G.toFunctor ≅ (sndSubfunctor G).toFunctor :=
  AddSubfunctor.rangeIsoOfMono (G.ι ≫ (biprod.inr : F ⟶ F ⊞ F)) ≪≫ eqToIso (congrArg _ (by
    ext N w; simp only [AddSubfunctor.mem_range, AddFunctorCat.hom_comp_app_apply, sndSubfunctor,
      AddSubfunctor.mem_map]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.1, z.2, hz⟩, fun ⟨x, hx, hxw⟩ ↦ ⟨⟨x, hx⟩, hxw⟩⟩))

theorem comap_inr_graphSubfunctor_sup_sndSubfunctor {F : AddFunctorCat M_fam} (α : Aut F)
    (G : AddSubfunctor F) :
    AddSubfunctor.comap (biprod.inr : F ⟶ F ⊞ F) (graphSubfunctor α ⊔ sndSubfunctor G) = G := by
  ext N y; rw [AddSubfunctor.mem_comap, AddSubfunctor.sup_obj]
  refine ⟨fun hm ↦ ?_, fun hy ↦ AddSubgroup.mem_sup_right <|
    (mem_sndSubfunctor_iff G N _).mpr ⟨by simp, by simpa using hy⟩⟩
  obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := AddSubgroup.mem_sup.mp hm
  rw [mem_graphSubfunctor_iff] at hw₁; rw [mem_sndSubfunctor_iff] at hw₂
  have hp := congrArg (biprodObjAddEquiv F F N) hsum
  simp only [map_add, biprodObjAddEquiv_inr, Prod.ext_iff, Prod.fst_add, Prod.snd_add, hw₂.1,
    add_zero] at hp
  rw [hp.1, map_zero] at hw₁; rw [← hp.2, ← hw₁, zero_add]; exact hw₂.2

/-- **Lemma 3.14 (internal splitting)**: if `graphSubfunctor α ≤ H`, then `H` splits internally as
`graphSubfunctor α ⊔ sndSubfunctor (AddSubfunctor.comap biprod.inr H)` with trivial intersection.
-/
theorem split_of_graphSubfunctor_le {F : AddFunctorCat M_fam} {H : AddSubfunctor (F ⊞ F)}
    {α : Aut F} (hle : graphSubfunctor α ≤ H) :
    H = graphSubfunctor α ⊔ sndSubfunctor (AddSubfunctor.comap biprod.inr H) ∧
      graphSubfunctor α ⊓ sndSubfunctor (AddSubfunctor.comap biprod.inr H) = ⊥ := by
  let G := AddSubfunctor.comap (biprod.inr : F ⟶ F ⊞ F) H
  refine ⟨le_antisymm (fun N w hw ↦ ?_) (sup_le hle ((AddSubfunctor.gc_map_comap _).l_u_le H)), ?_⟩
  · let p := biprodObjAddEquiv F F N w
    let w₁ := (biprodObjAddEquiv F F N).symm (p.1, α.asIso.hom.hom.app N p.1)
    have hw₁ : w₁ ∈ (graphSubfunctor α).obj N := (mem_graphSubfunctor_symm_iff α N _ _).mpr rfl
    have hinr : (biprod.inr : F ⟶ F ⊞ F).hom.app N (p.2 - α.asIso.hom.hom.app N p.1) = w - w₁ :=
      (biprodObjAddEquiv F F N).injective <| by simp [p, w₁, map_sub, Prod.ext_iff]
    have hw₂ : w - w₁ ∈ (sndSubfunctor G).obj N := AddSubfunctor.mem_map.mpr
      ⟨_, AddSubfunctor.mem_comap.mpr (hinr ▸ (H.obj N).sub_mem hw (hle N hw₁)), hinr⟩
    exact (show w = w₁ + (w - w₁) by abel) ▸
      (AddSubfunctor.sup_obj _ _ N).symm ▸ AddSubgroup.add_mem_sup hw₁ hw₂
  · ext N w; simp only [AddSubfunctor.inf_obj, AddSubgroup.mem_inf, mem_graphSubfunctor_iff,
      mem_sndSubfunctor_iff, AddSubfunctor.bot_obj, AddSubgroup.mem_bot]
    refine ⟨fun ⟨hα, h1, _⟩ ↦ (biprodObjAddEquiv F F N).injective ?_, fun h0 ↦ by subst h0; simp⟩
    rw [h1, map_zero] at hα; rw [map_zero]; exact Prod.ext h1 hα.symm

/-- **Lemma 3.14 (isomorphism form)**: if `graphSubfunctor α ≤ H` and `G = H.comap biprod.inr`,
then `F ⊞ G.toFunctor ≅ H.toFunctor`. -/
noncomputable def graphSupSndIso {F : AddFunctorCat M_fam} {H : AddSubfunctor (F ⊞ F)}
    {α : Aut F} (hle : graphSubfunctor α ≤ H) :
    F ⊞ (AddSubfunctor.comap (biprod.inr : F ⟶ F ⊞ F) H).toFunctor ≅ H.toFunctor := by
  let G := AddSubfunctor.comap (biprod.inr : F ⟶ F ⊞ F) H
  let φ : F ⊞ G.toFunctor ⟶ F ⊞ F :=
    biprod.desc (biprod.lift (𝟙 F) α.asIso.hom) (G.ι ≫ biprod.inr)
  let ψ : F ⊞ G.toFunctor ⟶ H.toFunctor := H.lift φ fun N _ hy ↦ by
    obtain ⟨z, rfl⟩ := AddSubfunctor.mem_range.mp hy
    rw [← (biprodObjAddEquiv F G.toFunctor N).symm_apply_apply z, biprod_desc_symm_app]
    refine (H.obj N).add_mem (hle N (AddSubfunctor.mem_range.mpr ⟨_, rfl⟩)) ?_
    let z2 : G.obj N := (biprodObjAddEquiv F G.toFunctor N z).2
    change (biprod.inr : F ⟶ F ⊞ F).hom.app N (G.ι.hom.app N z2) ∈ H.obj N
    rw [G.ι_app_apply]; exact AddSubfunctor.mem_comap.mp z2.2
  have : Mono ψ := (AddFunctorCat.mono_iff_injective_app ψ).mpr fun N ↦
    (injective_iff_map_eq_zero _).mpr fun z hz ↦ by
      obtain ⟨⟨x, y⟩, rfl⟩ := (biprodObjAddEquiv F G.toFunctor N).symm.surjective z
      have hp := congrArg (fun u ↦ biprodObjAddEquiv F F N (H.ι.hom.app N u)) hz; dsimp [ψ, φ] at hp
      rw [← AddFunctorCat.hom_comp_app_apply, H.lift_ι, map_zero, map_zero, biprod_desc_symm_app,
        map_add, biprodObjAddEquiv_apply, ← AddFunctorCat.hom_comp_app_apply, biprod.lift_fst,
        ← AddFunctorCat.hom_comp_app_apply, biprod.lift_snd, AddFunctorCat.hom_id_app_apply,
        AddFunctorCat.hom_comp_app_apply, biprodObjAddEquiv_inr, Prod.mk_add_mk, add_zero] at hp
      have hx0 : x = 0 := (Prod.ext_iff.mp hp).1
      have hy0 : y = 0 := ((AddFunctorCat.mono_iff_injective_app G.ι).mp inferInstance N) <| by
        simpa [hx0, map_zero] using (Prod.ext_iff.mp hp).2
      simp [hx0, hy0]
  have : Epi ψ := (AddFunctorCat.epi_iff_surjective_app ψ).mpr fun N ⟨w, hw⟩ ↦ by
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := AddSubgroup.mem_sup.mp
      ((split_of_graphSubfunctor_le hle).1 ▸ hw : w ∈ (graphSubfunctor α ⊔ sndSubfunctor G).obj N)
    obtain ⟨x₁, rfl⟩ := AddSubfunctor.mem_range.mp hw₁
    obtain ⟨y₂, hy₂, rfl⟩ := AddSubfunctor.mem_map.mp hw₂
    let y₂' : G.toFunctor.1.obj N := (⟨y₂, hy₂⟩ : G.obj N)
    refine ⟨(biprodObjAddEquiv F G.toFunctor N).symm (x₁, y₂'), Subtype.ext ?_⟩
    dsimp only [ψ, φ]
    rw [AddSubfunctor.lift_app_coe, biprod_desc_symm_app, AddFunctorCat.hom_comp_app_apply,
      show G.ι.hom.app N y₂' = y₂ from G.ι_app_apply N ⟨y₂, hy₂⟩]
  have := isIso_of_mono_of_epi ψ; exact asIso ψ

end SndSplitting

section RelationsAndSplitting

variable {R : Type u} [Ring R] {ι : Type w} [Finite ι]
  {M_fam : ι → ModuleCat.{u} R} [∀ i, Finite (M_fam i)]

/-- **Definition 3.12 (`\overline{T_H}`)**: image of `homSpanOp K M H` in `End (topSubrep K M F)`.
-/
@[expose] noncomputable def barHomSpanOp (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    {F : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ F)) : End (topSubrep K M F) :=
  thetaMap K M F (End.of (homSpanOp K M H))

/-- **Definition 3.12 (`\overline{L_H}`)**: image of `irredundantHomOp K M H` in
`End (topSubrep K M F)`. -/
@[expose] noncomputable def barIrredundantHomOp (K : Type v) [Field K] [CharZero K]
    (M : AddSpan M_fam) {F : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ F)) :
    End (topSubrep K M F) :=
  thetaMap K M F (End.of (irredundantHomOp K M H))

/-- Evaluation map `(AddSubfunctor (F ⊞ F) →₀ K) →ₗ[K] End (topSubrep K M F)` sending
`single H 1 ↦ barHomSpanOp K M H`. -/
@[expose] noncomputable def barHomSpanEval (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    (F : AddFunctorCat M_fam) : (AddSubfunctor (F ⊞ F) →₀ K) →ₗ[K] End (topSubrep K M F) :=
  Finsupp.linearCombination K (fun H : AddSubfunctor (F ⊞ F) ↦ barHomSpanOp K M H)

/-- Formal alternating sum in `AddSubfunctor (F ⊞ F) →₀ K` representing `L_H` via Lemma 3.6. -/
@[expose] noncomputable def altSumFinsupp (K : Type v) [Field K] {F : AddFunctorCat M_fam}
    (H : AddSubfunctor (F ⊞ F)) : AddSubfunctor (F ⊞ F) →₀ K :=
  ∑ s ∈ (maximalProperSubfunctors H).powerset,
    (-1 : K) ^ s.card • Finsupp.single (H ⊓ s.inf id) (1 : K)

theorem barHomSpanEval_altSumFinsupp (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam)
    {F : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ F)) :
    barHomSpanEval K M F (altSumFinsupp K H) = barIrredundantHomOp K M H := by
  simp only [barHomSpanEval, altSumFinsupp, map_sum, map_smul, Finsupp.linearCombination_single,
    one_smul, barHomSpanOp, barIrredundantHomOp, irredundantHomOp_eq_alternating_sum,
    end_of_sum, End.of_smul]

omit [Finite ι] [∀ i, Finite (M_fam i)] in
private lemma exists_single_mem_span_eq_evalEnd (K : Type v) [Field K]
    (M : AddSpan M_fam) (F : AddFunctorCat M_fam) {f : End (linearizeRep K F M)}
    (hf : f ∈ Submodule.span K { g : End (linearizeRep K F M) |
      ∃ H : AddSubfunctor (F ⊞ F), ¬ IsFTight H ∧ g = End.of (homSpanOp K M H) }) :
    ∃ y ∈ Submodule.span K
      { x : AddSubfunctor (F ⊞ F) →₀ K | ∃ H, ¬ IsFTight H ∧ x = Finsupp.single H 1 },
      Finsupp.linearCombination K (fun H ↦ End.of (homSpanOp K M H)) y = f := by
  induction hf using Submodule.span_induction with
  | mem _ hz => obtain ⟨H, hN, rfl⟩ := hz; exact ⟨_, Submodule.subset_span ⟨H, hN, rfl⟩, by simp⟩
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨_, hy₁, e₁⟩ := h₁; obtain ⟨_, hy₂, e₂⟩ := h₂
    exact ⟨_, add_mem hy₁ hy₂, by simp [e₁, e₂]⟩
  | smul c _ _ h₁ => obtain ⟨_, hy, e₁⟩ := h₁; exact ⟨_, Submodule.smul_mem _ c hy, by simp [e₁]⟩

/-- **Proposition 3.13**: `{barHomSpanOp K M H}` spans `End (topSubrep K M F)`, and the linear
relations among `{barHomSpanOp K M H}` are generated by `barHomSpanOp K M H = 0` (`¬ IsFTight H`)
together with `barIrredundantHomOp K M H = 0` (`IsMRedundant M H.toFunctor`). -/
theorem proposition_3_13_relations (hIndec : ∀ i, Indecomposable (M_fam i))
    (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam) (F : AddFunctorCat M_fam) :
    LinearMap.range (barHomSpanEval K M F) = ⊤ ∧
      LinearMap.ker (barHomSpanEval K M F) = Submodule.span K
        ({ x : AddSubfunctor (F ⊞ F) →₀ K | ∃ H, ¬ IsFTight H ∧ x = Finsupp.single H 1 } ∪
          { x : AddSubfunctor (F ⊞ F) →₀ K | ∃ H, IsMRedundant M H.toFunctor ∧
            x = altSumFinsupp K H }) := by
  classical
  let _ : Fintype (AddSubfunctor (F ⊞ F)) := AddSubfunctor.fintypeAddSubfunctor (F ⊞ F)
  let evalOp (N : AddSpan M_fam) := Finsupp.linearCombination K (homSpanOp K N (F := F) (G := F))
  let evalEnd := Finsupp.linearCombination K (fun H ↦ End.of (homSpanOp K M (F := F) (G := F) H))
  have hEvalAlt N G : evalOp N (altSumFinsupp K G) = irredundantHomOp K N G := by
    simp [evalOp, altSumFinsupp, irredundantHomOp_eq_alternating_sum]
  have hAltSpan : Submodule.span K (Set.range (altSumFinsupp K (F := F))) = ⊤ := by
    let Xmin (G : AddSubfunctor (F ⊞ F)) := exists_isMinimalPresentation M_fam hIndec G.toFunctor
    let M₀ := AddSpan.ofMult M_fam (fun i ↦ ∑ G : AddSubfunctor (F ⊞ F), (Xmin G).choose.mult i)
    have hIrrAll (G : AddSubfunctor (F ⊞ F)) : IsMIrredundant M₀ G.toFunctor := by
      obtain ⟨_, _, _, hMinG⟩ := (Xmin G).choose_spec
      rw [isMIrredundant_iff_isDirectSummand hIndec hMinG M₀,
        isDirectSummand_iff_exists_biprod_iso M_fam hIndec]
      exact ⟨AddSpan.ofMult M_fam (fun i ↦ M₀.mult i - (Xmin G).choose.mult i), ⟨biprodAddIso _ _ ≪≫
        eqToIso (AddSpan.ext (funext fun i ↦ Nat.add_sub_of_le (Finset.single_le_sum
          (f := fun G' : AddSubfunctor (F ⊞ F) ↦ (Xmin G').choose.mult i)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ G))))⟩⟩
    have hLI := LinearIndependent.of_comp (evalOp M₀) <| by
      rw [show evalOp M₀ ∘ altSumFinsupp K (F := F) = irredundantHomOp K M₀ from
        funext (hEvalAlt M₀)]
      simpa only [Function.comp_def, irredundantHomOpBasis_apply] using
        (irredundantHomOpBasis hIndec K M₀ F F).linearIndependent.comp
          (fun G ↦ (⟨G, hIrrAll G⟩ : { G // IsMIrredundant M₀ G.toFunctor }))
          (fun _ _ h ↦ congrArg Subtype.val h)
    exact Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hLI, Module.finrank_finsupp_self])
  let L : Submodule K (AddSubfunctor (F ⊞ F) →₀ K) := Submodule.span K
    ({ x | ∃ H, ¬ IsFTight H ∧ x = Finsupp.single H 1 } ∪
      { x | ∃ H, IsMRedundant M H.toFunctor ∧ x = altSumFinsupp K H })
  refine ⟨eq_top_iff.mpr fun y _ ↦ ?_, le_antisymm ?_ (Submodule.span_le.mpr ?_)⟩
  · obtain ⟨f, rfl⟩ := thetaMap_surjective K M F y
    suffices h : ∀ t ∈ Submodule.span K (Set.range (homSpanOp K M (F := F) (G := F))),
        ∃ x, barHomSpanEval K M F x = thetaMap K M F (End.of t) from
      h f.asHom (by rw [span_homSpanOp_eq_top hIndec K M F F]; trivial)
    intro t ht; induction ht using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨H, rfl⟩ := hx; exact ⟨Finsupp.single H 1, by simp [barHomSpanEval, barHomSpanOp]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h₁ h₂ => obtain ⟨x₁, e₁⟩ := h₁; obtain ⟨x₂, e₂⟩ := h₂
                           exact ⟨x₁ + x₂, by simp [e₁, e₂, End.of_add]⟩
    | smul c _ _ h₁ => obtain ⟨x, e₁⟩ := h₁; exact ⟨c • x, by simp [e₁, End.of_smul]⟩
  · intro x hx
    have hxS : x ∈ Submodule.span K (Set.range (altSumFinsupp K (F := F))) := hAltSpan ▸ trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hxS; obtain ⟨c, rfl⟩ := hxS
    let P := fun G : AddSubfunctor (F ⊞ F) ↦ ¬ IsMRedundant M G.toFunctor
    let x₀ := ∑ G ∈ Finset.univ.filter P, c G • altSumFinsupp K G
    let x₁ := ∑ G ∈ Finset.univ.filter (fun G ↦ ¬ P G), c G • altSumFinsupp K G
    have hmemRed (f : AddSubfunctor (F ⊞ F) → K) :
        ∑ G ∈ Finset.univ.filter (fun G ↦ ¬ P G), f G • altSumFinsupp K G ∈ L :=
      Submodule.sum_mem _ fun G hG ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inr ⟨G, not_not.mp (Finset.mem_filter.mp hG).2, rfl⟩))
    have hx₀EndKer : evalEnd x₀ ∈ LinearMap.ker (thetaMap K M F).toLinearMap := by
      have hx₁Ker : barHomSpanEval K M F x₁ = 0 := by
        simp only [x₁, map_sum, map_smul, barHomSpanEval_altSumFinsupp]
        exact Finset.sum_eq_zero fun G hG ↦ by
          rw [barIrredundantHomOp, irredundantHomOp_eq_zero_of_isMRedundant K M
            (not_not.mp (Finset.mem_filter.mp hG).2), End.of_zero, map_zero, smul_zero]
      have hx₀Ker : barHomSpanEval K M F x₀ = 0 := by
        rw [← add_zero (barHomSpanEval K M F x₀)]; nth_rw 1 [← hx₁Ker]
        rw [← map_add, Finset.sum_filter_add_sum_filter_not]; exact hx
      have hfac : barHomSpanEval K M F = (thetaMap K M F).toLinearMap.comp evalEnd := by
        ext H; simp [barHomSpanEval, evalEnd, barHomSpanOp]
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← hfac, hx₀Ker]
    rw [ker_thetaMap_eq_span_not_isFTight hIndec K M F] at hx₀EndKer
    obtain ⟨y, hy, hyEq⟩ := exists_single_mem_span_eq_evalEnd K M F hx₀EndKer
    have hdiffS : x₀ - y ∈ Submodule.span K (Set.range (altSumFinsupp K (F := F))) :=
      hAltSpan ▸ trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hdiffS; obtain ⟨d, hd⟩ := hdiffS
    have h1 : ∑ G : AddSubfunctor (F ⊞ F), d G • irredundantHomOp K M G = 0 := by
      have hd_evalOp : evalOp M (x₀ - y) = 0 := by
        have heq z : (evalEnd z).asHom = evalOp M z := Finsupp.induction_linear z (by simp)
          (fun _ _ ha hb ↦ by simp [End.add_asHom, ha, hb]) (fun _ _ ↦ by simp [evalEnd, evalOp])
        rw [← heq, map_sub, sub_eq_zero.mpr hyEq.symm, End.zero_asHom]
      simpa only [map_sum, map_smul, hEvalAlt] using (congrArg (evalOp M) hd).trans hd_evalOp
    have hred0 : ∑ G ∈ Finset.univ.filter (fun G ↦ ¬ P G), d G • irredundantHomOp K M G = 0 :=
      Finset.sum_eq_zero fun G hG ↦ by
        rw [irredundantHomOp_eq_zero_of_isMRedundant K M
          (not_not.mp (Finset.mem_filter.mp hG).2), smul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P, hred0, add_zero] at h1
    have hG_irr G (hG : G ∈ Finset.univ.filter P) : IsMIrredundant M G.toFunctor :=
      (isMIrredundant_def M G.toFunctor).mpr (show P G from (Finset.mem_filter.mp hG).2)
    have hsumIrr : ∑ G : {G : AddSubfunctor (F ⊞ F) // IsMIrredundant M G.toFunctor},
        d G.1 • irredundantHomOpBasis hIndec K M F F G = 0 := by
      simp_rw [irredundantHomOpBasis_apply]; rw [← h1]
      exact Finset.sum_bij (fun G _ ↦ G.1) (fun G _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (isMIrredundant_def _ _).mp G.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun G hG ↦ ⟨⟨G, hG_irr G hG⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    have hd0 := linearIndependent_iff'.mp
      (irredundantHomOpBasis hIndec K M F F).linearIndependent Finset.univ (fun G ↦ d G.1) hsumIrr
    have hdiffL : x₀ - y ∈ L := by
      rw [← hd, ← Finset.sum_filter_add_sum_filter_not Finset.univ P, Finset.sum_eq_zero
        (fun G hG ↦ by rw [hd0 ⟨G, hG_irr G hG⟩ (Finset.mem_univ _), zero_smul]), zero_add]
      exact hmemRed d
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
    exact L.add_mem (by simpa using L.add_mem hdiffL (Submodule.span_mono Set.subset_union_left hy))
      (hmemRed c)
  · rintro x (⟨H, hNot, rfl⟩ | ⟨H, hRed, rfl⟩)
    · simp [barHomSpanEval, barHomSpanOp, thetaMap_homSpanOp_eq_zero_of_not_isFTight K M hNot]
    · simp [barHomSpanEval_altSumFinsupp, barIrredundantHomOp,
        irredundantHomOp_eq_zero_of_isMRedundant K M hRed]

/-- **Lemma 3.15 (`lem:XM`) & Intro Lemma 1.1**: if `F` has minimal presentation `(f : X ⟶ Y, p)`
and `X` is not a direct summand of `M`, then `topSubrep K M F` is trivial (`Subsingleton`). -/
theorem topSubrep_subsingleton_of_not_isDirectSummand (hIndec : ∀ i, Indecomposable (M_fam i))
    (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam) {X Y : AddSpan M_fam}
    {F : AddFunctorCat M_fam} {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F}
    (hMin : IsMinimalPresentation f p) (hNot : ¬ IsDirectSummand X M) :
    Subsingleton (topSubrep K M F) := by
  classical
  let H := graphSubfunctor (1 : Aut F); have := (isFTight_graphSubfunctor (1 : Aut F)).1
  have hRedH : IsMRedundant M H.toFunctor :=
    (isMRedundant_iff_of_iso (asIso (H.ι ≫ (biprod.fst : F ⊞ F ⟶ F)))).mpr
      ((isMRedundant_iff_not_isDirectSummand hIndec hMin M).mpr hNot)
  have h0 : ∑ s ∈ (maximalProperSubfunctors H).powerset,
      (-1 : K) ^ s.card • barHomSpanOp K M (H ⊓ s.inf id) = 0 := by
    have hL : barIrredundantHomOp K M H = 0 :=
      by rw [barIrredundantHomOp, irredundantHomOp_eq_zero_of_isMRedundant K M hRedH]; simp
    rw [barIrredundantHomOp, irredundantHomOp_eq_alternating_sum, end_of_sum, map_sum] at hL
    simpa [barHomSpanOp, End.of_smul] using hL
  have hsum1 : (∑ s ∈ (maximalProperSubfunctors H).powerset,
      (-1 : K) ^ s.card • barHomSpanOp K M (H ⊓ s.inf id)) = 1 := by
    rw [Finset.sum_eq_single ∅]
    · simp [H, barHomSpanOp, homSpanOp_graphSubfunctor, autFunctorHom_one, End.of_id]
    · intro s hs hsne; obtain ⟨G, hGs⟩ := Finset.nonempty_iff_ne_empty.mpr hsne
      have hcov : G ⋖ H := mem_maximalProperSubfunctors.mp (Finset.mem_powerset.mp hs hGs)
      rw [barHomSpanOp, thetaMap_homSpanOp_eq_zero_of_not_isFTight K M (not_isFTight_of_lt
        (lt_of_le_of_lt (inf_le_right.trans (Finset.inf_le hGs)) hcov.lt)
        (isFTight_graphSubfunctor (1 : Aut F))), smul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_powerset.mpr (Finset.empty_subset _)) hnot
  refine ⟨fun x y ↦ sub_eq_zero.mp ?_⟩
  simpa [End.one_asHom, End.zero_asHom] using congrArg
    (fun e : End (topSubrep K M F) ↦ fdRepHomLinearMap e.asHom (x - y)) (hsum1.symm.trans h0)

theorem not_isFunctorMorphing_of_not_isDirectSummand (hIndec : ∀ i, Indecomposable (M_fam i))
    (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam) {X Y : AddSpan M_fam}
    {F : AddFunctorCat M_fam} {f : X ⟶ Y} {p : homFunctor M_fam X ⟶ F}
    (hMin : IsMinimalPresentation f p) (hNot : ¬ IsDirectSummand X M)
    (U : FDRep K (Aut F)) : ¬ IsFunctorMorphing K M F U := by
  have hSub := topSubrep_subsingleton_of_not_isDirectSummand hIndec K M hMin hNot
  rintro ⟨V, _, hns, _⟩; exact hns ⟨fun _ _ ↦ fdRep_hom_ext (LinearMap.ext fun x ↦ by
    rw [@Subsingleton.elim _ hSub x 0, map_zero, map_zero])⟩

private lemma isFiniteLength_of_finite_mod' {M : Type*} [AddCommGroup M] [Module R M] [Finite M] :
    IsFiniteLength R M :=
  have : IsNoetherian R M := ⟨fun s ↦ ⟨s.carrier.toFinite.toFinset, by simp⟩⟩
  have : IsArtinian R M := isArtinian_of_finite
  isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩

/-- Krull–Schmidt cancellation of direct summands in `AddSpan M_fam` without pairwise
non-isomorphism hypotheses. -/
theorem isDirectSummand_biprod_cancel_left' (hIndec : ∀ i, Indecomposable (M_fam i))
    (X X₁ Z : AddSpan M_fam) : IsDirectSummand (X ⊞ X₁) (X ⊞ Z) ↔ IsDirectSummand X₁ Z := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨W, ⟨e⟩⟩ := (isDirectSummand_iff_exists_biprod_iso M_fam hIndec _ _).mp h
    let prodEquiv (A : AddSpan M_fam) := (LinearEquiv.prodComm R (objMod M_fam A)
      (objMod M_fam X)).trans (addSpanProdEquiv X A)
    let iso1 : X.add (X₁.add W) ≅ X.add Z := (biprodAddIso X (X₁.add W)).symm ≪≫ biprod.mapIso
      (Iso.refl X) (biprodAddIso X₁ W).symm ≪≫ (biprod.associator X X₁ W).symm ≪≫ e ≪≫
      biprodAddIso X Z
    let eLin : objMod M_fam (X.add (X₁.add W)) ≃ₗ[R] objMod M_fam (X.add Z) :=
      LinearEquiv.ofLinearMap (AddSpan.toLinearMap iso1.hom) (AddSpan.toLinearMap iso1.inv)
        (by rw [← AddSpan.toLinearMap_comp, iso1.inv_hom_id, AddSpan.toLinearMap_id])
        (by rw [← AddSpan.toLinearMap_comp, iso1.hom_inv_id, AddSpan.toLinearMap_id])
    obtain ⟨eW⟩ := TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isFiniteLength
      (isFiniteLength_of_finite_mod' (R := R) (M := objMod M_fam X))
      ⟨(prodEquiv (X₁.add W)).trans (eLin.trans (prodEquiv Z).symm)⟩
    exact (isDirectSummand_iff_exists_biprod_iso M_fam hIndec X₁ Z).mpr ⟨W, ⟨biprodAddIso X₁ W ≪≫
      Iso.mk (AddSpan.ofLinearMap eW.toLinearMap) (AddSpan.ofLinearMap eW.symm.toLinearMap)
        (AddSpan.hom_ext (LinearMap.ext eW.left_inv))
        (AddSpan.hom_ext (LinearMap.ext eW.right_inv))⟩⟩
  · obtain ⟨s, _⟩ := (isDirectSummand_def X₁ Z).mp h
    exact (isDirectSummand_def _ _).mpr ⟨biprod.map (𝟙 X) s,
      IsSplitMono.mk' ⟨biprod.map (𝟙 X) (retraction s), by apply biprod.hom_ext' <;> simp⟩⟩

/-- **Lemma 3.17**: if `M ≅ X ⊞ Z`, `(f : X ⟶ Y, p)` is a minimal presentation of `F`, and
`H = graphSubfunctor α ⊔ sndSubfunctor G`, then
`IsMRedundant M H.toFunctor ↔ IsMRedundant Z G.toFunctor`. -/
theorem isMRedundant_graphSupSnd_iff (hIndec : ∀ i, Indecomposable (M_fam i))
    {M X Y Z : AddSpan M_fam} (eM : M ≅ X ⊞ Z) {F : AddFunctorCat M_fam} {f : X ⟶ Y}
    {p : homFunctor M_fam X ⟶ F} (hMin : IsMinimalPresentation f p) (α : Aut F)
    (G : AddSubfunctor F) {H : AddSubfunctor (F ⊞ F)}
    (hH : H = graphSubfunctor α ⊔ sndSubfunctor G) :
    IsMRedundant M H.toFunctor ↔ IsMRedundant Z G.toFunctor := by
  have hcomap : AddSubfunctor.comap (biprod.inr : F ⟶ F ⊞ F) H = G :=
    hH ▸ comap_inr_graphSubfunctor_sup_sndSubfunctor α G
  let eG : H.toFunctor ≅ F ⊞ G.toFunctor := (graphSupSndIso (hH ▸ le_sup_left)).symm ≪≫
    biprod.mapIso (Iso.refl F) (eqToIso (congrArg _ hcomap))
  obtain ⟨X₁, Y₁, f₁, p₁, hMin₁⟩ := exists_isMinimalPresentation M_fam hIndec G.toFunctor
  rw [isMRedundant_iff_of_iso eG, isMRedundant_iff_not_isDirectSummand hIndec (hMin.biprod hMin₁) M,
    isMRedundant_iff_not_isDirectSummand hIndec hMin₁ Z, not_iff_not,
    ← isDirectSummand_biprod_cancel_left' hIndec X X₁ Z, isDirectSummand_def, isDirectSummand_def]
  exact ⟨fun ⟨s, _⟩ ↦ ⟨s ≫ eM.hom, IsSplitMono.mk' ⟨eM.inv ≫ retraction s, by simp⟩⟩,
    fun ⟨s, _⟩ ↦ ⟨s ≫ eM.inv, IsSplitMono.mk' ⟨eM.hom ≫ retraction s, by simp⟩⟩⟩

end RelationsAndSplitting

/-! ### 3. Section 4 Lemmas 4.1 and 4.2 -/

section SectionFourRelations

variable {R : Type u} [Ring R] {ι : Type w} {M_fam : ι → ModuleCat.{u} R}

/-- **Lemma 4.1**: for `H = graphSubfunctor α ⊔ sndSubfunctor G`, `graphSubfunctor β ≤ H` iff
`AddSubfunctor.range (α.asIso.hom - β.asIso.hom) ≤ G`, in which case
`H = graphSubfunctor β ⊔ sndSubfunctor G`. -/
theorem graphSubfunctor_le_iff_range_sub_le {F : AddFunctorCat M_fam} (α β : Aut F)
    (G : AddSubfunctor F) :
    (graphSubfunctor β ≤ graphSubfunctor α ⊔ sndSubfunctor G ↔
      AddSubfunctor.range (α.asIso.hom - β.asIso.hom) ≤ G) ∧
      (graphSubfunctor β ≤ graphSubfunctor α ⊔ sndSubfunctor G →
        graphSubfunctor α ⊔ sndSubfunctor G = graphSubfunctor β ⊔ sndSubfunctor G) := by
  let H := graphSubfunctor α ⊔ sndSubfunctor G
  refine ⟨⟨fun hβ N y hy ↦ ?_, fun hr N w hw ↦ ?_⟩, fun hβ ↦ by
    simpa [comap_inr_graphSubfunctor_sup_sndSubfunctor] using (split_of_graphSubfunctor_le hβ).1⟩
  · obtain ⟨x, rfl⟩ := AddSubfunctor.mem_range.mp hy
    have hsub := (H.obj N).sub_mem ((le_sup_left : graphSubfunctor α ≤ H) N
      ((mem_graphSubfunctor_symm_iff α N x _).mpr rfl)) (hβ N
      ((mem_graphSubfunctor_symm_iff β N x _).mpr rfl))
    rw [← comap_inr_graphSubfunctor_sup_sndSubfunctor α G, AddSubfunctor.mem_comap]
    convert hsub using 1; exact (biprodObjAddEquiv F F N).injective (by simp [map_sub])
  · rw [mem_graphSubfunctor_iff] at hw; let x := (biprodObjAddEquiv F F N w).1
    have hsub := (H.obj N).sub_mem ((le_sup_left : graphSubfunctor α ≤ H) N
      ((mem_graphSubfunctor_symm_iff α N x _).mpr rfl)) ((le_sup_right : sndSubfunctor G ≤ H) N
      ((mem_sndSubfunctor_symm_iff G N 0 _).mpr ⟨rfl, hr N (AddSubfunctor.mem_range.mpr ⟨x, rfl⟩)⟩))
    convert hsub using 1; exact (biprodObjAddEquiv F F N).injective <| by simp [map_sub, x, hw]

/-- Alternating-sum coefficient `a_β` of `barHomSpanOp K M (graphSubfunctor β)` in
`barIrredundantHomOp K M H` (Equation `eq:abeta`). -/
@[expose] noncomputable def altCoeff [Finite ι] {F : AddFunctorCat M_fam}
    (H : AddSubfunctor (F ⊞ F)) (β : Aut F) : ℤ := by
  classical
  exact ∑ s ∈ (maximalProperSubfunctors H).powerset,
    (-1 : ℤ) ^ s.card * if H ⊓ s.inf id = graphSubfunctor β then 1 else 0

theorem barIrredundantHomOp_eq_sum_altCoeff [Finite ι] [∀ i, Finite (M_fam i)]
    (K : Type v) [Field K] [CharZero K] (M : AddSpan M_fam) {F : AddFunctorCat M_fam}
    [Fintype (Aut F)] (H : AddSubfunctor (F ⊞ F)) :
    barIrredundantHomOp K M H =
      ∑ β : Aut F, (altCoeff H β : K) • barHomSpanOp K M (graphSubfunctor β) := by
  classical
  rw [barIrredundantHomOp, irredundantHomOp_eq_alternating_sum, end_of_sum, map_sum]
  have hterm s (_ : s ∈ (maximalProperSubfunctors H).powerset) :
      thetaMap K M F (End.of ((-1 : K) ^ s.card • homSpanOp K M (H ⊓ s.inf id))) =
        ∑ β : Aut F, (((-1 : ℤ) ^ s.card *
          if H ⊓ s.inf id = graphSubfunctor β then 1 else 0 : ℤ) : K) •
          barHomSpanOp K M (graphSubfunctor β) := by
    rw [End.of_smul, map_smul]; by_cases hT : IsFTight (H ⊓ s.inf id)
    · obtain ⟨β₀, hβ₀⟩ := (graphSubfunctorEquiv F).surjective ⟨H ⊓ s.inf id, hT⟩
      have heq : H ⊓ s.inf id = graphSubfunctor β₀ := by
        simpa [graphSubfunctorEquiv_apply] using (congrArg Subtype.val hβ₀).symm
      rw [Finset.sum_eq_single β₀]
      · simp [heq, barHomSpanOp]
      · intro β _ hne; simp [show H ⊓ s.inf id ≠ graphSubfunctor β from
          fun h ↦ hne (graphSubfunctor_injective (h.symm.trans heq))]
      · exact fun hnot ↦ absurd (Finset.mem_univ β₀) hnot
    · rw [thetaMap_homSpanOp_eq_zero_of_not_isFTight K M hT, smul_zero]; symm
      exact Finset.sum_eq_zero fun β _ ↦ by simp [show H ⊓ s.inf id ≠ graphSubfunctor β from
        fun h ↦ hT (h ▸ isFTight_graphSubfunctor β)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ ↦ by simp only [altCoeff, Int.cast_sum, Finset.sum_smul]

private lemma map_iso_covBy_iff {F₁ F₂ : AddFunctorCat M_fam} (e : F₁ ≅ F₂)
    (K H : AddSubfunctor F₁) : AddSubfunctor.map e.hom K ⋖ AddSubfunctor.map e.hom H ↔ K ⋖ H :=
  ⟨fun h ↦ ⟨(AddSubfunctor.map_iso_lt_iff e).mp h.1, fun _ h1 h2 ↦ h.2
    ((AddSubfunctor.map_iso_lt_iff e).mpr h1) ((AddSubfunctor.map_iso_lt_iff e).mpr h2)⟩,
   fun h ↦ ⟨(AddSubfunctor.map_iso_lt_iff e).mpr h.1, fun _ h1 h2 ↦ h.2
    (by simpa [← AddSubfunctor.map_comp, e.hom_inv_id] using
      (AddSubfunctor.map_iso_lt_iff e.symm).mpr h1) (by simpa [← AddSubfunctor.map_comp,
      e.hom_inv_id] using (AddSubfunctor.map_iso_lt_iff e.symm).mpr h2)⟩⟩

private lemma altCoeff_eq_one_of_graphSubfunctor_le [Finite ι] {F : AddFunctorCat M_fam}
    {H : AddSubfunctor (F ⊞ F)} (h1 : graphSubfunctor (1 : Aut F) ≤ H)
    {β : Aut F} (hβ : graphSubfunctor β ≤ H) : altCoeff H β = altCoeff H (1 : Aut F) := by
  classical
  let G := AddSubfunctor.comap (biprod.inr : F ⟶ F ⊞ F) H
  have hH1 : H = graphSubfunctor (1 : Aut F) ⊔ sndSubfunctor G := (split_of_graphSubfunctor_le h1).1
  have hrange : AddSubfunctor.range ((1 : Aut F).asIso.hom - β.asIso.hom) ≤ G :=
    (graphSubfunctor_le_iff_range_sub_le (1 : Aut F) β G).1.mp (hH1 ▸ hβ)
  let e : F ⊞ F ≅ F ⊞ F := biprod.mapIso (Iso.refl F) β.asIso
  have heHom : e.hom = biprod.map (𝟙 F) β.asIso.hom := rfl
  have hmap1 : AddSubfunctor.map e.hom (graphSubfunctor (1 : Aut F)) = graphSubfunctor β := by
    ext N w; rw [AddSubfunctor.mem_map, mem_graphSubfunctor_iff]; refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨u, hu, rfl⟩; rw [mem_graphSubfunctor_iff, aut_one_asIso_hom] at hu
      rw [heHom, biprodObjAddEquiv_map_app]; simp only [AddFunctorCat.hom_id_app_apply] at hu ⊢
      rw [hu]
    · refine ⟨(biprodObjAddEquiv F F N).symm ((biprodObjAddEquiv F F N w).1,
        (biprodObjAddEquiv F F N w).1), (mem_graphSubfunctor_symm_iff (1 : Aut F) N _ _).mpr rfl,
        (biprodObjAddEquiv F F N).injective <| by simp [heHom, biprodObjAddEquiv_map_app, hw]⟩
  have hmapG_le : AddSubfunctor.map β.asIso.hom G ≤ G := fun N y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := AddSubfunctor.mem_map.mp hy
    have hx' : x - β.asIso.hom.hom.app N x ∈ G.obj N := by
      simpa using hrange N (AddSubfunctor.mem_range.mpr ⟨x, rfl⟩)
    exact (sub_sub_cancel x (β.asIso.hom.hom.app N x)) ▸ (G.obj N).sub_mem hx hx'
  have hmapG_eq : AddSubfunctor.map β.asIso.hom G = G := le_antisymm hmapG_le fun N y hy ↦ by
    have hinj : Function.Injective (fun x : G.obj N ↦ (⟨β.asIso.hom.hom.app N x.1,
        hmapG_le N (AddSubfunctor.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩ : G.obj N)) := fun _ _ hab ↦
      Subtype.ext (((AddFunctorCat.isIso_iff_bijective_app β.asIso.hom).mp inferInstance N).1
        (congrArg Subtype.val hab))
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨y, hy⟩
    exact AddSubfunctor.mem_map.mpr ⟨x.1, x.2, congrArg Subtype.val hx⟩
  have hmapSnd : AddSubfunctor.map e.hom (sndSubfunctor G) = sndSubfunctor G := by
    dsimp only [sndSubfunctor]; rw [← AddSubfunctor.map_comp, show (biprod.inr : F ⟶ F ⊞ F) ≫
      e.hom = β.asIso.hom ≫ biprod.inr by simp [e], AddSubfunctor.map_comp, hmapG_eq]
  have hmapH : AddSubfunctor.map e.hom H = H := by
    rw [hH1, (AddSubfunctor.gc_map_comap e.hom).l_sup, hmap1, hmapSnd,
      ← (graphSubfunctor_le_iff_range_sub_le (1 : Aut F) β G).2 (hH1 ▸ hβ)]
  have hMaxIm : (maximalProperSubfunctors H).image (AddSubfunctor.map e.hom) =
      maximalProperSubfunctors H := by
    ext K; simp only [Finset.mem_image, mem_maximalProperSubfunctors]
    refine ⟨fun ⟨K₀, hK₀, h⟩ ↦ h ▸ hmapH ▸ (map_iso_covBy_iff e K₀ H).mpr hK₀, fun hK ↦
      ⟨AddSubfunctor.map e.inv K, (map_iso_covBy_iff e _ H).mp (by
        simpa [← AddSubfunctor.map_comp, e.hom_inv_id, hmapH] using hK),
        by simp [← AddSubfunctor.map_comp, e.inv_hom_id]⟩⟩
  let gMap := Finset.image (AddSubfunctor.map e.hom)
  have hImage : (maximalProperSubfunctors H).powerset.image gMap =
      (maximalProperSubfunctors H).powerset :=
    Finset.powerset_image.symm.trans (congrArg Finset.powerset hMaxIm)
  have hinf (s : Finset (AddSubfunctor (F ⊞ F))) :
      H ⊓ (gMap s).inf id = AddSubfunctor.map e.hom (H ⊓ s.inf id) := by
    rw [AddSubfunctor.map_iso_inf, hmapH]; congr 1
    induction s using Finset.induction_on with
    | empty => simp [gMap] | insert _ _ _ ih => simp [gMap, ih, AddSubfunctor.map_iso_inf]
  rw [altCoeff, altCoeff]; conv_lhs => rw [← hImage, Finset.sum_image (fun _ _ _ _ h ↦
    Finset.image_injective (AddSubfunctor.map_iso_injective e) h)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have heq : (H ⊓ (gMap s).inf id = graphSubfunctor β) ↔
      (H ⊓ s.inf id = graphSubfunctor (1 : Aut F)) := by
    rw [hinf s, ← hmap1]; exact (AddSubfunctor.map_iso_injective e).eq_iff
  dsimp only [gMap] at heq
  simp only [Finset.card_image_of_injective s (AddSubfunctor.map_iso_injective e), heq]

/-- **Lemma 4.2**: if `graphSubfunctor 1 ≤ H`, `graphSubfunctor β ≤ H`, and `graphSubfunctor γ ≤ H`,
then `altCoeff H β = altCoeff H γ`. -/
theorem altCoeff_eq_of_graphSubfunctor_le [Finite ι] {F : AddFunctorCat M_fam}
    {H : AddSubfunctor (F ⊞ F)} (h1 : graphSubfunctor (1 : Aut F) ≤ H)
    {β γ : Aut F} (hβ : graphSubfunctor β ≤ H) (hγ : graphSubfunctor γ ≤ H) :
    altCoeff H β = altCoeff H γ :=
  (altCoeff_eq_one_of_graphSubfunctor_le h1 hβ).trans
    (altCoeff_eq_one_of_graphSubfunctor_le h1 hγ).symm

end SectionFourRelations

end Papers.arxiv_2603_26368
