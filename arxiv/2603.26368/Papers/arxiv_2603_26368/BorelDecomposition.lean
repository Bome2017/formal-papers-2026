module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26368.BorelIntervals
import PaperLib.RingTheory.Localization.BorelHyperplane
import Mathlib.LinearAlgebra.Quotient.Card
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct

/-!
# Quiver $A_n$ Direct-Sum Decomposition of `BorelFunctorCat`

Classification of additive finite functors in `BorelFunctorCat Fq n` (`arXiv:2603.26368v1`,
Section 5.2, lines 705–720) under standard Lean axioms:
1. `intervalBiprod Fq n a b hab`: finite biproduct `⨁_t F_{a t, b t}` of interval functors.
2. `exists_interval_biproduct_iso`: every functor `F : BorelFunctorCat Fq n` is isomorphic to a
   finite biproduct `intervalBiprod Fq n a b hab` of interval functors `F_{a_t, b_t}`.

## Source correspondence
* `arXiv:2603.26368v1`, Section 5.2 (`The groups B_n(𝔽_q)`, lines 705–720).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject

universe u

/-! ### Quiver `A_n` direct-sum decomposition of `BorelFunctorCat Fq n` -/

section IntervalDecomposition

/-- Finite biproduct `⨁_t F_{a t, b t}` of interval functors in `BorelFunctorCat Fq n`. -/
noncomputable def intervalBiprod (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ) {l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) : BorelFunctorCat Fq n :=
  ⨁ fun t : Fin l ↦ intervalFunctor Fq n (a t) (b t) (hab t)

/-- Definitional equation for `intervalBiprod`. -/
theorem intervalBiprod_def (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ) {l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t) :
    intervalBiprod Fq n a b hab =
      ⨁ fun t : Fin l ↦ intervalFunctor Fq n (a t) (b t) (hab t) := by
  dsimp only [intervalBiprod]

/-- Canonical `Fq`-vector space structure on `F.1.obj (borelSingle Fq n k)` induced by
`borelScalarEnd`. -/
@[instance_reducible]
private noncomputable def borelSingleModule (Fq : Type u) [Field Fq] {n : ℕ}
    (F : BorelFunctorCat Fq n) (k : Fin n) : Module Fq (F.1.obj (borelSingle Fq n k)) where
  smul c x := F.1.map (borelScalarEnd Fq n (borelSingle Fq n k) c) x
  one_smul x := by change F.1.map (borelScalarEnd Fq n _ 1) x = x; simp
  mul_smul c₁ c₂ x := by
    change F.1.map (borelScalarEnd Fq n _ (c₁ * c₂)) x =
      F.1.map (borelScalarEnd Fq n _ c₁) (F.1.map (borelScalarEnd Fq n _ c₂) x)
    rw [mul_comm c₁ c₂, borelScalarEnd_mul, F.1.map_comp]; rfl
  smul_zero c := by change F.1.map _ 0 = 0; simp
  smul_add c x y := by change F.1.map _ (x + y) = F.1.map _ x + F.1.map _ y; simp
  add_smul c₁ c₂ x := by
    change F.1.map (borelScalarEnd Fq n _ (c₁ + c₂)) x =
      F.1.map (borelScalarEnd Fq n _ c₁) x + F.1.map (borelScalarEnd Fq n _ c₂) x
    rw [borelScalarEnd_add, F.1.map_add]; rfl
  zero_smul x := by change F.1.map (borelScalarEnd Fq n _ 0) x = 0; simp

private lemma functorCard_biprod_eq_mul {Fq : Type u} [Field Fq] {n : ℕ}
    (A B : BorelFunctorCat Fq n) :
    Nat.card ((A ⊞ B).1.obj (borelMod Fq n)) =
      Nat.card (A.1.obj (borelMod Fq n)) * Nat.card (B.1.obj (borelMod Fq n)) := by
  let e : (A ⊞ B).1.obj (borelMod Fq n) ≃ A.1.obj (borelMod Fq n) × B.1.obj (borelMod Fq n) :=
    { toFun := fun x ↦
        ((biprod.fst : A ⊞ B ⟶ A).hom.app (borelMod Fq n) x,
         (biprod.snd : A ⊞ B ⟶ B).hom.app (borelMod Fq n) x)
      invFun := fun p ↦
        (biprod.inl : A ⟶ A ⊞ B).hom.app (borelMod Fq n) p.1 +
          (biprod.inr : B ⟶ A ⊞ B).hom.app (borelMod Fq n) p.2
      left_inv := fun x ↦ by
        have ht := congrArg (fun η : A ⊞ B ⟶ A ⊞ B ↦ η.hom.app (borelMod Fq n) x)
          (biprod.total (X := A) (Y := B)).symm
        simpa only [AddFunctorCat.hom_add_app_apply, AddFunctorCat.hom_comp_app_apply,
          AddFunctorCat.hom_id_app_apply] using ht.symm
      right_inv := fun ⟨a, b⟩ ↦ by
        ext
        · have h1 : (biprod.inl : A ⟶ A ⊞ B) ≫ biprod.fst = 𝟙 A := biprod.inl_fst
          have h2 : (biprod.inr : B ⟶ A ⊞ B) ≫ biprod.fst = 0 := biprod.inr_fst
          have ha := congrArg (fun η : A ⟶ A ↦ η.hom.app (borelMod Fq n) a) h1
          have hb := congrArg (fun η : B ⟶ A ↦ η.hom.app (borelMod Fq n) b) h2
          simp only [map_add, AddFunctorCat.hom_id_app_apply, AddFunctorCat.hom_comp_app_apply,
            AddFunctorCat.hom_zero_app_apply] at ha hb ⊢
          rw [ha, hb, add_zero]
        · have h1 : (biprod.inl : A ⟶ A ⊞ B) ≫ biprod.snd = 0 := biprod.inl_snd
          have h2 : (biprod.inr : B ⟶ A ⊞ B) ≫ biprod.snd = 𝟙 B := biprod.inr_snd
          have ha := congrArg (fun η : A ⟶ B ↦ η.hom.app (borelMod Fq n) a) h1
          have hb := congrArg (fun η : B ⟶ B ↦ η.hom.app (borelMod Fq n) b) h2
          simp only [map_add, AddFunctorCat.hom_id_app_apply, AddFunctorCat.hom_comp_app_apply,
            AddFunctorCat.hom_zero_app_apply] at ha hb ⊢
          rw [ha, hb, zero_add] }
  rw [Nat.card_congr e, Nat.card_prod]

private lemma isZero_of_forall_subsingleton_single {Fq : Type u} [Field Fq] {n : ℕ}
    (F : BorelFunctorCat Fq n) (h : ∀ k : Fin n, Subsingleton (F.1.obj (borelSingle Fq n k))) :
    IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  apply AddFunctorCat.hom_ext_basicGen
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
  rw [AddFunctorCat.hom_id_app_apply, AddFunctorCat.hom_zero_app_apply]
  have hx : x = ∑ k : Fin n,
      F.1.map (πBasic (borelColMod Fq n) k ≫ ιBasic (borelColMod Fq n) k) x := by
    have ht := congrArg (fun φ : borelMod Fq n ⟶ borelMod Fq n ↦ F.1.map φ x)
      (id_basicGen_eq_sum (borelColMod Fq n))
    rw [F.1.map_id, Functor.map_sum (F.1), addCommGrpCat_sum_apply] at ht
    exact ht
  conv_lhs => rw [hx]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hz : F.1.map (πBasic (borelColMod Fq n) k) x = 0 :=
    @Subsingleton.elim _ (h k) (F.1.map (πBasic (borelColMod Fq n) k) x) 0
  rw [F.1.map_comp, ConcreteCategory.comp_apply, hz, map_zero]

/-- **Quiver $A_n$ direct-sum decomposition**: every `F : BorelFunctorCat Fq n` is isomorphic to a
finite biproduct `intervalBiprod Fq n a b hab` of interval functors. -/
theorem exists_interval_biproduct_iso (Fq : Type u) [Field Fq] [Finite Fq] (n : ℕ)
    (F : BorelFunctorCat Fq n) :
    ∃ (l : ℕ) (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t),
      Nonempty (F ≅ intervalBiprod Fq n a b hab) := by
  classical
  suffices hInd : ∀ (c : ℕ) (F : BorelFunctorCat Fq n),
      Nat.card (F.1.obj (borelMod Fq n)) ≤ c →
      ∃ (l : ℕ) (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t),
        Nonempty (F ≅ intervalBiprod Fq n a b hab) from
    hInd (Nat.card (F.1.obj (borelMod Fq n))) F le_rfl
  intro c; induction c using Nat.strongRecOn with
  | ind c ih =>
    intro F hc
    by_cases hzero : ∀ k : Fin n, Subsingleton (F.1.obj (borelSingle Fq n k))
    · have hZ := isZero_of_forall_subsingleton_single F hzero
      refine ⟨0, Fin.elim0, Fin.elim0, fun t ↦ Fin.elim0 t, ⟨?_⟩⟩
      exact hZ.iso (TauCeti.isZero_biproduct_of_isEmpty _)
    · push Not at hzero
      let S_j : Finset (Fin n) :=
        Finset.univ.filter fun j ↦ ¬ Subsingleton (F.1.obj (borelSingle Fq n j))
      have hSj : S_j.Nonempty := by
        obtain ⟨j₀, hj₀⟩ := hzero
        exact ⟨j₀, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, not_subsingleton_iff_nontrivial.mpr hj₀⟩⟩
      let j : Fin n := S_j.max' hSj
      have hj_mem : ¬ Subsingleton (F.1.obj (borelSingle Fq n j)) :=
        (Finset.mem_filter.mp (S_j.max'_mem hSj)).2
      have hj_max : ∀ m : Fin n, j < m → Subsingleton (F.1.obj (borelSingle Fq n m)) :=
        fun m hjm ↦ by
          by_contra hns
          have hle := S_j.le_max' m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hns⟩)
          exact not_le_of_gt hjm hle
      let S_i : Finset (Fin n) := Finset.univ.filter fun i ↦
        ∃ (hij : i ≤ j) (v : F.1.obj (borelSingle Fq n j)),
          F.1.map (borelSingleHom Fq n hij) v ≠ 0
      have hSi : S_i.Nonempty := by
        have hnt : Nontrivial (F.1.obj (borelSingle Fq n j)) :=
          not_subsingleton_iff_nontrivial.mp hj_mem
        obtain ⟨v, hv⟩ := exists_ne (0 : F.1.obj (borelSingle Fq n j))
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, v, ?_⟩⟩
        rw [borelSingleHom_refl, F.1.map_id]; exact hv
      let i : Fin n := S_i.min' hSi
      have hi_spec := (Finset.mem_filter.mp (S_i.min'_mem hSi)).2
      obtain ⟨hij, v_j, hv_i_ne⟩ := hi_spec
      have hi_min : ∀ k : Fin n, k < i → ∀ hkj : k ≤ j,
          F.1.map (borelSingleHom Fq n hkj) v_j = 0 := by
        intro k hki hkj
        by_contra hne0
        have hle := S_i.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj, v_j, hne0⟩)
        exact not_le_of_gt hki hle
      -- Step 1: Build ι : F_{ij} ⟶ F via minimal presentation of F_{ij}
      let p : homFunctor (borelColMod Fq n) (borelSingle Fq n j) ⟶ F :=
        (homFunctorHomEquiv (borelColMod Fq n) (borelSingle Fq n j) F).symm v_j
      have hp1 : p.hom.app (borelSingle Fq n j) (𝟙 _) = v_j := by
        rw [← homFunctorHomEquiv_apply (borelColMod Fq n) (borelSingle Fq n j) F p]
        exact (homFunctorHomEquiv (borelColMod Fq n) (borelSingle Fq n j) F).apply_symm_apply v_j
      have hpred : p.hom.app (predObj Fq n i) (predHom Fq n i j hij) = 0 := by
        have hp_eq : p.hom.app (predObj Fq n i) (predHom Fq n i j hij) =
            F.1.map (predHom Fq n i j hij) v_j := by
          have hnat := congrArg (fun φ ↦ φ (𝟙 _)) (p.hom.naturality (predHom Fq n i j hij))
          change p.hom.app (predObj Fq n i)
              ((homFunctor (borelColMod Fq n) (borelSingle Fq n j)).1.map
                (predHom Fq n i j hij) (𝟙 _)) =
            F.1.map (predHom Fq n i j hij) (p.hom.app (borelSingle Fq n j) (𝟙 _)) at hnat
          have hL : (homFunctor (borelColMod Fq n) (borelSingle Fq n j)).1.map
              (predHom Fq n i j hij) (𝟙 (borelSingle Fq n j)) = predHom Fq n i j hij := by
            rw [homFunctor_obj_map_apply, Category.id_comp]
          rw [hL, hp1] at hnat
          exact hnat
        rw [hp_eq]
        by_cases hi0 : 0 < i.1
        · let i' : Fin n := ⟨i.1 - 1, by omega⟩
          have hi'lt : i' < i := Fin.lt_def.mpr (by
            change i.1 - 1 < i.1
            omega)
          have hi'j : i' ≤ j := Nat.le_trans (Nat.sub_le i.1 1) (Fin.le_def.mp hij)
          rw [predHom_of_pos hij hi0, F.1.map_comp, ConcreteCategory.comp_apply,
            hi_min i' hi'lt hi'j, map_zero]
        · rw [predHom_of_not_pos hij hi0, F.1.map_zero]; rfl
      have hMin := isMinimalPresentation_intervalFunctor Fq n i j hij
      have hMin' := (isMinimalPresentation_def _ _).mp hMin
      have hhomMap0 : homMap (borelColMod Fq n) (predHom Fq n i j hij) ≫ p = 0 := by
        apply (homFunctorHomEquiv (borelColMod Fq n) (predObj Fq n i) F).injective
        rw [map_zero, homFunctorHomEquiv_apply]
        calc (homMap (borelColMod Fq n) (predHom Fq n i j hij) ≫ p).hom.app
              (predObj Fq n i) (𝟙 (predObj Fq n i))
            = p.hom.app (predObj Fq n i) (predHom Fq n i j hij ≫ 𝟙 (predObj Fq n i)) := rfl
          _ = p.hom.app (predObj Fq n i) (predHom Fq n i j hij) := by rw [Category.comp_id]
          _ = 0 := hpred
      have hker_le : AddSubfunctor.ker (intervalProj Fq n i j hij) ≤ AddSubfunctor.ker p := by
        intro N φ hφ
        rw [AddSubfunctor.mem_ker] at hφ ⊢
        obtain ⟨ρ, rfl⟩ := (((isPresentation_def _ _).mp hMin'.1).2 N φ).mp hφ
        calc p.hom.app N (predHom Fq n i j hij ≫ ρ)
            = (homMap (borelColMod Fq n) (predHom Fq n i j hij) ≫ p).hom.app N ρ := rfl
          _ = (0 : homFunctor (borelColMod Fq n) (predObj Fq n i) ⟶ F).hom.app N ρ :=
            congrArg (fun η : homFunctor (borelColMod Fq n) (predObj Fq n i) ⟶ F ↦
              η.hom.app N ρ) hhomMap0
          _ = 0 := rfl
      have hEpiProj : Epi (intervalProj Fq n i j hij) := ((isPresentation_def _ _).mp hMin'.1).1
      let Kproj := AddSubfunctor.ker (intervalProj Fq n i j hij)
      let d : Kproj.quotient ⟶ intervalFunctor Fq n i j hij :=
        Kproj.desc (intervalProj Fq n i j hij) le_rfl
      have hd_mono : Mono d := by
        rw [← AddSubfunctor.ker_eq_bot_iff]; ext X q
        obtain ⟨φ, rfl⟩ := (AddFunctorCat.epi_iff_surjective_app Kproj.π).mp inferInstance X q
        rw [AddSubfunctor.mem_ker, AddSubfunctor.bot_obj, AddSubgroup.mem_bot,
          ← AddFunctorCat.hom_comp_app_apply, Kproj.π_desc, ← AddSubfunctor.mem_ker,
          AddSubfunctor.π_app_apply]
        exact (QuotientAddGroup.eq_zero_iff φ).symm
      have hd_epi : Epi d :=
        @epi_of_epi _ _ _ _ _ Kproj.π d (by rw [Kproj.π_desc]; exact hEpiProj)
      have : IsIso d := isIso_of_mono_of_epi d
      let ι : intervalFunctor Fq n i j hij ⟶ F := (asIso d).inv ≫ Kproj.desc p hker_le
      have hι_gen : ι.hom.app (borelSingle Fq n j) (intervalGen Fq n i j hij) = v_j := by
        have hid : intervalProj Fq n i j hij ≫ ι = p := by
          have hq : Kproj.π ≫ (asIso d).hom = intervalProj Fq n i j hij := Kproj.π_desc _ le_rfl
          rw [← hq, Category.assoc, Iso.hom_inv_id_assoc]
          exact Kproj.π_desc p hker_le
        have hproj1 : (intervalProj Fq n i j hij).hom.app (borelSingle Fq n j)
            (𝟙 (borelSingle Fq n j)) = intervalGen Fq n i j hij := by
          apply (intervalSingleEquivOfMem Fq n hij ⟨hij, le_rfl⟩).injective
          rw [intervalSingleEquivOfMem_apply, intervalSingleEquivOfMem_intervalGen]
          rw [intervalProj_app_apply hij (borelSingle Fq n j) (𝟙 _)
            ⟨j, ⟨hij, le_rfl⟩⟩ ⟨0, by simp⟩,
            borelCoordScalar_id_same, ite_eq_left rfl]
        calc ι.hom.app (borelSingle Fq n j) (intervalGen Fq n i j hij)
            = ι.hom.app (borelSingle Fq n j)
                ((intervalProj Fq n i j hij).hom.app (borelSingle Fq n j)
                  (𝟙 (borelSingle Fq n j))) := by rw [hproj1]
          _ = (intervalProj Fq n i j hij ≫ ι).hom.app (borelSingle Fq n j)
                (𝟙 (borelSingle Fq n j)) := rfl
          _ = p.hom.app (borelSingle Fq n j) (𝟙 (borelSingle Fq n j)) :=
            congrArg (fun η : homFunctor (borelColMod Fq n) (borelSingle Fq n j) ⟶ F ↦
              η.hom.app (borelSingle Fq n j) (𝟙 (borelSingle Fq n j))) hid
          _ = v_j := hp1
      -- Step 2: Choose an Fq-linear functional φ_i : F(M_i) →ₗ[Fq] Fq with φ_i v_i = 1
      let _ := borelSingleModule Fq F i
      obtain ⟨φ_i, _, hφ_v⟩ := Submodule.exists_dual_le_ker_and_apply_eq_one_of_notMem
        (K := (⊥ : Submodule Fq (F.1.obj (borelSingle Fq n i))))
        (by simpa using hv_i_ne)
      -- Step 3: Build π : F ⟶ intervalFunctor Fq n i j hij using φ_i
      let πApp (N : BorelAddSpan Fq n) :
          F.1.obj N ⟶ (intervalFunctor Fq n i j hij).1.obj N := AddCommGrpCat.ofHom
        { toFun := fun x ↦ (intervalObjEquiv Fq n hij N).symm fun k s ↦
            φ_i (F.1.map (bπCoord N k.1 s ≫ borelSingleHom Fq n k.2.1) x)
          map_zero' := intervalFunctor_obj_ext fun k s ↦ by simp
          map_add' := fun x y ↦ intervalFunctor_obj_ext fun k s ↦ by simp }
      have hπApp (N : BorelAddSpan Fq n) (x : F.1.obj N)
          (k : {k : Fin n // i ≤ k ∧ k ≤ j}) (s : Fin (N.mult k.1)) :
          intervalObjEquiv Fq n hij N (πApp N x) k s =
            φ_i (F.1.map (bπCoord N k.1 s ≫ borelSingleHom Fq n k.2.1) x) :=
        (intervalObjEquiv Fq n hij N).apply_symm_apply _ ▸ rfl
      let π : F ⟶ intervalFunctor Fq n i j hij := ObjectProperty.homMk
        { app := πApp
          naturality := fun N₁ N₂ f ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
            intervalFunctor_obj_ext fun k s ↦ by
              have hLHS : intervalObjEquiv Fq n hij N₂ (πApp N₂ (F.1.map f x)) k s =
                  φ_i (F.1.map (bπCoord N₂ k.1 s ≫ borelSingleHom Fq n k.2.1) (F.1.map f x)) :=
                hπApp N₂ (F.1.map f x) k s
              have hRHS : intervalObjEquiv Fq n hij N₂
                  ((intervalFunctor Fq n i j hij).1.map f (πApp N₁ x)) k s =
                  ∑ l : {l : Fin n // i ≤ l ∧ l ≤ j}, ∑ r : Fin (N₁.mult l.1),
                    borelCoordScalar f l.1 r k.1 s *
                      φ_i (F.1.map (bπCoord N₁ l.1 r ≫ borelSingleHom Fq n l.2.1) x) := by
                rw [intervalFunctor_map_apply]
                refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
                rw [hπApp N₁ x l r]
              change intervalObjEquiv Fq n hij N₂ ((F.1.map f ≫ πApp N₂) x) k s =
                intervalObjEquiv Fq n hij N₂
                  ((πApp N₁ ≫ (intervalFunctor Fq n i j hij).1.map f) x) k s
              rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hLHS, hRHS]
              have hcomp : f ≫ bπCoord N₂ k.1 s ≫ borelSingleHom Fq n k.2.1 =
                  ∑ l : Fin n, ∑ r : Fin (N₁.mult l),
                    bπCoord N₁ l r ≫ (bιCoord N₁ l r ≫ f ≫ bπCoord N₂ k.1 s) ≫
                      borelSingleHom Fq n k.2.1 := by
                calc f ≫ bπCoord N₂ k.1 s ≫ borelSingleHom Fq n k.2.1
                    = 𝟙 N₁ ≫ f ≫ bπCoord N₂ k.1 s ≫ borelSingleHom Fq n k.2.1 := by simp
                  _ = (∑ l : Fin n, ∑ r : Fin (N₁.mult l), bπCoord N₁ l r ≫ bιCoord N₁ l r) ≫
                        f ≫ bπCoord N₂ k.1 s ≫ borelSingleHom Fq n k.2.1 := by
                        rw [← id_eq_sum_bCoord N₁]
                  _ = _ := by
                      rw [Preadditive.sum_comp]; refine Finset.sum_congr rfl fun l _ ↦ ?_
                      rw [Preadditive.sum_comp]; refine Finset.sum_congr rfl fun r _ ↦ ?_
                      simp only [Category.assoc]
              have hL : F.1.map (bπCoord N₂ k.1 s ≫ borelSingleHom Fq n k.2.1) (F.1.map f x) =
                  F.1.map (f ≫ bπCoord N₂ k.1 s ≫ borelSingleHom Fq n k.2.1) x := by
                rw [← ConcreteCategory.comp_apply, ← F.1.map_comp]
              rw [hL, hcomp, Functor.map_sum (F.1), addCommGrpCat_sum_apply, map_sum]
              have hinner : ∀ l : Fin n,
                  φ_i (F.1.map (∑ r : Fin (N₁.mult l),
                    bπCoord N₁ l r ≫ (bιCoord N₁ l r ≫ f ≫ bπCoord N₂ k.1 s) ≫
                      borelSingleHom Fq n k.2.1) x) =
                  ∑ r : Fin (N₁.mult l),
                    φ_i (F.1.map (bπCoord N₁ l r ≫ (bιCoord N₁ l r ≫ f ≫ bπCoord N₂ k.1 s) ≫
                      borelSingleHom Fq n k.2.1) x) := fun l ↦ by
                rw [Functor.map_sum (F.1), addCommGrpCat_sum_apply, map_sum]
              simp_rw [hinner]
              have hsub : ∑ l : Fin n, ∑ r : Fin (N₁.mult l),
                    φ_i (F.1.map (bπCoord N₁ l r ≫ (bιCoord N₁ l r ≫ f ≫ bπCoord N₂ k.1 s) ≫
                      borelSingleHom Fq n k.2.1) x) =
                  ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ i ≤ l ∧ l ≤ j),
                    ∑ r : Fin (N₁.mult l),
                      φ_i (F.1.map (bπCoord N₁ l r ≫ (bιCoord N₁ l r ≫ f ≫ bπCoord N₂ k.1 s) ≫
                        borelSingleHom Fq n k.2.1) x) := by
                refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_).symm
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
                refine Finset.sum_eq_zero fun r _ ↦ ?_
                by_cases hil : i ≤ l
                · have hjl : j < l := not_le.mp fun hlj ↦ hl ⟨hil, hlj⟩
                  have := hj_max l hjl
                  rw [F.1.map_comp, ConcreteCategory.comp_apply,
                    Subsingleton.elim (F.1.map (bπCoord N₁ l r) x) 0, map_zero, map_zero]
                · have hlk : l < k.1 := lt_of_lt_of_le (not_le.mp hil) k.2.1
                  have h0 : bιCoord N₁ l r ≫ f ≫ bπCoord N₂ k.1 s = 0 :=
                    @Subsingleton.elim _ (borelSingleHom_subsingleton_of_lt hlk) _ 0
                  rw [h0, zero_comp, comp_zero, Functor.map_zero]; simp
              rw [hsub]
              calc ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ i ≤ l ∧ l ≤ j),
                      ∑ r : Fin (N₁.mult l),
                        φ_i (F.1.map (bπCoord N₁ l r ≫ (bιCoord N₁ l r ≫ f ≫ bπCoord N₂ k.1 s) ≫
                          borelSingleHom Fq n k.2.1) x)
                  = ∑ l : {l : Fin n // i ≤ l ∧ l ≤ j}, ∑ r : Fin (N₁.mult l.1),
                      φ_i (F.1.map (bπCoord N₁ l.1 r ≫ (bιCoord N₁ l.1 r ≫ f ≫ bπCoord N₂ k.1 s) ≫
                        borelSingleHom Fq n k.2.1) x) :=
                    Finset.sum_subtype (Finset.univ.filter _) (fun _ ↦ by simp)
                      fun l ↦ ∑ r : Fin (N₁.mult l),
                        φ_i (F.1.map (bπCoord N₁ l r ≫ (bιCoord N₁ l r ≫ f ≫ bπCoord N₂ k.1 s) ≫
                          borelSingleHom Fq n k.2.1) x)
                _ = _ := by
                    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
                    by_cases hkl : k.1 ≤ l.1
                    · rw [bιCoord_comp_bπCoord_eq f hkl,
                        show borelSingleScaledHom Fq n hkl (borelCoordScalar f l.1 r k.1 s) ≫
                            borelSingleHom Fq n k.2.1 =
                          borelSingleHom Fq n l.2.1 ≫
                            borelScalarEnd Fq n (borelSingle Fq n i)
                              (borelCoordScalar f l.1 r k.1 s) by
                          rw [borelSingleScaledHom_eq_comp_borelScalarEnd, Category.assoc,
                            borelScalarEnd_comm, ← Category.assoc, borelSingleHom_comp]]
                      have hmap : F.1.map (bπCoord N₁ l.1 r ≫ borelSingleHom Fq n l.2.1 ≫
                            borelScalarEnd Fq n (borelSingle Fq n i)
                              (borelCoordScalar f l.1 r k.1 s)) x =
                          (borelCoordScalar f l.1 r k.1 s) •
                            F.1.map (bπCoord N₁ l.1 r ≫ borelSingleHom Fq n l.2.1) x := by
                        rw [← Category.assoc, F.1.map_comp, ConcreteCategory.comp_apply]; rfl
                      rw [hmap, φ_i.map_smul, smul_eq_mul]
                    · have hlk : l.1 < k.1 := not_le.mp hkl
                      rw [borelCoordScalar_eq_zero_of_lt f hlk, zero_mul]
                      have h0 : bιCoord N₁ l.1 r ≫ f ≫ bπCoord N₂ k.1 s = 0 :=
                        @Subsingleton.elim _ (borelSingleHom_subsingleton_of_lt hlk) _ 0
                      rw [h0, zero_comp, comp_zero, Functor.map_zero]; simp }
      -- Step 4: Verify `ι ≫ π = 𝟙 (intervalFunctor Fq n i j hij)`
      have hsec : ι ≫ π = 𝟙 (intervalFunctor Fq n i j hij) := by
        refine intervalHom_ext ?_
        apply (intervalSingleEquivOfMem Fq n hij ⟨hij, le_rfl⟩).injective
        rw [AddFunctorCat.hom_comp_app_apply, hι_gen, AddFunctorCat.hom_id_app_apply,
          intervalSingleEquivOfMem_intervalGen, intervalSingleEquivOfMem_apply]
        change intervalObjEquiv Fq n hij (borelSingle Fq n j)
            (πApp (borelSingle Fq n j) v_j) ⟨j, ⟨hij, le_rfl⟩⟩ ⟨0, by simp⟩ = 1
        rw [hπApp (borelSingle Fq n j) v_j ⟨j, ⟨hij, le_rfl⟩⟩ ⟨0, by simp⟩,
          bπCoord_single, Category.id_comp]
        exact hφ_v
      -- Step 5: Split `F ≅ intervalFunctor Fq n i j hij ⊞ (AddSubfunctor.ker π).toFunctor`
      let K := AddSubfunctor.ker π
      let r : F ⟶ K.toFunctor := (AddSubfunctor.ker π).lift (𝟙 F - π ≫ ι) (fun N x hx ↦ by
        obtain ⟨y, rfl⟩ := AddSubfunctor.mem_range.mp hx
        rw [AddSubfunctor.mem_ker, AddFunctorCat.hom_sub_app_apply,
          AddFunctorCat.hom_id_app_apply, AddFunctorCat.hom_comp_app_apply, map_sub]
        have hpi := congrArg (fun η : intervalFunctor Fq n i j hij ⟶ intervalFunctor Fq n i j hij ↦
          η.hom.app N (π.hom.app N y)) hsec
        rw [AddFunctorCat.hom_comp_app_apply, AddFunctorCat.hom_id_app_apply] at hpi
        exact sub_eq_zero.mpr hpi.symm)
      have hr_ι : r ≫ K.ι = 𝟙 F - π ≫ ι := AddSubfunctor.lift_ι _ _ _
      have hKι_π : K.ι ≫ π = 0 := by
        apply AddFunctorCat.hom_ext_basicGen
        apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
        rw [AddFunctorCat.hom_comp_app_apply, AddFunctorCat.hom_zero_app_apply]
        have hx := AddSubfunctor.ι_app_apply K (basicGen (borelColMod Fq n)) x
        change π.hom.app _ ((K.ι.hom.app _) x) = 0
        rw [hx]
        exact AddSubfunctor.mem_ker.mp x.2
      have hKι_r : K.ι ≫ r = 𝟙 K.toFunctor := by
        rw [← cancel_mono K.ι, Category.assoc, hr_ι, Preadditive.comp_sub,
          Category.comp_id, ← Category.assoc, hKι_π, zero_comp, sub_zero, Category.id_comp]
      let eSplit : F ≅ intervalFunctor Fq n i j hij ⊞ K.toFunctor :=
        TauCeti.isoBiprodOfRetracts ι π K.ι r hsec hKι_r
          (by rw [hr_ι, add_sub_cancel])
      -- Step 6: Strict cardinality decrease `Nat.card (K.toFunctor.1.obj M) < Nat.card (F.1.obj M)`
      have hcardF : Nat.card (F.1.obj (borelMod Fq n)) =
          Nat.card ((intervalFunctor Fq n i j hij).1.obj (borelMod Fq n)) *
            Nat.card (K.toFunctor.1.obj (borelMod Fq n)) := by
        rw [← functorCard_biprod_eq_mul]
        exact Nat.card_congr (Equiv.ofBijective _
          ((AddFunctorCat.isIso_iff_bijective_app eSplit.hom).mp inferInstance (borelMod Fq n)))
      have hcardInt : 1 < Nat.card ((intervalFunctor Fq n i j hij).1.obj (borelMod Fq n)) := by
        have h1ne : (intervalFunctor Fq n i j hij).1.map (bιCoord (borelMod Fq n) i ⟨0, by simp⟩)
            ((intervalSingleEquivOfMem Fq n hij ⟨le_rfl, hij⟩).symm 1) ≠ 0 := by
          intro h0
          have hv := congrArg (fun z ↦ intervalObjEquiv Fq n hij (borelMod Fq n) z
              ⟨i, ⟨le_rfl, hij⟩⟩ ⟨0, by simp⟩) h0
          rw [map_zero, intervalFunctor_map_apply, Finset.sum_eq_single ⟨i, ⟨le_rfl, hij⟩⟩] at hv
          · rw [Finset.sum_eq_single ⟨0, by simp⟩] at hv
            · rw [borelCoordScalar_bιCoord, dite_eq_left rfl, ite_eq_left rfl,
                one_mul, intervalSingleEquivOfMem_symm_apply, dite_eq_left rfl] at hv
              change (1 : Fq) = 0 at hv
              exact one_ne_zero hv
            · intro r _ hr; exact absurd (Fin.ext (Nat.lt_one_iff.mp (by simpa using r.2))) hr
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro k _ hk
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            have hki : k.1 ≠ i := fun h ↦ hk (Subtype.ext h)
            exact Fin.elim0 (by simpa [mult_singleObj_of_ne _ hki] using r)
          · intro h; exact absurd (Finset.mem_univ _) h
        let fObj := Fintype.ofFinite ((intervalFunctor Fq n i j hij).1.obj (borelMod Fq n))
        rw [Nat.card_eq_fintype_card (α := (intervalFunctor Fq n i j hij).1.obj (borelMod Fq n))]
        exact (@Fintype.one_lt_card_iff _ fObj).mpr ⟨_, 0, h1ne⟩
      have hKpos : 0 < Nat.card (K.toFunctor.1.obj (borelMod Fq n)) := Nat.card_pos
      have hKlt : Nat.card (K.toFunctor.1.obj (borelMod Fq n)) < c := by
        have hlt1 : Nat.card (K.toFunctor.1.obj (borelMod Fq n)) <
            Nat.card (F.1.obj (borelMod Fq n)) := by
          rw [hcardF]; exact lt_mul_left hKpos hcardInt
        exact lt_of_lt_of_le hlt1 hc
      obtain ⟨l, a, b, hab, ⟨eK_dec⟩⟩ := ih _ hKlt K.toFunctor le_rfl
      -- Step 7: Combine `F_{ij} ⊞ ⨁_{t : Fin l} F_{a t, b t}` into `Fin (l + 1)`
      let a' : Fin (l + 1) → Fin n := Fin.cons i a
      let b' : Fin (l + 1) → Fin n := Fin.cons j b
      have hab' : ∀ t : Fin (l + 1), a' t ≤ b' t :=
        Fin.cases hij (fun t ↦ hab t)
      let G : Fin (l + 1) → BorelFunctorCat Fq n :=
        fun t ↦ intervalFunctor Fq n (a' t) (b' t) (hab' t)
      let G' : Fin l → BorelFunctorCat Fq n := fun t ↦ G t.succ
      let e₀ : G 0 ≅ intervalFunctor Fq n i j hij := Iso.refl _
      let eTail : ⨁ G' ≅ intervalBiprod Fq n a b hab := Iso.refl _
      let p₀ : ⨁ G ⟶ G 0 := biproduct.π G 0
      let s₀ : G 0 ⟶ ⨁ G := biproduct.ι G 0
      let p₁ : ⨁ G ⟶ ⨁ G' := biproduct.lift fun t : Fin l ↦ biproduct.π G t.succ
      let s₁ : ⨁ G' ⟶ ⨁ G := biproduct.desc fun t : Fin l ↦ biproduct.ι G t.succ
      have hs₀p₀ : s₀ ≫ p₀ = 𝟙 (G 0) := biproduct.ι_π_self G 0
      have hs₁p₁ : s₁ ≫ p₁ = 𝟙 (⨁ G') := by
        apply biproduct.hom_ext'; intro t
        apply biproduct.hom_ext; intro t'
        dsimp only [s₁, p₁]
        rw [← Category.assoc, biproduct.ι_desc, Category.assoc, biproduct.lift_π, Category.comp_id]
        by_cases h : t = t'
        · subst h; rw [biproduct.ι_π_self, biproduct.ι_π_self]
        · have hs : t.succ ≠ t'.succ := fun hs' ↦ h (Fin.succ_injective _ hs')
          rw [biproduct.ι_π_ne G hs, biproduct.ι_π_ne G' h]
      have htotG : p₀ ≫ s₀ + p₁ ≫ s₁ = 𝟙 (⨁ G) := by
        apply biproduct.hom_ext'; intro s
        cases s using Fin.cases with
        | zero =>
          have h01 : biproduct.ι G 0 ≫ p₁ = 0 := by
            apply biproduct.hom_ext; intro t
            dsimp only [p₁]
            rw [Category.assoc, biproduct.lift_π, biproduct.ι_π_ne G (Fin.succ_ne_zero t).symm,
              zero_comp]
          rw [Preadditive.comp_add, Category.comp_id, ← Category.assoc,
            show biproduct.ι G 0 ≫ p₀ = 𝟙 (G 0) from biproduct.ι_π_self G 0, Category.id_comp,
            ← Category.assoc, h01, zero_comp, add_zero]
        | succ t =>
          have ht0 : biproduct.ι G t.succ ≫ p₀ = 0 :=
            biproduct.ι_π_ne G (Fin.succ_ne_zero t)
          have ht1 : biproduct.ι G t.succ ≫ p₁ = biproduct.ι G' t := by
            apply biproduct.hom_ext; intro r
            dsimp only [p₁]
            rw [Category.assoc, biproduct.lift_π]
            by_cases h : t = r
            · subst h; rw [biproduct.ι_π_self, biproduct.ι_π_self]
            · have hs : t.succ ≠ r.succ := fun hs' ↦ h (Fin.succ_injective _ hs')
              rw [biproduct.ι_π_ne G hs, biproduct.ι_π_ne G' h]
          rw [Preadditive.comp_add, Category.comp_id, ← Category.assoc, ht0, zero_comp,
            zero_add, ← Category.assoc, ht1]
          exact biproduct.ι_desc (fun r : Fin l ↦ biproduct.ι G r.succ) t
      let eCons : intervalFunctor Fq n i j hij ⊞ intervalBiprod Fq n a b hab ≅
          intervalBiprod Fq n a' b' hab' :=
        biprod.mapIso e₀.symm eTail.symm ≪≫
          (TauCeti.isoBiprodOfRetracts s₀ p₀ s₁ p₁ hs₀p₀ hs₁p₁ htotG).symm
      exact ⟨l + 1, a', b', hab',
        ⟨eSplit ≪≫ biprod.mapIso (Iso.refl _) eK_dec ≪≫ eCons⟩⟩

end IntervalDecomposition

end Papers.arxiv_2603_26368
