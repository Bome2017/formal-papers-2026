module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26368.BorelParabolic

/-!
# Left-Endpoint Injectivity for Borel Functor Morphing (Lemma 5.3)

Partial formalization of Section 5.2 (lines 723–747) of Ehud Meir,
*The Image of Functor Morphing* (`arXiv:2603.26368v1`) under standard Lean axioms:
- **Lemma 5.3** (`injective_left_of_isFunctorMorphing`): if a simple `Aut F`-representation `U`
  arises by functor morphing from `borelMod Fq n`, then both endpoint maps `a` and `b` are
  injective.

## Source correspondence
* `arXiv:2603.26368v1`, Section 5.2 (`The groups B_n(𝔽_q)`, lines 723–747).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject

universe u v

private lemma eqToHom_comp_intervalHom {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i₁ i₂ j k l : Fin n} (h : i₁ = i₂) (hi₁j : i₁ ≤ j) (hi₂j : i₂ ≤ j) (hkl : k ≤ l)
    (hm₁ : i₁ ≤ k ∧ k ≤ j ∧ j ≤ l) (hm₂ : i₂ ≤ k ∧ k ≤ j ∧ j ≤ l) (c : Fq) :
    (eqToHom (by cases h; rfl) :
        intervalFunctor Fq n i₁ j hi₁j ⟶ intervalFunctor Fq n i₂ j hi₂j) ≫
      intervalHom Fq n hi₂j hkl hm₂ c = intervalHom Fq n hi₁j hkl hm₁ c := by
  cases h; rw [eqToHom_refl, Category.id_comp]

private lemma intervalHom_comp_eqToHom {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j k₁ k₂ l : Fin n} (h : k₁ = k₂) (hij : i ≤ j) (hk₁l : k₁ ≤ l) (hk₂l : k₂ ≤ l)
    (hm₁ : i ≤ k₁ ∧ k₁ ≤ j ∧ j ≤ l) (hm₂ : i ≤ k₂ ∧ k₂ ≤ j ∧ j ≤ l) (c : Fq) :
    intervalHom Fq n hij hk₁l hm₁ c ≫
      (eqToHom (by cases h; rfl) :
        intervalFunctor Fq n k₁ l hk₁l ⟶ intervalFunctor Fq n k₂ l hk₂l) =
      intervalHom Fq n hij hk₂l hm₂ c := by
  cases h; rw [eqToHom_refl, Category.comp_id]

private lemma intervalHom_comp_eqToHom_diag {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i j k₁ k₂ : Fin n} (h : k₁ = k₂) (hij : i ≤ j)
    (hm₁ : i ≤ k₁ ∧ k₁ ≤ j ∧ j ≤ k₁) (hm₂ : i ≤ k₂ ∧ k₂ ≤ j ∧ j ≤ k₂) (c : Fq) :
    intervalHom Fq n hij le_rfl hm₁ c ≫
      (eqToHom (by cases h; rfl) :
        intervalFunctor Fq n k₁ k₁ le_rfl ⟶ intervalFunctor Fq n k₂ k₂ le_rfl) =
      intervalHom Fq n hij le_rfl hm₂ c := by
  cases h; rw [eqToHom_refl, Category.comp_id]

private lemma eqToHom_diag_comp_intervalHom_scale {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i₁ i₂ l : Fin n} (h : i₁ = i₂) (hi₂l : i₂ ≤ l) (c : Fq) :
    intervalHom Fq n le_rfl le_rfl ⟨le_rfl, le_rfl, le_rfl⟩ c ≫
        (eqToHom (by cases h; rfl) :
          intervalFunctor Fq n i₁ i₁ le_rfl ⟶ intervalFunctor Fq n i₂ i₂ le_rfl) ≫
        intervalHom Fq n le_rfl hi₂l ⟨le_rfl, le_rfl, hi₂l⟩ 1 =
      (eqToHom (by cases h; rfl) :
          intervalFunctor Fq n i₁ i₁ le_rfl ⟶ intervalFunctor Fq n i₂ i₂ le_rfl) ≫
        intervalHom Fq n le_rfl hi₂l ⟨le_rfl, le_rfl, hi₂l⟩ c := by
  cases h
  rw [eqToHom_refl, Category.id_comp, Category.id_comp, intervalHom_comp_eq_of_mem, mul_one]

private lemma eqToHom_diag_eqToHom_cancel_intervalHom {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {i₁ i₂ l : Fin n} (h : i₁ = i₂) (hi₂l : i₂ ≤ l) (c : Fq) :
    (eqToHom (by cases h; rfl) :
        intervalFunctor Fq n i₂ i₂ le_rfl ⟶ intervalFunctor Fq n i₁ i₁ le_rfl) ≫
      ((eqToHom (by cases h; rfl) :
          intervalFunctor Fq n i₁ i₁ le_rfl ⟶ intervalFunctor Fq n i₂ i₂ le_rfl) ≫
        intervalHom Fq n le_rfl hi₂l ⟨le_rfl, le_rfl, hi₂l⟩ c) =
      intervalHom Fq n le_rfl hi₂l ⟨le_rfl, le_rfl, hi₂l⟩ c := by
  cases h; simp

private noncomputable def borelSoclePairHom (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} (hab : ∀ t : Fin l, a t ≤ b t) {i j : Fin l} (_hij : i ≠ j)
    (haij : a i = a j) :
    intervalFunctor Fq n (a i) (a i) le_rfl ⊞ intervalFunctor Fq n (a i) (a i) le_rfl ⟶
      (borelIntervalSocle Fq n a b hab i ⊔ borelIntervalSocle Fq n a b hab j).toFunctor :=
  (borelIntervalSocle Fq n a b hab i ⊔ borelIntervalSocle Fq n a b hab j).lift
    (biprod.desc (intervalSocleHom Fq n (hab i) ≫ intervalBiprodι Fq a b hab i)
      (eqToHom (by rw [haij]) ≫ intervalSocleHom Fq n (hab j) ≫ intervalBiprodι Fq a b hab j))
    fun N _ hy ↦ by
      obtain ⟨z, rfl⟩ := AddSubfunctor.mem_range.mp hy
      rw [← (biprodObjAddEquiv _ _ N).symm_apply_apply z, biprodObjAddEquiv_symm_apply, map_add,
        ← AddFunctorCat.hom_comp_app_apply, ← AddFunctorCat.hom_comp_app_apply,
        biprod.inl_desc, biprod.inr_desc]
      exact ((borelIntervalSocle Fq n a b hab i ⊔ borelIntervalSocle Fq n a b hab j).obj N).add_mem
        (AddSubfunctor.le_def.mp le_sup_left N (by
          rw [borelIntervalSocle_def]
          exact AddSubfunctor.mem_range.mpr ⟨_, rfl⟩))
        (AddSubfunctor.le_def.mp le_sup_right N (by
          rw [borelIntervalSocle_def, AddFunctorCat.hom_comp_app_apply]
          exact AddSubfunctor.mem_range.mpr ⟨_, rfl⟩))

private lemma isIso_borelSoclePairHom (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} (hab : ∀ t : Fin l, a t ≤ b t) {i j : Fin l} (hij : i ≠ j)
    (haij : a i = a j) :
    IsIso (borelSoclePairHom Fq hab hij haij) := by
  let F := intervalBiprod Fq n a b hab
  let G := borelIntervalSocle Fq n a b hab i ⊔ borelIntervalSocle Fq n a b hab j
  let m₁ : intervalFunctor Fq n (a i) (a i) le_rfl ⟶ F :=
    intervalSocleHom Fq n (hab i) ≫ intervalBiprodι Fq a b hab i
  let m₂ : intervalFunctor Fq n (a i) (a i) le_rfl ⟶ F :=
    eqToHom (by rw [haij]) ≫ intervalSocleHom Fq n (hab j) ≫ intervalBiprodι Fq a b hab j
  let φDesc := borelSoclePairHom Fq hab hij haij
  have hφDesc : φDesc ≫ G.ι = biprod.desc m₁ m₂ := by
    dsimp only [φDesc, borelSoclePairHom]
    rw [AddSubfunctor.lift_ι]
  have hMono : Mono φDesc := (AddFunctorCat.mono_iff_injective_app φDesc).mpr fun N ↦
    (injective_iff_map_eq_zero _).mpr fun z hz ↦ by
      have h0 := congrArg (G.ι.hom.app N) hz
      rw [← AddFunctorCat.hom_comp_app_apply, hφDesc, map_zero] at h0
      have h1 : (intervalBiprodπ Fq a b hab i).hom.app N ((biprod.desc m₁ m₂).hom.app N z) = 0 := by
        rw [h0, map_zero]
      have h2 : (intervalBiprodπ Fq a b hab j).hom.app N ((biprod.desc m₁ m₂).hom.app N z) = 0 := by
        rw [h0, map_zero]
      rw [← (biprodObjAddEquiv _ _ N).symm_apply_apply z, biprodObjAddEquiv_symm_apply, map_add,
        ← AddFunctorCat.hom_comp_app_apply, ← AddFunctorCat.hom_comp_app_apply,
        biprod.inl_desc, biprod.inr_desc, map_add] at h1 h2
      have h1' : (intervalSocleHom Fq n (hab i)).hom.app N (biprodObjAddEquiv _ _ N z).1 = 0 := by
        have hc1 : m₁ ≫ intervalBiprodπ Fq a b hab i = intervalSocleHom Fq n (hab i) := by
          dsimp only [m₁]; rw [Category.assoc, intervalBiprodι_π_self, Category.comp_id]
        have hc2 : m₂ ≫ intervalBiprodπ Fq a b hab i = 0 := by
          dsimp only [m₂]
          rw [Category.assoc, Category.assoc, intervalBiprodι_π_ne Fq a b hab hij.symm,
            comp_zero, comp_zero]
        simpa [← AddFunctorCat.hom_comp_app_apply, hc1, hc2] using h1
      have h2' : (eqToHom (by rw [haij]) ≫ intervalSocleHom Fq n (hab j)).hom.app N
          (biprodObjAddEquiv _ _ N z).2 = 0 := by
        have hc1 : m₁ ≫ intervalBiprodπ Fq a b hab j = 0 := by
          dsimp only [m₁]; rw [Category.assoc, intervalBiprodι_π_ne Fq a b hab hij, comp_zero]
        have hc2 : m₂ ≫ intervalBiprodπ Fq a b hab j =
            eqToHom (by rw [haij]) ≫ intervalSocleHom Fq n (hab j) := by
          dsimp only [m₂]
          rw [Category.assoc, Category.assoc, intervalBiprodι_π_self, Category.comp_id]
        simpa [← AddFunctorCat.hom_comp_app_apply, hc1, hc2] using h2
      have hz1 : (biprodObjAddEquiv _ _ N z).1 = 0 :=
        ((AddFunctorCat.mono_iff_injective_app (intervalSocleHom Fq n (hab i))).mp
          inferInstance N) (h1'.trans (map_zero _).symm)
      have hz2 : (biprodObjAddEquiv (intervalFunctor Fq n (a i) (a i) le_rfl)
          (intervalFunctor Fq n (a i) (a i) le_rfl) N z).2 = 0 :=
        ((AddFunctorCat.mono_iff_injective_app
          (eqToHom (by rw [haij]) ≫ intervalSocleHom Fq n (hab j))).mp
          inferInstance N) (h2'.trans (map_zero _).symm)
      exact (biprodObjAddEquiv _ _ N).injective
        ((Prod.ext hz1 hz2).trans (map_zero (biprodObjAddEquiv _ _ N)).symm)
  have hEpi : Epi φDesc := by
    rw [← AddSubfunctor.range_eq_top_iff, eq_top_iff]
    intro N ⟨x, hx⟩ _
    let inlD : intervalFunctor Fq n (a i) (a i) le_rfl ⟶
        intervalFunctor Fq n (a i) (a i) le_rfl ⊞ intervalFunctor Fq n (a i) (a i) le_rfl :=
      biprod.inl
    let inrD : intervalFunctor Fq n (a i) (a i) le_rfl ⟶
        intervalFunctor Fq n (a i) (a i) le_rfl ⊞ intervalFunctor Fq n (a i) (a i) le_rfl :=
      biprod.inr
    let eji : intervalFunctor Fq n (a j) (a j) le_rfl ⟶
        intervalFunctor Fq n (a i) (a i) le_rfl := eqToHom (by rw [haij.symm])
    have hsup : G ≤ AddSubfunctor.range (φDesc ≫ G.ι) := sup_le
      (fun M y hy ↦ by
        rw [borelIntervalSocle_def] at hy
        obtain ⟨u, rfl⟩ := AddSubfunctor.mem_range.mp hy
        exact AddSubfunctor.mem_range.mpr ⟨inlD.hom.app M u, by
          dsimp only [inlD]
          rw [← AddFunctorCat.hom_comp_app_apply, hφDesc, biprod.inl_desc]⟩)
      (fun M y hy ↦ by
        rw [borelIntervalSocle_def] at hy
        obtain ⟨u, rfl⟩ := AddSubfunctor.mem_range.mp hy
        exact AddSubfunctor.mem_range.mpr ⟨inrD.hom.app M (eji.hom.app M u), by
          dsimp only [inrD, eji]
          rw [← AddFunctorCat.hom_comp_app_apply, hφDesc, biprod.inr_desc]
          dsimp only [m₂]
          rw [← AddFunctorCat.hom_comp_app_apply, ← Category.assoc, eqToHom_trans,
            eqToHom_refl, Category.id_comp]⟩)
    obtain ⟨z, hz⟩ := AddSubfunctor.mem_range.mp (hsup N hx)
    exact AddSubfunctor.mem_range.mpr ⟨z, Subtype.ext hz⟩
  exact isIso_of_mono_of_epi φDesc

private noncomputable def borelSoclePairIso (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} (hab : ∀ t : Fin l, a t ≤ b t) {i j : Fin l} (hij : i ≠ j)
    (haij : a i = a j) :
    intervalFunctor Fq n (a i) (a i) le_rfl ⊞ intervalFunctor Fq n (a i) (a i) le_rfl ≅
      (borelIntervalSocle Fq n a b hab i ⊔ borelIntervalSocle Fq n a b hab j).toFunctor :=
  @asIso _ _ _ _ (borelSoclePairHom Fq hab hij haij) (isIso_borelSoclePairHom Fq hab hij haij)

private lemma borelSoclePairIso_hom_ι (Fq : Type u) [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} (hab : ∀ t : Fin l, a t ≤ b t) {i j : Fin l} (hij : i ≠ j)
    (haij : a i = a j) :
    (borelSoclePairIso Fq hab hij haij).hom ≫
      (borelIntervalSocle Fq n a b hab i ⊔ borelIntervalSocle Fq n a b hab j).ι =
      biprod.desc (intervalSocleHom Fq n (hab i) ≫ intervalBiprodι Fq a b hab i)
        (eqToHom (by rw [haij]) ≫ intervalSocleHom Fq n (hab j) ≫
          intervalBiprodι Fq a b hab j) := by
  dsimp only [borelSoclePairIso]
  rw [asIso_hom]
  dsimp only [borelSoclePairHom]
  rw [AddSubfunctor.lift_ι]

private lemma isFunctorMorphing_case1_notMem {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {l : ℕ} {a b : Fin l → Fin n} (hab : ∀ t : Fin l, a t ≤ b t)
    {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    {i j : Fin l} (hij : i ≠ j) (haij : a i = a j) (hnot : ¬ ∃ k : Fin l, b k = a i)
    {Z : BorelAddSpan Fq n}
    (eM : borelMod Fq n ≅ (⨁ fun t : Fin l ↦ borelSingle Fq n (b t)) ⊞ Z)
    (hZ : ∀ k : Fin n, Z.mult k = if k ∈ Set.range b then 0 else 1)
    {U : FDRep K (Aut (intervalBiprod Fq n a b hab))} [Simple U]
    (hFM : IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a b hab) U) : False := by
  have hb_not : ∀ t : Fin l, b t ≠ a i := fun t ht ↦ hnot ⟨t, ht⟩
  let G := borelIntervalSocle Fq n a b hab i ⊔ borelIntervalSocle Fq n a b hab j
  have hG_le : G ≤ socle (intervalBiprod Fq n a b hab) := by
    rw [socle_intervalBiprod_eq_iSup]; exact sup_le (le_iSup _ i) (le_iSup _ j)
  let eG := borelSoclePairIso Fq hab hij haij
  let q := (homFunctorBiprodIso (borelColMod Fq n) (borelSingle Fq n (a i))
    (borelSingle Fq n (a i))).hom ≫
    biprod.map (intervalProj Fq n (a i) (a i) le_rfl) (intervalProj Fq n (a i) (a i) le_rfl) ≫
    eG.hom
  have hq : IsProjectiveCover q := isProjectiveCover_comp_iso
    (((isMinimalPresentation_def _ _).mp
      (isMinimalPresentation_intervalFunctor Fq n (a i) (a i) le_rfl)).2.1.biprod
      ((isMinimalPresentation_def _ _).mp
      (isMinimalPresentation_intervalFunctor Fq n (a i) (a i) le_rfl)).2.1) eG
  have hSub := (theorem_4_9_main (borelColMod_indecomposable Fq n) K eM
    (isMinimalPresentation_intervalBiprod Fq n a b hab) U).mp hFM G
    (isSemisimpleFunctor_of_le_socle hG_le) hq
    (not_isDirectSummand_borelSingle_biprod (fun k ↦ by rw [hZ k]; split_ifs <;> omega) (a i))
  have hPG : ∀ γ ∈ parabolicSubgroup G, γ = 1 := fun γ hγ ↦ by
    apply Aut.ext; apply Iso.ext
    rw [aut_one_asIso_hom, ← sub_eq_zero]
    let θ := G.lift (γ.asIso.hom - 𝟙 _) hγ ≫ eG.inv
    have hθ1 := intervalBiprod_hom_to_diag_of_notMem hab hb_not (θ ≫ biprod.fst)
    have hθ2 := intervalBiprod_hom_to_diag_of_notMem hab hb_not (θ ≫ biprod.snd)
    have hθ : θ = 0 := by
      rw [← Category.comp_id θ, ← biprod.total, Preadditive.comp_add, ← Category.assoc, hθ1,
        ← Category.assoc, hθ2, zero_comp, zero_comp, add_zero]
    calc γ.asIso.hom - 𝟙 _ = G.lift (γ.asIso.hom - 𝟙 _) hγ ≫ G.ι := (G.lift_ι _ _).symm
      _ = (θ ≫ eG.hom) ≫ G.ι := by simp [θ]
      _ = 0 := by rw [hθ, zero_comp, zero_comp]
  have : Nontrivial U := (FDRep.isIrreducible_of_simple U).nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : U)
  exact not_subsingleton_invariants_eq_bot (parabolicSubgroup G) U v hv
    (fun γ hγ ↦ by rw [hPG γ hγ, map_one, Module.End.one_eq_id, LinearMap.id_apply]) hSub

private lemma isFunctorMorphing_case2_offDiag {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {l : ℕ} {a b : Fin l → Fin n} (hab : ∀ t : Fin l, a t ≤ b t) (hb : Function.Injective b)
    {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    {i j k : Fin l} (hij : i ≠ j) (haij : a i = a j) (hbk : b k = a i)
    (hbi : b i ≠ a i) (hbj : b j ≠ a i)
    {Z : BorelAddSpan Fq n}
    (eM : borelMod Fq n ≅ (⨁ fun t : Fin l ↦ borelSingle Fq n (b t)) ⊞ Z)
    (hZ : ∀ k : Fin n, Z.mult k = if k ∈ Set.range b then 0 else 1)
    {U : FDRep K (Aut (intervalBiprod Fq n a b hab))} [Simple U]
    (hFM : IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a b hab) U) : False := by
  let _ := Fintype.ofFinite Fq
  have hki : i ≠ k := fun h ↦ hbi (h ▸ hbk)
  have hkj : j ≠ k := fun h ↦ hbj (h ▸ hbk)
  let F := intervalBiprod Fq n a b hab
  let G := borelIntervalSocle Fq n a b hab i ⊔ borelIntervalSocle Fq n a b hab j
  have hG_le : G ≤ socle F := by
    rw [socle_intervalBiprod_eq_iSup]; exact sup_le (le_iSup _ i) (le_iSup _ j)
  let eG := borelSoclePairIso Fq hab hij haij
  let qG := (homFunctorBiprodIso (borelColMod Fq n) (borelSingle Fq n (a i))
    (borelSingle Fq n (a i))).hom ≫
    biprod.map (intervalProj Fq n (a i) (a i) le_rfl) (intervalProj Fq n (a i) (a i) le_rfl) ≫
    eG.hom
  have hqG : IsProjectiveCover qG := isProjectiveCover_comp_iso
    (((isMinimalPresentation_def _ _).mp
      (isMinimalPresentation_intervalFunctor Fq n (a i) (a i) le_rfl)).2.1.biprod
      ((isMinimalPresentation_def _ _).mp
      (isMinimalPresentation_intervalFunctor Fq n (a i) (a i) le_rfl)).2.1) eG
  have hSubG := (theorem_4_9_main (borelColMod_indecomposable Fq n) K eM
    (isMinimalPresentation_intervalBiprod Fq n a b hab) U).mp hFM G
    (isSemisimpleFunctor_of_le_socle hG_le) hqG
    (not_isDirectSummand_borelSingle_biprod (fun r ↦ by rw [hZ r]; split_ifs <;> omega) (a i))
  let hbkj : b k = a j := hbk.trans haij
  let ψ (z w : Fq) : F ⟶ F := borelElemEnd Fq a b hab hbk z + borelElemEnd Fq a b hab hbkj w
  have hψ_sq (z₁ w₁ z₂ w₂ : Fq) : ψ z₁ w₁ ≫ ψ z₂ w₂ = 0 := by
    simp [ψ, Preadditive.add_comp, Preadditive.comp_add,
      borelElemEnd_comp_of_ne Fq a b hab hbk hbk hki,
      borelElemEnd_comp_of_ne Fq a b hab hbk hbkj hki,
      borelElemEnd_comp_of_ne Fq a b hab hbkj hbk hkj,
      borelElemEnd_comp_of_ne Fq a b hab hbkj hbkj hkj]
  let φ : Multiplicative (Fq × Fq) →* Aut F :=
    { toFun := fun p ↦ Aut.of
        { hom := 𝟙 F + ψ p.toAdd.1 p.toAdd.2
          inv := 𝟙 F - ψ p.toAdd.1 p.toAdd.2
          hom_inv_id := by simp [Preadditive.comp_sub, Preadditive.add_comp, hψ_sq]
          inv_hom_id := by simp [Preadditive.comp_add, Preadditive.sub_comp, hψ_sq] }
      map_one' := Aut.ext (Iso.ext (by simp [ψ]))
      map_mul' := fun p₁ p₂ ↦ Aut.ext (Iso.ext (by
        simp only [aut_mul_asIso_hom, Preadditive.comp_add, Preadditive.add_comp, Category.id_comp,
          Category.comp_id, hψ_sq, add_zero, toAdd_mul, Prod.fst_add, Prod.snd_add]
        dsimp only [ψ]
        rw [borelElemEnd_add Fq _ _ _ _ p₁.toAdd.1 p₂.toAdd.1,
          borelElemEnd_add Fq _ _ _ _ p₁.toAdd.2 p₂.toAdd.2]
        abel)) }
  have hPG_surj : ∀ γ ∈ parabolicSubgroup G, ∃ p : Multiplicative (Fq × Fq), φ p = γ := by
    intro γ hγ
    let θ := G.lift (γ.asIso.hom - 𝟙 F) hγ ≫ eG.inv
    obtain ⟨z, hz⟩ := intervalBiprod_hom_to_diag hab hb hbk (θ ≫ biprod.fst)
    obtain ⟨w, hw⟩ := intervalBiprod_hom_to_diag hab hb hbk (θ ≫ biprod.snd)
    refine ⟨Multiplicative.ofAdd (z, w), Aut.ext (Iso.ext ?_)⟩
    have hm1 : biprod.inl ≫ eG.hom ≫ G.ι =
        intervalSocleHom Fq n (hab i) ≫ intervalBiprodι Fq a b hab i := by
      rw [borelSoclePairIso_hom_ι, biprod.inl_desc]
    have hm2 : biprod.inr ≫ eG.hom ≫ G.ι =
        eqToHom (by rw [haij]) ≫ intervalSocleHom Fq n (hab j) ≫
          intervalBiprodι Fq a b hab j := by
      rw [borelSoclePairIso_hom_ι, biprod.inr_desc]
    have hη : γ.asIso.hom - 𝟙 F = ψ z w := by
      calc γ.asIso.hom - 𝟙 F = G.lift (γ.asIso.hom - 𝟙 F) hγ ≫ G.ι := (G.lift_ι _ _).symm
        _ = (θ ≫ 𝟙 _) ≫ eG.hom ≫ G.ι := by simp [θ]
        _ = (θ ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr)) ≫ eG.hom ≫ G.ι := by
            rw [biprod.total]
        _ = (θ ≫ biprod.fst) ≫ (biprod.inl ≫ eG.hom ≫ G.ι) +
            (θ ≫ biprod.snd) ≫ (biprod.inr ≫ eG.hom ≫ G.ι) := by
            simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
        _ = borelElemEnd Fq a b hab hbk z + borelElemEnd Fq a b hab hbkj w := by
            rw [hm1, hm2, hz, hw, borelElemEnd_def, borelElemEnd_def,
              intervalSocleHom_def, intervalSocleHom_def]
            congr 1
            · simp only [Category.assoc]
              congr 1; rw [← Category.assoc, intervalHom_comp_eq_of_mem, mul_one]
            · simp only [Category.assoc]
              congr 1
              have hcomp : intervalHom Fq n (hab k) le_rfl ⟨hbk ▸ hab k, hbk.ge, hbk.le⟩ w ≫
                  eqToHom (by rw [haij]) ≫
                    intervalHom Fq n le_rfl (hab j) ⟨le_rfl, le_rfl, hab j⟩ 1 =
                  intervalHom Fq n (hab k) (hab j) ⟨hbkj ▸ hab k, hbkj.ge, hbkj ▸ hab j⟩ w := by
                rw [← Category.assoc,
                  intervalHom_comp_eqToHom_diag haij (hab k)
                    ⟨hbk ▸ hab k, hbk.ge, hbk.le⟩ ⟨hbkj ▸ hab k, hbkj.ge, hbkj.le⟩ w,
                  intervalHom_comp_eq_of_mem, mul_one]
              rw [← Category.assoc (intervalHom Fq n (hab k) le_rfl _ w)
                  (eqToHom (by rw [haij])) _,
                ← Category.assoc _
                  (intervalHom Fq n le_rfl (hab j) ⟨le_rfl, le_rfl, hab j⟩ 1)
                  (intervalBiprodι Fq a b hab j),
                Category.assoc (intervalHom Fq n (hab k) le_rfl _ w), hcomp]
    exact (eq_add_of_sub_eq' hη).symm
  obtain ⟨v₀, χ, hv₀, hχ⟩ := exists_linearChar_eigenvector φ U
  by_cases hχ1 : χ = 1
  · exact not_subsingleton_invariants_eq_bot (parabolicSubgroup G) U v₀ hv₀ (fun γ hγ ↦ by
      obtain ⟨p, rfl⟩ := hPG_surj γ hγ
      rw [hχ p, hχ1, MonoidHom.one_apply, Units.val_one, one_smul]) hSubG
  · have hFq : 1 < Nat.card (Multiplicative Fq) := by
      rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative Fq ≃ Fq),
        Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    obtain ⟨ζ, hζ⟩ := exists_nontrivial_char_of_nontrivial K (Multiplicative Fq) hFq
    obtain ⟨x₀, y₀, hxy⟩ := exists_addChar_factor_prod ζ hζ χ
    have hxy_ne : x₀ ≠ 0 ∨ y₀ ≠ 0 := by
      by_contra h0; push Not at h0
      apply hχ1; refine MonoidHom.ext fun p ↦ ?_
      have hp := hxy p.toAdd.1 p.toAdd.2
      simpa [h0.1, h0.2] using hp
    let m₁ : intervalFunctor Fq n (a i) (a i) le_rfl ⟶ F :=
      intervalSocleHom Fq n (hab i) ≫ intervalBiprodι Fq a b hab i
    let m₂ : intervalFunctor Fq n (a i) (a i) le_rfl ⟶ F :=
      eqToHom (by rw [haij]) ≫ intervalSocleHom Fq n (hab j) ≫ intervalBiprodι Fq a b hab j
    let scale (c : Fq) :=
      intervalHom Fq n (le_refl (a i)) (le_refl (a i)) ⟨le_rfl, le_rfl, le_rfl⟩ c
    let mLine : intervalFunctor Fq n (a i) (a i) le_rfl ⟶ F :=
      scale y₀ ≫ m₁ + scale (-x₀) ≫ m₂
    have hmLine_ne : mLine ≠ 0 := by
      intro h0
      rcases hxy_ne with hx | hy
      · have h2 := congrArg (· ≫ intervalBiprodπ Fq a b hab j) h0
        simp only [mLine, m₁, m₂, Preadditive.add_comp, zero_comp, Category.assoc,
          intervalBiprodι_π_ne Fq a b hab hij, comp_zero, intervalBiprodι_π_self,
          Category.comp_id, zero_add] at h2
        have hcomp : scale (-x₀) ≫ eqToHom (by rw [haij]) ≫ intervalSocleHom Fq n (hab j) =
            eqToHom (by rw [haij]) ≫
              intervalHom Fq n le_rfl (hab j) ⟨le_rfl, le_rfl, hab j⟩ (-x₀) := by
          rw [intervalSocleHom_def]
          exact eqToHom_diag_comp_intervalHom_scale haij (hab j) (-x₀)
        rw [hcomp] at h2
        have h2' := congrArg (fun η : intervalFunctor Fq n (a i) (a i) le_rfl ⟶
            intervalFunctor Fq n (a j) (b j) (hab j) ↦
          (intervalHomEquiv Fq n le_rfl (hab j) ⟨le_rfl, le_rfl, hab j⟩).symm
            (eqToHom (by rw [haij.symm]) ≫ η)) h2
        rw [eqToHom_diag_eqToHom_cancel_intervalHom haij (hab j) (-x₀),
          ← intervalHomEquiv_apply, AddEquiv.symm_apply_apply, comp_zero, map_zero] at h2'
        exact hx (neg_eq_zero.mp h2')
      · have h1 := congrArg (· ≫ intervalBiprodπ Fq a b hab i) h0
        simp only [mLine, m₁, m₂, Preadditive.add_comp, zero_comp, Category.assoc,
          intervalBiprodι_π_ne Fq a b hab hij.symm, comp_zero, add_zero, intervalBiprodι_π_self,
          Category.comp_id] at h1
        rw [show scale y₀ ≫ intervalSocleHom Fq n (hab i) =
            intervalHom Fq n le_rfl (hab i) ⟨le_rfl, le_rfl, hab i⟩ y₀ by
          rw [intervalSocleHom_def, intervalHom_comp_eq_of_mem, mul_one]] at h1
        have h1' := congrArg (fun η ↦ (intervalHomEquiv Fq n le_rfl (hab i)
            ⟨le_rfl, le_rfl, hab i⟩).symm η) h1
        simp only [← intervalHomEquiv_apply, AddEquiv.symm_apply_apply, map_zero] at h1'
        exact hy h1'
    have := simple_intervalFunctor_diag Fq n (a i)
    have : Mono mLine := CategoryTheory.mono_of_ne_zero_from_simple hmLine_ne
    let GLine := AddSubfunctor.range mLine
    have hGLine_le : GLine ≤ G := fun M y hy ↦ by
      obtain ⟨u, rfl⟩ := AddSubfunctor.mem_range.mp hy
      change (scale y₀ ≫ m₁).hom.app M u + (scale (-x₀) ≫ m₂).hom.app M u ∈ G.obj M
      exact (G.obj M).add_mem
        (AddSubfunctor.le_def.mp le_sup_left M (by
          rw [borelIntervalSocle_def]
          exact AddSubfunctor.mem_range.mpr ⟨(scale y₀).hom.app M u, rfl⟩))
        (AddSubfunctor.le_def.mp le_sup_right M (by
          rw [borelIntervalSocle_def]
          dsimp only [m₂]
          rw [AddFunctorCat.hom_comp_app_apply, AddFunctorCat.hom_comp_app_apply]
          exact AddSubfunctor.mem_range.mpr
            ⟨(eqToHom (by rw [haij]) :
                intervalFunctor Fq n (a i) (a i) le_rfl ⟶
                  intervalFunctor Fq n (a j) (a j) le_rfl).hom.app M
                ((scale (-x₀)).hom.app M u), rfl⟩))
    let eLine : intervalFunctor Fq n (a i) (a i) le_rfl ≅ GLine.toFunctor :=
      AddSubfunctor.rangeIsoOfMono mLine
    have hSSLine : IsSemisimpleFunctor GLine.toFunctor :=
      isSemisimpleFunctor_of_le_socle (hGLine_le.trans hG_le)
    have hqLine : IsProjectiveCover (intervalProj Fq n (a i) (a i) le_rfl ≫ eLine.hom) :=
      isProjectiveCover_comp_iso ((isMinimalPresentation_def _ _).mp
        (isMinimalPresentation_intervalFunctor Fq n (a i) (a i) le_rfl)).2.1 eLine
    have hSubLine := (theorem_4_9_main (borelColMod_indecomposable Fq n) K eM
      (isMinimalPresentation_intervalBiprod Fq n a b hab) U).mp hFM GLine hSSLine hqLine
      (not_isDirectSummand_borelSingle_of_zero
        (by rw [hZ (a i), ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, hbk⟩ h]))
    have hLine_in : ∀ γ ∈ parabolicSubgroup GLine,
        ∃ t : Fq, γ = φ (Multiplicative.ofAdd (t * y₀, t * (-x₀))) := fun γ hγ ↦ by
      let θ := GLine.lift (γ.asIso.hom - 𝟙 F) hγ ≫ eLine.inv
      obtain ⟨t, ht⟩ := intervalBiprod_hom_to_diag hab hb hbk θ
      refine ⟨t, Aut.ext (Iso.ext ?_)⟩
      rw [show (φ (Multiplicative.ofAdd (t * y₀, t * -x₀))).asIso.hom =
          𝟙 F + ψ (t * y₀) (t * -x₀) from rfl, ← sub_eq_iff_eq_add']
      calc γ.asIso.hom - 𝟙 F = GLine.lift (γ.asIso.hom - 𝟙 F) hγ ≫ GLine.ι :=
            (GLine.lift_ι _ _).symm
        _ = (θ ≫ eLine.hom) ≫ GLine.ι := by simp [θ]
        _ = θ ≫ mLine := by rw [Category.assoc, AddSubfunctor.rangeIsoOfMono_hom_ι]
        _ = (intervalBiprodπ Fq a b hab k ≫
              intervalHom Fq n (hab k) le_rfl ⟨hbk ▸ hab k, hbk.ge, hbk.le⟩ t) ≫
            (scale y₀ ≫ m₁ + scale (-x₀) ≫ m₂) := by rw [ht]
        _ = ψ (t * y₀) (t * (-x₀)) := by
            rw [Preadditive.comp_add]
            congr 1
            · dsimp only [m₁, scale]
              rw [borelElemEnd_def, intervalSocleHom_def]
              simp only [Category.assoc]
              congr 1
              rw [← Category.assoc _ (intervalHom _ _ _ _ _ y₀),
                intervalHom_comp_eq_of_mem (h₃ := ⟨hbk ▸ hab k, hbk.ge, hbk.le⟩),
                ← Category.assoc, intervalHom_comp_eq_of_mem, mul_one]
            · dsimp only [m₂, scale]
              rw [borelElemEnd_def, intervalSocleHom_def]
              simp only [Category.assoc]
              congr 1
              rw [← Category.assoc _ (intervalHom _ _ _ _ _ (-x₀)),
                intervalHom_comp_eq_of_mem (h₃ := ⟨hbk ▸ hab k, hbk.ge, hbk.le⟩),
                ← Category.assoc _ (eqToHom _),
                intervalHom_comp_eqToHom_diag haij (hab k)
                  ⟨hbk ▸ hab k, hbk.ge, hbk.le⟩ ⟨hbkj ▸ hab k, hbkj.ge, hbkj.le⟩ (t * (-x₀)),
                ← Category.assoc (intervalHom _ _ _ _ _ (t * -x₀)),
                intervalHom_comp_eq_of_mem, mul_one]
    exact not_subsingleton_invariants_eq_bot (parabolicSubgroup GLine) U v₀ hv₀ (fun γ hγ ↦ by
      obtain ⟨t, rfl⟩ := hLine_in γ hγ
      rw [hχ, hxy, show x₀ * (t * y₀) + y₀ * (t * -x₀) = 0 by ring, ofAdd_zero, map_one,
        Units.val_one, one_smul]) hSubLine

private lemma isFunctorMorphing_case3_diag {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {l : ℕ} {a b : Fin l → Fin n} (hab : ∀ t : Fin l, a t ≤ b t) (hb : Function.Injective b)
    {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    {i j : Fin l} (hij : i ≠ j) (haij : a i = a j) (hbi : b i = a i)
    {Z : BorelAddSpan Fq n}
    (eM : borelMod Fq n ≅ (⨁ fun t : Fin l ↦ borelSingle Fq n (b t)) ⊞ Z)
    (hZ : ∀ k : Fin n, Z.mult k = if k ∈ Set.range b then 0 else 1)
    {U : FDRep K (Aut (intervalBiprod Fq n a b hab))} [Simple U]
    (hFM : IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a b hab) U) : False := by
  classical
  let _ := Fintype.ofFinite Fq
  let _ := Fintype.ofFinite Fqˣ
  let F := intervalBiprod Fq n a b hab
  let Gᵢ := borelIntervalSocle Fq n a b hab i
  let Gⱼ := borelIntervalSocle Fq n a b hab j
  have hSSi : IsSemisimpleFunctor Gᵢ.toFunctor :=
    isSemisimpleFunctor_of_le_socle (by rw [socle_intervalBiprod_eq_iSup]; exact le_iSup _ i)
  have hSSj : IsSemisimpleFunctor Gⱼ.toFunctor :=
    isSemisimpleFunctor_of_le_socle (by rw [socle_intervalBiprod_eq_iSup]; exact le_iSup _ j)
  have hqi : IsProjectiveCover
      (intervalProj Fq n (a i) (a i) le_rfl ≫ (borelIntervalSocleIso Fq n a b hab i).symm.hom) :=
    isProjectiveCover_comp_iso ((isMinimalPresentation_def _ _).mp
      (isMinimalPresentation_intervalFunctor Fq n (a i) (a i) le_rfl)).2.1
      (borelIntervalSocleIso Fq n a b hab i).symm
  have hqj : IsProjectiveCover
      (intervalProj Fq n (a j) (a j) le_rfl ≫ (borelIntervalSocleIso Fq n a b hab j).symm.hom) :=
    isProjectiveCover_comp_iso ((isMinimalPresentation_def _ _).mp
      (isMinimalPresentation_intervalFunctor Fq n (a j) (a j) le_rfl)).2.1
      (borelIntervalSocleIso Fq n a b hab j).symm
  have hSubi := (theorem_4_9_main (borelColMod_indecomposable Fq n) K eM
    (isMinimalPresentation_intervalBiprod Fq n a b hab) U).mp hFM Gᵢ hSSi hqi
    (not_isDirectSummand_borelSingle_of_zero
      (by rw [hZ (a i), ite_eq_left_iff.mpr fun h ↦ absurd ⟨i, hbi⟩ h]))
  have hSubj := (theorem_4_9_main (borelColMod_indecomposable Fq n) K eM
    (isMinimalPresentation_intervalBiprod Fq n a b hab) U).mp hFM Gⱼ hSSj hqj
    (not_isDirectSummand_borelSingle_of_zero
      (by rw [hZ (a j), ite_eq_left_iff.mpr fun h ↦ absurd ⟨i, hbi.trans haij⟩ h]))
  let hij' : b i = a j := hbi.trans haij
  let eδ := (borelDiagParabolicEquiv (Fq := Fq) a b hab hb hbi).symm
  let eτ := (borelOffDiagParabolicEquiv (Fq := Fq) a b hab hb hij.symm hij').symm
  let δ : Fqˣ →* Aut F := (parabolicSubgroup Gᵢ).subtype.comp eδ.toMonoidHom
  let τ : Multiplicative Fq →* Aut F := (parabolicSubgroup Gⱼ).subtype.comp eτ.toMonoidHom
  obtain ⟨v₀, ζ, hv₀, hζ⟩ := exists_linearChar_eigenvector τ U
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ not_subsingleton_invariants_eq_bot (parabolicSubgroup Gⱼ) U v₀ hv₀
    (fun γ hγ ↦ by
      obtain ⟨y, hy⟩ := eτ.surjective ⟨γ, hγ⟩
      have hγ' : γ = τ y := congrArg Subtype.val hy.symm
      rw [hγ', hζ, h1, MonoidHom.one_apply, Units.val_one, one_smul]) hSubj
  let w : U := ∑ u : Fqˣ, U.ρ (δ u) v₀
  let T : U →ₗ[K] U :=
    ∑ y : Fq, (ζ (Multiplicative.ofAdd y) : K)⁻¹ • U.ρ (τ (Multiplicative.ofAdd y))
  have hTw : T w = (Fintype.card Fq : K) • v₀ := by
    rw [map_sum, Finset.sum_eq_single (1 : Fqˣ)]
    · rw [map_one, map_one, Module.End.one_eq_id, LinearMap.id_apply]
      dsimp only [T]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, hζ, smul_smul,
        inv_mul_cancel₀ (Units.ne_zero _), one_smul, Finset.sum_const, Finset.card_univ]
      rw [Nat.cast_smul_eq_nsmul K]
    · intro u _ hu
      dsimp only [T]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      have hterm (y : Fq) : (ζ (Multiplicative.ofAdd y) : K)⁻¹ •
          U.ρ (τ (Multiplicative.ofAdd y)) (U.ρ (δ u) v₀) =
          (ζ (Multiplicative.ofAdd ((u.1 - 1) * y)) : K) • U.ρ (δ u) v₀ := by
        have hconj : τ (Multiplicative.ofAdd y) * δ u =
            δ u * τ (Multiplicative.ofAdd (u.1 * y)) := by
          have hc := borelDiag_conj_offDiag a b hab hb hij hbi hij' u (Multiplicative.ofAdd y)
          calc τ (Multiplicative.ofAdd y) * δ u
              = δ u * ((δ u)⁻¹ * τ (Multiplicative.ofAdd y) * δ u) := by group
            _ = δ u * τ (Multiplicative.ofAdd (u.1 * y)) := by congr 1
        rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp, hζ,
          map_smul, smul_smul]
        congr 1
        have heq : Multiplicative.ofAdd ((u.1 - 1) * y) =
            (Multiplicative.ofAdd y)⁻¹ * Multiplicative.ofAdd (u.1 * y) :=
          Multiplicative.toAdd.injective (by simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]; ring)
        rw [heq, ζ.map_mul, ζ.map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      simp_rw [hterm, ← Finset.sum_smul]
      let χ : Multiplicative Fq →* Kˣ :=
        { toFun := fun y ↦ ζ (Multiplicative.ofAdd ((u.1 - 1) * y.toAdd))
          map_one' := by simp
          map_mul' := fun a b ↦ by simp [mul_add, ofAdd_add] }
      have hu1 : u.1 - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hu (Units.ext h)
      have hχne : χ ≠ 1 := fun h1 ↦ hζ_ne (MonoidHom.ext fun y ↦ by
        have h0 := congrArg (fun f : Multiplicative Fq →* Kˣ ↦
          f (Multiplicative.ofAdd ((u.1 - 1)⁻¹ * y.toAdd))) h1
        simpa [χ, ← mul_assoc, mul_inv_cancel₀ hu1] using h0)
      obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Multiplicative Fq, χ y₀ ≠ 1 := by
        by_contra h; push Not at h; exact hχne (MonoidHom.ext h)
      have hsum0 : ∑ y : Fq, (ζ (Multiplicative.ofAdd ((u.1 - 1) * y)) : K) = 0 := by
        let S : K := ∑ y : Multiplicative Fq, (χ y : K)
        have hS : S = ∑ y : Fq, (ζ (Multiplicative.ofAdd ((u.1 - 1) * y)) : K) :=
          Fintype.sum_equiv Multiplicative.toAdd _ _ (fun _ ↦ rfl)
        have hmulS : (χ y₀ : K) * S = S := by
          rw [Finset.mul_sum]
          have h1 : ∑ y : Multiplicative Fq, (χ y₀ : K) * (χ y : K) =
              ∑ y : Multiplicative Fq, (χ (y₀ * y) : K) :=
            Finset.sum_congr rfl fun y _ ↦ by rw [map_mul, Units.val_mul]
          rw [h1]
          exact Fintype.sum_equiv (Equiv.mulLeft y₀) _ _ (fun _ ↦ rfl)
        have hne0 : (χ y₀ : K) - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hy₀ (Units.ext h))
        rw [← hS]
        exact (mul_eq_zero.mp (by linear_combination hmulS)).resolve_left hne0
      rw [hsum0, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    rw [hw0, map_zero] at hTw
    have hcard : (Fintype.card Fq : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact hv₀ (smul_eq_zero.mp hTw.symm |>.resolve_left hcard)
  exact not_subsingleton_invariants_eq_bot (parabolicSubgroup Gᵢ) U w hw_ne (fun γ hγ ↦ by
    obtain ⟨u', hu'⟩ := eδ.surjective ⟨γ, hγ⟩
    have hγ' : γ = δ u' := congrArg Subtype.val hu'.symm
    rw [hγ', map_sum]
    simp_rw [← mul_apply_eq_comp, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft u') _ _ (fun _ ↦ rfl)) hSubi

/-- **Lemma 5.3 (lines 723–747)**: if a simple representation `U` of `Aut (intervalBiprod Fq n a b
hab)` arises by functor morphing from `borelMod Fq n`, then `a` is injective (and `b` is
injective). -/
theorem injective_left_of_isFunctorMorphing {Fq : Type u} [Field Fq] [Finite Fq] {n : ℕ}
    {l : ℕ} {a b : Fin l → Fin n} {hab : ∀ t : Fin l, a t ≤ b t}
    {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    {U : FDRep K (Aut (intervalBiprod Fq n a b hab))} [Simple U]
    (hFM : IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a b hab) U) :
    Function.Injective a ∧ Function.Injective b := by
  have hb : Function.Injective b := isFunctorMorphing_injective_right hFM
  refine ⟨fun i j haij ↦ ?_, hb⟩
  by_contra hij
  obtain ⟨Z, ⟨eM⟩, hZ⟩ := borel_decomposition_of_injective_right (Fq := Fq) (n := n) hb
  by_cases hk : ∃ k : Fin l, b k = a i
  · obtain ⟨k, hbk⟩ := hk
    by_cases hbi : b i = a i
    · exact isFunctorMorphing_case3_diag hab hb hij haij hbi eM hZ hFM
    · by_cases hbj : b j = a i
      · exact isFunctorMorphing_case3_diag hab hb (Ne.symm hij) haij.symm (hbj.trans haij) eM hZ hFM
      · exact isFunctorMorphing_case2_offDiag hab hb hij haij hbk hbi hbj eM hZ hFM
  · exact isFunctorMorphing_case1_notMem hab hij haij hk eM hZ hFM

end Papers.arxiv_2603_26368
