module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, "Initial algebras from
   constructive ordinals", arXiv:2607.25460, https://arxiv.org/abs/2607.25460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25460.GarnerPresentation

/-!
# `⇓ λ`-Cocontinuity and Monadicity of Garner's Special Endofunctor

This module proves that Garner's special endofunctor `(garnerF A, garnerG A)` preserves colimits
of shape `⇓ λ` whenever every generating object `(A.obj j).as` is `λ`-small for a constructive
limit ordinal `λ`, and deduces that `RightLiftingAlg.forget A : RightLiftingAlg A ⥤ Arrow C` is
monadic (Theorem  of Benno van den Berg, *Initial algebras from
constructive ordinals*, `arXiv:2607.25460`).

## Main declarations

- `Papers.arxiv_2607_25460.hasColimitsOfShape_arrow`: `Arrow C` inherits colimits of shape `J'`
  componentwise from `C`.
- `Papers.arxiv_2607_25460.preservesColimitsOfShape_garnerF`: `garnerF A` preserves `⇓ λ`-colimits
  when every `(A.obj j).as` is `λ`-small.
- `Papers.arxiv_2607_25460.preservesColimitsOfShape_garnerG`: `garnerG A` preserves `⇓ λ`-colimits
  when every `(A.obj j).as` is `λ`-small.
- `Papers.arxiv_2607_25460.monadicRightAdjoint_forget_rightLiftingAlg`: monadicity of
  `RightLiftingAlg.forget A` for an inhabited limit ordinal `λ`.

## Source correspondence

All labels refer to `ordinals.tex` (`arXiv:2607.25460`):
- : `preservesColimitsOfShape_garnerF`,
  `preservesColimitsOfShape_garnerG`, `monadicRightAdjoint_forget_rightLiftingAlg`

## Formalization notes

`monadicRightAdjoint_forget_rightLiftingAlg` requires `Nonempty (Ord.Downset lam)` so that
Garner's special endofunctor `(garnerF A, garnerG A)` preserves `⇓ λ`-colimits; without it,
Theorem 6.2 fails at `λ = Ord.zero.{0}` (see `Papers/arxiv_2607_25460/ZeroLimitCounterexamples.lean`
and `Papers/arxiv_2607_25460/README.md`).
-/

@[expose] public section

universe w v u

namespace Papers.arxiv_2607_25460

open CategoryTheory Limits Opposite

section CocontinuityAndMonadicity

variable {C : Type u} [Category.{w} C] {J : Type w} [StrictDoubleCategory.{w, w, w} J]

lemma exists_factor_of_isLambdaSmall {lam : Ord.{w}} {X : C} (hX : IsLambdaSmall lam X)
    {K : Ord.Downset lam ⥤ C} {c : Cocone K} (hc : IsColimit c) (u : X ⟶ c.pt) :
    ∃ (γ : Ord.Downset lam) (u₀ : X ⟶ K.obj γ), u₀ ≫ c.ι.app γ = u := by
  have _ : PreservesColimitsOfShape (Ord.Downset lam) (coyoneda.obj (op X)) := hX
  exact Types.jointly_surjective_of_isColimit (isColimitOfPreserves (coyoneda.obj (op X)) hc) u

lemma exists_eq_of_isLambdaSmall {lam : Ord.{w}} (hlam : Ord.IsLimitOrdinal lam) {X : C}
    (hX : IsLambdaSmall lam X) {K : Ord.Downset lam ⥤ C} {c : Cocone K} (hc : IsColimit c)
    {γ₁ γ₂ : Ord.Downset lam} (u₁ : X ⟶ K.obj γ₁) (u₂ : X ⟶ K.obj γ₂)
    (heq : u₁ ≫ c.ι.app γ₁ = u₂ ≫ c.ι.app γ₂) :
    ∃ (δ : Ord.Downset lam) (h₁ : γ₁ ≤ δ) (h₂ : γ₂ ≤ δ),
      u₁ ≫ K.map (homOfLE h₁) = u₂ ≫ K.map (homOfLE h₂) := by
  have _ : PreservesColimitsOfShape (Ord.Downset lam) (coyoneda.obj (op X)) := hX
  let hcX := isColimitOfPreserves (coyoneda.obj (op X)) hc
  let st : Setoid (Σ γ : Ord.Downset lam, (X ⟶ K.obj γ)) :=
    { r := fun a b ↦ ∃ (δ : Ord.Downset lam) (h₁ : a.1 ≤ δ) (h₂ : b.1 ≤ δ),
        a.2 ≫ K.map (homOfLE h₁) = b.2 ≫ K.map (homOfLE h₂)
      iseqv :=
        { refl := fun a ↦ ⟨a.1, le_rfl, le_rfl, rfl⟩
          symm := fun ⟨δ, h₁, h₂, h⟩ ↦ ⟨δ, h₂, h₁, h.symm⟩
          trans := fun {a b c'} ⟨δ₁, ha, hb₁, h₁⟩ ⟨δ₂, hb₂, hc₂, h₂⟩ ↦ by
            obtain ⟨δ, hδl, h1, h2⟩ := hlam δ₁.1 δ₁.2 δ₂.1 δ₂.2
            let d : Ord.Downset lam := ⟨δ, hδl⟩
            have hd₁ : δ₁ ≤ d := Subtype.mk_le_mk.mpr (le_of_lt h1)
            have hd₂ : δ₂ ≤ d := Subtype.mk_le_mk.mpr (le_of_lt h2)
            refine ⟨d, le_trans ha hd₁, le_trans hc₂ hd₂, ?_⟩
            have hA : homOfLE (le_trans ha hd₁) = homOfLE ha ≫ homOfLE hd₁ := rfl
            have hB1 : homOfLE (le_trans hb₁ hd₁) = homOfLE hb₁ ≫ homOfLE hd₁ := rfl
            have hB2 : homOfLE (le_trans hb₂ hd₂) = homOfLE hb₂ ≫ homOfLE hd₂ := rfl
            have hC : homOfLE (le_trans hc₂ hd₂) = homOfLE hc₂ ≫ homOfLE hd₂ := rfl
            rw [hA, hC, K.map_comp, K.map_comp, ← Category.assoc, h₁, Category.assoc,
              ← K.map_comp, ← hB1, hB2, K.map_comp, ← Category.assoc, h₂, Category.assoc] } }
  let qEquiv := equivShrink.{w} (Quotient st)
  let s : Cocone (K ⋙ coyoneda.obj (op X)) :=
    { pt := Shrink.{w} (Quotient st)
      ι := { app := fun γ ↦ TypeCat.ofHom fun u ↦ qEquiv (Quotient.mk st ⟨γ, u⟩)
             naturality := fun {γ γ'} h ↦ by
               ext u; exact congrArg qEquiv (@Quotient.sound _ st ⟨γ, u⟩ ⟨γ', _⟩ ⟨γ', leOfHom h,
                 le_rfl, by dsimp [coyoneda]; rw [K.map_id, Category.comp_id]; rfl⟩).symm } }
  have h1 : (hcX.desc s) (u₁ ≫ c.ι.app γ₁) = qEquiv (Quotient.mk st ⟨γ₁, u₁⟩) :=
    ConcreteCategory.congr_hom (hcX.fac s γ₁) u₁
  have h2 : (hcX.desc s) (u₂ ≫ c.ι.app γ₂) = qEquiv (Quotient.mk st ⟨γ₂, u₂⟩) :=
    ConcreteCategory.congr_hom (hcX.fac s γ₂) u₂
  rw [heq] at h1; exact Quotient.exact (qEquiv.injective (h1.symm.trans h2))

/-- A cocone in `Arrow C` is a colimit whenever its left and right projections are colimits. -/
def isColimitArrowOfLeftRight {J' : Type*} [Category J'] {K : J' ⥤ Arrow C}
    {c : Cocone K} (hcL : IsColimit (Arrow.leftFunc.mapCocone c))
    (hcR : IsColimit (Arrow.rightFunc.mapCocone c)) : IsColimit c :=
  IsColimit.mk
    (fun s ↦ Arrow.homMk (hcL.desc (Arrow.leftFunc.mapCocone s))
      (hcR.desc (Arrow.rightFunc.mapCocone s)) (hcL.hom_ext fun j ↦ by
        rw [← Category.assoc, hcL.fac (Arrow.leftFunc.mapCocone s) j]
        have hsw := (s.ι.app j).w; have hcw := (c.ι.app j).w; dsimp at hsw hcw ⊢
        rw [hsw, ← Category.assoc, hcw, Category.assoc]
        exact congrArg ((K.obj j).hom ≫ ·) (hcR.fac (Arrow.rightFunc.mapCocone s) j).symm))
    (fun s j ↦ by ext <;> [exact hcL.fac _ j; exact hcR.fac _ j])
    (fun s m hm ↦ by
      ext
      · exact hcL.uniq (Arrow.leftFunc.mapCocone s) m.left fun j ↦ congrArg Arrow.Hom.left (hm j)
      · exact hcR.uniq (Arrow.rightFunc.mapCocone s) m.right fun j ↦
          congrArg Arrow.Hom.right (hm j))

/-- Componentwise colimit cocone in `Arrow C` constructed from colimits in `C`. -/
noncomputable def coconeArrowOfLeftRight {J' : Type*} [Category J'] [HasColimitsOfShape J' C]
    (K : J' ⥤ Arrow C) : Cocone K :=
  let cL := colimit.cocone (K ⋙ Arrow.leftFunc); let cR := colimit.cocone (K ⋙ Arrow.rightFunc)
  let h : cL.pt ⟶ cR.pt := colimit.desc (K ⋙ Arrow.leftFunc)
    { pt := cR.pt
      ι := { app := fun j ↦ (K.obj j).hom ≫ cR.ι.app j
             naturality := fun {j₁ j₂} f ↦ by
               dsimp [cR]; rw [Category.comp_id, ← Category.assoc, (K.map f).w, Category.assoc]
               exact congrArg ((K.obj j₁).hom ≫ ·) (colimit.w (K ⋙ Arrow.rightFunc) f) } }
  { pt := Arrow.mk h
    ι := { app := fun j ↦ Arrow.homMk (cL.ι.app j) (cR.ι.app j) (by dsimp [cL, cR, h]; simp)
           naturality := fun {j₁ j₂} f ↦ by
             ext
             · dsimp [cL]; rw [Category.comp_id]; exact colimit.w (K ⋙ Arrow.leftFunc) f
             · dsimp [cR]; rw [Category.comp_id]; exact colimit.w (K ⋙ Arrow.rightFunc) f } }

/-- The componentwise cocone `coconeArrowOfLeftRight K` is a colimit cocone in `Arrow C`. -/
noncomputable def isColimitCoconeArrowOfLeftRight {J' : Type*} [Category J']
    [HasColimitsOfShape J' C] (K : J' ⥤ Arrow C) : IsColimit (coconeArrowOfLeftRight K) :=
  isColimitArrowOfLeftRight (colimit.isColimit _) (colimit.isColimit _)

/-- Any colimit cocone in `Arrow C` projects to colimit cocones under `Arrow.leftFunc` and
`Arrow.rightFunc`. -/
noncomputable def isColimitLeftRightOfColimit {J' : Type*} [Category J'] [HasColimitsOfShape J' C]
    {K : J' ⥤ Arrow C} {c : Cocone K} (hc : IsColimit c) :
    IsColimit (Arrow.leftFunc.mapCocone c) × IsColimit (Arrow.rightFunc.mapCocone c) :=
  let hc0 := isColimitCoconeArrowOfLeftRight K; let i := hc.coconePointUniqueUpToIso hc0
  let mkIso {F : Arrow C ⥤ C} (hi : ∀ j, (F.mapCocone c).ι.app j ≫ (F.mapIso i).hom =
      (F.mapCocone (coconeArrowOfLeftRight K)).ι.app j) :
      F.mapCocone c ≅ F.mapCocone (coconeArrowOfLeftRight K) :=
    { hom := { hom := (F.mapIso i).hom, w := hi }
      inv := { hom := (F.mapIso i).inv
               w := fun j ↦ by
                 have hw := congrArg (· ≫ (F.mapIso i).inv) (hi j)
                 dsimp at hw ⊢; rw [Category.assoc, ← F.map_comp, i.hom_inv_id, F.map_id,
                   Category.comp_id] at hw; exact hw.symm }
      hom_inv_id := by ext; exact (F.mapIso i).hom_inv_id
      inv_hom_id := by ext; exact (F.mapIso i).inv_hom_id }
  let eL := mkIso (F := Arrow.leftFunc) fun j ↦
    congrArg Arrow.Hom.left (hc.comp_coconePointUniqueUpToIso_hom hc0 j)
  let eR := mkIso (F := Arrow.rightFunc) fun j ↦
    congrArg Arrow.Hom.right (hc.comp_coconePointUniqueUpToIso_hom hc0 j)
  ⟨IsColimit.ofIsoColimit (colimit.isColimit _) eL.symm,
    IsColimit.ofIsoColimit (colimit.isColimit _) eR.symm⟩

theorem hasColimitsOfShape_arrow {J' : Type*} [Category J'] [HasColimitsOfShape J' C] :
    HasColimitsOfShape J' (Arrow C) where
  has_colimit K := ⟨⟨coconeArrowOfLeftRight K, isColimitCoconeArrowOfLeftRight K⟩⟩

variable [HasColimitsOfSize.{w, w} C]

lemma liftingProblem_factor {A : StrictDoubleFunctor J (SquareDouble C)} {lam : Ord.{w}}
    (hlam : Ord.IsLimitOrdinal lam) (hsmall : ∀ j : J, IsLambdaSmall lam (A.obj j).as)
    {K : Ord.Downset lam ⥤ Arrow C} {c : Cocone K} (hc : IsColimit c)
    (p : LiftingProblem A c.pt) :
    ∃ (γ : Ord.Downset lam) (p₀ : LiftingProblem A (K.obj γ)), p₀.map (c.ι.app γ) = p := by
  have _ : HasColimitsOfShape (Ord.Downset lam) C := SmallDownset.hasColimitsOfShape_downset lam
  obtain ⟨hcL, hcR⟩ := isColimitLeftRightOfColimit hc
  obtain ⟨γ₁, u₁, hu₁⟩ := exists_factor_of_isLambdaSmall (hsmall p.j) hcL p.u
  obtain ⟨γ₂, v₁, hv₁⟩ := exists_factor_of_isLambdaSmall (hsmall p.k) hcR p.v
  obtain ⟨γ₃, hγ₃l, h13, h23⟩ := hlam γ₁.1 γ₁.2 γ₂.1 γ₂.2
  let γ₄ : Ord.Downset lam := Subtype.mk γ₃ hγ₃l
  have h14 : γ₁ ≤ γ₄ := Subtype.mk_le_mk.mpr (le_of_lt h13)
  have h24 : γ₂ ≤ γ₄ := Subtype.mk_le_mk.mpr (le_of_lt h23)
  let u₂ := u₁ ≫ (K.map (homOfLE h14)).left; let v₂ := v₁ ≫ (K.map (homOfLE h24)).right
  have hu₂ : u₂ ≫ (c.ι.app γ₄).left = p.u := by
    dsimp [u₂]; rw [Category.assoc]
    exact (congrArg (fun f ↦ u₁ ≫ f.left) (c.w (homOfLE h14))).trans hu₁
  have hv₂ : v₂ ≫ (c.ι.app γ₄).right = p.v := by
    dsimp [v₂]; rw [Category.assoc]
    exact (congrArg (fun f ↦ v₁ ≫ f.right) (c.w (homOfLE h24))).trans hv₁
  have hsqC : (u₂ ≫ (K.obj γ₄).hom) ≫ (Arrow.rightFunc.mapCocone c).ι.app γ₄ =
      ((A.mapPro p.m : (A.obj p.j).as ⟶ (A.obj p.k).as) ≫ v₂) ≫
        (Arrow.rightFunc.mapCocone c).ι.app γ₄ := by
    have hw := (c.ι.app γ₄).w; dsimp at hw ⊢
    rw [Category.assoc, ← hw, ← Category.assoc, hu₂, p.sq, Category.assoc, hv₂]
  obtain ⟨δ, h4δ, _, hsqδ⟩ := exists_eq_of_isLambdaSmall hlam (hsmall p.j) hcR _ _ hsqC
  let f₄δ := K.map (homOfLE h4δ)
  refine ⟨δ, ⟨p.j, p.k, p.m, u₂ ≫ f₄δ.left, v₂ ≫ f₄δ.right, ?_⟩, ?_⟩
  · dsimp [Arrow.rightFunc] at hsqδ
    rw [Category.assoc, f₄δ.w, ← Category.assoc, hsqδ, Category.assoc]
  · refine LiftingProblem.ext rfl rfl (by simp) (heq_of_eq ?_) (heq_of_eq ?_)
    · rw [LiftingProblem.map_u]; dsimp; rw [Category.assoc]
      exact (congrArg (fun f ↦ u₂ ≫ f.left) (c.w (homOfLE h4δ))).trans hu₂
    · rw [LiftingProblem.map_v]; dsimp; rw [Category.assoc]
      exact (congrArg (fun f ↦ v₂ ≫ f.right) (c.w (homOfLE h4δ))).trans hv₂

lemma bound_pair_eq {A : StrictDoubleFunctor J (SquareDouble C)} {lam : Ord.{w}}
    (hlam : Ord.IsLimitOrdinal lam) (hsmall : ∀ j : J, IsLambdaSmall lam (A.obj j).as)
    {K : Ord.Downset lam ⥤ Arrow C} {c : Cocone K} (hc : IsColimit c)
    {j k : J} {γ₁ γ₂ : Ord.Downset lam}
    (u₁ : (A.obj j).as ⟶ (K.obj γ₁).left) (u₂ : (A.obj j).as ⟶ (K.obj γ₂).left)
    (v₁ : (A.obj k).as ⟶ (K.obj γ₁).right) (v₂ : (A.obj k).as ⟶ (K.obj γ₂).right)
    (hu : u₁ ≫ (c.ι.app γ₁).left = u₂ ≫ (c.ι.app γ₂).left)
    (hv : v₁ ≫ (c.ι.app γ₁).right = v₂ ≫ (c.ι.app γ₂).right) :
    ∃ (δ : Ord.Downset lam) (h₁ : γ₁ ≤ δ) (h₂ : γ₂ ≤ δ),
      u₁ ≫ (K.map (homOfLE h₁)).left = u₂ ≫ (K.map (homOfLE h₂)).left ∧
      v₁ ≫ (K.map (homOfLE h₁)).right = v₂ ≫ (K.map (homOfLE h₂)).right := by
  have _ : HasColimitsOfShape (Ord.Downset lam) C := SmallDownset.hasColimitsOfShape_downset lam
  obtain ⟨hcL, hcR⟩ := isColimitLeftRightOfColimit hc
  obtain ⟨δ₁, h1a, h2a, hua⟩ := exists_eq_of_isLambdaSmall hlam (hsmall j) hcL u₁ u₂ hu
  obtain ⟨δ₂, h1b, h2b, hvb⟩ := exists_eq_of_isLambdaSmall hlam (hsmall k) hcR v₁ v₂ hv
  dsimp [Arrow.leftFunc] at hua; dsimp [Arrow.rightFunc] at hvb
  obtain ⟨δ₀, hδ₀l, h10, h20⟩ := hlam δ₁.1 δ₁.2 δ₂.1 δ₂.2
  let δ : Ord.Downset lam := ⟨δ₀, hδ₀l⟩
  have hd₁ : δ₁ ≤ δ := Subtype.mk_le_mk.mpr (le_of_lt h10)
  have hd₂ : δ₂ ≤ δ := Subtype.mk_le_mk.mpr (le_of_lt h20)
  refine ⟨δ, le_trans h1a hd₁, le_trans h2a hd₁, ?_, ?_⟩
  · have hm1 : homOfLE (le_trans h1a hd₁) = homOfLE h1a ≫ homOfLE hd₁ := rfl
    have hm2 : homOfLE (le_trans h2a hd₁) = homOfLE h2a ≫ homOfLE hd₁ := rfl
    rw [hm1, hm2, K.map_comp, K.map_comp]; simp only [Arrow.comp_left]
    rw [← Category.assoc, ← Category.assoc]; exact congrArg (· ≫ (K.map (homOfLE hd₁)).left) hua
  · have hm1 : homOfLE (le_trans h1b hd₂) = homOfLE h1b ≫ homOfLE hd₂ := rfl
    have hm2 : homOfLE (le_trans h2b hd₂) = homOfLE h2b ≫ homOfLE hd₂ := rfl
    rw [hm1, hm2, K.map_comp, K.map_comp]; simp only [Arrow.comp_right]
    rw [← Category.assoc, ← Category.assoc]; exact congrArg (· ≫ (K.map (homOfLE hd₂)).right) hvb

lemma liftingProblem_eq {A : StrictDoubleFunctor J (SquareDouble C)} {lam : Ord.{w}}
    (hlam : Ord.IsLimitOrdinal lam) (hsmall : ∀ j : J, IsLambdaSmall lam (A.obj j).as)
    {K : Ord.Downset lam ⥤ Arrow C} {c : Cocone K} (hc : IsColimit c)
    {γ₁ γ₂ : Ord.Downset lam} (p₁ : LiftingProblem A (K.obj γ₁))
    (p₂ : LiftingProblem A (K.obj γ₂)) (heq : p₁.map (c.ι.app γ₁) = p₂.map (c.ι.app γ₂)) :
    ∃ (δ : Ord.Downset lam) (h₁ : γ₁ ≤ δ) (h₂ : γ₂ ≤ δ),
      p₁.map (K.map (homOfLE h₁)) = p₂.map (K.map (homOfLE h₂)) := by
  rcases p₁ with ⟨j₁, k₁, m₁, u₁, v₁, sq₁⟩; rcases p₂ with ⟨j₂, k₂, m₂, u₂, v₂, sq₂⟩
  have hj : j₁ = j₂ := congrArg LiftingProblem.j heq
  have hk : k₁ = k₂ := congrArg LiftingProblem.k heq
  subst hj hk; injection heq with _ _ hm hu hv; subst hm
  obtain ⟨δ, h1, h2, hu', hv'⟩ := bound_pair_eq hlam hsmall hc u₁ u₂ v₁ v₂ hu hv
  exact ⟨δ, h1, h2, LiftingProblem.ext rfl rfl (by simp) (heq_of_eq hu') (heq_of_eq hv')⟩

lemma relationProblem_factor {A : StrictDoubleFunctor J (SquareDouble C)} {lam : Ord.{w}}
    (hlam : Ord.IsLimitOrdinal lam) (hsmall : ∀ j : J, IsLambdaSmall lam (A.obj j).as)
    {K : Ord.Downset lam ⥤ Arrow C} {c : Cocone K} (hc : IsColimit c)
    (r : RelationProblem A c.pt) :
    ∃ (γ : Ord.Downset lam) (r₀ : RelationProblem A (K.obj γ)), r₀.map (c.ι.app γ) = r := by
  cases r with
  | nat r =>
    obtain ⟨γ, p₀, hp₀⟩ := liftingProblem_factor hlam hsmall hc r.rightProblem
    rcases p₀ with ⟨j₀, k₀, m₀, u₀', v₀', sq₀⟩
    have hj : j₀ = r.j' := congrArg LiftingProblem.j hp₀
    have hk : k₀ = r.k' := congrArg LiftingProblem.k hp₀
    subst hj hk; injection hp₀ with _ _ hm hu hv; subst hm
    refine ⟨γ, .nat ⟨r.j, r.k, r.j', r.k', r.m, r.m', r.u₀, r.v₀, r.α, u₀', v₀', sq₀⟩, ?_⟩
    rw [RelationProblem.map_nat]; congr 1
    exact NatProblem.ext rfl rfl rfl rfl (by simp) (by simp) (by simp) (by simp) (by simp)
      (heq_of_eq hu) (heq_of_eq hv)
  | unit r =>
    obtain ⟨γ, p₀, hp₀⟩ := liftingProblem_factor hlam hsmall hc r.toLiftingProblem
    rcases p₀ with ⟨j₀, k₀, m₀, u₀, v₀, sq₀⟩
    have hj : j₀ = r.j := congrArg LiftingProblem.j hp₀
    have hk : k₀ = r.j := congrArg LiftingProblem.k hp₀
    subst hj hk; injection hp₀ with _ _ hm hu hv; subst hm
    refine ⟨γ, .unit ⟨r.j, u₀, v₀, sq₀⟩, ?_⟩
    rw [RelationProblem.map_unit]; congr 1
    exact UnitProblem.ext rfl (heq_of_eq hu) (heq_of_eq hv)
  | comp r =>
    obtain ⟨γ, p₀, hp₀⟩ := liftingProblem_factor hlam hsmall hc r.compProblem
    rcases p₀ with ⟨i₀, k₀, m₀, u₀, v₀, sq₀⟩
    have hi : i₀ = r.i := congrArg LiftingProblem.j hp₀
    have hk : k₀ = r.k := congrArg LiftingProblem.k hp₀
    subst hi hk; injection hp₀ with _ _ hm hu hv; subst hm
    refine ⟨γ, .comp ⟨r.i, r.j, r.k, r.m₁, r.m₂, u₀, v₀, sq₀⟩, ?_⟩
    rw [RelationProblem.map_comp_prob]; congr 1
    exact CompProblem.ext rfl rfl rfl (by simp) (by simp) (heq_of_eq hu) (heq_of_eq hv)

lemma relationProblem_eq {A : StrictDoubleFunctor J (SquareDouble C)} {lam : Ord.{w}}
    (hlam : Ord.IsLimitOrdinal lam) (hsmall : ∀ j : J, IsLambdaSmall lam (A.obj j).as)
    {K : Ord.Downset lam ⥤ Arrow C} {c : Cocone K} (hc : IsColimit c)
    {γ₁ γ₂ : Ord.Downset lam} (r₁ : RelationProblem A (K.obj γ₁))
    (r₂ : RelationProblem A (K.obj γ₂)) (heq : r₁.map (c.ι.app γ₁) = r₂.map (c.ι.app γ₂)) :
    ∃ (δ : Ord.Downset lam) (h₁ : γ₁ ≤ δ) (h₂ : γ₂ ≤ δ),
      r₁.map (K.map (homOfLE h₁)) = r₂.map (K.map (homOfLE h₂)) := by
  cases r₁ with
  | nat r₁ =>
    cases r₂ with
    | nat r₂ =>
      have h := RelationProblem.nat.inj heq
      rcases r₁ with ⟨j₁, k₁, j₁', k₁', m₁, m₁', u₀₁, v₀₁, α₁, u₁', v₁', sq₁'⟩
      rcases r₂ with ⟨j₂, k₂, j₂', k₂', m₂, m₂', u₀₂, v₀₂, α₂, u₂', v₂', sq₂'⟩
      have hj : j₁ = j₂ := congrArg NatProblem.j h; have hk : k₁ = k₂ := congrArg NatProblem.k h
      have hj' : j₁' = j₂' := congrArg NatProblem.j' h
      have hk' : k₁' = k₂' := congrArg NatProblem.k' h
      subst hj hk hj' hk'; injection h with _ _ _ _ hm hm' hu₀ hv₀ hα hu' hv'
      subst hm hm' hu₀ hv₀ hα
      obtain ⟨δ, h1, h2, hu, hv⟩ := bound_pair_eq hlam hsmall hc u₁' u₂' v₁' v₂' hu' hv'
      refine ⟨δ, h1, h2, ?_⟩
      rw [RelationProblem.map_nat, RelationProblem.map_nat]; congr 1
      exact NatProblem.ext rfl rfl rfl rfl (by simp) (by simp) (by simp) (by simp) (by simp)
        (heq_of_eq hu) (heq_of_eq hv)
    | unit _ => nomatch heq | comp _ => nomatch heq
  | unit r₁ =>
    cases r₂ with
    | nat _ => nomatch heq | comp _ => nomatch heq
    | unit r₂ =>
      have h := RelationProblem.unit.inj heq
      rcases r₁ with ⟨j₁, u₁, v₁, sq₁⟩; rcases r₂ with ⟨j₂, u₂, v₂, sq₂⟩
      have hj : j₁ = j₂ := congrArg UnitProblem.j h; subst hj; injection h with _ hu hv
      obtain ⟨δ, h1, h2, hu', hv'⟩ := bound_pair_eq hlam hsmall hc u₁ u₂ v₁ v₂ hu hv
      refine ⟨δ, h1, h2, ?_⟩
      rw [RelationProblem.map_unit, RelationProblem.map_unit]; congr 1
      exact UnitProblem.ext rfl (heq_of_eq hu') (heq_of_eq hv')
  | comp r₁ =>
    cases r₂ with
    | nat _ => nomatch heq | unit _ => nomatch heq
    | comp r₂ =>
      have h := RelationProblem.comp.inj heq
      rcases r₁ with ⟨i₁, j₁, k₁, m₁₁, m₂₁, u₁, v₁, sq₁⟩
      rcases r₂ with ⟨i₂, j₂, k₂, m₁₂, m₂₂, u₂, v₂, sq₂⟩
      have hi : i₁ = i₂ := congrArg CompProblem.i h; have hj : j₁ = j₂ := congrArg CompProblem.j h
      have hk : k₁ = k₂ := congrArg CompProblem.k h
      subst hi hj hk; injection h with _ _ _ hm₁ hm₂ hu hv; subst hm₁ hm₂
      obtain ⟨δ, h1, h2, hu', hv'⟩ := bound_pair_eq hlam hsmall hc u₁ u₂ v₁ v₂ hu hv
      refine ⟨δ, h1, h2, ?_⟩
      rw [RelationProblem.map_comp_prob, RelationProblem.map_comp_prob]; congr 1
      exact CompProblem.ext rfl rfl rfl (by simp) (by simp) (heq_of_eq hu') (heq_of_eq hv')

section

variable [HasPushouts C] [HasCoproducts.{w} C]

/-- Cocone leg `garnerMid A (K.obj γ) ⟶ s.pt` typed at reducible transparency. -/
noncomputable abbrev coconeLegF {A : StrictDoubleFunctor J (SquareDouble C)} {lam : Ord.{w}}
    {K : Ord.Downset lam ⥤ Arrow C} (s : Cocone (K ⋙ garnerF A ⋙ Arrow.leftFunc))
    (γ : Ord.Downset lam) : garnerMid A (K.obj γ) ⟶ s.pt := s.ι.app γ

/-- Cocone leg `garnerRelObj A (K.obj γ) ⟶ s.pt` typed at reducible transparency. -/
noncomputable abbrev coconeLegG {A : StrictDoubleFunctor J (SquareDouble C)} {lam : Ord.{w}}
    {K : Ord.Downset lam ⥤ Arrow C} (s : Cocone (K ⋙ garnerG A ⋙ Arrow.leftFunc))
    (γ : Ord.Downset lam) : garnerRelObj A (K.obj γ) ⟶ s.pt := s.ι.app γ

lemma garnerF_leg_eq {A : StrictDoubleFunctor J (SquareDouble C)} {lam : Ord.{w}}
    (hlam : Ord.IsLimitOrdinal lam) (hsmall : ∀ j : J, IsLambdaSmall lam (A.obj j).as)
    {K : Ord.Downset lam ⥤ Arrow C} {c : Cocone K} (hc : IsColimit c)
    (s : Cocone (K ⋙ garnerF A ⋙ Arrow.leftFunc))
    {γ₁ γ₂ : Ord.Downset lam} (p₁ : LiftingProblem A (K.obj γ₁))
    (p₂ : LiftingProblem A (K.obj γ₂)) (hk : p₁.k = p₂.k)
    (hp : p₁.map (c.ι.app γ₁) = p₂.map (c.ι.app γ₂)) :
    @eqToHom C _ (A.obj p₁.k).as (A.obj p₂.k).as (congrArg (fun k ↦ (A.obj k).as) hk) ≫
      (garnerLift A (K.obj γ₂) p₂ ≫ coconeLegF s γ₂) =
    garnerLift A (K.obj γ₁) p₁ ≫ coconeLegF s γ₁ := by
  obtain ⟨δ, hδ1, hδ2, hpδ⟩ := liftingProblem_eq hlam hsmall hc p₁ p₂ hp
  have hw1 : garnerMidMap A (K.map (homOfLE hδ1)) ≫ coconeLegF s δ = coconeLegF s γ₁ :=
    s.w (homOfLE hδ1)
  have hw2 : garnerMidMap A (K.map (homOfLE hδ2)) ≫ coconeLegF s δ = coconeLegF s γ₂ :=
    s.w (homOfLE hδ2)
  rcases p₁ with ⟨j₁, k₁, m₁, u₁, v₁, sq₁⟩; rcases p₂ with ⟨j₂, k₂, m₂, u₂, v₂, sq₂⟩
  dsimp at hk; subst hk
  have hcongr : ∀ (q₁ q₂ : LiftingProblem A (K.obj δ)), q₁ = q₂ →
      (garnerLift A (K.obj δ) q₁ ≫ coconeLegF s δ) ≍
      (garnerLift A (K.obj δ) q₂ ≫ coconeLegF s δ) :=
    fun _ _ h ↦ by cases h; rfl
  have hleg : garnerLift A (K.obj γ₁) ⟨j₁, k₁, m₁, u₁, v₁, sq₁⟩ ≫ coconeLegF s γ₁ =
      garnerLift A (K.obj γ₂) ⟨j₂, k₁, m₂, u₂, v₂, sq₂⟩ ≫ coconeLegF s γ₂ := by
    rw [← hw1, ← hw2, ← Category.assoc, ← Category.assoc,
      garnerLift_comp_garnerMidMap, garnerLift_comp_garnerMidMap]
    exact eq_of_heq (hcongr _ _ hpδ)
  simp only [eqToHom_refl, Category.id_comp]; exact hleg.symm

omit [HasPushouts C] in
lemma garnerG_leg_eq {A : StrictDoubleFunctor J (SquareDouble C)} {lam : Ord.{w}}
    (hlam : Ord.IsLimitOrdinal lam) (hsmall : ∀ j : J, IsLambdaSmall lam (A.obj j).as)
    {K : Ord.Downset lam ⥤ Arrow C} {c : Cocone K} (hc : IsColimit c)
    (s : Cocone (K ⋙ garnerG A ⋙ Arrow.leftFunc))
    {γ₁ γ₂ : Ord.Downset lam} (r₁ : RelationProblem A (K.obj γ₁))
    (r₂ : RelationProblem A (K.obj γ₂)) (hcod : r₁.codObj = r₂.codObj)
    (hr : r₁.map (c.ι.app γ₁) = r₂.map (c.ι.app γ₂)) :
    @eqToHom C _ r₁.codObj r₂.codObj hcod ≫
      (Sigma.ι (fun q : RelationProblem A (K.obj γ₂) ↦ q.codObj) r₂ ≫ coconeLegG s γ₂) =
    Sigma.ι (fun q : RelationProblem A (K.obj γ₁) ↦ q.codObj) r₁ ≫ coconeLegG s γ₁ := by
  obtain ⟨δ, hδ1, hδ2, hrδ⟩ := relationProblem_eq hlam hsmall hc r₁ r₂ hr
  have hw1 : (@Sigma.desc _ _ _ (fun q : RelationProblem A (K.obj γ₁) ↦ q.codObj) _ s.pt
      fun r : RelationProblem A (K.obj γ₁) ↦
        eqToHom (RelationProblem.map_codObj (K.map (homOfLE hδ1)) r).symm ≫
          Sigma.ι (fun q : RelationProblem A (K.obj δ) ↦ q.codObj) (r.map (K.map (homOfLE hδ1))) ≫
          coconeLegG s δ) = coconeLegG s γ₁ := by
    apply Sigma.hom_ext; intro r; simp only [Sigma.ι_comp_desc]
    have swr := congrArg (Sigma.ι (fun q : RelationProblem A (K.obj γ₁) ↦ q.codObj) r ≫ ·)
      (s.w (homOfLE hδ1))
    change Sigma.ι (fun q : RelationProblem A (K.obj γ₁) ↦ q.codObj) r ≫
        ((garnerG A).map (K.map (homOfLE hδ1))).left ≫ coconeLegG s δ =
      Sigma.ι (fun q : RelationProblem A (K.obj γ₁) ↦ q.codObj) r ≫ coconeLegG s γ₁ at swr
    exact (Category.assoc _ _ _).symm.trans
      (((garnerG_ι_comp_map_left_assoc A (K.map (homOfLE hδ1)) r
        (coconeLegG s δ)).symm.trans (Category.assoc _ _ _)).trans swr)
  have hw2 : (@Sigma.desc _ _ _ (fun q : RelationProblem A (K.obj γ₂) ↦ q.codObj) _ s.pt
      fun r : RelationProblem A (K.obj γ₂) ↦
        eqToHom (RelationProblem.map_codObj (K.map (homOfLE hδ2)) r).symm ≫
          Sigma.ι (fun q : RelationProblem A (K.obj δ) ↦ q.codObj) (r.map (K.map (homOfLE hδ2))) ≫
          coconeLegG s δ) = coconeLegG s γ₂ := by
    apply Sigma.hom_ext; intro r; simp only [Sigma.ι_comp_desc]
    have swr := congrArg (Sigma.ι (fun q : RelationProblem A (K.obj γ₂) ↦ q.codObj) r ≫ ·)
      (s.w (homOfLE hδ2))
    change Sigma.ι (fun q : RelationProblem A (K.obj γ₂) ↦ q.codObj) r ≫
        ((garnerG A).map (K.map (homOfLE hδ2))).left ≫ coconeLegG s δ =
      Sigma.ι (fun q : RelationProblem A (K.obj γ₂) ↦ q.codObj) r ≫ coconeLegG s γ₂ at swr
    exact (Category.assoc _ _ _).symm.trans
      (((garnerG_ι_comp_map_left_assoc A (K.map (homOfLE hδ2)) r
        (coconeLegG s δ)).symm.trans (Category.assoc _ _ _)).trans swr)
  have heq_eqToHom : ∀ {X Y : C} (p : X = Y) (f : Y ⟶ s.pt), (eqToHom p ≫ f) ≍ f := by
    rintro X _ rfl f; rw [eqToHom_refl, Category.id_comp]
  have hcongr : ∀ (q₁ q₂ : RelationProblem A (K.obj δ)), q₁ = q₂ →
      (Sigma.ι (fun q : RelationProblem A (K.obj δ) ↦ q.codObj) q₁ ≫ coconeLegG s δ) ≍
      (Sigma.ι (fun q : RelationProblem A (K.obj δ) ↦ q.codObj) q₂ ≫ coconeLegG s δ) :=
    fun _ _ h ↦ by cases h; rfl
  have hheq : (Sigma.ι (fun q : RelationProblem A (K.obj γ₁) ↦ q.codObj) r₁ ≫ coconeLegG s γ₁) ≍
      (Sigma.ι (fun q : RelationProblem A (K.obj γ₂) ↦ q.codObj) r₂ ≫ coconeLegG s γ₂) := by
    rw [← hw1, ← hw2, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
    exact (heq_eqToHom _ _).trans ((hcongr _ _ hrδ).trans (heq_eqToHom _ _).symm)
  have hfinish : ∀ {X Y : C} (h : X = Y) (f : X ⟶ s.pt) (g : Y ⟶ s.pt),
      f ≍ g → @eqToHom C _ X Y h ≫ g = f := by
    rintro X _ rfl f g h; cases eq_of_heq h; exact Category.id_comp _
  exact hfinish hcod _ _ hheq

omit [HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasCoproducts.{w} C] in
lemma liftingProblem_map_u_eq {A : StrictDoubleFunctor J (SquareDouble C)} {f g : Arrow C}
    (φ : f ⟶ g) (p₀ : LiftingProblem A f) (p : LiftingProblem A g) (hp : p₀.map φ = p)
    (hdom : (A.obj p.j).as = (A.obj p₀.j).as) :
    p.u = @eqToHom C _ (A.obj p.j).as (A.obj p₀.j).as hdom ≫ p₀.u ≫ φ.left := by
  subst hp
  change p₀.u ≫ φ.left = eqToHom (rfl : (A.obj p₀.j).as = (A.obj p₀.j).as) ≫ p₀.u ≫ φ.left
  rw [eqToHom_refl, Category.id_comp]

omit [HasColimitsOfSize.{w, w} C] in
lemma garnerCell_factor_leg
    {A : StrictDoubleFunctor J (SquareDouble C)} {lam : Ord.{w}}
    {K : Ord.Downset lam ⥤ Arrow C} {c : Cocone K}
    (s : Cocone (K ⋙ garnerF A ⋙ Arrow.leftFunc))
    {γ : Ord.Downset lam} (p₀ : LiftingProblem A (K.obj γ)) (p : LiftingProblem A c.pt)
    (hp₀ : p₀.map (c.ι.app γ) = p)
    (hdom : (A.obj p.j).as = (A.obj p₀.j).as)
    (hcod : (A.obj p.k).as = (A.obj p₀.k).as) :
    (A.mapPro p.m : (A.obj p.j).as ⟶ (A.obj p.k).as) ≫
      @eqToHom C _ (A.obj p.k).as (A.obj p₀.k).as hcod ≫
      garnerLift A (K.obj γ) p₀ ≫ coconeLegF s γ =
    @eqToHom C _ (A.obj p.j).as (A.obj p₀.j).as hdom ≫
      p₀.u ≫ garnerInl A (K.obj γ) ≫ coconeLegF s γ := by
  subst hp₀
  change (A.mapPro p₀.m : (A.obj p₀.j).as ⟶ (A.obj p₀.k).as) ≫
      eqToHom (rfl : (A.obj p₀.k).as = (A.obj p₀.k).as) ≫
      garnerLift A (K.obj γ) p₀ ≫ coconeLegF s γ =
    eqToHom (rfl : (A.obj p₀.j).as = (A.obj p₀.j).as) ≫
      p₀.u ≫ garnerInl A (K.obj γ) ≫ coconeLegF s γ
  simp only [eqToHom_refl, Category.id_comp]
  rw [← Category.assoc, mapPro_comp_garnerLift, Category.assoc]

/-- Preservation of `⇓ λ`-colimits by `garnerF A` when `(A.obj j).as` is `λ`-small. -/
theorem preservesColimitsOfShape_garnerF
    (A : StrictDoubleFunctor J (SquareDouble C)) (lam : Ord.{w}) (hlam : Ord.IsLimitOrdinal lam)
    (hsmall : ∀ j : J, IsLambdaSmall lam (A.obj j).as) :
    PreservesColimitsOfShape (Ord.Downset lam) (garnerF A) where
  preservesColimit {K} :=
    { preserves := fun {c} hc ↦ by
        have _ : HasColimitsOfShape (Ord.Downset lam) C :=
          SmallDownset.hasColimitsOfShape_downset lam
        obtain ⟨hcL, hcR⟩ := isColimitLeftRightOfColimit hc
        refine ⟨isColimitArrowOfLeftRight ?_ hcR⟩
        let cocL (s : Cocone ((K ⋙ garnerF A) ⋙ Arrow.leftFunc)) :
            Cocone (K ⋙ Arrow.leftFunc) :=
          { pt := s.pt
            ι := { app := fun γ ↦ garnerInl A (K.obj γ) ≫ coconeLegF ⟨s.pt, s.ι⟩ γ
                   naturality := fun {γ₁ γ₂} f ↦ by
                     have sw : garnerMidMap A (K.map f) ≫ coconeLegF ⟨s.pt, s.ι⟩ γ₂ =
                         coconeLegF ⟨s.pt, s.ι⟩ γ₁ := s.w f
                     change (K.map f).left ≫ garnerInl A (K.obj γ₂) ≫ coconeLegF ⟨s.pt, s.ι⟩ γ₂ =
                       (garnerInl A (K.obj γ₁) ≫ coconeLegF ⟨s.pt, s.ι⟩ γ₁) ≫ 𝟙 s.pt
                     rw [← Category.assoc, ← garnerInl_comp_garnerMidMap, Category.assoc, sw,
                       Category.comp_id] } }
        let descR (s : Cocone ((K ⋙ garnerF A) ⋙ Arrow.leftFunc)) :
            garnerCodCoprod A c.pt ⟶ s.pt :=
          Sigma.desc fun p ↦
            let hex := liftingProblem_factor hlam hsmall hc p
            let γ := Classical.choose hex; let p₀ := Classical.choose (Classical.choose_spec hex)
            @eqToHom C _ (A.obj p.k).as (A.obj p₀.k).as
              (congrArg (fun q ↦ (A.obj q.k).as)
                (Classical.choose_spec (Classical.choose_spec hex)).symm) ≫
              garnerLift A (K.obj γ) p₀ ≫ coconeLegF ⟨s.pt, s.ι⟩ γ
        let descF (s : Cocone ((K ⋙ garnerF A) ⋙ Arrow.leftFunc)) :
            garnerMid A c.pt ⟶ s.pt :=
          pushout.desc (hcL.desc (cocL s)) (descR s) (Sigma.hom_ext _ _ fun p ↦ by
            rw [← Category.assoc, garnerLiftDom_comp_garnerAttach, ← Category.assoc,
              garnerLiftDom_comp_garnerCell, Category.assoc]
            dsimp only [descR]
            rw [Sigma.ι_comp_desc]
            generalize_proofs h1 h2
            let γ := Classical.choose h1; let p₀ := Classical.choose h2
            have hp₀ : p₀.map (c.ι.app γ) = p := Classical.choose_spec h2
            have hdom : (A.obj p.j).as = (A.obj p₀.j).as :=
              congrArg (fun q ↦ (A.obj q.j).as) hp₀.symm
            have hcod : (A.obj p.k).as = (A.obj p₀.k).as :=
              congrArg (fun q ↦ (A.obj q.k).as) hp₀.symm
            have hu := liftingProblem_map_u_eq (c.ι.app γ) p₀ p hp₀ hdom
            have hfacL : (c.ι.app γ).left ≫ hcL.desc (cocL s) =
                garnerInl A (K.obj γ) ≫ coconeLegF ⟨s.pt, s.ι⟩ γ := hcL.fac (cocL s) γ
            rw [hu, Category.assoc, Category.assoc, hfacL]
            exact (garnerCell_factor_leg ⟨s.pt, s.ι⟩ p₀ p hp₀ hdom hcod).symm)
        refine IsColimit.mk descF ?_ ?_
        · intro s γ
          let ιγ : K.obj γ ⟶ c.pt := c.ι.app γ
          apply pushout.hom_ext
          · change garnerInl A (K.obj γ) ≫ garnerMidMap A ιγ ≫ descF s =
              garnerInl A (K.obj γ) ≫ coconeLegF ⟨s.pt, s.ι⟩ γ
            rw [← Category.assoc, garnerInl_comp_garnerMidMap, Category.assoc,
              show garnerInl A c.pt ≫ descF s = hcL.desc (cocL s) from pushout.inl_desc _ _ _]
            exact hcL.fac (cocL s) γ
          · apply Sigma.hom_ext; intro p₀
            change Sigma.ι _ p₀ ≫ garnerInr A (K.obj γ) ≫ garnerMidMap A ιγ ≫ descF s =
              Sigma.ι _ p₀ ≫ garnerInr A (K.obj γ) ≫ coconeLegF ⟨s.pt, s.ι⟩ γ
            rw [← Category.assoc (Sigma.ι _ p₀), ← Category.assoc (Sigma.ι _ p₀)]
            change garnerLift A (K.obj γ) p₀ ≫ garnerMidMap A ιγ ≫ descF s =
              garnerLift A (K.obj γ) p₀ ≫ coconeLegF ⟨s.pt, s.ι⟩ γ
            rw [← Category.assoc, garnerLift_comp_garnerMidMap]
            change (Sigma.ι (fun q : LiftingProblem A c.pt ↦ (A.obj q.k).as) (p₀.map ιγ) ≫
                garnerInr A c.pt) ≫ descF s =
              garnerLift A (K.obj γ) p₀ ≫ coconeLegF ⟨s.pt, s.ι⟩ γ
            have hinr : garnerInr A c.pt ≫ descF s = descR s := pushout.inr_desc _ _ _
            rw [Category.assoc, hinr]; dsimp only [descR]; rw [Sigma.ι_comp_desc]
            generalize_proofs h1 h2; have hp' := (Classical.choose_spec h2).symm
            have hk' : p₀.k = (Classical.choose h2).k := congrArg LiftingProblem.k hp'
            exact garnerF_leg_eq hlam hsmall hc ⟨s.pt, s.ι⟩ p₀ (Classical.choose h2) hk' hp'
        · intro s m hm
          let m' : garnerMid A c.pt ⟶ s.pt := m
          apply pushout.hom_ext
          · refine hcL.hom_ext fun γ ↦ ?_
            let ιγ : K.obj γ ⟶ c.pt := c.ι.app γ
            have hmγ : garnerMidMap A ιγ ≫ m' = coconeLegF ⟨s.pt, s.ι⟩ γ := hm γ
            change ιγ.left ≫ garnerInl A c.pt ≫ m' = ιγ.left ≫ garnerInl A c.pt ≫ descF s
            rw [show garnerInl A c.pt ≫ descF s = hcL.desc (cocL s) from pushout.inl_desc _ _ _,
              ← Category.assoc, ← garnerInl_comp_garnerMidMap, Category.assoc, hmγ]
            exact (hcL.fac (cocL s) γ).symm
          · apply Sigma.hom_ext; intro p
            obtain ⟨γ, p₀, hp₀⟩ := liftingProblem_factor hlam hsmall hc p; cases hp₀
            let ιγ : K.obj γ ⟶ c.pt := c.ι.app γ
            have hmγ : garnerMidMap A ιγ ≫ m' = coconeLegF ⟨s.pt, s.ι⟩ γ := hm γ
            change Sigma.ι _ (p₀.map ιγ) ≫ garnerInr A c.pt ≫ m' =
              Sigma.ι _ (p₀.map ιγ) ≫ garnerInr A c.pt ≫ descF s
            rw [← Category.assoc (Sigma.ι _ _), ← Category.assoc (Sigma.ι _ _)]
            have hL : garnerLift A c.pt (p₀.map ιγ) ≫ m' =
                garnerLift A (K.obj γ) p₀ ≫ coconeLegF ⟨s.pt, s.ι⟩ γ :=
              (congrArg (· ≫ m') (garnerLift_comp_garnerMidMap A ιγ p₀).symm).trans
                ((Category.assoc _ _ _).trans (congrArg (garnerLift A (K.obj γ) p₀ ≫ ·) hmγ))
            refine hL.trans ?_
            change _ = (Sigma.ι (fun q : LiftingProblem A c.pt ↦ (A.obj q.k).as) (p₀.map ιγ) ≫
                garnerInr A c.pt) ≫ descF s
            have hinr : garnerInr A c.pt ≫ descF s = descR s := pushout.inr_desc _ _ _
            rw [Category.assoc, hinr]; dsimp only [descR]; rw [Sigma.ι_comp_desc]
            generalize_proofs h1 h2; have hp' := (Classical.choose_spec h2).symm
            have hk' : p₀.k = (Classical.choose h2).k := congrArg LiftingProblem.k hp'
            exact (garnerF_leg_eq hlam hsmall hc ⟨s.pt, s.ι⟩ p₀ (Classical.choose h2)
              hk' hp').symm }

omit [HasPushouts C] in
/-- Preservation of `⇓ λ`-colimits by `garnerG A` when `(A.obj j).as` is `λ`-small. -/
theorem preservesColimitsOfShape_garnerG
    (A : StrictDoubleFunctor J (SquareDouble C)) (lam : Ord.{w}) (hlam : Ord.IsLimitOrdinal lam)
    (hsmall : ∀ j : J, IsLambdaSmall lam (A.obj j).as) :
    PreservesColimitsOfShape (Ord.Downset lam) (garnerG A) where
  preservesColimit {K} :=
    { preserves := fun {c} hc ↦ by
        have _ : HasColimitsOfShape (Ord.Downset lam) C :=
          SmallDownset.hasColimitsOfShape_downset lam
        obtain ⟨_, hcR⟩ := isColimitLeftRightOfColimit hc
        refine ⟨isColimitArrowOfLeftRight ?_ hcR⟩
        let descG (s : Cocone (K ⋙ garnerG A ⋙ Arrow.leftFunc)) :
            garnerRelObj A c.pt ⟶ s.pt :=
          Sigma.desc fun r ↦
            let hex := relationProblem_factor hlam hsmall hc r
            let γ := Classical.choose hex; let r₀ := Classical.choose (Classical.choose_spec hex)
            have hr₀ : r₀.map (c.ι.app γ) = r := Classical.choose_spec (Classical.choose_spec hex)
            have hcod : r.codObj = r₀.codObj :=
              (congrArg RelationProblem.codObj hr₀.symm).trans (RelationProblem.map_codObj _ _)
            @eqToHom C _ r.codObj r₀.codObj hcod ≫
              Sigma.ι (fun q : RelationProblem A (K.obj γ) ↦ q.codObj) r₀ ≫ coconeLegG s γ
        refine IsColimit.mk descG ?_ ?_
        · intro s γ
          apply Sigma.hom_ext; intro r₀
          change Sigma.ι (fun q : RelationProblem A (K.obj γ) ↦ q.codObj) r₀ ≫
              ((garnerG A).map (c.ι.app γ)).left ≫ descG s =
            Sigma.ι (fun q : RelationProblem A (K.obj γ) ↦ q.codObj) r₀ ≫ coconeLegG s γ
          have hassoc1 : Sigma.ι (fun q : RelationProblem A (K.obj γ) ↦ q.codObj) r₀ ≫
              ((garnerG A).map (c.ι.app γ)).left ≫ descG s =
              (Sigma.ι (fun q : RelationProblem A (K.obj γ) ↦ q.codObj) r₀ ≫
                ((garnerG A).map (c.ι.app γ)).left) ≫ descG s :=
            (Category.assoc _ _ _).symm
          rw [hassoc1, garnerG_ι_comp_map_left]
          refine (Category.assoc _ _ _).trans ?_
          change eqToHom (RelationProblem.map_codObj (c.ι.app γ) r₀).symm ≫
              (Sigma.ι (fun q : RelationProblem A c.pt ↦ q.codObj) (r₀.map (c.ι.app γ)) ≫
                descG s) =
            Sigma.ι (fun q : RelationProblem A (K.obj γ) ↦ q.codObj) r₀ ≫ coconeLegG s γ
          dsimp only [descG]; rw [Sigma.ι_comp_desc]
          generalize_proofs h1 h2 h3; have hr' := (Classical.choose_spec h3).symm
          have hcod : r₀.codObj = (Classical.choose h3).codObj :=
            (RelationProblem.map_codObj (c.ι.app γ) r₀).symm.trans
              ((congrArg RelationProblem.codObj hr').trans (RelationProblem.map_codObj _ _))
          have hleg0 := garnerG_leg_eq hlam hsmall hc ⟨s.pt, s.ι⟩ r₀ _ hcod hr'
          rw [← hleg0, ← Category.assoc, ← Category.assoc, eqToHom_trans, Category.assoc]
        · intro s m hm
          let m' : garnerRelObj A c.pt ⟶ s.pt := m
          apply Sigma.hom_ext; intro r
          obtain ⟨γ, r₀, hr₀⟩ := relationProblem_factor hlam hsmall hc r; cases hr₀
          let ιγ : K.obj γ ⟶ c.pt := c.ι.app γ
          have hcomp : ((garnerG A).map ιγ).left ≫ m' = coconeLegG s γ := hm γ
          have hleg : (Sigma.ι (fun q : RelationProblem A (K.obj γ) ↦ q.codObj) r₀ ≫
                ((garnerG A).map ιγ).left) ≫ m' =
              Sigma.ι (fun q : RelationProblem A (K.obj γ) ↦ q.codObj) r₀ ≫ coconeLegG s γ :=
            (Category.assoc _ _ _).trans (congrArg (Sigma.ι _ r₀ ≫ ·) hcomp)
          rw [garnerG_ι_comp_map_left] at hleg
          have hlegA : eqToHom (RelationProblem.map_codObj ιγ r₀).symm ≫
              Sigma.ι (fun q : RelationProblem A c.pt ↦ q.codObj) (r₀.map ιγ) ≫ m' =
              Sigma.ι (fun q : RelationProblem A (K.obj γ) ↦ q.codObj) r₀ ≫ coconeLegG s γ :=
            (Category.assoc _ _ _).symm.trans hleg
          have hleg' : Sigma.ι (fun q : RelationProblem A c.pt ↦ q.codObj)
              (r₀.map ιγ) ≫ m' =
              eqToHom (RelationProblem.map_codObj ιγ r₀) ≫
                Sigma.ι (fun q : RelationProblem A (K.obj γ) ↦ q.codObj) r₀ ≫ coconeLegG s γ := by
            have hstep := congrArg (eqToHom (RelationProblem.map_codObj ιγ r₀) ≫ ·) hlegA
            rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at hstep
            exact hstep
          change Sigma.ι (fun q : RelationProblem A c.pt ↦ q.codObj) (r₀.map ιγ) ≫ m' =
            Sigma.ι (fun q : RelationProblem A c.pt ↦ q.codObj) (r₀.map ιγ) ≫ descG s
          rw [hleg']; dsimp only [descG]; rw [Sigma.ι_comp_desc]
          let hex := relationProblem_factor hlam hsmall hc (r₀.map ιγ)
          have hr' : r₀.map ιγ = (Classical.choose (Classical.choose_spec hex)).map
              (c.ι.app (Classical.choose hex)) :=
            (Classical.choose_spec (Classical.choose_spec hex)).symm
          have hcod : r₀.codObj = (Classical.choose (Classical.choose_spec hex)).codObj :=
            (RelationProblem.map_codObj ιγ r₀).symm.trans
              ((congrArg RelationProblem.codObj hr').trans (RelationProblem.map_codObj _ _))
          have hleg0 := (garnerG_leg_eq hlam hsmall hc s r₀
            (Classical.choose (Classical.choose_spec hex)) hcod hr').symm
          rw [hleg0, ← Category.assoc, eqToHom_trans] }

end

/-- Monadicity of `RightLiftingAlg.forget A : RightLiftingAlg A ⥤ Arrow C` for a small double
functor `A : StrictDoubleFunctor J (SquareDouble C)` whose generating objects `(A.obj j).as` are
`λ`-small for an inhabited limit ordinal `λ`. -/
@[instance_reducible]
noncomputable def monadicRightAdjoint_forget_rightLiftingAlg
    (A : StrictDoubleFunctor J (SquareDouble C)) (lam : Ord.{w}) (hlam : Ord.IsLimitOrdinal lam)
    (hne : Nonempty (Ord.Downset lam)) (hsmall : ∀ j : J, IsLambdaSmall lam (A.obj j).as) :
    MonadicRightAdjoint (RightLiftingAlg.forget A) := by
  have _ : HasPushouts C := hasPushouts_of_hasColimitsOfSize.{w}
  have _ : HasBinaryCoproducts C := hasBinaryCoproducts_of_hasColimitsOfSize.{w}
  have _ : HasBinaryCoproducts (Arrow C) := hasColimitsOfShape_arrow
  have _ : HasColimitsOfSize.{w, w} (Arrow C) :=
    { has_colimits_of_shape := fun {J'} _ ↦ hasColimitsOfShape_arrow }
  have _ : PreservesColimitsOfShape (Ord.Downset lam) (garnerF A) :=
    preservesColimitsOfShape_garnerF A lam hlam hsmall
  have _ : PreservesColimitsOfShape (Ord.Downset lam) (garnerG A) :=
    preservesColimitsOfShape_garnerG A lam hlam hsmall
  let R₁ := SpecialAlgebra.forget (garnerF A) (garnerG A)
    (garnerEta A) (garnerSigma A) (garnerTau A)
  let R₂ := RightLiftingAlg.forget A
  let e := specialAlgebraGarnerEquivRightLiftingAlg A
  have _ : ∀ f : Arrow C, HasInitial (StructuredArrow f (RightLiftingAlg.forget A)) := by
    intro f
    let hInit0 : HasInitial (StructuredArrow f R₁) :=
      hasInitial_structuredArrow_forget_specialAlgebra lam hlam hne (garnerF A) (garnerG A)
        (garnerEta A) (garnerSigma A) (garnerTau A) f
    let I0 := @initial (StructuredArrow f R₁) _ hInit0
    let I' : StructuredArrow f R₂ := StructuredArrow.mk (Y := e.functor.obj I0.right) I0.hom
    refine (@IsInitial.ofUnique _ _ I' fun Y ↦
      let Y0 : StructuredArrow f R₁ := StructuredArrow.mk (Y := e.inverse.obj Y.right) Y.hom
      let m0 : I0 ⟶ Y0 := @initial.to _ _ hInit0 Y0
      { default := StructuredArrow.homMk (e.functor.map m0.right ≫ e.counit.app Y.right) (by
          have hw : I0.hom ≫ m0.right.f = Y.hom := StructuredArrow.w m0
          change I0.hom ≫ (e.functor.map m0.right ≫ e.counit.app Y.right).hom = Y.hom
          rw [RightLiftingAlg.comp_hom, specialAlgebraGarnerEquivRightLiftingAlg_counit_app_hom]
          erw [Category.comp_id]; exact hw)
        uniq := fun g ↦ by
          let g0 : I0 ⟶ Y0 :=
            StructuredArrow.homMk (e.unit.app I0.right ≫ e.inverse.map g.right) (by
              have hw : I0.hom ≫ g.right.hom = Y.hom := StructuredArrow.w g
              change I0.hom ≫ (e.unit.app I0.right ≫ e.inverse.map g.right).f = Y.hom
              rw [SpecialAlgebra.comp_f, specialAlgebraGarnerEquivRightLiftingAlg_unit_app_f]
              erw [Category.id_comp]; exact hw)
          have huniq : g0 = m0 := (@initialIsInitial _ _ hInit0).hom_ext g0 m0
          have hrf : e.unit.app I0.right ≫ e.inverse.map g.right = m0.right :=
            congrArg CommaMorphism.right huniq
          apply StructuredArrow.hom_ext
          have hstep := congrArg (fun k ↦ e.functor.map k ≫ e.counit.app Y.right) hrf
          rw [Functor.map_comp, Category.assoc] at hstep
          erw [e.counit.naturality g.right] at hstep
          rw [← Category.assoc] at hstep
          erw [e.functor_unitIso_comp, Category.id_comp] at hstep
          exact hstep }).hasInitial
  let _ : (RightLiftingAlg.forget A).IsRightAdjoint :=
    (adjunctionOfStructuredArrowInitials (RightLiftingAlg.forget A)).isRightAdjoint
  exact monadicOfEquivFullSubcategory (RightLiftingAlg.forget A)
    (specialObjectProperty (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A) (garnerTau A))
    ((specialAlgebraGarnerEquivRightLiftingAlg A).symm.trans
      (specialAlgebraEquivFullSubcategory (garnerF A) (garnerG A) (garnerEta A)
        (garnerSigma A) (garnerTau A)))
    (CategoryTheory.Functor.ext
      (fun _ ↦ rfl)
      (fun _ _ _ ↦ by erw [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl))
    (specialObjectProperty_closed (garnerF A) (garnerG A) (garnerEta A) (garnerSigma A)
      (garnerTau A))

end CocontinuityAndMonadicity

end Papers.arxiv_2607_25460
