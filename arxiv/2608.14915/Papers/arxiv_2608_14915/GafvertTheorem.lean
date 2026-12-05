module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jens
Agerberg, Wojciech Chachólski, and Christina Kapatsori, "Choosing the Geometry: valuations, norms,
and contours.", arXiv:2608.14915 (v1), https://arxiv.org/abs/2608.14915v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_14915.ContourCalculus
public import Papers.arxiv_2608_14915.SimpleValuations

/-!
# Simplicity of Contour Valuations, Gäfvert's Bijection, and Contour Transformations on Norms

Sections 7.6–7.8 of Agerberg–Chachólski–Kapatsori (`arXiv:2608.14915v1`) under standard Lean axioms:
simplicity of `contourValuation` (`ω_*`) and `contourNorm` (`N_*`), Gäfvert's inverse bijection
between contours in dimension `ℓ` and simple norms on `TameFunctor K ℓ`, and the behavior of `N_*`
under order-isomorphism conjugation, truncation, translation, and contour-type reparameterization.
* Source (`arxiv.tex`, `arXiv:2608.14915v1`): `\label{sadxcbgfgjh}`
  (`isSimpleValuation_contourValuation`, `contourNorm`, `isSimpleNorm_contourNorm`);
  `\label{sadgfghjg}` (`inducedContour_contourNorm`, `contourNorm_inducedContour`,
  `contourEquivSimpleNorm`); Section 7.8 (`cokerPair`, `pullbackOrderIso`,
  `contourNorm_conjExtOrderIso`, `contourNorm_truncate_le`, `contourNorm_translate_le`,
  `contourNorm_reparam`).
* Source discrepancies: None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2608_14915.Persistence
open scoped NNReal ENNReal
open CategoryTheory CategoryTheory.Limits ZeroObject
universe u

section Prop76
section Regularity
variable {K : Type u} [Field K] {ℓ : ℕ}

private lemma comp_apply_eq {V W U : Type u} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [AddCommGroup U] [Module K U] {a : W →ₗ[K] U} {b : V →ₗ[K] W} {d : V →ₗ[K] U}
    (h : a.comp b = d) (x : V) : a (b x) = d x := LinearMap.congr_fun h x

/-- Pushout squares reverse inclusion on `contourLiftSet`: `c_f ⊆ c_g`. -/
theorem contourLiftSet_subset_of_isPushout (c : Contour ℓ) {X₀ X₁ Y₀ Y₁ : TameFunctor K ℓ}
    {f : X₀ ⟶ X₁} {v₀ : X₀ ⟶ Y₀} {v₁ : X₁ ⟶ Y₁} {g : Y₀ ⟶ Y₁} (sq : IsPushout f v₀ v₁ g) :
    contourLiftSet c f ⊆ contourLiftSet c g := by
  intro t ht v w hw
  have hvw : v ≤ w := WithTop.coe_le_coe.mp ((c.le_act_apply (v : ExtParamPoset ℓ) t).trans_eq hw)
  obtain ⟨lf, hlf₁, hlf₂⟩ := ht v w hw
  have sq_v : IsPushout (f.hom.app v) (v₀.hom.app v) (v₁.hom.app v) (g.hom.app v) :=
    sq.map (tameEval (K := K) v)
  let h₁ : X₁.obj.obj v ⟶ Y₀.obj.obj w := FGModuleCat.ofHom lf ≫ v₀.hom.app w
  let h₂ : Y₀.obj.obj v ⟶ Y₀.obj.obj w := Y₀.obj.map (ParamPoset.homOfLE hvw)
  have hcomm : f.hom.app v ≫ h₁ = v₀.hom.app v ≫ h₂ := FGModuleCat.hom_ext <| LinearMap.ext
    fun x ↦ by
      change Rep.appMap v₀.hom w (lf (Rep.appMap f.hom v x)) =
        Rep.evalMap Y₀.obj hvw (Rep.appMap v₀.hom v x)
      rw [comp_apply_eq hlf₁, Rep.appMap_evalMap]
  let L : Y₁.obj.obj v ⟶ Y₀.obj.obj w := sq_v.desc h₁ h₂ hcomm
  have hL₁ : g.hom.app v ≫ L = h₂ := sq_v.inr_desc h₁ h₂ hcomm
  have hL₂ : L ≫ g.hom.app w = Y₁.obj.map (ParamPoset.homOfLE hvw) := by
    refine sq_v.hom_ext ?_ ?_
    · rw [← Category.assoc, sq_v.inl_desc h₁ h₂ hcomm]
      refine FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
      change Rep.appMap g.hom w (Rep.appMap v₀.hom w (lf x)) =
        Rep.evalMap Y₁.obj hvw (Rep.appMap v₁.hom v x)
      have hsqw := congrArg (fun k : X₀ ⟶ Y₁ ↦ Rep.appMap k.hom w (lf x)) sq.w.symm
      change Rep.appMap g.hom w (Rep.appMap v₀.hom w (lf x)) =
        Rep.appMap v₁.hom w (Rep.appMap f.hom w (lf x)) at hsqw
      rw [hsqw, comp_apply_eq hlf₂, Rep.appMap_evalMap]
    · rw [← Category.assoc, hL₁]
      exact g.hom.naturality (ParamPoset.homOfLE hvw)
  exact ⟨L.hom.hom, congrArg (·.hom.hom) hL₁, congrArg (·.hom.hom) hL₂⟩

/-- `contourValuation K c` is push-out non-expansive. -/
theorem isPushoutNonExpansive_contourValuation (c : Contour ℓ) :
    (contourValuation K c).IsPushoutNonExpansive := by
  intro _ _ _ _ f _ _ g sq
  refine le_sInf fun _ hmem ↦ ?_
  rcases hmem with ⟨t, ht, rfl⟩
  exact (contourValuation_le_coe_iff c g t).mpr (contourLiftSet_subset_of_isPushout c sq ht)

/-- Pullback squares preserve inclusion on `contourLiftSet`: `c_g ⊆ c_f`. -/
theorem contourLiftSet_subset_of_isPullback (c : Contour ℓ) {X₀ X₁ Y₀ Y₁ : TameFunctor K ℓ}
    {f : X₀ ⟶ X₁} {v₀ : X₀ ⟶ Y₀} {v₁ : X₁ ⟶ Y₁} {g : Y₀ ⟶ Y₁} (sq : IsPullback f v₀ v₁ g) :
    contourLiftSet c g ⊆ contourLiftSet c f := by
  intro t ht v w hw
  have hvw : v ≤ w := WithTop.coe_le_coe.mp ((c.le_act_apply (v : ExtParamPoset ℓ) t).trans_eq hw)
  obtain ⟨lg, hlg₁, hlg₂⟩ := ht v w hw
  have sq_w : IsPullback (f.hom.app w) (v₀.hom.app w) (v₁.hom.app w) (g.hom.app w) :=
    sq.map (tameEval (K := K) w)
  let h₁ : X₁.obj.obj v ⟶ X₁.obj.obj w := X₁.obj.map (ParamPoset.homOfLE hvw)
  let h₂ : X₁.obj.obj v ⟶ Y₀.obj.obj w := v₁.hom.app v ≫ FGModuleCat.ofHom lg
  have hcomm : h₁ ≫ v₁.hom.app w = h₂ ≫ g.hom.app w := FGModuleCat.hom_ext <| LinearMap.ext
    fun x ↦ by
      change Rep.appMap v₁.hom w (Rep.evalMap X₁.obj hvw x) =
        Rep.appMap g.hom w (lg (Rep.appMap v₁.hom v x))
      rw [Rep.appMap_evalMap, comp_apply_eq hlg₂]
  let L : X₁.obj.obj v ⟶ X₀.obj.obj w := sq_w.lift h₁ h₂ hcomm
  have hL₂ : L ≫ f.hom.app w = h₁ := sq_w.lift_fst h₁ h₂ hcomm
  have hL₁ : f.hom.app v ≫ L = X₀.obj.map (ParamPoset.homOfLE hvw) := by
    refine sq_w.hom_ext ?_ ?_
    · rw [Category.assoc, hL₂]; exact (f.hom.naturality (ParamPoset.homOfLE hvw)).symm
    · rw [Category.assoc, sq_w.lift_snd h₁ h₂ hcomm]
      refine FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
      change lg (Rep.appMap v₁.hom v (Rep.appMap f.hom v x)) =
        Rep.appMap v₀.hom w (Rep.evalMap X₀.obj hvw x)
      have hsqv := congrArg (fun k : X₀ ⟶ Y₁ ↦ lg (Rep.appMap k.hom v x)) sq.w
      change lg (Rep.appMap v₁.hom v (Rep.appMap f.hom v x)) =
        lg (Rep.appMap g.hom v (Rep.appMap v₀.hom v x)) at hsqv
      rw [hsqv, comp_apply_eq hlg₁, Rep.appMap_evalMap]
  exact ⟨L.hom.hom, congrArg (·.hom.hom) hL₁, congrArg (·.hom.hom) hL₂⟩

/-- `contourValuation K c` is pull-back non-expansive. -/
theorem isPullbackNonExpansive_contourValuation (c : Contour ℓ) :
    (contourValuation K c).IsPullbackNonExpansive := by
  intro _ _ _ _ f _ _ g sq
  refine le_sInf fun _ hmem ↦ ?_
  rcases hmem with ⟨t, ht, rfl⟩
  exact (contourValuation_le_coe_iff c f t).mpr (contourLiftSet_subset_of_isPullback c sq ht)

/-- Sum of lift scales `s ∈ c_g` and `t ∈ c_f` belongs to `c_{f ≫ g}`. -/
theorem add_mem_contourLiftSet_comp (c : Contour ℓ) {X Y Z : TameFunctor K ℓ}
    (f : X ⟶ Y) (g : Y ⟶ Z) {s t : ℝ≥0} (hs : s ∈ contourLiftSet c g)
    (ht : t ∈ contourLiftSet c f) : s + t ∈ contourLiftSet c (f ≫ g) := by
  intro v w hw
  have hlt₂ : c (c (v : ExtParamPoset ℓ) s) t < ⊤ :=
    lt_of_le_of_lt (c.act_act_le_apply (v : ExtParamPoset ℓ) s t) (hw ▸ WithTop.coe_lt_top w)
  obtain ⟨u₂, hu₂⟩ := WithTop.ne_top_iff_exists.mp hlt₂.ne
  have hlt₁ : c (v : ExtParamPoset ℓ) s < ⊤ :=
    lt_of_le_of_lt (c.le_act_apply _ t) (hu₂ ▸ WithTop.coe_lt_top u₂)
  obtain ⟨u₁, hu₁⟩ := WithTop.ne_top_iff_exists.mp hlt₁.ne
  have hu₁₂ : c (u₁ : ExtParamPoset ℓ) t = ↑u₂ := hu₁ ▸ hu₂.symm
  have hu₂w : u₂ ≤ w :=
    WithTop.coe_le_coe.mp (hu₂ ▸ hw ▸ c.act_act_le_apply (v : ExtParamPoset ℓ) s t)
  obtain ⟨lg, hlg₁, hlg₂⟩ := hs v u₁ hu₁.symm
  obtain ⟨lf, hlf₁, hlf₂⟩ := ht u₁ u₂ hu₁₂
  refine ⟨(Rep.evalMap X.obj hu₂w).comp (lf.comp lg), ?_, ?_⟩
  · ext x; simp only [LinearMap.comp_apply]
    change Rep.evalMap X.obj hu₂w (lf (lg (Rep.appMap g.hom v (Rep.appMap f.hom v x)))) = _
    rw [comp_apply_eq hlg₁, ← Rep.appMap_evalMap, comp_apply_eq hlf₁, Rep.evalMap_comp_apply,
      Rep.evalMap_comp_apply]
  · ext z; simp only [LinearMap.comp_apply]
    change Rep.appMap g.hom w (Rep.appMap f.hom w (Rep.evalMap X.obj hu₂w (lf (lg z)))) = _
    rw [Rep.appMap_evalMap, Rep.appMap_evalMap, comp_apply_eq hlf₂, Rep.appMap_evalMap,
      comp_apply_eq hlg₂, Rep.evalMap_comp_apply, Rep.evalMap_comp_apply]

/-- `contourValuation K c` is composition sub-additive. -/
theorem isCompSubadditive_contourValuation (c : Contour ℓ) :
    (contourValuation K c).IsCompSubadditive := by
  intro X Y Z f g
  rcases eq_top_or_lt_top (contourValuation K c f) with htf | hltf
  · rw [htf, top_add]; exact le_top
  · rcases eq_top_or_lt_top (contourValuation K c g) with htg | hltg
    · rw [htg, add_top]; exact le_top
    · set tf := (contourValuation K c f).toNNReal
      set tg := (contourValuation K c g).toNNReal
      have hmemf : tf ∈ contourLiftSet c f :=
        (contourValuation_le_coe_iff c f tf).mp (by rw [ENNReal.coe_toNNReal hltf.ne])
      have hmemg : tg ∈ contourLiftSet c g :=
        (contourValuation_le_coe_iff c g tg).mp (by rw [ENNReal.coe_toNNReal hltg.ne])
      have hsum := (contourValuation_le_coe_iff c (f ≫ g) (tg + tf)).mpr
        (add_mem_contourLiftSet_comp c f g hmemg hmemf)
      rwa [ENNReal.coe_add, ENNReal.coe_toNNReal hltg.ne, ENNReal.coe_toNNReal hltf.ne,
        add_comm] at hsum

/-- `contourLiftSet c (f ≫ g) ⊆ c_f ∩ c_g` whenever `Epi f` or `Mono g`. -/
theorem contourLiftSet_comp_subset_of_epi_or_mono (c : Contour ℓ) {X Y Z : TameFunctor K ℓ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Epi f ∨ Mono g) :
    contourLiftSet c (f ≫ g) ⊆ contourLiftSet c f ∩ contourLiftSet c g := by
  intro t ht; refine ⟨fun v w hw ↦ ?_, fun v w hw ↦ ?_⟩ <;>
    have hvw : v ≤ w := WithTop.coe_le_coe.mp ((c.le_act_apply (v : ExtParamPoset ℓ) t).trans_eq hw)
  · obtain ⟨l, hl₁, hl₂⟩ := ht v w hw
    have hmid : (Rep.appMap f.hom w).comp (l.comp (Rep.appMap g.hom v)) =
        Rep.evalMap Y.obj hvw := by
      rcases h with hf | hg
      · ext y; obtain ⟨x, rfl⟩ := (TameFunctor.epi_iff f).mp hf v y
        simp only [LinearMap.comp_apply]
        have hcomp : Rep.appMap g.hom v (Rep.appMap f.hom v x) = Rep.appMap (f ≫ g).hom v x := rfl
        rw [hcomp, comp_apply_eq hl₁, Rep.appMap_evalMap]
      · ext y; apply (TameFunctor.mono_iff g).mp hg w
        simp only [LinearMap.comp_apply]
        have hcomp : Rep.appMap g.hom w (Rep.appMap f.hom w (l (Rep.appMap g.hom v y))) =
            Rep.appMap (f ≫ g).hom w (l (Rep.appMap g.hom v y)) := rfl
        rw [hcomp, comp_apply_eq hl₂, Rep.appMap_evalMap]
    exact ⟨l.comp (Rep.appMap g.hom v), hl₁, hmid⟩
  · obtain ⟨l, hl₁, hl₂⟩ := ht v w hw
    have hmid : ((Rep.appMap f.hom w).comp l).comp (Rep.appMap g.hom v) =
        Rep.evalMap Y.obj hvw := by
      rcases h with hf | hg
      · ext y; obtain ⟨x, rfl⟩ := (TameFunctor.epi_iff f).mp hf v y
        simp only [LinearMap.comp_apply]
        have hcomp : Rep.appMap g.hom v (Rep.appMap f.hom v x) = Rep.appMap (f ≫ g).hom v x := rfl
        rw [hcomp, comp_apply_eq hl₁, Rep.appMap_evalMap]
      · ext y; apply (TameFunctor.mono_iff g).mp hg w
        simp only [LinearMap.comp_apply]
        have hcomp : Rep.appMap g.hom w (Rep.appMap f.hom w (l (Rep.appMap g.hom v y))) =
            Rep.appMap (f ≫ g).hom w (l (Rep.appMap g.hom v y)) := rfl
        rw [hcomp, comp_apply_eq hl₂, Rep.appMap_evalMap]
    exact ⟨(Rep.appMap f.hom w).comp l, hmid, hl₂⟩

/-- `contourValuation K c` is monotone along epimorphisms and monomorphisms. -/
theorem isMonotone_contourValuation (c : Contour ℓ) : (contourValuation K c).IsMonotone := by
  intro X Y Z f g h
  refine le_sInf fun _ hmem ↦ ?_
  rcases hmem with ⟨t, ht, rfl⟩
  obtain ⟨htf, htg⟩ := contourLiftSet_comp_subset_of_epi_or_mono c f g h ht
  exact max_le ((contourValuation_le_coe_iff c f t).mpr htf)
    ((contourValuation_le_coe_iff c g t).mpr htg)

end Regularity

/-- The valuation `contourValuation K c` associated with any contour `c` is simple. -/
theorem isSimpleValuation_contourValuation (K : Type u) [Field K] {ℓ : ℕ} (c : Contour ℓ) :
    IsSimpleValuation (contourValuation K c) := by
  have hpb : (contourValuation K c).IsPullbackNonExpansive :=
    isPullbackNonExpansive_contourValuation c
  have hbip : (contourValuation K c).IsBiprodMonoLeMax :=
    isBiprodMonoLeMax_contourValuation c
  have hex : ∀ (t : ℝ≥0) (X : TameFunctor K ℓ),
      ∃ (A : TameFunctor K ℓ) (f : A ⟶ X), (contourValuation K c).IsTMinimal t f :=
    fun t X ↦ ⟨contourShift c X t, contourShiftIncl c X t, isTMinimal_contourShiftIncl c X t⟩
  refine ⟨isPushoutNonExpansive_contourValuation c, hpb, isCompSubadditive_contourValuation c,
    isMonotone_contourValuation c, hbip, hex, fun t X ↦ ?_⟩
  let hU : (contourValuation K c).IsUltra := ⟨hpb, hbip, hex⟩
  obtain ⟨h, ⟨_, _⟩, _⟩ := (contourValuation K c).tShiftObj_unique_iso hU
    (isTMinimal_contourShiftIncl c X t)
  rw [← totalBetti0_eq_of_iso (asIso h)]
  exact totalBetti0_contourShift_le c X t

/-- Norm `N_*` on `TameFunctor K ℓ` associated with a contour `c` in dimension `ℓ`. -/
def contourNorm (K : Type u) [Field K] {ℓ : ℕ} (c : Contour ℓ) :
    AbelianNorm (TameFunctor K ℓ) :=
  normOfValuation (contourValuation K c) (isPushoutNonExpansive_contourValuation c)
    (isPullbackNonExpansive_contourValuation c) (isCompSubadditive_contourValuation c)

/-- The norm `contourNorm K c` associated with any contour `c` is simple. -/
theorem isSimpleNorm_contourNorm (K : Type u) [Field K] {ℓ : ℕ} (c : Contour ℓ) :
    IsSimpleNorm (contourNorm K c) :=
  (isSimpleValuation_iff_isSimpleNorm_normOfValuation (contourValuation K c)
    (isPushoutNonExpansive_contourValuation c) (isPullbackNonExpansive_contourValuation c)
    (isCompSubadditive_contourValuation c) (isMonotone_contourValuation c)).mp
    (isSimpleValuation_contourValuation K c)

section ContourNormSimp
variable {K : Type u} [Field K] {ℓ : ℕ}

theorem contourNorm_apply (c : Contour ℓ) (X : TameFunctor K ℓ) :
    contourNorm K c X = contourNormVal K c X := (contourNormVal_eq_val_zero_left c X).symm

@[simp, grind =] theorem contourNorm_le_coe_iff (c : Contour ℓ) (X : TameFunctor K ℓ) (t : ℝ≥0) :
    contourNorm K c X ≤ (t : ℝ≥0∞) ↔ t ∈ contourZeroSet c X := by
  rw [contourNorm_apply, contourNormVal_le_coe_iff]

@[simp] theorem contourNorm_biprod (c : Contour ℓ) (X Y : TameFunctor K ℓ) :
    contourNorm K c (X ⊞ Y) = max (contourNorm K c X) (contourNorm K c Y) := by
  rw [contourNorm_apply, contourNorm_apply, contourNorm_apply, contourNormVal_biprod]

end ContourNormSimp
end Prop76

section GafvertBijection
section TupleShiftHelpers
variable {K : Type u} [Field K] {ℓ : ℕ}

/-- Binary-biproduct object `K(v_0, -) ⊞ ⋯ ⊞ K(v_{n-1}, -)` for a parameter tuple `v`. -/
def tupleBiprodObj : ∀ {n : ℕ}, ParamTuple ℓ n → TameFunctor K ℓ
  | 0, _ => 0
  | _ + 1, v => tameFreeOne K ℓ ↑(v 0) ⊞ tupleBiprodObj (v ∘ Fin.succ)

/-- Morphism `tupleBiprodObj v ⟶ X` induced by generators `x : ∀ i, X.obj.obj (v i)`. -/
def tupleBiprodHom :
    ∀ {n : ℕ} {X : TameFunctor K ℓ} (v : ParamTuple ℓ n) (_ : ∀ i, X.obj.obj (v i)),
      tupleBiprodObj (K := K) v ⟶ X
  | 0, _, _, _ => 0
  | n + 1, X, v, x =>
      biprod.desc (ObjectProperty.homMk (yonedaHom K ℓ (v 0) X.obj (x 0)))
        (tupleBiprodHom (v ∘ Fin.succ) (fun i : Fin n ↦ x i.succ))

private lemma evalMap_mem_range_tupleBiprodHom :
    ∀ {n : ℕ} {X : TameFunctor K ℓ} (v : ParamTuple ℓ n) (x : ∀ i, X.obj.obj (v i))
      (u : ParamPoset ℓ) (i : Fin n) (hvi : v i ≤ u),
      Rep.evalMap X.obj hvi (x i) ∈ LinearMap.range (Rep.appMap (tupleBiprodHom v x).hom u)
  | 0, _, _, _, _, i, _ => Fin.elim0 i
  | n + 1, X, v, x, u, i, hvi => by
      let B : TameFunctor K ℓ := tameFreeOne K ℓ ↑(v 0) ⊞ tupleBiprodObj (K := K) (v ∘ Fin.succ)
      let f₀ : tameFreeOne K ℓ ↑(v 0) ⟶ X :=
        ObjectProperty.homMk (yonedaHom K ℓ (v 0) X.obj (x 0))
      let inl₀ : tameFreeOne K ℓ ↑(v 0) ⟶ B := biprod.inl
      let inr₀ : tupleBiprodObj (K := K) (v ∘ Fin.succ) ⟶ B := biprod.inr
      revert hvi
      refine Fin.cases (fun hv0 ↦ ?_) (fun j hvj ↦ ?_) i
      · let y₀ : (tameFreeOne K ℓ ↑(v 0)).obj.obj u :=
          (freeOneObjLinearEquiv K ℓ (WithTop.coe_le_coe.mpr hv0)).symm 1
        refine ⟨Rep.appMap inl₀.hom u y₀, ?_⟩
        have hfac := congrArg (fun k : tameFreeOne K ℓ ↑(v 0) ⟶ X ↦ Rep.appMap k.hom u y₀)
          (biprod.inl_desc f₀ (tupleBiprodHom (v ∘ Fin.succ) (fun j : Fin n ↦ x j.succ)))
        change Rep.appMap (tupleBiprodHom v x).hom u (Rep.appMap inl₀.hom u y₀) =
          Rep.appMap (yonedaHom K ℓ (v 0) X.obj (x 0)) u y₀ at hfac
        rw [hfac]; simp [y₀]
      · obtain ⟨y', hy'⟩ := evalMap_mem_range_tupleBiprodHom (v ∘ Fin.succ)
          (fun k : Fin n ↦ x k.succ) u j hvj
        refine ⟨Rep.appMap inr₀.hom u y', ?_⟩
        have hfac := congrArg (fun k : tupleBiprodObj (v ∘ Fin.succ) ⟶ X ↦ Rep.appMap k.hom u y')
          (biprod.inr_desc f₀ (tupleBiprodHom (v ∘ Fin.succ) (fun k : Fin n ↦ x k.succ)))
        exact hfac.trans hy'

private lemma epi_tupleBiprodHom_of_generates {n : ℕ} {X : TameFunctor K ℓ} (v : ParamTuple ℓ n)
    (x : ∀ i, X.obj.obj (v i)) (hgen : Generates X.obj v x) : Epi (tupleBiprodHom v x) := by
  rw [TameFunctor.epi_iff]; intro u; rw [← LinearMap.range_eq_top, ← top_le_iff]
  refine ((generates_iff_forall_mem_span X.obj v x).mp hgen u).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, hvi, rfl⟩; exact evalMap_mem_range_tupleBiprodHom v x u i hvi

/-- Shifted binary-biproduct object `K(v_0 *_\omega t, -) ⊞ ⋯` for a simple valuation `ω`. -/
def tupleShiftBiprodObj {ω : Valuation (TameFunctor K ℓ)} (hω : IsSimpleValuation ω) :
    ∀ {n : ℕ}, ParamTuple ℓ n → ℝ≥0 → TameFunctor K ℓ
  | 0, _, _ => 0
  | _ + 1, v, t =>
      tameFreeOne K ℓ (inducedAction hω ↑(v 0) t) ⊞ tupleShiftBiprodObj hω (v ∘ Fin.succ) t

/-- Componentwise inclusion `tupleShiftBiprodObj hω v t ⟶ tupleBiprodObj v`. -/
def tupleShiftBiprodIncl {ω : Valuation (TameFunctor K ℓ)} (hω : IsSimpleValuation ω) :
    ∀ {n : ℕ} (v : ParamTuple ℓ n) (t : ℝ≥0),
      tupleShiftBiprodObj hω v t ⟶ tupleBiprodObj (K := K) v
  | 0, _, _ => 0
  | _ + 1, v, t =>
      biprod.map (tameFreeOneIncl K ℓ (le_inducedAction hω ↑(v 0) t))
        (tupleShiftBiprodIncl hω (v ∘ Fin.succ) t)

private lemma exists_iso_tShiftObj_tupleBiprod {ω : Valuation (TameFunctor K ℓ)}
    (hω : IsSimpleValuation ω) :
    ∀ {n : ℕ} (v : ParamTuple ℓ n) (t : ℝ≥0),
      ∃ e : tupleShiftBiprodObj hω v t ≅ ω.tShiftObj hω.isUltra (tupleBiprodObj v) t,
        e.hom ≫ ω.tShiftHom hω.isUltra (tupleBiprodObj v) t = tupleShiftBiprodIncl hω v t
  | 0, _, t => by
      simp only [tupleShiftBiprodObj, tupleBiprodObj, tupleShiftBiprodIncl]
      have h0 : ω.IsTMinimal t (0 : (0 : TameFunctor K ℓ) ⟶ (0 : TameFunctor K ℓ)) :=
        (ω.isTMinimal_zero_iff t 0).mpr (by rw [ω.map_zero_zero]; exact bot_le)
      obtain ⟨h, ⟨_, _⟩, _⟩ := ω.tShiftObj_unique_iso hω.isUltra h0
      exact ⟨asIso h, (isZero_zero _).eq_of_src _ _⟩
  | _ + 1, v, t => by
      simp only [tupleShiftBiprodObj, tupleBiprodObj, tupleShiftBiprodIncl]
      obtain ⟨e', he'⟩ := exists_iso_tShiftObj_tupleBiprod hω (v ∘ Fin.succ) t
      let e₀ := (tShiftTameFreeOneIso hω ↑(v 0) t).symm
      have he₀ : e₀.hom ≫ ω.tShiftHom hω.isUltra (tameFreeOne K ℓ ↑(v 0)) t =
          tameFreeOneIncl K ℓ (le_inducedAction hω ↑(v 0) t) := by
        dsimp only [e₀]
        rw [Iso.symm_hom, Iso.inv_comp_eq,
          Eq.symm (tShiftTameFreeOneIso_hom_comp_incl hω ↑(v 0) t)]
      refine ⟨biprod.mapIso e₀ e' ≪≫
        asIso (ω.tShiftBiprodHom hω.isUltra _ _ t), ?_⟩
      rw [Iso.trans_hom, Category.assoc, asIso_hom, ω.tShiftBiprodHom_comp_tShiftHom,
        biprod.mapIso_hom]
      apply biprod.hom_ext'
      · rw [biprod.inl_map_assoc, biprod.inl_map, biprod.inl_map, ← Category.assoc, he₀]
      · rw [biprod.inr_map_assoc, biprod.inr_map, biprod.inr_map, ← Category.assoc, he']

private lemma tupleShiftBiprodIncl_comp_eq_zero_iff {ω : Valuation (TameFunctor K ℓ)}
    (hω : IsSimpleValuation ω) :
    ∀ {n : ℕ} {X : TameFunctor K ℓ} (v : ParamTuple ℓ n) (x : ∀ i, X.obj.obj (v i)) (t : ℝ≥0),
      tupleShiftBiprodIncl hω v t ≫ tupleBiprodHom v x = 0 ↔
        ∀ i : Fin n, tameFreeOneIncl K ℓ (le_inducedAction hω ↑(v i) t) ≫
          ObjectProperty.homMk (yonedaHom K ℓ (v i) X.obj (x i)) = 0
  | 0, _, _, _, _ => ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ (isZero_zero _).eq_of_src _ _⟩
  | n + 1, X, v, x, t => by
      let m₀ := tameFreeOneIncl K ℓ (le_inducedAction hω ↑(v 0) t)
      let f₀ : tameFreeOne K ℓ ↑(v 0) ⟶ X := ObjectProperty.homMk (yonedaHom K ℓ (v 0) X.obj (x 0))
      let m' := tupleShiftBiprodIncl hω (v ∘ Fin.succ) t
      let f' := tupleBiprodHom (v ∘ Fin.succ) (fun j : Fin n ↦ x j.succ)
      have hbip : biprod.map m₀ m' ≫ biprod.desc f₀ f' = 0 ↔ m₀ ≫ f₀ = 0 ∧ m' ≫ f' = 0 := by
        refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
        · simpa [biprod.inl_map_assoc] using congrArg (biprod.inl ≫ ·) h
        · simpa [biprod.inr_map_assoc] using congrArg (biprod.inr ≫ ·) h
        · apply biprod.hom_ext' <;> simp [biprod.inl_map_assoc, biprod.inr_map_assoc, h₁, h₂]
      change biprod.map m₀ m' ≫ biprod.desc f₀ f' = 0 ↔ _
      rw [hbip,
        tupleShiftBiprodIncl_comp_eq_zero_iff hω (v ∘ Fin.succ) (fun j : Fin n ↦ x j.succ) t]
      exact ⟨fun ⟨h₀, hs⟩ i ↦ Fin.cases h₀ hs i, fun hall ↦ ⟨hall 0, fun j ↦ hall j.succ⟩⟩

private lemma incl_comp_yonedaHom_eq_zero_iff {ω : Valuation (TameFunctor K ℓ)}
    (hω : IsSimpleValuation ω) {X : TameFunctor K ℓ} (v₀ : ParamPoset ℓ) (x₀ : X.obj.obj v₀)
    (t : ℝ≥0) :
    tameFreeOneIncl K ℓ (le_inducedAction hω ↑v₀ t) ≫
        ObjectProperty.homMk (yonedaHom K ℓ v₀ X.obj x₀) = 0 ↔
      ∀ (w : ParamPoset ℓ) (hw : inducedAction hω ↑v₀ t = ↑w),
        Rep.evalMap X.obj
          (WithTop.coe_le_coe.mp ((le_inducedAction hω ↑v₀ t).trans_eq hw)) x₀ = 0 := by
  rcases eq_or_ne (inducedAction hω ↑v₀ t) ⊤ with htop | hne
  · refine ⟨fun _ w hw ↦ absurd (htop.symm.trans hw) WithTop.top_ne_coe, fun _ ↦ ?_⟩
    have hZ : IsZero (tameFreeOne K ℓ (inducedAction hω ↑v₀ t)) :=
      htop ▸ isZero_tameFreeOne_top
    exact hZ.eq_of_src _ _
  · obtain ⟨w₀, hw₀⟩ := WithTop.ne_top_iff_exists.mp hne
    have hvw₀ : v₀ ≤ w₀ :=
      WithTop.coe_le_coe.mp ((le_inducedAction hω ↑v₀ t).trans_eq hw₀.symm)
    have hcomp : ∀ {z : ExtParamPoset ℓ} (hz : z = ↑w₀) (hvz : (v₀ : ExtParamPoset ℓ) ≤ z),
        (tameFreeOneIncl K ℓ hvz ≫ ObjectProperty.homMk (yonedaHom K ℓ v₀ X.obj x₀) = 0) ↔
          Rep.evalMap X.obj hvw₀ x₀ = 0 := by
      rintro _ rfl hvz
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ InducedCategory.hom_ext ?_⟩
      · have hhom : freeOneIncl K ℓ hvz ≫ yonedaHom K ℓ v₀ X.obj x₀ = 0 :=
          congrArg InducedCategory.Hom.hom h0
        rw [freeOneIncl_comp_yonedaHom K ℓ hvw₀] at hhom
        exact (yonedaLinearEquiv K ℓ w₀ X.obj).symm.map_eq_zero_iff.mp hhom
      · change freeOneIncl K ℓ hvz ≫ yonedaHom K ℓ v₀ X.obj x₀ = 0
        rw [freeOneIncl_comp_yonedaHom K ℓ hvw₀, h0]
        exact (yonedaLinearEquiv K ℓ w₀ X.obj).symm.map_zero
    rw [hcomp hw₀.symm (le_inducedAction hω ↑v₀ t)]
    refine ⟨fun h0 w hw ↦ ?_, fun hall ↦ hall w₀ hw₀.symm⟩
    obtain rfl : w = w₀ := WithTop.coe_inj.mp (hw.symm.trans hw₀.symm)
    exact h0

end TupleShiftHelpers

/-- Left inverse on valuations: `inducedContour (isSimpleValuation_contourValuation K c) = c`. -/
@[simp] theorem inducedContour_contourValuation (K : Type u) [Field K] {ℓ : ℕ} (c : Contour ℓ) :
    inducedContour (isSimpleValuation_contourValuation K c) = c := by
  apply DFunLike.coe_injective; ext v t; rw [inducedContour_apply]
  obtain ⟨h, ⟨_, _⟩, _⟩ := (contourValuation K c).tShiftObj_unique_iso
    (isSimpleValuation_contourValuation K c).isUltra (isTMinimal_tameFreeOneIncl c v t)
  exact (inducedAction_eq_iff_nonempty_iso _ v (c v t) t).mpr ⟨(asIso h).symm⟩

/-- Left inverse in Gäfvert's bijection: `*_{N_*} = *` for every contour `*` in dimension `ℓ`. -/
@[simp] theorem inducedContour_contourNorm (K : Type u) [Field K] {ℓ : ℕ} (c : Contour ℓ) :
    inducedContour (isSimpleNorm_contourNorm K c) = c := by
  dsimp only [contourNorm]
  exact (congrArg inducedContour (Subsingleton.elim _ _)).trans
    ((inducedContour_eq_normOfValuation (isSimpleValuation_contourValuation K c)).symm.trans
      (inducedContour_contourValuation K c))

/-- Right inverse in Gäfvert's bijection: `N_{*_N} = N` for every simple norm `N`. -/
@[simp] theorem contourNorm_inducedContour {K : Type u} [Field K] {ℓ : ℕ}
    {N : AbelianNorm (TameFunctor K ℓ)} (hN : IsSimpleNorm N) :
    contourNorm K (inducedContour hN) = N := by
  let hω : IsSimpleValuation N.toValuation := (isSimpleNorm_def N).mp hN
  let ω := N.toValuation; let hU := hω.isUltra
  ext X; change contourNorm K (inducedContour hω) X = N X
  refine ENNReal.eq_of_forall_le_nnreal_iff fun t ↦ ?_
  have hN_iff : N X ≤ (t : ℝ≥0∞) ↔ IsZero (ω.tShiftObj hU X t) := by
    rw [← N.toValuation_zero_left X]
    refine ⟨fun hval ↦ ?_, fun hZ ↦ ?_⟩
    · obtain ⟨h, ⟨_, _⟩, _⟩ := ω.tShiftObj_unique_iso hU ((ω.isTMinimal_zero_iff t X).mpr hval)
      exact (isZero_zero _).of_iso (asIso h).symm
    · let e0 : (0 : TameFunctor K ℓ) ≅ ω.tShiftObj hU X t := (isZero_zero _).iso hZ
      rw [← (isZero_zero _).eq_of_src (e0.hom ≫ ω.tShiftHom hU X t) 0,
        ω.map_eq_of_comp_iso_left e0 _ hω.comp_subadd]
      exact ω.tShiftHom_val_le hU X t
  let v := minGenParam X; let x := minGenElem X
  have hgen : Generates X.obj v x := generates_minGen X
  have _ : Epi (tupleBiprodHom v x) := epi_tupleBiprodHom_of_generates v x hgen
  have _ : Epi (ω.tShiftMap hU (tupleBiprodHom v x) t) :=
    ω.epi_tShiftMap_of_epi hω.pushout_non_exp hω.pullback_non_exp hω.comp_subadd hU
      (tupleBiprodHom v x) t
  obtain ⟨eT, heT⟩ := exists_iso_tShiftObj_tupleBiprod hω v t
  let p : tupleShiftBiprodObj hω v t ⟶ ω.tShiftObj hU X t :=
    eT.hom ≫ ω.tShiftMap hU (tupleBiprodHom v x) t
  have _ : Epi p := epi_comp _ _
  have hp_comp : p ≫ ω.tShiftHom hU X t = tupleShiftBiprodIncl hω v t ≫ tupleBiprodHom v x := by
    dsimp only [p]; rw [Category.assoc, ω.tShiftMap_comp_tShiftHom, ← Category.assoc, heT]
  have hZ_iff : IsZero (ω.tShiftObj hU X t) ↔
      tupleShiftBiprodIncl hω v t ≫ tupleBiprodHom v x = 0 := by
    rw [← hp_comp]
    refine ⟨fun hZ ↦ by rw [hZ.eq_of_tgt p 0, zero_comp], fun h0 ↦ ?_⟩
    have hp0 : p = 0 := (cancel_mono (ω.tShiftHom hU X t)).mp (by rw [h0, zero_comp])
    exact (IsZero.iff_id_eq_zero _).mpr ((cancel_epi p).mp (by rw [hp0, zero_comp, comp_zero]))
  rw [contourNorm_apply, hN_iff, hZ_iff, tupleShiftBiprodIncl_comp_eq_zero_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · intro hle i
    have hall := ((contourNormVal_le_tfae (inducedContour hω) X t).out 1 4).mp hle
    exact (incl_comp_yonedaHom_eq_zero_iff hω (v i) (x i) t).mpr (hall _ v x hgen i)
  · have hkill : ∀ (i : Fin (totalBetti0 X)) (w : ParamPoset ℓ)
        (hw : inducedContour hω ↑(v i) t = ↑w),
        Rep.evalMap X.obj
          (WithTop.coe_le_coe.mp (((inducedContour hω).le_act_apply _ t).trans_eq hw))
          (x i) = 0 :=
      fun i w hw ↦ (incl_comp_yonedaHom_eq_zero_iff hω (v i) (x i) t).mp (h i) w hw
    refine ((contourNormVal_le_tfae (inducedContour hω) X t).out 3 1).mp ?_
    exact ⟨_, v, x, hgen, hkill⟩

/-- Gäfvert's bijection between contours in dimension `ℓ` and simple norms on `TameFunctor K ℓ`. -/
def contourEquivSimpleNorm (K : Type u) [Field K] (ℓ : ℕ) :
    Contour ℓ ≃ { N : AbelianNorm (TameFunctor K ℓ) // IsSimpleNorm N } where
  toFun c := ⟨contourNorm K c, isSimpleNorm_contourNorm K c⟩
  invFun N := inducedContour N.2
  left_inv c := inducedContour_contourNorm K c
  right_inv N := Subtype.ext (contourNorm_inducedContour N.2)

end GafvertBijection

section ContourTransformations
/-- Elementary pair quotient `cokernel (tameFreeOneIncl K ℓ hwu)` for `w ≤ u` in `[0, ∞)^ℓ_∞`. -/
def cokerPair (K : Type u) [Field K] (ℓ : ℕ) {w u : ExtParamPoset ℓ} (hwu : w ≤ u) :
    TameFunctor K ℓ := cokernel (tameFreeOneIncl K ℓ hwu)

section TransformProps
variable {K : Type u} [Field K] {ℓ : ℕ}

@[simp] theorem contourNorm_cokerPair (c : Contour ℓ) {w u : ExtParamPoset ℓ} (hwu : w ≤ u) :
    contourNorm K c (cokerPair K ℓ hwu) = c.stepFunction w u := by
  rw [contourNorm_apply]; exact contourNormVal_cokernel_tameFreeOneIncl c hwu

lemma orderIso_coe_ne_top (φ : ExtParamPoset ℓ ≃o ExtParamPoset ℓ) (v : ParamPoset ℓ) :
    φ (v : ExtParamPoset ℓ) ≠ ⊤ := fun h ↦
  WithTop.coe_ne_top (φ.injective (h.trans (ExtParamPoset.orderIso_apply_top φ).symm))

/-- Restriction of an order isomorphism `φ : [0, ∞)^ℓ_∞ ≃o [0, ∞)^ℓ_∞` to `[0, ∞)^ℓ`. -/
def restrictExtOrderIso (φ : ExtParamPoset ℓ ≃o ExtParamPoset ℓ) :
    ParamPoset ℓ ≃o ParamPoset ℓ where
  toFun v := (WithTop.ne_top_iff_exists.mp (orderIso_coe_ne_top φ v)).choose
  invFun v := (WithTop.ne_top_iff_exists.mp (orderIso_coe_ne_top φ.symm v)).choose
  left_inv v := WithTop.coe_inj.mp <| by
    rw [(WithTop.ne_top_iff_exists.mp (orderIso_coe_ne_top φ.symm _)).choose_spec,
      (WithTop.ne_top_iff_exists.mp (orderIso_coe_ne_top φ v)).choose_spec, φ.symm_apply_apply]
  right_inv v := WithTop.coe_inj.mp <| by
    rw [(WithTop.ne_top_iff_exists.mp (orderIso_coe_ne_top φ _)).choose_spec,
      (WithTop.ne_top_iff_exists.mp (orderIso_coe_ne_top φ.symm v)).choose_spec, φ.apply_symm_apply]
  map_rel_iff' {v w} := by
    dsimp only [Equiv.coe_fn_mk]
    rw [← WithTop.coe_le_coe,
      (WithTop.ne_top_iff_exists.mp (orderIso_coe_ne_top φ v)).choose_spec,
      (WithTop.ne_top_iff_exists.mp (orderIso_coe_ne_top φ w)).choose_spec]
    exact φ.map_rel_iff.trans WithTop.coe_le_coe

@[simp] lemma coe_restrictExtOrderIso_apply (φ : ExtParamPoset ℓ ≃o ExtParamPoset ℓ)
    (v : ParamPoset ℓ) : (restrictExtOrderIso φ v : ExtParamPoset ℓ) = φ ↑v := by
  change ↑((WithTop.ne_top_iff_exists.mp (orderIso_coe_ne_top φ v)).choose) = φ ↑v
  exact (WithTop.ne_top_iff_exists.mp (orderIso_coe_ne_top φ v)).choose_spec

@[simp] lemma restrictExtOrderIso_symm (φ : ExtParamPoset ℓ ≃o ExtParamPoset ℓ) :
    (restrictExtOrderIso φ).symm = restrictExtOrderIso φ.symm := by
  apply DFunLike.coe_injective; funext v
  apply (restrictExtOrderIso φ).injective
  rw [OrderIso.apply_symm_apply]
  exact WithTop.coe_inj.mp (by
    rw [coe_restrictExtOrderIso_apply, coe_restrictExtOrderIso_apply, φ.apply_symm_apply])

@[simp] lemma restrictExtOrderIso_liftOrderIso (φ₀ : ParamPoset ℓ ≃o ParamPoset ℓ) :
    restrictExtOrderIso (ExtParamPoset.liftOrderIso φ₀) = φ₀ := by
  apply DFunLike.coe_injective; funext v
  exact WithTop.coe_inj.mp
    ((coe_restrictExtOrderIso_apply _ v).trans (ExtParamPoset.liftOrderIso_coe φ₀ v))

/-- Poset endofunctor on `ParamPoset ℓ` induced by an order isomorphism `ψ₀`. -/
@[simps] def orderIsoFunctor (ψ₀ : ParamPoset ℓ ≃o ParamPoset ℓ) : ParamPoset ℓ ⥤ ParamPoset ℓ where
  obj v := ψ₀ v
  map f := ParamPoset.homOfLE (ψ₀.monotone (ParamPoset.leOfHom f))

private def whiskerFreeOneIso (ψ₀ : ParamPoset ℓ ≃o ParamPoset ℓ) (v : ParamPoset ℓ) :
    freeOne K ℓ ↑(ψ₀.symm v) ≅ orderIsoFunctor ψ₀ ⋙ freeOne K ℓ ↑v := by
  let G : Rep K ℓ := orderIsoFunctor ψ₀ ⋙ freeOne K ℓ ↑v
  have hv₀ : (v : ExtParamPoset ℓ) ≤ ↑(ψ₀ (ψ₀.symm v)) :=
    WithTop.coe_le_coe.mpr (ψ₀.apply_symm_apply v).ge
  let m₀' : (freeOne K ℓ ↑v).obj (ψ₀ (ψ₀.symm v)) := (freeOneObjLinearEquiv K ℓ hv₀).symm 1
  let m₀ : G.obj (ψ₀.symm v) := m₀'
  let f : freeOne K ℓ ↑(ψ₀.symm v) ⟶ G := yonedaHom K ℓ (ψ₀.symm v) G m₀
  have hf : IsIso f := by
    rw [Rep.isIso_iff]; intro x
    by_cases hvx : ψ₀.symm v ≤ x
    · have hvx₁ : (ψ₀.symm v : ExtParamPoset ℓ) ≤ ↑x := WithTop.coe_le_coe.mpr hvx
      have hvx₂ : (v : ExtParamPoset ℓ) ≤ ↑(ψ₀ x) :=
        WithTop.coe_le_coe.mpr (ψ₀.symm_apply_le.mp hvx)
      let e₁ := freeOneObjLinearEquiv K ℓ hvx₁
      let e₂₀ := freeOneObjLinearEquiv K ℓ hvx₂
      let e₂ : G.obj x ≃ₗ[K] K := e₂₀
      have hne : e₂ (Rep.appMap f x (e₁.symm 1)) ≠ 0 := by
        dsimp only [f]; rw [yonedaHom_app_symm, one_smul]
        change e₂₀ (Rep.evalMap (freeOne K ℓ ↑v) (ψ₀.monotone hvx) m₀') ≠ 0
        have heq := LinearMap.congr_fun (freeOne_evalMap_of_le K ℓ (ψ₀.monotone hvx) hv₀) m₀'
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe] at heq
        dsimp only [e₂₀]; rw [heq]; simp [m₀']
      have hmul : ∀ c : (freeOne K ℓ ↑(ψ₀.symm v)).obj x,
          e₂ (Rep.appMap f x c) = e₁ c * e₂ (Rep.appMap f x (e₁.symm 1)) := fun c ↦ by
        conv_lhs => rw [← e₁.symm_apply_apply c]
        have hc : e₁.symm (e₁ c) = e₁ c • e₁.symm 1 := by
          simpa using e₁.symm.map_smul (e₁ c) (1 : K)
        rw [hc, map_smul, map_smul, smul_eq_mul]
      have hinj : Function.Injective (Rep.appMap f x) := fun a b hab ↦
        e₁.injective <|
          mul_right_cancel₀ hne ((hmul a).symm.trans ((congrArg e₂ hab).trans (hmul b)))
      exact ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        ((finrank_freeOne_obj_of_le K ℓ hvx₁).trans (finrank_freeOne_obj_of_le K ℓ hvx₂).symm)
        |>.mp hinj⟩
    · have hvx₁ : ¬ (ψ₀.symm v : ExtParamPoset ℓ) ≤ ↑x := by simpa [WithTop.coe_le_coe] using hvx
      have hvx₂ : ¬ (v : ExtParamPoset ℓ) ≤ ↑(ψ₀ x) := by
        simpa [WithTop.coe_le_coe, ψ₀.symm_apply_le] using hvx
      have : Subsingleton ((freeOne K ℓ ↑(ψ₀.symm v)).obj x) :=
        subsingleton_freeOne_obj_of_not_le K ℓ (v := ↑(ψ₀.symm v)) (x := x) hvx₁
      have : Subsingleton (G.obj x) :=
        subsingleton_freeOne_obj_of_not_le K ℓ (v := ↑v) (x := ψ₀ x) hvx₂
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  exact asIso f

lemma isTame_orderIsoComp (Y : TameFunctor K ℓ) (ψ₀ : ParamPoset ℓ ≃o ParamPoset ℓ) :
    isTame K ℓ (orderIsoFunctor ψ₀ ⋙ Y.obj) := by
  let W : Rep K ℓ ⥤ Rep K ℓ :=
    (Functor.whiskeringLeft (ParamPoset ℓ) (ParamPoset ℓ) (FGModuleCat.{u} K)).obj
      (orderIsoFunctor ψ₀)
  have hW_tuple : ∀ {m : ℕ} (u : ParamTuple ℓ m), isTame K ℓ (W.obj (freeTuple K ℓ u)) := by
    intro m u
    let eBip : W.obj (freeTuple K ℓ u) ≅ freeTuple K ℓ (ψ₀.symm ∘ u) :=
      W.mapBiproduct (fun j : Fin m ↦ freeOne K ℓ ↑(u j)) ≪≫
        biproduct.mapIso fun j ↦ (whiskerFreeOneIso ψ₀ (u j)).symm
    exact (isTame K ℓ).prop_of_iso eBip.symm (isTame_freeTuple K ℓ (ψ₀.symm ∘ u))
  obtain ⟨_, p, hp, _, _, ⟨eY⟩⟩ := exists_minimal_cone_cokernel Y
  let d : freeTuple K ℓ p.1 ⟶ freeTuple K ℓ p.2 := freeTupleHomOfCone K ℓ hp
  have hd_tame : isTame K ℓ (cokernel (W.map d)) :=
    (isTame K ℓ).prop_cokernel (W.map d) (hW_tuple p.1) (hW_tuple p.2)
  let eCok : W.obj Y.obj ≅ cokernel (W.map d) :=
    W.mapIso ((isTame K ℓ).ι.mapIso eY.symm ≪≫ TameFunctor.cokernelObjIso _) ≪≫
      PreservesCokernel.iso W d
  exact (isTame K ℓ).prop_of_iso eCok.symm hd_tame

/-- Precomposition `Y ∘ ψ₀` of a tame functor `Y` with `ψ₀ : ParamPoset ℓ ≃o ParamPoset ℓ`. -/
def pullbackParamOrderIso (Y : TameFunctor K ℓ) (ψ₀ : ParamPoset ℓ ≃o ParamPoset ℓ) :
    TameFunctor K ℓ := ⟨orderIsoFunctor ψ₀ ⋙ Y.obj, isTame_orderIsoComp Y ψ₀⟩

/-- Precomposition `Y ∘ ψ` of a tame functor `Y` with `ψ : ExtParamPoset ℓ ≃o ExtParamPoset ℓ`. -/
def pullbackOrderIso (Y : TameFunctor K ℓ) (ψ : ExtParamPoset ℓ ≃o ExtParamPoset ℓ) :
    TameFunctor K ℓ := pullbackParamOrderIso Y (restrictExtOrderIso ψ)

lemma evalMap_pullbackParamOrderIso (Y : TameFunctor K ℓ) (ψ₀ : ParamPoset ℓ ≃o ParamPoset ℓ)
    {v w : ParamPoset ℓ} (hvw : v ≤ w) :
    Rep.evalMap (pullbackParamOrderIso Y ψ₀).obj hvw = Rep.evalMap Y.obj (ψ₀.monotone hvw) := by
  rw [Rep.evalMap_def, Rep.evalMap_def]; rfl

private lemma evalMap_eq_zero_of_eq {X : Rep K ℓ} {v w v' w' : ParamPoset ℓ} (hvw : v ≤ w)
    (hv'w' : v' ≤ w') (hv : v' = v) (hw : w' = w) (h0 : Rep.evalMap X hv'w' = 0) :
    Rep.evalMap X hvw = 0 := by subst hv; subst hw; exact h0

/-- Conjugation transformation on `contourNorm`: `N_{*^φ}(Y) = N_*(Y ∘ φ⁻¹)`. -/
theorem contourNorm_conjExtOrderIso (c : Contour ℓ) (φ : ExtParamPoset ℓ ≃o ExtParamPoset ℓ)
    (Y : TameFunctor K ℓ) :
    contourNorm K (c.conjExtOrderIso φ) Y = contourNorm K c (pullbackOrderIso Y φ.symm) := by
  unfold pullbackOrderIso; rw [← restrictExtOrderIso_symm]
  let φ₀ := restrictExtOrderIso φ
  refine ENNReal.eq_of_forall_le_nnreal_iff fun t ↦ ?_
  rw [contourNorm_le_coe_iff, contourNorm_le_coe_iff]
  constructor
  · intro ht v w hw
    have hact : c.conjExtOrderIso φ ↑(φ₀.symm v) t = ↑(φ₀.symm w) := by
      rw [Contour.conjExtOrderIso_apply, ← coe_restrictExtOrderIso_apply φ (φ₀.symm v),
        φ₀.apply_symm_apply, hw]
      dsimp only [φ₀]
      rw [restrictExtOrderIso_symm, coe_restrictExtOrderIso_apply]
    rw [evalMap_pullbackParamOrderIso]
    exact ht (φ₀.symm v) (φ₀.symm w) hact
  · intro ht v w hw
    have hact : c ↑(φ₀ v) t = ↑(φ₀ w) := by
      rw [coe_restrictExtOrderIso_apply, coe_restrictExtOrderIso_apply]
      exact φ.symm_apply_eq.mp hw
    have h0 := ht (φ₀ v) (φ₀ w) hact
    rw [evalMap_pullbackParamOrderIso] at h0
    exact evalMap_eq_zero_of_eq _ _ (φ₀.symm_apply_apply v) (φ₀.symm_apply_apply w) h0

/-- Conjugation by `φ₀ : ParamPoset ℓ ≃o ParamPoset ℓ` on `contourNorm`. -/
theorem contourNorm_conjOrderIso (c : Contour ℓ) (φ₀ : ParamPoset ℓ ≃o ParamPoset ℓ)
    (Y : TameFunctor K ℓ) :
    contourNorm K (c.conjOrderIso φ₀) Y = contourNorm K c (pullbackParamOrderIso Y φ₀.symm) := by
  rw [Contour.conjOrderIso_def, contourNorm_conjExtOrderIso]
  unfold pullbackOrderIso
  rw [ExtParamPoset.liftOrderIso_symm, restrictExtOrderIso_liftOrderIso]

/-- On `X = cokerPair K ℓ hwu`, `N_{*^φ}(X) = δ(φ w, φ u)`. -/
theorem contourNorm_conjExtOrderIso_cokerPair (c : Contour ℓ)
    (φ : ExtParamPoset ℓ ≃o ExtParamPoset ℓ) {w u : ExtParamPoset ℓ} (hwu : w ≤ u) :
    contourNorm K (c.conjExtOrderIso φ) (cokerPair K ℓ hwu) = c.stepFunction (φ w) (φ u) := by
  rw [contourNorm_cokerPair, Contour.stepFunction_conjExtOrderIso]

/-- Truncating a contour decreases `contourNorm`: `N_{*_{/Γ}}(Y) ≤ N_*(Y)`. -/
theorem contourNorm_truncate_le (c : Contour ℓ) (Γ : Finset (ParamPoset ℓ))
    (Y : TameFunctor K ℓ) : contourNorm K (c.truncate Γ) Y ≤ contourNorm K c Y := by
  rcases eq_top_or_lt_top (contourNorm K c Y) with htop | hlt
  · rw [htop]; exact le_top
  · set t := (contourNorm K c Y).toNNReal
    have ht : t ∈ contourZeroSet c Y :=
      (contourNorm_le_coe_iff c Y t).mp (by rw [ENNReal.coe_toNNReal hlt.ne])
    have ht_tr : t ∈ contourZeroSet (c.truncate Γ) Y := fun v w hw ↦ by
      have hnot : ¬ ∃ x ∈ Γ, (x : ExtParamPoset ℓ) ≤ c ↑v t := fun hex ↦
        WithTop.top_ne_coe ((c.truncate_apply_of_exists Γ hex).symm.trans hw)
      exact ht v w ((c.truncate_apply_of_not_exists Γ hnot).symm.trans hw)
    have hle := (contourNorm_le_coe_iff (c.truncate Γ) Y t).mpr ht_tr
    rwa [ENNReal.coe_toNNReal hlt.ne] at hle

/-- Explicit truncation formula on `X = cokerPair K ℓ hwu`. -/
theorem contourNorm_truncate_cokerPair (c : Contour ℓ) (Γ : Finset (ParamPoset ℓ))
    {w u : ExtParamPoset ℓ} (hwu : w ≤ u) :
    contourNorm K (c.truncate Γ) (cokerPair K ℓ hwu) = (c.truncate Γ).stepFunction w u ∧
      contourNorm K (c.truncate Γ) (cokerPair K ℓ hwu) =
        min (contourNorm K c (cokerPair K ℓ hwu))
          (Γ.inf fun x ↦ c.stepFunction w (x : ExtParamPoset ℓ)) := by
  refine ⟨contourNorm_cokerPair (c.truncate Γ) hwu, ?_⟩
  rw [contourNorm_cokerPair, Contour.stepFunction_truncate, contourNorm_cokerPair]

/-- Translating a contour decreases `contourNorm`: `N_{*_{∨ x}}(Y) ≤ N_*(Y)`. -/
theorem contourNorm_translate_le (c : Contour ℓ) (x : ExtParamPoset ℓ) (Y : TameFunctor K ℓ) :
    contourNorm K (c.translate x) Y ≤ contourNorm K c Y := by
  rcases eq_top_or_lt_top (contourNorm K c Y) with htop | hlt
  · rw [htop]; exact le_top
  · set t := (contourNorm K c Y).toNNReal
    have ht : t ∈ contourZeroSet c Y :=
      (contourNorm_le_coe_iff c Y t).mp (by rw [ENNReal.coe_toNNReal hlt.ne])
    have ht_tr : t ∈ contourZeroSet (c.translate x) Y := fun v w hw ↦ by
      have hw' : c (↑v ⊔ x) t = ↑w := by rwa [Contour.translate_apply] at hw
      have hlt_vx : (v : ExtParamPoset ℓ) ⊔ x < ⊤ :=
        lt_of_le_of_lt (c.le_act_apply _ t) (hw' ▸ WithTop.coe_lt_top w)
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hlt_vx.ne
      have hvu : v ≤ u := WithTop.coe_le_coe.mp (hu ▸ le_sup_left)
      have huw : u ≤ w := WithTop.coe_le_coe.mp ((c.le_act_apply ↑u t).trans_eq (hu ▸ hw'))
      have h0 : Rep.evalMap Y.obj huw = 0 := ht u w (hu ▸ hw')
      have hvw : v ≤ w := WithTop.coe_le_coe.mp (((c.translate x).le_act_apply ↑v t).trans_eq hw)
      change Rep.evalMap Y.obj hvw = 0
      rw [show hvw = hvu.trans huw from rfl, Rep.evalMap_trans Y.obj hvu huw, h0,
        LinearMap.zero_comp]
    have hle := (contourNorm_le_coe_iff (c.translate x) Y t).mpr ht_tr
    rwa [ENNReal.coe_toNNReal hlt.ne] at hle

/-- Explicit translation formula on `X = cokerPair K ℓ hwu`: `N_{*_{∨ x}}(X) = δ(w ⊔ x, u ⊔ x)`. -/
theorem contourNorm_translate_cokerPair (c : Contour ℓ) (x : ExtParamPoset ℓ)
    {w u : ExtParamPoset ℓ} (hwu : w ≤ u) :
    contourNorm K (c.translate x) (cokerPair K ℓ hwu) = c.stepFunction (w ⊔ x) (u ⊔ x) ∧
      contourNorm K (c.translate x) (cokerPair K ℓ hwu) = c.stepFunction (w ⊔ x) u := by
  have htr : contourNorm K (c.translate x) (cokerPair K ℓ hwu) = c.stepFunction (w ⊔ x) u := by
    rw [contourNorm_cokerPair, Contour.stepFunction_translate]
  refine ⟨htr.trans ?_, htr⟩
  exact Contour.stepFunction_eq_of_threshold_eq fun t ↦
    ⟨fun hu ↦ sup_le hu (le_sup_right.trans (c.le_act_apply (w ⊔ x) t)),
      fun hsup ↦ le_sup_left.trans hsup⟩

/-- Contour-type time reparameterization rescales `contourNorm`:
`N_{*_f}(Y) = inf {t ∈ [0, ∞) | N_*(Y) ≤ f t}`. -/
theorem contourNorm_reparam (c : Contour ℓ) (f : ℝ≥0 → ℝ≥0∞) (hf : IsContourType f)
    (Y : TameFunctor K ℓ) :
    contourNorm K (c.reparam f hf) Y =
      sInf (ENNReal.ofNNReal '' {t : ℝ≥0 | contourNorm K c Y ≤ f t}) := by
  have hset : contourZeroSet (c.reparam f hf) Y = {t : ℝ≥0 | contourNorm K c Y ≤ f t} := by
    ext t; simp only [Set.mem_ofPred_eq]
    cases hft : f t with
    | top =>
      simp only [le_top, iff_true]; intro v w hw
      rw [Contour.reparam_apply, hft, Contour.actENNReal_top] at hw
      exact absurd hw WithTop.top_ne_coe
    | coe s =>
      rw [← contourNorm_le_coe_iff (c.reparam f hf) Y t, contourNorm_le_coe_iff c Y s]
      rw [contourNorm_le_coe_iff (c.reparam f hf) Y t]
      constructor <;> intro ht v w hw
      · have hw' : c.reparam f hf ↑v t = ↑w := by
          rw [Contour.reparam_apply, hft, Contour.actENNReal_coe]; exact hw
        exact ht v w hw'
      · rw [Contour.reparam_apply, hft, Contour.actENNReal_coe] at hw
        exact ht v w hw
  rw [contourNorm_apply, contourNormVal_def, hset]

end TransformProps
end ContourTransformations

end Papers.arxiv_2608_14915.Persistence
end
