module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Wegmann, "The Theory behind UMAP?",
   arXiv:2603.03375 (v1), https://arxiv.org/abs/2603.03375v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03375.FiniteFuzzySets

/-!
# Finite Metric Realization and Finite Singular Nerve (Section 4.5, Part 2)

Formalizes the finite metric simplices, finite metric realization, finite singular nerve, and
quotient-coequalizer colimit proof from Section 4.5 (`Sec:FinMetRe`) of David Wegmann, *"The Theory
behind UMAP?"* (`arXiv:2603.03375v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `FinMetricSimplex`, `negLogScale`, `finMetricSimplexFunctor`: finite discrete `a`-scaled metric
  simplices and functor `F : Δ × (0, 1] ⥤ FinEPMetCat`.
* `FinMetReQuotient`, `instFiniteFinMetReQuotient`, `finMetReQuotientFunctor`,
  `createsColimitFinMetReDiagram`, `finMetricRealization`, `finSingularNerve`,
  `finMetricRealizationAdj`, `finMetricRealization_isLeftKanExtension`,
  `finMetricRealizationNatIsoQuotient`: quotient finiteness, colimit creation in `FinEPMetCat`,
  finite metric realization left Kan extension, adjunction, and explicit quotient isomorphism.

## Source correspondence

* `Def:FiniteMetricSimplices`, `Def:F`, `Def:FinMetRe`, `eq:FinMetReQuotient`
  (`sections/EPMetAndMetRe.tex:791–867`)

## Formalization Notes

* `Def:FinMetRe` cover-gluing step (`sections/EPMetAndMetRe.tex:865`): proved via `le_iInf` in
  `finMetricSimplexFunctor_hasUniqueCoverGluing` without assuming supremum attainment on infinite
  `(0, 1]` covers (`ErrataWitnesses.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2603_03375

open CategoryTheory CategoryTheory.Limits Metric Opposite
open scoped CategoryTheory.Prod ENNReal NNReal Simplicial

universe u v

noncomputable section

/-- Local instance witnessing `0 ≤ (1 : ℝ)` for `Set.Icc` complete-lattice instances on
`unitInterval`. -/
local instance instFactZeroLeOneFiniteRealization : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-! ## Finite Metric Simplices and Functor `F` (`Def:FiniteMetricSimplices`, `Def:F`) -/

section FinMetricSimplices

/-- The finite metric `n`-simplex `Fin(Δ^{n, a})` of size `a : ℝ≥0`, whose carrier is
`Fin (n + 1)` equipped with the `a`-scaled discrete extended pseudometric
(`Def:FiniteMetricSimplices`). -/
@[ext]
structure FinMetricSimplex (n : ℕ) (a : ℝ≥0) : Type where
  /-- The underlying vertex in `Fin (n + 1)`. -/
  val : Fin (n + 1)
  deriving DecidableEq

/-- Canonical bijection `FinMetricSimplex n a ≃ Fin (n + 1)` (`Def:FiniteMetricSimplices`). -/
def finMetricSimplexEquivFin (n : ℕ) (a : ℝ≥0) : FinMetricSimplex n a ≃ Fin (n + 1) where
  toFun := FinMetricSimplex.val
  invFun := FinMetricSimplex.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem finMetricSimplexEquivFin_apply {n : ℕ} {a : ℝ≥0} (x : FinMetricSimplex n a) :
    finMetricSimplexEquivFin n a x = x.val := rfl

@[simp]
theorem finMetricSimplexEquivFin_symm_apply {n : ℕ} {a : ℝ≥0} (i : Fin (n + 1)) :
    (finMetricSimplexEquivFin n a).symm i = ⟨i⟩ := rfl

instance instFiniteFinMetricSimplex (n : ℕ) (a : ℝ≥0) : Finite (FinMetricSimplex n a) :=
  Finite.of_equiv (Fin (n + 1)) (finMetricSimplexEquivFin n a).symm

instance instFintypeFinMetricSimplex (n : ℕ) (a : ℝ≥0) : Fintype (FinMetricSimplex n a) :=
  Fintype.ofEquiv (Fin (n + 1)) (finMetricSimplexEquivFin n a).symm

instance instInhabitedFinMetricSimplex (n : ℕ) (a : ℝ≥0) : Inhabited (FinMetricSimplex n a) :=
  ⟨⟨0⟩⟩

instance instPseudoEMetricSpaceFinMetricSimplex (n : ℕ) (a : ℝ≥0) :
    PseudoEMetricSpace (FinMetricSimplex n a) where
  edist x y := if x.val = y.val then 0 else (a : ℝ≥0∞)
  edist_self _ := by simp
  edist_comm x y := by
    by_cases h : x.val = y.val
    · simp [h]
    · have h' : y.val ≠ x.val := fun h' ↦ h h'.symm
      simp [h, h']
  edist_triangle x y z := by
    by_cases hxz : x.val = z.val
    · simp [hxz]
    · by_cases hxy : x.val = y.val
      · have hyz : y.val ≠ z.val := fun hyz ↦ hxz (hxy.trans hyz)
        simp [hxy, hyz]
      · simp [hxz, hxy]

theorem finMetricSimplex_edist_eq {n : ℕ} {a : ℝ≥0} (x y : FinMetricSimplex n a) :
    edist x y = if x.val = y.val then 0 else (a : ℝ≥0∞) := rfl

theorem finMetricSimplex_edist_ne_top {n : ℕ} {a : ℝ≥0} (x y : FinMetricSimplex n a) :
    edist x y ≠ ⊤ := by
  rw [finMetricSimplex_edist_eq]
  split_ifs <;> simp

theorem finMetricSimplex_edist_le_self {n : ℕ} {a : ℝ≥0} (x y : FinMetricSimplex n a) :
    edist x y ≤ (a : ℝ≥0∞) := by
  rw [finMetricSimplex_edist_eq]
  split_ifs <;> simp

/-- Nonnegative scale `-log(a) ∈ ℝ≥0` associated to `a : NonBot unitInterval` (`Def:F`). -/
def negLogScale (a : NonBot unitInterval) : ℝ≥0 :=
  ⟨-Real.log (a.1 : ℝ), neg_nonneg.mpr (Real.log_nonpos a.1.2.1 a.1.2.2)⟩

theorem coe_negLogScale (a : NonBot unitInterval) :
    (negLogScale a : ℝ) = -Real.log (a.1 : ℝ) := rfl

theorem ennreal_coe_negLogScale (a : NonBot unitInterval) :
    (negLogScale a : ℝ≥0∞) = OrderDual.ofDual (negLogDualOrderIso a.1) := by
  have ha_pos : (0 : unitInterval) < a.1 :=
    bot_lt_iff_ne_bot.mpr a.2
  rw [negLogDualOrderIso_apply_of_pos ha_pos]
  change (negLogScale a : ℝ≥0∞) = ENNReal.ofReal (-Real.log (a.1 : ℝ))
  rw [ENNReal.ofReal_eq_coe_nnreal]; rfl

theorem negLogScale_eq_norm (a : NonBot unitInterval) :
    negLogScale a = nonBotENNRealDualEquivNNReal (negLogNonBotFunctor.obj a) := by
  apply ENNReal.coe_injective
  have hcoe : (nonBotENNRealDualEquivNNReal (negLogNonBotFunctor.obj a) : ℝ≥0∞) =
      OrderDual.ofDual (negLogNonBotFunctor.obj a).1 :=
    coe_nonBotENNRealDualEquivNNReal (negLogNonBotFunctor.obj a)
  exact (ennreal_coe_negLogScale a).trans hcoe.symm

theorem negLogScale_antitone {a b : NonBot unitInterval} (hab : a ≤ b) :
    negLogScale b ≤ negLogScale a := by
  have ha_pos : 0 < (a.1 : ℝ) :=
    lt_of_le_of_ne a.1.2.1 fun h ↦ a.2 (Subtype.ext h.symm)
  exact NNReal.coe_le_coe.mp (neg_le_neg (Real.log_le_log ha_pos (Subtype.coe_le_coe.mpr hab)))

/-- Simplicial transition map `FinMetricSimplex m a → FinMetricSimplex n b` for `f : ⦋m⦌ ⟶ ⦋n⦌`
(`Def:F`). -/
def finMetricSimplexMap {m n : ℕ} {a b : ℝ≥0} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    FinMetricSimplex m a → FinMetricSimplex n b :=
  fun x ↦ ⟨f.toOrderHom x.val⟩

theorem lipschitzWith_finMetricSimplexMap {m n : ℕ} {a b : ℝ≥0} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (hab : b ≤ a) : LipschitzWith 1 (finMetricSimplexMap (a := a) (b := b) f) :=
  LipschitzWith.of_edist_le fun x y ↦ by
    change (if f.toOrderHom x.val = f.toOrderHom y.val then (0 : ℝ≥0∞) else (b : ℝ≥0∞)) ≤
      if x.val = y.val then 0 else (a : ℝ≥0∞)
    by_cases hxy : x.val = y.val
    · simp [hxy]
    · split_ifs with hfx
      · simp
      · simp [ENNReal.coe_le_coe.mpr hab]

/-- Universe-lifted non-expansive map `ULift (FinMetricSimplex m a) → ULift (FinMetricSimplex n b)`
(`Def:F`). -/
def uliftFinMetricSimplexMap {m n : ℕ} {a b : ℝ≥0} (f : ⦋m⦌ ⟶ ⦋n⦌) (hab : b ≤ a) :
    NonExpansiveMap (ULift.{u} (FinMetricSimplex m a)) (ULift.{u} (FinMetricSimplex n b)) where
  toFun x := ULift.up (finMetricSimplexMap f x.down)
  lipschitzWith_one' x y := by
    rw [ENNReal.coe_one, one_mul, ULift.edist_up_up, ULift.edist_eq x y]
    simpa only [ENNReal.coe_one, one_mul] using
      (lipschitzWith_finMetricSimplexMap f hab).edist_le_mul x.down y.down

/-- Non-expansive scale-rescaling map on universe-lifted finite metric simplices along `b ≤ a`. -/
def uliftFinMetricSimplexScale {n : ℕ} {a b : ℝ≥0} (hab : b ≤ a) :
    NonExpansiveMap (ULift.{u} (FinMetricSimplex n a)) (ULift.{u} (FinMetricSimplex n b)) where
  toFun x := ULift.up ⟨x.down.val⟩
  lipschitzWith_one' x y := by
    rw [ENNReal.coe_one, one_mul, ULift.edist_up_up, ULift.edist_eq x y,
      finMetricSimplex_edist_eq, finMetricSimplex_edist_eq]
    split_ifs <;> simp [ENNReal.coe_le_coe.mpr hab]

/-- `Def:F`: functor `F : Δ × (0, 1] ⥤ FinEPMetCat` assigning `Fin(Δ^{n, -log(a)})` and
`F(f, a ≤ b) = f`. -/
def finMetricSimplexFunctor : SimplexCategory × NonBot unitInterval ⥤ FinEPMetCat.{u} where
  obj p := FinPseudoEMetricCat.of (ULift.{u} (FinMetricSimplex p.1.len (negLogScale p.2)))
  map {p q} φ := FinPseudoEMetricCat.ofHom
    (uliftFinMetricSimplexMap φ.1 (negLogScale_antitone (leOfHom φ.2)))
  map_id p := FinPseudoEMetricCat.hom_ext fun x ↦ ULift.down_injective <| FinMetricSimplex.ext <| by
    change (𝟙 p.1 : p.1 ⟶ p.1).toOrderHom x.down.val = x.down.val
    rw [SimplexCategory.id_toOrderHom]; rfl
  map_comp {p q r} φ ψ :=
    FinPseudoEMetricCat.hom_ext fun x ↦ ULift.down_injective <| FinMetricSimplex.ext <| by
      change (φ.1 ≫ ψ.1).toOrderHom x.down.val = ψ.1.toOrderHom (φ.1.toOrderHom x.down.val)
      rw [SimplexCategory.comp_toOrderHom]; rfl

@[simp]
theorem finMetricSimplexFunctor_obj_carrier (p : SimplexCategory × NonBot unitInterval) :
    (finMetricSimplexFunctor.{u}.obj p).obj.carrier =
      ULift.{u} (FinMetricSimplex p.1.len (negLogScale p.2)) := rfl

theorem finMetricSimplexFunctor_map_apply {p q : SimplexCategory × NonBot unitInterval}
    (φ : p ⟶ q) (x : ULift.{u} (FinMetricSimplex p.1.len (negLogScale p.2))) :
    (finMetricSimplexFunctor.{u}.map φ).hom x = ULift.up ⟨φ.1.toOrderHom x.down.val⟩ := rfl

/-- Ambient functor `F ⋙ ι : Δ × (0, 1] ⥤ EPMetCat`. -/
abbrev finMetricSimplexFunctorToEPMet : SimplexCategory × NonBot unitInterval ⥤ EPMetCat.{u} :=
  finMetricSimplexFunctor.{u} ⋙ finitePseudoEMetricProp.{u}.ι

/-- Condition (1) of `Cor:SimplicialKanExt` for `finMetricSimplexFunctor` (`Def:FinMetRe`). -/
theorem finMetricSimplexFunctor_isLevelwiseEpi :
    IsLevelwiseEpi finMetricSimplexFunctor.{u} := by
  intro n a b h
  refine ⟨fun {Z} g₁ g₂ hg ↦ ?_⟩
  refine FinPseudoEMetricCat.hom_ext fun y ↦ ?_
  let y' : ULift.{u} (FinMetricSimplex n.len (negLogScale a)) := ULift.up ⟨y.down.val⟩
  have hy : (finMetricSimplexFunctor.{u}.map (𝟙 n ×ₘ homOfLE h)).hom y' = y := by
    apply ULift.down_injective; apply FinMetricSimplex.ext
    change (𝟙 n : n ⟶ n).toOrderHom y.down.val = y.down.val
    rw [SimplexCategory.id_toOrderHom]; rfl
  have heq := congrArg (fun k : finMetricSimplexFunctor.{u}.obj (n, a) ⟶ Z ↦ k.hom y') hg
  change g₁.hom ((finMetricSimplexFunctor.{u}.map (𝟙 n ×ₘ homOfLE h)).hom y') =
    g₂.hom ((finMetricSimplexFunctor.{u}.map (𝟙 n ×ₘ homOfLE h)).hom y') at heq
  rwa [hy] at heq

/-- Condition (2) of `Cor:SimplicialKanExt` for `finMetricSimplexFunctor` (`Def:FinMetRe`). -/
theorem finMetricSimplexFunctor_hasUniqueCoverGluing :
    HasUniqueCoverGluing isTotallyConnected_unitInterval finMetricSimplexFunctor.{u} := by
  intro n ι a c hc E f hcomp
  have hne : Nonempty ι := by
    by_contra hEmpty
    exact a.2 (hc.trans (iSup_eq_bot.mpr fun i ↦ False.elim (hEmpty ⟨i⟩)))
  obtain ⟨i₀⟩ := hne
  let gFun : ULift.{u} (FinMetricSimplex n.len (negLogScale a)) → E.obj.carrier :=
    fun x ↦ (f i₀).hom (ULift.up ⟨x.down.val⟩)
  have hcompat_pt : ∀ i (j : Fin (n.len + 1)),
      (f i).hom (ULift.up ⟨j⟩) = (f i₀).hom (ULift.up ⟨j⟩) := fun i j ↦ by
    have h := congrArg
      (fun k : finMetricSimplexFunctor.{u}.obj
          (n, ⟨(c i).1 ⊓ (c i₀).1, isTotallyConnected_unitInterval (c i).2 (c i₀).2⟩) ⟶ E ↦
        k.hom (ULift.up ⟨j⟩))
      (hcomp i i₀)
    change (f i).hom ((finMetricSimplexFunctor.{u}.map (𝟙 n ×ₘ homOfLE _)).hom (ULift.up ⟨j⟩)) =
      (f i₀).hom ((finMetricSimplexFunctor.{u}.map (𝟙 n ×ₘ homOfLE _)).hom (ULift.up ⟨j⟩)) at h
    rw [finMetricSimplexFunctor_map_apply, finMetricSimplexFunctor_map_apply,
      SimplexCategory.id_toOrderHom] at h
    exact h
  have hsup : negLogDualOrderIso a.1 = ⨆ i, negLogDualOrderIso (c i).1 :=
    (congrArg negLogDualOrderIso hc).trans (negLogDualOrderIso.map_iSup _)
  have hinf : (negLogScale a : ℝ≥0∞) = ⨅ i, (negLogScale (c i) : ℝ≥0∞) := by
    rw [ennreal_coe_negLogScale, show OrderDual.ofDual (negLogDualOrderIso a.1) =
      OrderDual.ofDual (⨆ i, negLogDualOrderIso (c i).1) from
        congrArg OrderDual.ofDual hsup, ofDual_iSup]
    exact iInf_congr fun i ↦ (ennreal_coe_negLogScale (c i)).symm
  have hLip : LipschitzWith 1 gFun := LipschitzWith.of_edist_le fun x y ↦ by
    have hed : edist x y = if x.down.val = y.down.val then 0 else (negLogScale a : ℝ≥0∞) := by
      rw [ULift.edist_eq x y, finMetricSimplex_edist_eq]
    rw [hed]
    by_cases hxy : x.down.val = y.down.val
    · dsimp only [gFun]; rw [hxy, edist_self]; simp
    · simp only [hxy, ↓reduceIte, hinf]
      refine le_iInf fun i ↦ ?_
      dsimp only [gFun]
      rw [← hcompat_pt i x.down.val, ← hcompat_pt i y.down.val]
      let xᵢ : ULift.{u} (FinMetricSimplex n.len (negLogScale (c i))) := ULift.up ⟨x.down.val⟩
      let yᵢ : ULift.{u} (FinMetricSimplex n.len (negLogScale (c i))) := ULift.up ⟨y.down.val⟩
      have hle : edist ((f i).hom xᵢ) ((f i).hom yᵢ) ≤ edist xᵢ yᵢ := (f i).hom.hom.edist_le xᵢ yᵢ
      refine hle.trans ?_
      rw [ULift.edist_up_up, finMetricSimplex_edist_eq]
      simp only [hxy, ↓reduceIte, le_rfl]
  refine ⟨ObjectProperty.homMk (PseudoEMetricCat.ofHom ⟨gFun, hLip⟩),
    fun i ↦ FinPseudoEMetricCat.hom_ext fun x ↦ ?_,
    fun g' hg' ↦ FinPseudoEMetricCat.hom_ext fun x ↦ ?_⟩
  · change (f i₀).hom (ULift.up ⟨(𝟙 n : n ⟶ n).toOrderHom x.down.val⟩) = (f i).hom x
    rw [SimplexCategory.id_toOrderHom, OrderHom.id_coe]
    exact (hcompat_pt i x.down.val).symm
  · have h := congrArg (fun k : finMetricSimplexFunctor.{u}.obj (n, c i₀) ⟶ E ↦
      k.hom (ULift.up ⟨x.down.val⟩)) (hg' i₀)
    change g'.hom ((finMetricSimplexFunctor.{u}.map
        (𝟙 n ×ₘ homOfLE ((le_iSup (fun k ↦ (c k).1) i₀).trans_eq hc.symm))).hom
        (ULift.up ⟨x.down.val⟩)) = gFun x at h
    rw [finMetricSimplexFunctor_map_apply, SimplexCategory.id_toOrderHom] at h
    exact h

end FinMetricSimplices

/-! ## Finite Presheaf Equivalence and Finite Singular Nerve (`Def:FinMetRe`) -/

section FinPresheafAndNerve

/-- Presheaf category of finite uncurried bottomless simplicial fuzzy sets. -/
abbrev FinSFuzPresheafCat : Type (u + 1) := (isFinSFuzPresheafProp.{u}).FullSubcategory

/-- Canonical equivalence `FinSFuzCat ≌ FinSFuzPresheafCat`. -/
@[implicit_reducible]
def finSFuzPresheafEquiv : FinSFuzCat.{u} ≌ FinSFuzPresheafCat.{u} :=
  finSFuzEquivFinSFuzNoBot.{u}.trans finSFuzNoBotEquivPresheaf.{u}

/-- Restricted Yoneda embedding `Δ × (0, 1] ⥤ FinSFuzPresheafCat`. -/
abbrev finYonedaPresheaf : SimplexCategory × NonBot unitInterval ⥤ FinSFuzPresheafCat.{u} :=
  subcatYoneda isFinSFuzPresheafProp.{u} isFinSFuzPresheaf_uliftYoneda.{u}

/-- The restricted nerve `Hom_{FinEPMet}(F(-, -), E)` satisfies `isFinSFuzPresheafProp`
(`Def:FinMetRe`). -/
theorem isFinSFuzPresheaf_restrictedULiftYoneda (E : FinEPMetCat.{u}) :
    isFinSFuzPresheafProp.{u}
      ((Presheaf.restrictedULiftYoneda.{0} finMetricSimplexFunctor.{u}).obj E) := by
  refine ⟨isUSValNoBotProp_restrictedULiftYoneda.{0, 0, u + 1, u} isTotallyConnected_unitInterval
    finMetricSimplexFunctor.{u} finMetricSimplexFunctor_isLevelwiseEpi
    finMetricSimplexFunctor_hasUniqueCoverGluing E, fun n ↦ ?_⟩
  have _instFinE : Finite E.obj.carrier := E.property
  refine ⟨Nat.card (Fin (n.len + 1) → E.obj.carrier) + 1, fun a ↦ ?_⟩
  let toFun : ULift.{0} (finMetricSimplexFunctor.{u}.obj (n, a) ⟶ E) →
      (Fin (n.len + 1) → E.obj.carrier) := fun φ i ↦ φ.down.hom (ULift.up ⟨i⟩)
  have hinj : Function.Injective toFun := fun φ ψ h ↦ by
    apply ULift.down_injective; apply FinPseudoEMetricCat.hom_ext; intro x
    exact congrFun h x.down.val
  have _instFin : Finite (ULift.{0} (finMetricSimplexFunctor.{u}.obj (n, a) ⟶ E)) :=
    Finite.of_injective toFun hinj
  exact ⟨_instFin, Nat.lt_succ_of_le (Nat.card_le_card_of_injective toFun hinj)⟩

/-- Restricted finite singular nerve landing in `FinSFuzPresheafCat` (`Def:FinMetRe`). -/
@[implicit_reducible]
def finSingularNervePresheaf : FinEPMetCat.{u} ⥤ FinSFuzPresheafCat.{u} :=
  restrictedNerveSubcat.{0, 0, u, 0, u + 1} finMetricSimplexFunctor.{u}
    isFinSFuzPresheafProp.{u} isFinSFuzPresheaf_restrictedULiftYoneda

/-- Bottomless finite singular nerve `FinEPMetCat ⥤ FinSFuzNoBotCat` (`Def:FinMetRe`). -/
@[implicit_reducible]
def finSingularNerveNoBot : FinEPMetCat.{u} ⥤ FinSFuzNoBotCat.{u} :=
  finSingularNervePresheaf.{u} ⋙ finSFuzNoBotEquivPresheaf.{u}.inverse

/-- Finite singular nerve `Fin(Sing_{-log}) : FinEPMetCat ⥤ FinSFuzCat` (`Def:FinMetRe`). -/
@[implicit_reducible]
def finSingularNerve : FinEPMetCat.{u} ⥤ FinSFuzCat.{u} :=
  finSingularNervePresheaf.{u} ⋙ finSFuzPresheafEquiv.{u}.inverse

end FinPresheafAndNerve

/-! ## Explicit Finite Quotient Model (`eq:FinMetReQuotient`, `Def:FinMetRe`) -/

section FinMetReQuotientSection

/-- Index `(n, a, s)` for the quotient model of `Fin(MetRe_{-log})(S)`
(`eq:FinMetReQuotient`). -/
abbrev FinMetReIndex (S : FinSFuzCat.{u}) : Type u :=
  Σ (n : ℕ) (a : NonBot unitInterval), S.obj.obj.obj (op (⦋n⦌, a.1))

/-- Summand `ULift (FinMetricSimplex q.1 (negLogScale q.2.1))` (`eq:FinMetReQuotient`). -/
abbrev FinMetReSummand (S : FinSFuzCat.{u}) (q : FinMetReIndex S) : Type u :=
  ULift.{u} (FinMetricSimplex q.1 (negLogScale q.2.1))

/-- Disjoint union `∐_{n, a, s} Fin(Δ^{n, -log(a)})` (`eq:FinMetReQuotient`). -/
abbrev FinMetRePre (S : FinSFuzCat.{u}) : Type u :=
  SigmaPseudoEMetric (FinMetReSummand S)

/-- Generating relation `ι_{m, b, S(f, b ≤ a)(s)}(x) ~ ι_{n, a, s}(F(f, b ≤ a)(x))`
(`EPMetAndMetRe.tex:831-832`). -/
inductive FinMetReRel (S : FinSFuzCat.{u}) : FinMetRePre S → FinMetRePre S → Prop where
  | rel {m n : ℕ} {b a : NonBot unitInterval} (f : ⦋m⦌ ⟶ ⦋n⦌) (hba : b ≤ a)
      (s : S.obj.obj.obj (op (⦋n⦌, a.1))) (x : FinMetricSimplex m (negLogScale b)) :
      FinMetReRel S
        (SigmaPseudoEMetric.mk
          ⟨m, b, S.obj.obj.map (f ×ₘ homOfLE (Subtype.coe_le_coe.mpr hba)).op s⟩ (ULift.up x))
        (SigmaPseudoEMetric.mk ⟨n, a, s⟩ (ULift.up ⟨f.toOrderHom x.val⟩))

/-- Equivalence relation generated by `FinMetReRel S` (`eq:FinMetReQuotient`). -/
def finMetReSetoid (S : FinSFuzCat.{u}) : Setoid (FinMetRePre S) :=
  Relation.EqvGen.setoid (FinMetReRel S)

/-- Explicit quotient space `(∐_{n, a, s} Fin(Δ^{n, -log(a)})) / ~` (`eq:FinMetReQuotient`). -/
abbrev FinMetReQuotient (S : FinSFuzCat.{u}) : Type u :=
  QuotPseudoEMetric (finMetReSetoid S)

/-- Canonical quotient class `[ι_{n, a, s}(x)]` in `FinMetReQuotient S`. -/
def finMetReMk (S : FinSFuzCat.{u}) (n : ℕ) (a : NonBot unitInterval)
    (s : S.obj.obj.obj (op (⦋n⦌, a.1))) (x : FinMetricSimplex n (negLogScale a)) :
    FinMetReQuotient S :=
  QuotPseudoEMetric.mk (finMetReSetoid S) (SigmaPseudoEMetric.mk ⟨n, a, s⟩ (ULift.up x))

theorem finMetReMk_rel (S : FinSFuzCat.{u}) {m n : ℕ} {b a : NonBot unitInterval}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (hba : b ≤ a) (s : S.obj.obj.obj (op (⦋n⦌, a.1)))
    (x : FinMetricSimplex m (negLogScale b)) :
    finMetReMk S m b (S.obj.obj.map (f ×ₘ homOfLE (Subtype.coe_le_coe.mpr hba)).op s) x =
      finMetReMk S n a s ⟨f.toOrderHom x.val⟩ :=
  QuotPseudoEMetric.sound (Relation.EqvGen.rel _ _ (FinMetReRel.rel f hba s x))

theorem finMetReLift_sound {S : FinSFuzCat.{u}} {β : Sort*} (g : FinMetRePre S → β)
    (hg : ∀ {m n : ℕ} {b a : NonBot unitInterval} (f : ⦋m⦌ ⟶ ⦋n⦌) (hba : b ≤ a)
      (s : S.obj.obj.obj (op (⦋n⦌, a.1))) (x : FinMetricSimplex m (negLogScale b)),
      g (SigmaPseudoEMetric.mk
          ⟨m, b, S.obj.obj.map (f ×ₘ homOfLE (Subtype.coe_le_coe.mpr hba)).op s⟩ (ULift.up x)) =
        g (SigmaPseudoEMetric.mk ⟨n, a, s⟩ (ULift.up ⟨f.toOrderHom x.val⟩)))
    {p q : FinMetRePre S} (hpq : (finMetReSetoid S).r p q) : g p = g q := by
  induction hpq with
  | rel _ _ h => cases h with | rel f hba s x => exact hg f hba s x
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Finite set `S([0], l_{S([0], -)})` bounding the cardinality of `FinMetReQuotient S`
(`EPMetAndMetRe.tex:840-846`). -/
abbrev FinMetReCore (S : FinSFuzCat.{u}) : Type u :=
  S.obj.obj.obj (op (⦋0⦌, (finSFuzZeroMinLevel S).1))

/-- Canonical map `S([0], l) → FinMetReQuotient S` sending `s₀ ↦ [ι_{0, l, s₀}(0)]`
(`EPMetAndMetRe.tex:840-846`). -/
def coreToFinMetReQuotient (S : FinSFuzCat.{u}) :
    FinMetReCore S → FinMetReQuotient S :=
  fun s₀ ↦ finMetReMk S 0 (finSFuzZeroMinLevel S) s₀ ⟨0⟩

/-- Every equivalence class in `FinMetReQuotient S` comes from `S([0], l_{S([0], -)})`, proved via
`finSFuzZero_res_bijective` (`EPMetAndMetRe.tex:846-863`). -/
theorem coreToFinMetReQuotient_surjective (S : FinSFuzCat.{u}) :
    Function.Surjective (coreToFinMetReQuotient S) := by
  intro q
  induction q using QuotPseudoEMetric.ind with | h p =>
  induction p using SigmaPseudoEMetric.induction with | h idx x =>
  rcases idx with ⟨n, a, s⟩; rcases x with ⟨⟨i⟩⟩
  let l := finSFuzZeroMinLevel S
  let f : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨fun _ ↦ i, fun _ _ _ ↦ le_rfl⟩
  let s' : S.obj.obj.obj (op (⦋0⦌, a.1)) :=
    S.obj.obj.map (f ×ₘ homOfLE (Subtype.coe_le_coe.mpr (le_refl a))).op s
  have hstep1 : finMetReMk S 0 a s' ⟨0⟩ = finMetReMk S n a s ⟨i⟩ :=
    finMetReMk_rel S f (le_refl a) s ⟨0⟩
  rcases le_total l a with hla | hal
  · let s₀ : FinMetReCore S :=
      S.obj.obj.map (𝟙 ⦋0⦌ ×ₘ homOfLE (Subtype.coe_le_coe.mpr hla)).op s'
    refine ⟨s₀, ?_⟩
    have hstep2 : finMetReMk S 0 l s₀ ⟨0⟩ = finMetReMk S 0 a s' ⟨0⟩ :=
      finMetReMk_rel S (𝟙 ⦋0⦌) hla s' ⟨0⟩
    exact hstep2.trans hstep1
  · obtain ⟨s₀, hs₀⟩ := (finSFuzZero_res_bijective S hal).2 s'
    have hs₀' : S.obj.obj.map (𝟙 ⦋0⦌ ×ₘ homOfLE (Subtype.coe_le_coe.mpr hal)).op s₀ = s' := hs₀
    refine ⟨s₀, ?_⟩
    have hstep2 : finMetReMk S 0 a s' ⟨0⟩ = finMetReMk S 0 l s₀ ⟨0⟩ := by
      rw [← hs₀']
      exact finMetReMk_rel S (𝟙 ⦋0⦌) hal s₀ ⟨0⟩
    exact hstep2.symm.trans hstep1

instance instFiniteFinMetReQuotient (S : FinSFuzCat.{u}) : Finite (FinMetReQuotient S) :=
  let _ : Finite (FinMetReCore S) := (S.property ⦋0⦌).finite_level (finSFuzZeroMinLevel S)
  Finite.of_surjective (coreToFinMetReQuotient S) (coreToFinMetReQuotient_surjective S)

/-- Explicit quotient object `FinMetReQuotient S` in `FinEPMetCat.{u}` (`eq:FinMetReQuotient`). -/
def finMetReQuotientObj (S : FinSFuzCat.{u}) : FinEPMetCat.{u} :=
  FinPseudoEMetricCat.of (FinMetReQuotient S)

/-- Induced morphism `FinMetReQuotient S ⟶ FinMetReQuotient S'` in `FinEPMetCat.{u}`. -/
def finMetReQuotientMap {S S' : FinSFuzCat.{u}} (α : S ⟶ S') :
    finMetReQuotientObj S ⟶ finMetReQuotientObj S' :=
  let pre : NonExpansiveMap (FinMetRePre S) (FinMetReQuotient S') :=
    QuotPseudoEMetric.compMk (finMetReSetoid S')
      (SigmaPseudoEMetric.descMap fun q ↦
        SigmaPseudoEMetric.mkMap (FinMetReSummand S')
          ⟨q.1, q.2.1, α.hom.hom.app (op (⦋q.1⦌, q.2.1.1)) q.2.2⟩)
  FinPseudoEMetricCat.ofHom <| QuotPseudoEMetric.liftMap pre fun _ _ hpq ↦
    finMetReLift_sound pre (fun {m n b a} f hba s x ↦ by
      have hnat : α.hom.hom.app (op (⦋m⦌, b.1))
            (S.obj.obj.map (f ×ₘ homOfLE (Subtype.coe_le_coe.mpr hba)).op s) =
          S'.obj.obj.map (f ×ₘ homOfLE (Subtype.coe_le_coe.mpr hba)).op
            (α.hom.hom.app (op (⦋n⦌, a.1)) s) :=
        ConcreteCategory.congr_hom
          (α.hom.hom.naturality (f ×ₘ homOfLE (Subtype.coe_le_coe.mpr hba)).op) s
      change finMetReMk S' m b (α.hom.hom.app _ (S.obj.obj.map _ s)) x =
        finMetReMk S' n a (α.hom.hom.app _ s) ⟨f.toOrderHom x.val⟩
      rw [hnat]
      exact finMetReMk_rel S' f hba (α.hom.hom.app (op (⦋n⦌, a.1)) s) x) hpq

@[simp]
theorem finMetReQuotientMap_finMetReMk {S S' : FinSFuzCat.{u}} (α : S ⟶ S') (n : ℕ)
    (a : NonBot unitInterval) (s : S.obj.obj.obj (op (⦋n⦌, a.1)))
    (x : FinMetricSimplex n (negLogScale a)) :
    (finMetReQuotientMap α).hom (finMetReMk S n a s x) =
      finMetReMk S' n a (α.hom.hom.app (op (⦋n⦌, a.1)) s) x := rfl

/-- Explicit quotient functor `FinSFuzCat.{u} ⥤ FinEPMetCat.{u}` (`eq:FinMetReQuotient`). -/
def finMetReQuotientFunctor : FinSFuzCat.{u} ⥤ FinEPMetCat.{u} where
  obj := finMetReQuotientObj
  map := finMetReQuotientMap
  map_id S := FinPseudoEMetricCat.hom_ext fun q ↦ by
    induction q using QuotPseudoEMetric.ind with | h p =>
    induction p using SigmaPseudoEMetric.induction with | h i x =>
    rcases i with ⟨n, a, s⟩; cases x with | up x => rfl
  map_comp α β := FinPseudoEMetricCat.hom_ext fun q ↦ by
    induction q using QuotPseudoEMetric.ind with | h p =>
    induction p using SigmaPseudoEMetric.induction with | h i x =>
    rcases i with ⟨n, a, s⟩; cases x with | up x => rfl

end FinMetReQuotientSection

/-! ## Finite Metric Realization Left Kan Extension and Adjunction (`Def:FinMetRe`) -/

section FinMetricRealizationSection

/-- Extract the element `S(X.left)` represented by
`X : CostructuredArrow finYonedaPresheaf (finSFuzPresheafEquiv.functor.obj S)`. -/
def costructuredArrowSec {S : FinSFuzCat.{u}}
    (X : CostructuredArrow finYonedaPresheaf.{u} (finSFuzPresheafEquiv.{u}.functor.obj S)) :
    S.obj.obj.obj (op (⦋X.left.1.len⦌, X.left.2.1)) :=
  let Q := finSFuzPresheafEquiv.{u}.functor.obj S
  let φ : uliftYoneda.{u}.obj X.left ⟶ Q.obj := X.hom.hom
  show Q.obj.obj (op X.left) from uliftYonedaEquiv.{u} φ

/-- Component map `F(X.left) ⟶ FinMetReQuotient S` for `finMetReBaseCocone`. -/
def finMetReBaseCoconeApp (S : FinSFuzCat.{u})
    (X : CostructuredArrow finYonedaPresheaf.{u} (finSFuzPresheafEquiv.{u}.functor.obj S)) :
    finMetricSimplexFunctorToEPMet.{u}.obj X.left ⟶ (finMetReQuotientObj S).obj :=
  PseudoEMetricCat.ofHom
    { toFun := fun (x : ULift.{u} (FinMetricSimplex X.left.1.len (negLogScale X.left.2))) ↦
        finMetReMk S X.left.1.len X.left.2 (costructuredArrowSec X) x.down
      lipschitzWith_one' := fun x y ↦ by
        rw [ENNReal.coe_one, one_mul]
        refine (QuotPseudoEMetric.edist_mk_le _ _ _).trans_eq ?_
        rw [sigmaPseudoEMetric_edist_same, ULift.edist_up_up] }

/-- Explicit colimit cocone in `EPMetCat` for the finite realization diagram at
`finSFuzPresheafEquiv.functor.obj S` (`Def:FinMetRe`). -/
def finMetReBaseCocone (S : FinSFuzCat.{u}) :
    Cocone (CostructuredArrow.proj finYonedaPresheaf.{u} (finSFuzPresheafEquiv.{u}.functor.obj S) ⋙
      finMetricSimplexFunctorToEPMet.{u}) where
  pt := (finMetReQuotientObj S).obj
  ι :=
    { app := finMetReBaseCoconeApp S
      naturality := fun {X Y} φ ↦ PseudoEMetricCat.hom_ext fun x ↦ by
        have hw := congrArg InducedCategory.Hom.hom (CostructuredArrow.w φ)
        change uliftYoneda.{u}.map φ.left ≫ Y.hom.hom = X.hom.hom at hw
        have hs : (finSFuzPresheafEquiv.{u}.functor.obj S).obj.map φ.left.op
            (costructuredArrowSec Y) = costructuredArrowSec X := by
          dsimp [costructuredArrowSec]; rw [← hw]
          exact uliftYonedaEquiv_naturality.{u} Y.hom.hom φ.left.op
        have hφ : φ.left = φ.left.1 ×ₘ homOfLE (leOfHom φ.left.2) :=
          Prod.hom_ext rfl (Subsingleton.elim _ _)
        have hmap : (finSFuzPresheafEquiv.{u}.functor.obj S).obj.map φ.left.op
              (costructuredArrowSec Y) =
            S.obj.obj.map (φ.left.1 ×ₘ homOfLE (Subtype.coe_le_coe.mpr (leOfHom φ.left.2))).op
              (costructuredArrowSec Y) := by
          rw [hφ]
          exact ConcreteCategory.congr_hom
            (usvalEquivUSValNoBot_functor_obj_map unitInterval S.obj φ.left.1 (leOfHom φ.left.2))
            (costructuredArrowSec Y)
        change finMetReMk S Y.left.1.len Y.left.2 (costructuredArrowSec Y)
            ⟨φ.left.1.toOrderHom x.down.val⟩ =
          finMetReMk S X.left.1.len X.left.2 (costructuredArrowSec X) x.down
        rw [← hs, hmap]
        exact (finMetReMk_rel S φ.left.1 (leOfHom φ.left.2) (costructuredArrowSec Y) x.down).symm }

/-- `finMetReBaseCocone S` is a colimit cocone in `EPMetCat` (`Def:FinMetRe`). -/
def isColimitFinMetReBaseCocone (S : FinSFuzCat.{u}) :
    IsColimit (finMetReBaseCocone.{u} S) :=
  let Q := finSFuzPresheafEquiv.{u}.functor.obj S
  let mkCA : ∀ {n : ℕ} {a : NonBot unitInterval},
      S.obj.obj.obj (op (⦋n⦌, a.1)) → CostructuredArrow finYonedaPresheaf.{u} Q :=
    fun {n a} s ↦
      let sQ : Q.obj.obj (op (⦋n⦌, a)) := s
      CostructuredArrow.mk (ObjectProperty.homMk (uliftYonedaEquiv.{u}.symm sQ))
  { desc := fun t ↦
      let pre : NonExpansiveMap (FinMetRePre S) t.pt := SigmaPseudoEMetric.descMap fun q ↦
        { toFun := fun (x : FinMetReSummand S q) ↦ (t.ι.app (mkCA q.2.2)).hom x
          lipschitzWith_one' := fun x y ↦ (t.ι.app (mkCA q.2.2)).hom.lipschitzWith x y }
      PseudoEMetricCat.ofHom <| QuotPseudoEMetric.liftMap pre fun _ _ hpq ↦
        finMetReLift_sound pre (fun {m n b a} f hba s x ↦ by
          let s' := S.obj.obj.map (f ×ₘ homOfLE (Subtype.coe_le_coe.mpr hba)).op s
          have hQ : Q.obj.map (f ×ₘ homOfLE hba).op s = s' :=
            ConcreteCategory.congr_hom
              (usvalEquivUSValNoBot_functor_obj_map unitInterval S.obj f hba) s
          let sQ : Q.obj.obj (op (⦋n⦌, a)) := s
          let φ : mkCA s' ⟶ mkCA s :=
            CostructuredArrow.homMk (f ×ₘ homOfLE hba) (ObjectProperty.hom_ext _ (by
              dsimp [mkCA, finYonedaPresheaf]
              have hu := uliftYonedaEquiv_symm_naturality_left (f ×ₘ homOfLE hba) Q.obj sQ
              simpa [sQ, hQ] using hu))
          have hw := t.w φ
          have hx := ConcreteCategory.congr_hom hw (ULift.up x)
          dsimp [pre, mkCA] at hx ⊢
          exact hx.symm) hpq
    fac := fun t X ↦ PseudoEMetricCat.hom_ext fun x ↦ by
      let Y := mkCA (costructuredArrowSec X)
      let φ : X ⟶ Y := CostructuredArrow.homMk (𝟙 X.left.1 ×ₘ 𝟙 X.left.2)
        (ObjectProperty.hom_ext _ (by
          dsimp [Y, mkCA, finYonedaPresheaf, costructuredArrowSec]
          rw [Equiv.symm_apply_apply,
            show 𝟙 X.left.1 ×ₘ 𝟙 X.left.2 = 𝟙 X.left from rfl,
            uliftYoneda.map_id, Category.id_comp]))
      have hw := ConcreteCategory.congr_hom (t.w φ) x
      change (t.ι.app Y) ((finMetricSimplexFunctor.{u}.map (𝟙 X.left.1 ×ₘ 𝟙 X.left.2)).hom x) =
        t.ι.app X x at hw
      have hmap : (finMetricSimplexFunctor.{u}.map (𝟙 X.left.1 ×ₘ 𝟙 X.left.2)).hom x =
          ULift.up x.down := by
        apply ULift.down_injective; apply FinMetricSimplex.ext
        change (𝟙 X.left.1 : X.left.1 ⟶ X.left.1).toOrderHom x.down.val = x.down.val
        rw [SimplexCategory.id_toOrderHom]; rfl
      change (t.ι.app Y) (ULift.up x.down) = t.ι.app X x
      rwa [hmap] at hw
    uniq := fun t m hm ↦ PseudoEMetricCat.hom_ext fun q ↦ by
      induction q using QuotPseudoEMetric.ind with | h p =>
      induction p using SigmaPseudoEMetric.induction with | h idx x =>
      rcases idx with ⟨n, a, s⟩; rcases x with ⟨x⟩
      have hmX := ConcreteCategory.congr_hom (hm (mkCA s)) (ULift.up x)
      have hsec : costructuredArrowSec (mkCA s) = s := by
        dsimp [costructuredArrowSec, mkCA]
        let sQ : Q.obj.obj (op (⦋n⦌, a)) := s
        exact Equiv.apply_symm_apply uliftYonedaEquiv.{u} sQ
      change m (finMetReMk S n a (costructuredArrowSec (mkCA s)) x) = _ at hmX
      rw [hsec] at hmX
      exact hmX }

/-- Lifted colimit cocone in `FinEPMetCat` for `finSFuzPresheafEquiv.functor.obj S` whose point is
literally `finMetReQuotientObj S`. -/
def finMetReBaseLiftedCocone (S : FinSFuzCat.{u}) :
    Cocone (CostructuredArrow.proj finYonedaPresheaf.{u}
      (finSFuzPresheafEquiv.{u}.functor.obj S) ⋙ finMetricSimplexFunctor.{u}) :=
  liftCoconeFullSubcategory finitePseudoEMetricProp.{u}
    (CostructuredArrow.proj finYonedaPresheaf.{u} (finSFuzPresheafEquiv.{u}.functor.obj S) ⋙
      finMetricSimplexFunctor.{u})
    (finMetReBaseCocone.{u} S)
    (show finitePseudoEMetricProp.{u} (finMetReBaseCocone.{u} S).pt from
      (finMetReQuotientObj S).property)

/-- `finMetReBaseLiftedCocone S` is a colimit cocone in `FinEPMetCat` (`Def:FinMetRe`). -/
def isColimitFinMetReBaseLiftedCocone (S : FinSFuzCat.{u}) :
    IsColimit (finMetReBaseLiftedCocone.{u} S) :=
  isColimitLiftCoconeFullSubcategory finitePseudoEMetricProp.{u}
    (CostructuredArrow.proj finYonedaPresheaf.{u} (finSFuzPresheafEquiv.{u}.functor.obj S) ⋙
      finMetricSimplexFunctor.{u})
    (isColimitFinMetReBaseCocone.{u} S)
    (show finitePseudoEMetricProp.{u} (finMetReBaseCocone.{u} S).pt from
      (finMetReQuotientObj S).property)

/-- Diagram isomorphism transporting the finite realization diagram at `P` to
`finSFuzPresheafEquiv.functor.obj (finSFuzPresheafEquiv.inverse.obj P)`. -/
def finMetReDiagIso (P : FinSFuzPresheafCat.{u}) :
    CostructuredArrow.proj finYonedaPresheaf.{u} P ⋙ finMetricSimplexFunctorToEPMet.{u} ≅
      (CostructuredArrow.mapIso (finSFuzPresheafEquiv.{u}.counitIso.app P)).symm.functor ⋙
        CostructuredArrow.proj finYonedaPresheaf.{u}
          (finSFuzPresheafEquiv.{u}.functor.obj (finSFuzPresheafEquiv.{u}.inverse.obj P)) ⋙
          finMetricSimplexFunctorToEPMet.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by dsimp; simp)

/-- Explicit colimit cocone in `EPMetCat` for any `P : FinSFuzPresheafCat` obtained by transporting
`finMetReBaseCocone (finSFuzPresheafEquiv.inverse.obj P)` along `counitIso.app P`. -/
def finMetReCocone (P : FinSFuzPresheafCat.{u}) :
    Cocone (CostructuredArrow.proj finYonedaPresheaf.{u} P ⋙
      finMetricSimplexFunctorToEPMet.{u}) :=
  (Cocone.precompose (finMetReDiagIso.{u} P).hom).obj
    ((finMetReBaseCocone.{u} (finSFuzPresheafEquiv.{u}.inverse.obj P)).whisker
      (CostructuredArrow.mapIso (finSFuzPresheafEquiv.{u}.counitIso.app P)).symm.functor)

/-- `finMetReCocone P` is a colimit cocone in `EPMetCat` (`Def:FinMetRe`). -/
def isColimitFinMetReCocone (P : FinSFuzPresheafCat.{u}) :
    IsColimit (finMetReCocone.{u} P) :=
  let S := finSFuzPresheafEquiv.{u}.inverse.obj P
  let eqCA := (CostructuredArrow.mapIso (finSFuzPresheafEquiv.{u}.counitIso.app P)).symm
  (IsColimit.precomposeHomEquiv (finMetReDiagIso.{u} P)
    ((finMetReBaseCocone.{u} S).whisker eqCA.functor)).symm
    ((isColimitFinMetReBaseCocone.{u} S).whiskerEquivalence eqCA)

/-- `FinEPMetCat` creates every pointwise Kan extension colimit over `finYonedaPresheaf`,
bypassing the lack of global cocompleteness (`Def:FinMetRe`). -/
@[implicit_reducible]
def createsColimitFinMetReDiagram (P : FinSFuzPresheafCat.{u}) :
    CreatesColimit (CostructuredArrow.proj finYonedaPresheaf.{u} P ⋙ finMetricSimplexFunctor.{u})
      finitePseudoEMetricProp.{u}.ι :=
  createsColimitFullSubcategoryInclusion'
    (CostructuredArrow.proj finYonedaPresheaf.{u} P ⋙ finMetricSimplexFunctor.{u})
    (isColimitFinMetReCocone.{u} P)
    (show finitePseudoEMetricProp.{u} (finMetReCocone.{u} P).pt from
      (finMetReQuotientObj (finSFuzPresheafEquiv.{u}.inverse.obj P)).property)

theorem hasPointwiseLeftKanExtension_finYonedaPresheaf :
    finYonedaPresheaf.{u}.HasPointwiseLeftKanExtension finMetricSimplexFunctor.{u} :=
  fun P ↦
    let _ := createsColimitFinMetReDiagram.{u} P
    let _ : HasColimit ((CostructuredArrow.proj finYonedaPresheaf.{u} P ⋙
        finMetricSimplexFunctor.{u}) ⋙ finitePseudoEMetricProp.{u}.ι) :=
      HasColimit.mk ⟨_, isColimitFinMetReCocone.{u} P⟩
    hasColimit_of_created
      (CostructuredArrow.proj finYonedaPresheaf.{u} P ⋙ finMetricSimplexFunctor.{u})
      finitePseudoEMetricProp.{u}.ι

attribute [local instance] hasPointwiseLeftKanExtension_finYonedaPresheaf

/-- Presheaf-level left Kan extension `FinSFuzPresheafCat ⥤ FinEPMetCat` (`Def:FinMetRe`). -/
abbrev finMetricRealizationPresheaf : FinSFuzPresheafCat.{u} ⥤ FinEPMetCat.{u} :=
  finYonedaPresheaf.{u}.pointwiseLeftKanExtension finMetricSimplexFunctor.{u}

/-- Presheaf-level adjunction `finMetricRealizationPresheaf ⊣ finSingularNervePresheaf`
(`Def:FinMetRe`). -/
def finMetricRealizationPresheafAdj :
    finMetricRealizationPresheaf.{u} ⊣ finSingularNervePresheaf.{u} :=
  kanExtYonedaSubcatAdjunction.{0, 0, u, 0, u + 1} finMetricSimplexFunctor.{u}
    isFinSFuzPresheafProp.{u} isFinSFuzPresheaf_uliftYoneda.{u}
    isFinSFuzPresheaf_restrictedULiftYoneda.{u}

/-- Finite metric realization `Fin(MetRe_{-log}) : FinSFuzCat ⥤ FinEPMetCat` (`Def:FinMetRe`). -/
@[implicit_reducible]
def finMetricRealization : FinSFuzCat.{u} ⥤ FinEPMetCat.{u} :=
  finSFuzPresheafEquiv.{u}.functor ⋙ finMetricRealizationPresheaf.{u}

/-- Adjunction `Fin(MetRe_{-log}) ⊣ Fin(Sing_{-log})` (`Def:FinMetRe`). -/
def finMetricRealizationAdj : finMetricRealization.{u} ⊣ finSingularNerve.{u} :=
  finSFuzPresheafEquiv.{u}.toAdjunction.comp finMetricRealizationPresheafAdj.{u}

/-- Unit natural transformation `F ⟶ finYoneda ⋙ finMetricRealization` (`Def:FinMetRe`). -/
def finMetricRealizationUnit :
    finMetricSimplexFunctor.{u} ⟶ finYoneda.{u} ⋙ finMetricRealization.{u} :=
  let y₀ := finYonedaPresheaf.{u}
  let e := finSFuzPresheafEquiv.{u}
  let L₀ := finMetricRealizationPresheaf.{u}
  y₀.pointwiseLeftKanExtensionUnit finMetricSimplexFunctor.{u} ≫
    Functor.whiskerRight
      (y₀.rightUnitor.inv ≫ Functor.whiskerLeft y₀ e.counitIso.inv ≫
        (Functor.associator y₀ e.inverse e.functor).inv) L₀ ≫
    (Functor.associator (y₀ ⋙ e.inverse) e.functor L₀).hom

/-- `finMetricRealization` is a genuine left Kan extension of `finMetricSimplexFunctor` along
`finYoneda` (`Def:FinMetRe`). -/
theorem finMetricRealization_isLeftKanExtension :
    finMetricRealization.{u}.IsLeftKanExtension finMetricRealizationUnit.{u} := by
  let y₀ := finYonedaPresheaf.{u}
  let e := finSFuzPresheafEquiv.{u}
  let L₀ := finMetricRealizationPresheaf.{u}
  let iso : 𝟭 (SimplexCategory × NonBot unitInterval) ⋙ y₀ ≅ finYoneda.{u} ⋙ e.functor :=
    (Functor.leftUnitor y₀).trans ((Functor.rightUnitor y₀).symm.trans
      ((Functor.isoWhiskerLeft y₀ e.counitIso.symm).trans
        (Functor.associator y₀ e.inverse e.functor).symm))
  have hunit : finMetricRealizationUnit.{u} =
      (Functor.leftUnitor finMetricSimplexFunctor.{u}).symm.hom ≫
        Functor.whiskerLeft (𝟭 _) (y₀.pointwiseLeftKanExtensionUnit finMetricSimplexFunctor.{u}) ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight iso.hom L₀ ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft finYoneda.{u} (Iso.refl _).hom := by
    ext p
    simp only [finMetricRealizationUnit, iso, y₀, e, L₀, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_inv_app,
      Functor.associator_hom_app, Functor.leftUnitor_hom_app, Functor.leftUnitor_inv_app,
      Functor.rightUnitor_inv_app, Functor.id_obj, Functor.comp_obj, Iso.symm_hom,
      Iso.trans_hom, Iso.refl_hom, NatTrans.id_app, Functor.isoWhiskerLeft_hom,
      Category.id_comp, Category.comp_id]
  exact (Functor.isLeftKanExtension_iff_precomp_equivalence
    finMetricRealizationUnit.{u} (y₀.pointwiseLeftKanExtensionUnit finMetricSimplexFunctor.{u})
    (G := 𝟭 (SimplexCategory × NonBot unitInterval)) (G' := e.functor)
    iso (Functor.leftUnitor finMetricSimplexFunctor.{u}).symm
    (Iso.refl (e.functor ⋙ L₀)) hunit).mp inferInstance

/-- Componentwise isomorphism `finMetricRealization.obj S ≅ finMetReQuotientObj S`
(`eq:FinMetReQuotient`). -/
def finMetricRealizationObjIso (S : FinSFuzCat.{u}) :
    finMetricRealization.{u}.obj S ≅ finMetReQuotientObj S :=
  (colimit.isColimit (CostructuredArrow.proj finYonedaPresheaf.{u}
      (finSFuzPresheafEquiv.{u}.functor.obj S) ⋙
        finMetricSimplexFunctor.{u})).coconePointUniqueUpToIso
    (isColimitFinMetReBaseLiftedCocone.{u} S)

/-- `eq:FinMetReQuotient`, `Def:FinMetRe`: natural isomorphism between finite metric realization
and the explicit finite quotient functor `finMetReQuotientFunctor`. -/
def finMetricRealizationNatIsoQuotient :
    finMetricRealization.{u} ≅ finMetReQuotientFunctor.{u} :=
  NatIso.ofComponents finMetricRealizationObjIso fun {S S'} α ↦ by
    dsimp only [finMetricRealization, finMetricRealizationPresheaf, finMetReQuotientFunctor]
    refine colimit.hom_ext fun X ↦ ?_
    let D := CostructuredArrow.proj finYonedaPresheaf.{u}
      (finSFuzPresheafEquiv.{u}.functor.obj S) ⋙ finMetricSimplexFunctor.{u}
    let D' := CostructuredArrow.proj finYonedaPresheaf.{u}
      (finSFuzPresheafEquiv.{u}.functor.obj S') ⋙ finMetricSimplexFunctor.{u}
    let β := finSFuzPresheafEquiv.{u}.functor.map α
    have h1 : colimit.ι D X ≫ (finMetricRealizationObjIso.{u} S).hom =
        (finMetReBaseLiftedCocone.{u} S).ι.app X :=
      IsColimit.comp_coconePointUniqueUpToIso_hom
        (colimit.isColimit D) (isColimitFinMetReBaseLiftedCocone.{u} S) X
    have h2 : colimit.ι D' ((CostructuredArrow.map β).obj X) ≫
        (finMetricRealizationObjIso.{u} S').hom =
        (finMetReBaseLiftedCocone.{u} S').ι.app ((CostructuredArrow.map β).obj X) :=
      IsColimit.comp_coconePointUniqueUpToIso_hom
        (colimit.isColimit D') (isColimitFinMetReBaseLiftedCocone.{u} S')
        ((CostructuredArrow.map β).obj X)
    have hmap : colimit.ι D X ≫
        (finYonedaPresheaf.{u}.pointwiseLeftKanExtension finMetricSimplexFunctor.{u}).map β =
        colimit.ι D' ((CostructuredArrow.map β).obj X) := by
      rw [Functor.pointwiseLeftKanExtension_map]
      exact colimit.ι_desc _ X
    have hL : colimit.ι D X ≫
        ((finYonedaPresheaf.{u}.pointwiseLeftKanExtension finMetricSimplexFunctor.{u}).map β ≫
          (finMetricRealizationObjIso.{u} S').hom) =
        (finMetReBaseLiftedCocone.{u} S').ι.app ((CostructuredArrow.map β).obj X) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (finMetricRealizationObjIso.{u} S').hom) hmap).trans h2)
    have hR : colimit.ι D X ≫
        ((finMetricRealizationObjIso.{u} S).hom ≫ finMetReQuotientMap α) =
        (finMetReBaseLiftedCocone.{u} S).ι.app X ≫ finMetReQuotientMap α :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ finMetReQuotientMap α) h1)
    change colimit.ι D X ≫
        ((finYonedaPresheaf.{u}.pointwiseLeftKanExtension finMetricSimplexFunctor.{u}).map β ≫
          (finMetricRealizationObjIso.{u} S').hom) =
      colimit.ι D X ≫ ((finMetricRealizationObjIso.{u} S).hom ≫ finMetReQuotientMap α)
    rw [hL, hR]
    refine FinPseudoEMetricCat.hom_ext fun x ↦ ?_
    change finMetReMk S' X.left.1.len X.left.2
        (costructuredArrowSec ((CostructuredArrow.map β).obj X)) x.down =
      (finMetReQuotientMap α).hom
        (finMetReMk S X.left.1.len X.left.2 (costructuredArrowSec X) x.down)
    have hsec : costructuredArrowSec ((CostructuredArrow.map β).obj X) =
        α.hom.hom.app (op (⦋X.left.1.len⦌, X.left.2.1)) (costructuredArrowSec X) := by
      dsimp [costructuredArrowSec]
      exact uliftYonedaEquiv_comp (X.hom.hom : uliftYoneda.{u}.obj X.left ⟶ _) β.hom
    rw [hsec, finMetReQuotientMap_finMetReMk]

/-- Explicit isomorphism `finMetricRealization.obj S ≅ finMetReQuotientObj S`
(`eq:FinMetReQuotient`). -/
def finMetricRealizationIsoQuotient (S : FinSFuzCat.{u}) :
    finMetricRealization.{u}.obj S ≅ finMetReQuotientObj S :=
  finMetricRealizationNatIsoQuotient.{u}.app S

end FinMetricRealizationSection

end

end Papers.arxiv_2603_03375
