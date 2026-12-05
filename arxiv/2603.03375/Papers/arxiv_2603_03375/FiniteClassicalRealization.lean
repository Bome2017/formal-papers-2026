module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Wegmann, "The Theory behind UMAP?",
   arXiv:2603.03375 (v1), https://arxiv.org/abs/2603.03375v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03375.FiniteRealization

/-!
# Finite Classical Realization and Finite Classical Singular Nerve (Section 4.5, Part 3)

Formalizes the final three results of Section 4.5 (`Sec:FinMetRe`) of David Wegmann, *"The Theory
behind UMAP?"* (`arXiv:2603.03375v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `finClassicalMetricRealization`, `FinCMetReQuotient`, `finMetReQuotientToClassicalObjIso`,
  `finCMetReQuotientFunctor`, `finClassicalMetricRealizationNatIsoQuotient`: finite classical
  metric realization `Fin(CMetRe_{-log})` and explicit finite quotient isomorphism.
* `finClassicalSingularNerve`, `finClassicalMetricRealizationAdj`, `lipClassicalFuzzySet`,
  `finCSingObjIso`, `finCSing_map_apply`, `finClassicalSingularNerve_map_apply`: finite classical
  singular nerve `Fin(CSing_{-log})`, adjunction, and Lipschitz membership `exp(-‖σ‖)`.
* `FiniteDistPair`, `finCSingOneSkeletonEquiv`, `finCSingOneSkeleton_strength`,
  `finCSingOneSkeleton_symm_strength`: 1-skeleton finite-distance pair bijection and `exp(-edist)`
  membership strength.

## Source correspondence

* Unlabelled finite classical quotient proposition (`sections/EPMetAndMetRe.tex:936–946`)
* `Prop:CSing` (finite classical singular nerve, `sections/EPMetAndMetRe.tex:948–971`)
* `Rem:OneSkeleton` (`sections/EPMetAndMetRe.tex:975–979`)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03375

open CategoryTheory CategoryTheory.Limits Metric Opposite
open scoped CategoryTheory.Prod ENNReal NNReal Simplicial

universe u v

noncomputable section

/-- Local instance witnessing `0 ≤ (1 : ℝ)` for `Set.Icc` complete-lattice instances on
`unitInterval`. -/
local instance instFactZeroLeOneFiniteClassicalRealization : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

private lemma finMetricSimplex_id_map {n : ℕ} {a : ℝ≥0} (x : FinMetricSimplex n a) :
    (⟨(𝟙 ⦋n⦌ : ⦋n⦌ ⟶ ⦋n⦌).toOrderHom x.val⟩ : FinMetricSimplex n a) = x := by
  apply FinMetricSimplex.ext
  rw [SimplexCategory.id_toOrderHom]; rfl

private theorem mSectionGet_mSectionMap_fin {L : Type u} [PartialOrder L] [OrderBot L]
    {X Y : CValCat.{u, v} L} (f : X ⟶ Y) {a : L} (ha : a ≠ ⊥) (s : MSection X a) :
    mSectionGet ha (mSectionMap f a s) = f (mSectionGet ha s) := by
  cases s with
  | bot h => exact False.elim (ha h)
  | elem _ _ _ => rfl

/-- `-log(exp(-c)) = c` for `c : ℝ≥0`. -/
theorem negLogScale_expNeg (c : ℝ≥0) :
    negLogScale (expNegNonBotFunctor.obj (nonBotENNRealDualEquivNNReal.symm c)) = c := by
  rw [negLogScale_eq_norm]
  have h : negLogNonBotFunctor.obj
      (expNegNonBotFunctor.obj (nonBotENNRealDualEquivNNReal.symm c)) =
      nonBotENNRealDualEquivNNReal.symm c :=
    localeIsoMapNonBot_apply_symm negLogDualLocaleIso (nonBotENNRealDualEquivNNReal.symm c)
  rw [h, nonBotENNRealDualEquivNNReal.apply_symm_apply]

/-- `exp(-(-log(a))) = a` for `a : NonBot unitInterval`. -/
theorem expNeg_negLogScale (a : NonBot unitInterval) :
    expNegNonBotFunctor.obj (nonBotENNRealDualEquivNNReal.symm (negLogScale a)) = a := by
  rw [negLogScale_eq_norm, nonBotENNRealDualEquivNNReal.symm_apply_apply]
  exact localeIsoMapNonBot_symm_apply negLogDualLocaleIso a

/-- Strict antitonicity of `negLogScale` on `NonBot unitInterval`. -/
theorem negLogScale_strictAnti {a b : NonBot unitInterval} (hab : a < b) :
    negLogScale b < negLogScale a := by
  have ha_pos : 0 < (a.1 : ℝ) :=
    lt_of_le_of_ne a.1.2.1 fun h ↦ a.2 (Subtype.ext h.symm)
  exact NNReal.coe_lt_coe.mp (neg_lt_neg (Real.log_lt_log ha_pos (Subtype.coe_lt_coe.mpr hab)))

/-! ## Finite Classical Metric Realization (`Fin(CMetRe_{-log})`) -/

section FinClassicalMetricRealizationSection

/-- Classical variant of McInnes et al.'s finite realization
`Fin(CMetRe_{-log}) := Fin(MetRe_{-log}) ∘ Fin(SM) : SimpFinCFuzCat ⥤ FinEPMetCat`
(`Sec:FinMetRe`). -/
@[implicit_reducible]
def finClassicalMetricRealization : SimpFinCFuzCat.{u} ⥤ FinEPMetCat.{u} :=
  finSMFunctor.{u} ⋙ finMetricRealization.{u}

/-- Consistency of `negLogScale` on `X.val s` with `spivakSimplexScale s`. -/
theorem negLogScale_val_eq_spivakSimplexScale {X : CFuzCat.{u}} (s : X.carrier) :
    negLogScale (X.val s) = spivakSimplexScale s := rfl

/-- Index `(n, s)` ranging over all `n`-simplices `s ∈ S_n` of a simplicial finite classical
fuzzy set `S` (`Sec:FinMetRe`). -/
abbrev FinCMetReIndex (S : SimpFinCFuzCat.{u}) : Type u :=
  Σ n : ℕ, (S.obj (op ⦋n⦌)).obj.carrier

/-- Finite metric simplex summand `Fin(Δ^{n, -log(μ_{S_n}(s))})` for `q = ⟨n, s⟩`
(`Sec:FinMetRe`). -/
abbrev FinCMetReSummand (S : SimpFinCFuzCat.{u}) (q : FinCMetReIndex S) : Type u :=
  ULift.{u} (FinMetricSimplex q.1 (negLogScale ((S.obj (op ⦋q.1⦌)).obj.val q.2)))

/-- Disjoint union `∐_{s ∈ S} Fin(Δ^{n, -log(μ_{S_n}(s))})` prior to quotienting
(`Sec:FinMetRe`). -/
abbrev FinCMetRePre (S : SimpFinCFuzCat.{u}) : Type u :=
  SigmaPseudoEMetric (FinCMetReSummand S)

/-- Generating relation `ι_{S(f)(s)}(i) ~_F ι_s(F(f)(i))` (`Sec:FinMetRe`). -/
inductive FinCMetReRel (S : SimpFinCFuzCat.{u}) :
    FinCMetRePre S → FinCMetRePre S → Prop where
  | rel {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : (S.obj (op ⦋n⦌)).obj.carrier)
      (x : FinMetricSimplex m (negLogScale ((S.obj (op ⦋m⦌)).obj.val ((S.map f.op).hom s)))) :
      FinCMetReRel S
        (SigmaPseudoEMetric.mk ⟨m, (S.map f.op).hom s⟩ (ULift.up x))
        (SigmaPseudoEMetric.mk ⟨n, s⟩ (ULift.up ⟨f.toOrderHom x.val⟩))

/-- Equivalence relation `~_F` generated by `FinCMetReRel S` (`Sec:FinMetRe`). -/
def finCMetReSetoid (S : SimpFinCFuzCat.{u}) : Setoid (FinCMetRePre S) :=
  Relation.EqvGen.setoid (FinCMetReRel S)

/-- Explicit quotient space `(∐_{s ∈ S} Fin(Δ^{n, -log(μ_{S_n}(s))})) / ~_F`
(`Sec:FinMetRe`). -/
abbrev FinCMetReQuotient (S : SimpFinCFuzCat.{u}) : Type u :=
  QuotPseudoEMetric (finCMetReSetoid S)

/-- Ambient `EPMetCat` object `(∐_{s ∈ S} Fin(Δ^{n, -log(μ_{S_n}(s))})) / ~_F`. -/
def finCMetReQuotientEPMetObj (S : SimpFinCFuzCat.{u}) : EPMetCat.{u} :=
  PseudoEMetricCat.of (FinCMetReQuotient S)

/-- Canonical class `[ι_s(x)]` in `FinCMetReQuotient S` (`Sec:FinMetRe`). -/
def finCMetReMk (S : SimpFinCFuzCat.{u}) (n : ℕ) (s : (S.obj (op ⦋n⦌)).obj.carrier)
    (x : FinMetricSimplex n (negLogScale ((S.obj (op ⦋n⦌)).obj.val s))) :
    FinCMetReQuotient S :=
  QuotPseudoEMetric.mk (finCMetReSetoid S) (SigmaPseudoEMetric.mk ⟨n, s⟩ (ULift.up x))

private theorem finCMetReMk_congr {S : SimpFinCFuzCat.{u}} {n : ℕ}
    {s t : (S.obj (op ⦋n⦌)).obj.carrier} (hst : s = t) (i : Fin (n + 1)) :
    finCMetReMk S n s ⟨i⟩ = finCMetReMk S n t ⟨i⟩ := by
  subst hst; rfl

/-- Generating relation in `FinCMetReQuotient S`: `[ι_{S(f)(s)}(x)] = [ι_s(F(f)(x))]`. -/
theorem finCMetReMk_rel (S : SimpFinCFuzCat.{u}) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (s : (S.obj (op ⦋n⦌)).obj.carrier)
    (x : FinMetricSimplex m (negLogScale ((S.obj (op ⦋m⦌)).obj.val ((S.map f.op).hom s)))) :
    finCMetReMk S m ((S.map f.op).hom s) x = finCMetReMk S n s ⟨f.toOrderHom x.val⟩ :=
  QuotPseudoEMetric.sound (Relation.EqvGen.rel _ _ (FinCMetReRel.rel f s x))

/-- Soundness principle for functions out of `FinCMetRePre S` respecting `FinCMetReRel S`. -/
theorem finCMetReLift_sound {S : SimpFinCFuzCat.{u}} {β : Sort*} (g : FinCMetRePre S → β)
    (hg : ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : (S.obj (op ⦋n⦌)).obj.carrier)
      (x : FinMetricSimplex m (negLogScale ((S.obj (op ⦋m⦌)).obj.val ((S.map f.op).hom s)))),
      g (SigmaPseudoEMetric.mk ⟨m, (S.map f.op).hom s⟩ (ULift.up x)) =
        g (SigmaPseudoEMetric.mk ⟨n, s⟩ (ULift.up ⟨f.toOrderHom x.val⟩)))
    {p q : FinCMetRePre S} (hpq : (finCMetReSetoid S).r p q) : g p = g q := by
  induction hpq with
  | rel _ _ h => cases h with | rel f s x => exact hg f s x
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem finSM_map_elem (S : SimpFinCFuzCat.{u}) {m n : ℕ} {b a : NonBot unitInterval}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (hba : b ≤ a) (s : (S.obj (op ⦋n⦌)).obj.carrier)
    (hs : a.1 ≤ ((S.obj (op ⦋n⦌)).obj.val s).1) :
    (finSMFunctor.{u}.obj S).obj.obj.map (f ×ₘ homOfLE (Subtype.coe_le_coe.mpr hba)).op
        (MSection.elem a.2 s hs) =
      MSection.elem b.2 ((S.map f.op).hom s)
        (((Subtype.coe_le_coe.mpr hba).trans hs).trans ((S.map f.op).hom.val_le' s)) :=
  smFunctor_obj_map_elem isTotallyConnected_unitInterval (simpFinCFuzInclusion.obj S) f
    (Subtype.coe_le_coe.mpr hba) a.2 b.2 s hs

/-- Forward quotient comparison map
`FinMetReQuotient (Fin(SM)(S)) ⟶ FinCMetReQuotient S` (`Sec:FinMetRe`). -/
def finCMetRePhi (S : SimpFinCFuzCat.{u}) :
    (finMetReQuotientObj (finSMFunctor.{u}.obj S)).obj ⟶ finCMetReQuotientEPMetObj S :=
  let S' := finSMFunctor.{u}.obj S
  let pre : NonExpansiveMap (FinMetRePre S') (FinCMetReQuotient S) :=
    QuotPseudoEMetric.compMk (finCMetReSetoid S) (SigmaPseudoEMetric.descMap fun q ↦
      (SigmaPseudoEMetric.mkMap (FinCMetReSummand S) ⟨q.1, mSectionGet q.2.1.2 q.2.2⟩).comp
        (uliftFinMetricSimplexScale (negLogScale_antitone (mSectionGet_le q.2.1.2 q.2.2))))
  PseudoEMetricCat.ofHom <| QuotPseudoEMetric.liftMap pre fun _ _ hpq ↦
    finMetReLift_sound pre (fun {m n b a} f hba ms x ↦ by
      let s := mSectionGet a.2 ms
      have hmap_ms := (congrArg (S'.obj.obj.map (f ×ₘ homOfLE (Subtype.coe_le_coe.mpr hba)).op)
        (mSection_elem_get a.2 ms).symm).trans (finSM_map_elem S f hba s (mSectionGet_le a.2 ms))
      have hget : mSectionGet b.2 (S'.obj.obj.map
          (f ×ₘ homOfLE (Subtype.coe_le_coe.mpr hba)).op ms) = (S.map f.op).hom s := by
        rw [hmap_ms]; rfl
      exact (finCMetReMk_congr hget x.val).trans (finCMetReMk_rel S f s ⟨x.val⟩)) hpq

/-- Inverse quotient comparison map
`FinCMetReQuotient S ⟶ FinMetReQuotient (Fin(SM)(S))` (`Sec:FinMetRe`). -/
def finCMetRePsi (S : SimpFinCFuzCat.{u}) :
    finCMetReQuotientEPMetObj S ⟶ (finMetReQuotientObj (finSMFunctor.{u}.obj S)).obj :=
  let S' := finSMFunctor.{u}.obj S
  let pre : NonExpansiveMap (FinCMetRePre S) (FinMetReQuotient S') :=
    QuotPseudoEMetric.compMk (finMetReSetoid S') (SigmaPseudoEMetric.descMap fun q ↦
      SigmaPseudoEMetric.mkMap (FinMetReSummand S')
        ⟨q.1, (S.obj (op ⦋q.1⦌)).obj.val q.2,
          MSection.elem ((S.obj (op ⦋q.1⦌)).obj.val q.2).2 q.2 le_rfl⟩)
  PseudoEMetricCat.ofHom <| QuotPseudoEMetric.liftMap pre fun _ _ hpq ↦
    finCMetReLift_sound pre (fun {m n} f s x ↦ by
      let a := (S.obj (op ⦋n⦌)).obj.val s
      let b := (S.obj (op ⦋m⦌)).obj.val ((S.map f.op).hom s)
      have hab : a ≤ b := (S.map f.op).hom.val_le' s
      let xa : FinMetricSimplex m (negLogScale a) := ⟨x.val⟩
      have hid : (S.map (𝟙 ⦋m⦌).op).hom ((S.map f.op).hom s) = (S.map f.op).hom s := by
        rw [op_id, S.map_id]; rfl
      let msb : S'.obj.obj.obj (op (⦋m⦌, b.1)) := MSection.elem b.2 ((S.map f.op).hom s) le_rfl
      let msa : S'.obj.obj.obj (op (⦋n⦌, a.1)) := MSection.elem a.2 s le_rfl
      have h1 : S'.obj.obj.map (𝟙 ⦋m⦌ ×ₘ homOfLE (Subtype.coe_le_coe.mpr hab)).op msb =
          S'.obj.obj.map (f ×ₘ homOfLE (Subtype.coe_le_coe.mpr (le_refl a))).op msa :=
        (finSM_map_elem S (𝟙 ⦋m⦌) hab ((S.map f.op).hom s) le_rfl).trans
          ((by congr 1 : MSection.elem a.2 ((S.map (𝟙 ⦋m⦌).op).hom ((S.map f.op).hom s)) _ =
            MSection.elem a.2 ((S.map f.op).hom s) _).trans
              (finSM_map_elem S f (le_refl a) s le_rfl).symm)
      have hstep1 := (finMetReMk_rel S' (𝟙 ⦋m⦌) hab msb xa).trans
        (congrArg (finMetReMk S' m b msb) (finMetricSimplex_id_map x))
      exact hstep1.symm.trans ((congrArg (fun t ↦ finMetReMk S' m a t xa) h1).trans
        (finMetReMk_rel S' f (le_refl a) msa xa))) hpq

/-- Explicit `EPMetCat` isomorphism comparing the sheaf-based finite realization quotient
`FinMetReQuotient (Fin(SM)(S))` with the classical quotient `FinCMetReQuotient S`
(`Sec:FinMetRe`). -/
def finMetReQuotientToClassicalObjIso (S : SimpFinCFuzCat.{u}) :
    (finMetReQuotientObj (finSMFunctor.{u}.obj S)).obj ≅ finCMetReQuotientEPMetObj S where
  hom := finCMetRePhi S
  inv := finCMetRePsi S
  hom_inv_id := by
    ext q; induction q using QuotPseudoEMetric.ind with | h p =>
    induction p using SigmaPseudoEMetric.induction with | h i x =>
    rcases i with ⟨n, a, ms⟩; cases x with | up x =>
    let S' := finSMFunctor.{u}.obj S
    let s := mSectionGet a.2 ms
    let b := (S.obj (op ⦋n⦌)).obj.val s
    have hab : a ≤ b := mSectionGet_le a.2 ms
    have hid : (S.map (𝟙 ⦋n⦌).op).hom s = s := by rw [op_id, S.map_id]; rfl
    let msb : S'.obj.obj.obj (op (⦋n⦌, b.1)) := MSection.elem b.2 s le_rfl
    have hms : S'.obj.obj.map (𝟙 ⦋n⦌ ×ₘ homOfLE (Subtype.coe_le_coe.mpr hab)).op msb = ms :=
      (finSM_map_elem S (𝟙 ⦋n⦌) hab s le_rfl).trans
        ((by congr 1 : MSection.elem a.2 ((S.map (𝟙 ⦋n⦌).op).hom s) _ =
          MSection.elem a.2 s (mSectionGet_le a.2 ms)).trans (mSection_elem_get a.2 ms))
    exact (hms ▸ ((finMetReMk_rel S' (𝟙 ⦋n⦌) hab msb x).trans
      (congrArg (finMetReMk S' n b msb) (finMetricSimplex_id_map ⟨x.val⟩)))).symm
  inv_hom_id := by
    ext q; induction q using QuotPseudoEMetric.ind with | h p =>
    induction p using SigmaPseudoEMetric.induction with | h i x =>
    rcases i with ⟨_, _⟩; cases x with | up x => cases x; rfl

/-- Finiteness of `FinCMetReQuotient S` deduced from `FinMetReQuotient (Fin(SM)(S))` via
`Finite.of_equiv` (`Sec:FinMetRe`). -/
theorem finitePseudoEMetricProp_finCMetReQuotient (S : SimpFinCFuzCat.{u}) :
    finitePseudoEMetricProp.{u} (finCMetReQuotientEPMetObj S) := by
  let iso := finMetReQuotientToClassicalObjIso S
  let e : FinMetReQuotient (finSMFunctor.{u}.obj S) ≃ FinCMetReQuotient S :=
    { toFun := iso.hom
      invFun := iso.inv
      left_inv := ConcreteCategory.congr_hom iso.hom_inv_id
      right_inv := ConcreteCategory.congr_hom iso.inv_hom_id }
  exact Finite.of_equiv (FinMetReQuotient (finSMFunctor.{u}.obj S)) e

instance instFiniteFinCMetReQuotient (S : SimpFinCFuzCat.{u}) : Finite (FinCMetReQuotient S) :=
  finitePseudoEMetricProp_finCMetReQuotient S

/-- Explicit finite classical quotient object in `FinEPMetCat.{u}` (`Sec:FinMetRe`). -/
def finCMetReQuotientObj (S : SimpFinCFuzCat.{u}) : FinEPMetCat.{u} :=
  FinPseudoEMetricCat.of (FinCMetReQuotient S)

/-- Induced morphism `finCMetReQuotientObj S ⟶ finCMetReQuotientObj S'` in `FinEPMetCat.{u}`. -/
def finCMetReQuotientMap {S S' : SimpFinCFuzCat.{u}} (α : S ⟶ S') :
    finCMetReQuotientObj S ⟶ finCMetReQuotientObj S' :=
  let pre : NonExpansiveMap (FinCMetRePre S) (FinCMetReQuotient S') :=
    QuotPseudoEMetric.compMk (finCMetReSetoid S') (SigmaPseudoEMetric.descMap fun q ↦
      (SigmaPseudoEMetric.mkMap (FinCMetReSummand S') ⟨q.1, (α.app (op ⦋q.1⦌)).hom q.2⟩).comp
        (uliftFinMetricSimplexScale (negLogScale_antitone ((α.app (op ⦋q.1⦌)).hom.val_le' q.2))))
  FinPseudoEMetricCat.ofHom <| QuotPseudoEMetric.liftMap pre fun _ _ hpq ↦
    finCMetReLift_sound pre (fun {m n} f s x ↦ by
      have hnat : (α.app (op ⦋m⦌)).hom ((S.map f.op).hom s) =
          (S'.map f.op).hom ((α.app (op ⦋n⦌)).hom s) :=
        ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom (α.naturality f.op)) s
      exact (finCMetReMk_congr hnat x.val).trans
        (finCMetReMk_rel S' f ((α.app (op ⦋n⦌)).hom s) ⟨x.val⟩)) hpq

/-- Evaluation of `finCMetReQuotientMap` on representatives (`Sec:FinMetRe`). -/
@[simp] theorem finCMetReQuotientMap_finCMetReMk {S S' : SimpFinCFuzCat.{u}} (α : S ⟶ S') (n : ℕ)
    (s : (S.obj (op ⦋n⦌)).obj.carrier)
    (x : FinMetricSimplex n (negLogScale ((S.obj (op ⦋n⦌)).obj.val s))) :
    (finCMetReQuotientMap α).hom (finCMetReMk S n s x) =
      finCMetReMk S' n ((α.app (op ⦋n⦌)).hom s) ⟨x.val⟩ := rfl

/-- Explicit finite classical quotient functor `SimpFinCFuzCat.{u} ⥤ FinEPMetCat.{u}`
(`Sec:FinMetRe`). -/
def finCMetReQuotientFunctor : SimpFinCFuzCat.{u} ⥤ FinEPMetCat.{u} where
  obj := finCMetReQuotientObj
  map := finCMetReQuotientMap
  map_id S := FinPseudoEMetricCat.hom_ext fun q ↦ by
    induction q using QuotPseudoEMetric.ind with | h p =>
    induction p using SigmaPseudoEMetric.induction with | h i x =>
    rcases i with ⟨_, _⟩; cases x; rfl
  map_comp α β := FinPseudoEMetricCat.hom_ext fun q ↦ by
    induction q using QuotPseudoEMetric.ind with | h p =>
    induction p using SigmaPseudoEMetric.induction with | h i x =>
    rcases i with ⟨_, _⟩; cases x; rfl

/-- Lifted isomorphism `finMetReQuotientObj (finSMFunctor.obj S) ≅ finCMetReQuotientObj S` in
`FinEPMetCat.{u}` (`Sec:FinMetRe`). -/
def finCMetReQuotientIso (S : SimpFinCFuzCat.{u}) :
    finMetReQuotientObj (finSMFunctor.{u}.obj S) ≅ finCMetReQuotientObj S where
  hom := ObjectProperty.homMk (finMetReQuotientToClassicalObjIso S).hom
  inv := ObjectProperty.homMk (finMetReQuotientToClassicalObjIso S).inv
  hom_inv_id := ObjectProperty.hom_ext _ (finMetReQuotientToClassicalObjIso S).hom_inv_id
  inv_hom_id := ObjectProperty.hom_ext _ (finMetReQuotientToClassicalObjIso S).inv_hom_id

/-- Natural isomorphism `finClassicalMetricRealization ≅ finCMetReQuotientFunctor`
(`EPMetAndMetRe.tex:936-946`). -/
def finClassicalMetricRealizationNatIsoQuotient :
    finClassicalMetricRealization.{u} ≅ finCMetReQuotientFunctor.{u} :=
  (Functor.isoWhiskerLeft finSMFunctor.{u} finMetricRealizationNatIsoQuotient.{u}).trans <|
    NatIso.ofComponents finCMetReQuotientIso fun {S S'} α ↦
      FinPseudoEMetricCat.hom_ext fun q ↦ by
        induction q using QuotPseudoEMetric.ind with | h p =>
        induction p using SigmaPseudoEMetric.induction with | h i x =>
        rcases i with ⟨n, a, ms⟩; cases x with | up x =>
        exact finCMetReMk_congr (mSectionGet_mSectionMap_fin (α.app (op ⦋n⦌)).hom a.2 ms) x.val

/-- Componentwise isomorphism `finClassicalMetricRealization.obj S ≅ finCMetReQuotientObj S`. -/
def finClassicalMetricRealizationIsoQuotient (S : SimpFinCFuzCat.{u}) :
    finClassicalMetricRealization.{u}.obj S ≅ finCMetReQuotientObj S :=
  finClassicalMetricRealizationNatIsoQuotient.{u}.app S

end FinClassicalMetricRealizationSection

/-! ## Finite Classical Singular Nerve (`Prop:CSing`) -/

section FinClassicalSingularNerveSection

/-- Classical variant of McInnes et al.'s finite singular nerve
`Fin(CSing_{-log}) := Fin(SC) ∘ Fin(Sing_{-log}) : FinEPMetCat ⥤ SimpFinCFuzCat`
(`Prop:CSing`). -/
@[implicit_reducible]
def finClassicalSingularNerve : FinEPMetCat.{u} ⥤ SimpFinCFuzCat.{u} :=
  finSingularNerve.{u} ⋙ finSCFunctor.{u}

/-- Adjunction `Fin(CMetRe_{-log}) ⊣ Fin(CSing_{-log})` (`Prop:CSing`). -/
def finClassicalMetricRealizationAdj :
    finClassicalMetricRealization.{u} ⊣ finClassicalSingularNerve.{u} :=
  finEquivSimpCFuzSFuz.{u}.toAdjunction.comp finMetricRealizationAdj.{u}

/-- Classical fuzzy set `(Lip(X, Y), σ ↦ exp(-‖σ‖))` of Lipschitz maps weighted by the negative
exponential of the best Lipschitz constant (`Prop:CSing`). -/
def lipClassicalFuzzySet (X : Type u) (Y : Type v) [PseudoEMetricSpace X] [PseudoEMetricSpace Y] :
    CFuzCat.{max u v} where
  carrier := LipSet X Y
  val σ := expNegNonBotFunctor.obj (nonBotENNRealDualEquivNNReal.symm (bestLipConst X Y σ.1))

@[simp] theorem lipClassicalFuzzySet_carrier (X : Type u) (Y : Type v) [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] : (lipClassicalFuzzySet X Y).carrier = LipSet X Y := rfl

@[simp] theorem lipClassicalFuzzySet_val (X : Type u) (Y : Type v) [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] (σ : LipSet X Y) :
    (lipClassicalFuzzySet X Y).val σ =
      expNegNonBotFunctor.obj (nonBotENNRealDualEquivNNReal.symm (bestLipConst X Y σ.1)) := rfl

/-- Membership strength of `σ` in `lipClassicalFuzzySet X Y` is `exp(-bestLipConst X Y σ.1)`
(`Prop:CSing`). -/
theorem lipClassicalFuzzySet_strength (X : Type u) (Y : Type v) [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] (σ : LipSet X Y) :
    (CFuzCat.strength (X := lipClassicalFuzzySet X Y) σ : ℝ) =
      Real.exp (-((bestLipConst X Y σ.1 : ℝ≥0) : ℝ)) := by
  let A := nonBotENNRealDualEquivNNReal.symm (bestLipConst X Y σ.1)
  change (negLogDualOrderIso.symm A.1 : ℝ) = Real.exp (-((bestLipConst X Y σ.1 : ℝ≥0) : ℝ))
  rw [negLogDualOrderIso_symm_apply_coe_of_ne_bot A.2]
  have hcoe : OrderDual.ofDual A.1 = (bestLipConst X Y σ.1 : ℝ≥0∞) := by
    rw [← coe_nonBotENNRealDualEquivNNReal A, nonBotENNRealDualEquivNNReal.apply_symm_apply]
  rw [hcoe, ENNReal.coe_toReal]

/-- `FinMetricSimplex n a → M` is `1`-Lipschitz iff `FinMetricSimplex n 1 → M` is
`a`-Lipschitz. -/
theorem lipschitzWith_one_finMetricSimplex_iff {n : ℕ} {a : ℝ≥0} {M : Type v}
    [PseudoEMetricSpace M] (f : Fin (n + 1) → M) :
    LipschitzWith 1 (fun x : FinMetricSimplex n a ↦ f x.val) ↔
      LipschitzWith a (fun x : FinMetricSimplex n 1 ↦ f x.val) := by
  constructor <;> intro h x y
  · simpa [finMetricSimplex_edist_eq] using h ⟨x.val⟩ ⟨y.val⟩
  · simpa [finMetricSimplex_edist_eq] using h ⟨x.val⟩ ⟨y.val⟩

/-- A map `σ : FinMetricSimplex n 1 → M` lifts to `FinMetricSimplex n a → M` (`1`-Lipschitz) iff
it is Lipschitz continuous with `bestLipConst ≤ a`. -/
theorem bestLipConst_finMetricSimplex_le_iff_lipschitzWith_one {n : ℕ} {a : ℝ≥0} {M : Type v}
    [PseudoEMetricSpace M] (σ : FinMetricSimplex n 1 → M) :
    ((∃ c : ℝ≥0, LipschitzWith c σ) ∧ bestLipConst (FinMetricSimplex n 1) M σ ≤ a) ↔
      LipschitzWith 1 (fun x : FinMetricSimplex n a ↦ σ ⟨x.val⟩) := by
  constructor
  · rintro ⟨hne, hle⟩
    exact (lipschitzWith_one_finMetricSimplex_iff (fun i ↦ σ ⟨i⟩)).mpr
      ((lipschitzWith_bestLipConst_of_ne_top finMetricSimplex_edist_ne_top hne).weaken hle)
  · intro h
    have ha := (lipschitzWith_one_finMetricSimplex_iff (fun i ↦ σ ⟨i⟩)).mp h
    exact ⟨⟨a, ha⟩, bestLipConst_le ha⟩

/-- Construct a section of `finSingularNerve.obj M` at `(n, a.1)` from `F(n, a) ⟶ M`. -/
def finSingularNerveMk {M : FinEPMetCat.{u}} {n : SimplexCategory} {a : NonBot unitInterval}
    (φ : finMetricSimplexFunctor.{u}.obj (n, a) ⟶ M) :
    (usvalSliceVal (finSingularNerve.{u}.obj M).obj n).obj.obj.obj (op a.1) :=
  LiftBotVal.val a.2 (ULift.up φ)

/-- Extract the underlying morphism `F(n, a) ⟶ M` from a section of `finSingularNerve.obj M`. -/
def finSingularNerveGet {M : FinEPMetCat.{u}} {n : SimplexCategory} {a : NonBot unitInterval}
    (x : (usvalSliceVal (finSingularNerve.{u}.obj M).obj n).obj.obj.obj (op a.1)) :
    finMetricSimplexFunctor.{u}.obj (n, a) ⟶ M :=
  (liftBotValGet a.2 x).down

private theorem finSingularNerveMk_get {M : FinEPMetCat.{u}} {n : SimplexCategory}
    {a : NonBot unitInterval}
    (x : (usvalSliceVal (finSingularNerve.{u}.obj M).obj n).obj.obj.obj (op a.1)) :
    finSingularNerveMk (finSingularNerveGet x) = x :=
  val_liftBotValGet a.2 x

private theorem res_finSingularNerveMk {M : FinEPMetCat.{u}} {n : SimplexCategory}
    {a b : NonBot unitInterval} (h : a.1 ≤ b.1)
    (φ : finMetricSimplexFunctor.{u}.obj (n, b) ⟶ M) :
    res (usvalSliceVal (finSingularNerve.{u}.obj M).obj n).obj.obj h (finSingularNerveMk φ) =
      finSingularNerveMk (finMetricSimplexFunctor.{u}.map (𝟙 n ×ₘ homOfLE h) ≫ φ) :=
  usvalEquivUSValNoBot_inverse_obj_map_val unitInterval (finSingularNerveNoBot.{u}.obj M).obj
    (𝟙 n) h b.2 a.2 (ULift.up φ)

/-- Extract the underlying `FinMetricSimplex n.len 1 → M.obj` map from `F(n, a) ⟶ M`. -/
def finSimplexMorToFun {M : FinEPMetCat.{u}} {n : SimplexCategory} {a : NonBot unitInterval}
    (φ : finMetricSimplexFunctor.{u}.obj (n, a) ⟶ M) : FinMetricSimplex n.len 1 → M.obj :=
  fun x ↦ φ.hom (ULift.up ⟨x.val⟩)

/-- Underlying simplex maps of `F(n, a) ⟶ M` are `negLogScale a`-Lipschitz. -/
theorem lipschitzWith_finSimplexMorToFun {M : FinEPMetCat.{u}} {n : SimplexCategory}
    {a : NonBot unitInterval} (φ : finMetricSimplexFunctor.{u}.obj (n, a) ⟶ M) :
    LipschitzWith (negLogScale a) (finSimplexMorToFun φ) := fun x y ↦ by
  have h : edist (φ.hom (ULift.up ⟨x.val⟩)) (φ.hom (ULift.up ⟨y.val⟩)) ≤
      edist (ULift.up.{u} (FinMetricSimplex.mk (a := negLogScale a) x.val))
        (ULift.up.{u} (FinMetricSimplex.mk (a := negLogScale a) y.val)) :=
    φ.hom.hom.edist_le _ _
  rw [ULift.edist_up_up] at h
  simpa only [finSimplexMorToFun, finMetricSimplex_edist_eq, mul_ite, mul_zero,
    ENNReal.coe_one, mul_one] using h

/-- Lift a Lipschitz map `σ : FinMetricSimplex n.len 1 → M.obj` with `bestLipConst ≤ -log(a)` to
a morphism `F(n, a) ⟶ M` in `FinEPMetCat`. -/
def funToFinSimplexMor {M : FinEPMetCat.{u}} {n : SimplexCategory} {a : NonBot unitInterval}
    (σ : LipSet (FinMetricSimplex n.len 1) M.obj)
    (hle : bestLipConst (FinMetricSimplex n.len 1) M.obj σ.1 ≤ negLogScale a) :
    finMetricSimplexFunctor.{u}.obj (n, a) ⟶ M :=
  ObjectProperty.homMk <| PseudoEMetricCat.ofHom
    { toFun := fun x ↦ σ.1 ⟨x.down.val⟩
      lipschitzWith_one' := fun x y ↦ by
        have h1 := (bestLipConst_finMetricSimplex_le_iff_lipschitzWith_one σ.1).mp ⟨σ.2, hle⟩
        simpa [ULift.edist_eq] using h1 ⟨x.down.val⟩ ⟨y.down.val⟩ }

/-- `exactLevel` characterization for `finSingularNerve M` at `(n, a)` via `bestLipConst`
(`Prop:CSing`). -/
theorem exactLevel_finSingularNerve_iff (M : FinEPMetCat.{u}) (n : SimplexCategory)
    (a : NonBot unitInterval)
    (x : (usvalSliceVal (finSingularNerve.{u}.obj M).obj n).obj.obj.obj (op a.1)) :
    x ∈ exactLevel (usvalSliceVal (finSingularNerve.{u}.obj M).obj n) a ↔
      bestLipConst (FinMetricSimplex n.len 1) M.obj (finSimplexMorToFun (finSingularNerveGet x)) =
        negLogScale a := by
  let φ := finSingularNerveGet x
  let σ := finSimplexMorToFun φ
  have hσ_le := bestLipConst_le (lipschitzWith_finSimplexMorToFun φ)
  constructor
  · intro hx
    refine le_antisymm hσ_le ?_
    by_contra hlt
    have hlt' : bestLipConst (FinMetricSimplex n.len 1) M.obj σ < negLogScale a :=
      lt_of_not_ge hlt
    let b := expNegNonBotFunctor.obj
      (nonBotENNRealDualEquivNNReal.symm (bestLipConst (FinMetricSimplex n.len 1) M.obj σ))
    have hab : a.1 < b.1 := by
      by_contra hba
      exact hlt'.not_ge ((negLogScale_antitone (not_lt.mp hba)).trans_eq (negLogScale_expNeg _))
    let ψ : finMetricSimplexFunctor.{u}.obj (n, b) ⟶ M :=
      funToFinSimplexMor ⟨σ, ⟨negLogScale a, lipschitzWith_finSimplexMorToFun φ⟩⟩
        (le_of_eq (negLogScale_expNeg _).symm)
    refine hx hab (finSingularNerveMk ψ) ?_
    rw [res_finSingularNerveMk (a := a) (b := b) hab.le ψ, ← finSingularNerveMk_get x]
    exact congrArg finSingularNerveMk (FinPseudoEMetricCat.hom_ext fun p ↦
      congrArg φ.hom (ULift.ext (FinMetricSimplex.ext (by
        change (𝟙 n : n ⟶ n).toOrderHom p.down.val = p.down.val
        rw [SimplexCategory.id_toOrderHom]; rfl))))
  · intro heq b hab y hy
    have hb_ne : b ≠ ⊥ := fun hbot ↦ (hab.trans_eq hbot).not_ge bot_le
    let b' : NonBot unitInterval := ⟨b, hb_ne⟩
    let ψ := finSingularNerveGet (a := b') y
    rw [← finSingularNerveMk_get (a := b') y, ← finSingularNerveMk_get x,
      res_finSingularNerveMk (a := a) (b := b') hab.le ψ] at hy
    have hdown := congrArg ULift.down (liftBotVal_val_inj hy)
    have hfun : σ = finSimplexMorToFun ψ := by
      ext p
      have hp := congrArg (fun k : finMetricSimplexFunctor.{u}.obj (n, a) ⟶ M ↦
        k.hom (ULift.up ⟨p.val⟩)) hdown
      change ψ.hom (ULift.up ⟨(𝟙 n : n ⟶ n).toOrderHom p.val⟩) = φ.hom (ULift.up ⟨p.val⟩) at hp
      rw [SimplexCategory.id_toOrderHom] at hp
      exact hp.symm
    have hlip_b := hfun ▸ bestLipConst_le (lipschitzWith_finSimplexMorToFun ψ)
    exact (negLogScale_strictAnti (show a < b' from hab)).not_ge (heq ▸ hlip_b)

/-- Levelwise isomorphism `Fin(CSing_{-log})(M)_n ≅ Lip(Fin(Δ^{n.len, 1}), M)` in `CFuzCat`
(`Prop:CSing`). -/
def finCSingObjIsoSimp (M : FinEPMetCat.{u}) (n : SimplexCategory) :
    ((finClassicalSingularNerve.{u}.obj M).obj (op n)).obj ≅
      lipClassicalFuzzySet (FinMetricSimplex n.len 1) M.obj :=
  CValCat.isoMk
    { toFun := fun p ↦
        let φ := finSingularNerveGet p.2.1
        ⟨finSimplexMorToFun φ, ⟨negLogScale p.1, lipschitzWith_finSimplexMorToFun φ⟩⟩
      invFun := fun σ ↦
        let c := bestLipConst (FinMetricSimplex n.len 1) M.obj σ.1
        let a := expNegNonBotFunctor.obj (nonBotENNRealDualEquivNNReal.symm c)
        let φ := funToFinSimplexMor σ (negLogScale_expNeg c).ge
        ⟨a, ⟨finSingularNerveMk φ, (exactLevel_finSingularNerve_iff M n a _).mpr
          (show bestLipConst _ _ (finSimplexMorToFun φ) = negLogScale a from
            (negLogScale_expNeg c).symm)⟩⟩
      left_inv := fun ⟨a, ⟨x, hx⟩⟩ ↦ by
        let φ := finSingularNerveGet x
        let σ : LipSet (FinMetricSimplex n.len 1) M.obj :=
          ⟨finSimplexMorToFun φ, ⟨negLogScale a, lipschitzWith_finSimplexMorToFun φ⟩⟩
        have ha : expNegNonBotFunctor.obj (nonBotENNRealDualEquivNNReal.symm
            (bestLipConst (FinMetricSimplex n.len 1) M.obj σ.1)) = a := by
          rw [(exactLevel_finSingularNerve_iff M n a x).mp hx]
          exact expNeg_negLogScale a
        have hgen : ∀ (b : NonBot unitInterval) (_hba : b = a)
            (hle : bestLipConst (FinMetricSimplex n.len 1) M.obj σ.1 ≤ negLogScale b)
            (hb : finSingularNerveMk (funToFinSimplexMor σ hle) ∈
              exactLevel (usvalSliceVal (finSingularNerve.{u}.obj M).obj n) b),
            (⟨b, ⟨finSingularNerveMk (funToFinSimplexMor σ hle), hb⟩⟩ :
              ((finClassicalSingularNerve.{u}.obj M).obj (op n)).obj.carrier) = ⟨a, ⟨x, hx⟩⟩ := by
          intro b _ hle hb; subst b
          refine congrArg (Sigma.mk _) (Subtype.ext ?_)
          exact (congrArg finSingularNerveMk (FinPseudoEMetricCat.hom_ext fun _ ↦ rfl)).trans
            (finSingularNerveMk_get x)
        exact hgen _ ha _ _
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl }
    fun ⟨a, ⟨x, hx⟩⟩ ↦ by
      change expNegNonBotFunctor.obj (nonBotENNRealDualEquivNNReal.symm
        (bestLipConst (FinMetricSimplex n.len 1) M.obj
          (finSimplexMorToFun (finSingularNerveGet x)))) = a
      rw [(exactLevel_finSingularNerve_iff M n a x).mp hx]
      exact expNeg_negLogScale a

/-- Levelwise isomorphism `Fin(CSing_{-log})(M)_n ≅ Lip(Fin(Δ^{n, 1}), M)` in `CFuzCat`
(`Prop:CSing`). -/
def finCSingObjIso (M : FinEPMetCat.{u}) (n : ℕ) :
    ((finClassicalSingularNerve.{u}.obj M).obj (op ⦋n⦌)).obj ≅
      lipClassicalFuzzySet (FinMetricSimplex n 1) M.obj :=
  finCSingObjIsoSimp M ⦋n⦌

private theorem liftToTrueLevel_finUsvalNoBot {T₀ : USValNoBotCat.{0, u} unitInterval}
    {n : SimplexCategory} {a : NonBot unitInterval}
    {y : (usvalSliceVal ((usvalEquivUSValNoBot.{0, u} unitInterval).inverse.obj T₀)
      n).obj.obj.obj (op a.1)}
    {φ₀ : T₀.obj.obj (op (n, a))} (hy : y = LiftBotVal.val a.2 φ₀) :
    let T := (usvalEquivUSValNoBot.{0, u} unitInterval).inverse.obj T₀
    let l := liftToTrueLevel (usvalSliceVal T n) a y
    T₀.obj.map (𝟙 n ×ₘ homOfLE (show a ≤ l.1 from le_trueLevel _ a y)).op
        (liftBotValGet l.1.2 l.2.1) = φ₀ := by
  intro T l
  have h1 := usvalEquivUSValNoBot_inverse_obj_map_val unitInterval T₀ (𝟙 n)
    (le_trueLevel (usvalSliceVal T n) a y) l.1.2 a.2 (liftBotValGet l.1.2 l.2.1)
  have h2 : T.obj.map (𝟙 n ×ₘ homOfLE (le_trueLevel (usvalSliceVal T n) a y)).op
      (LiftBotVal.val l.1.2 (liftBotValGet l.1.2 l.2.1)) = y :=
    (congrArg (T.obj.map (𝟙 n ×ₘ homOfLE _).op) (val_liftBotValGet l.1.2 l.2.1)).trans
      (liftToTrueLevel_res_eq (usvalSliceVal T n) a y)
  exact liftBotVal_val_inj (h1.symm.trans (h2.trans hy))

private theorem finSingularNerve_trueLevel_eval {M : FinEPMetCat.{u}} {n : SimplexCategory}
    {a : NonBot unitInterval}
    {y : (usvalSliceVal (finSingularNerve.{u}.obj M).obj n).obj.obj.obj (op a.1)}
    {φ₀ : finMetricSimplexFunctor.{u}.obj (n, a) ⟶ M}
    (hy : y = LiftBotVal.val a.2 (ULift.up φ₀)) (x : FinMetricSimplex n.len 1) :
    finSimplexMorToFun (finSingularNerveGet (liftToTrueLevel
      (usvalSliceVal (finSingularNerve.{u}.obj M).obj n) a y).2.1) x =
      φ₀.hom (ULift.up ⟨x.val⟩) := by
  have hl := liftToTrueLevel_finUsvalNoBot (T₀ := (finSingularNerveNoBot.{u}.obj M).obj) hy
  have hx := congrArg (fun k : (finSingularNerveNoBot.{u}.obj M).obj.obj.obj (op (n, a)) ↦
    (ULift.down k : finMetricSimplexFunctor.{u}.obj (n, a) ⟶ M).hom (ULift.up ⟨x.val⟩)) hl
  change (finSingularNerveGet (liftToTrueLevel
      (usvalSliceVal (finSingularNerve.{u}.obj M).obj n) a y).2.1).hom
      ((finMetricSimplexFunctor.{u}.map (𝟙 n ×ₘ homOfLE _)).hom (ULift.up ⟨x.val⟩)) =
    φ₀.hom (ULift.up ⟨x.val⟩) at hx
  rw [finMetricSimplexFunctor_map_apply, SimplexCategory.id_toOrderHom] at hx
  exact hx

private theorem finCSing_map_apply_simp (M : FinEPMetCat.{u}) {m n : SimplexCategory}
    (f : m ⟶ n) (σ : LipSet (FinMetricSimplex n.len 1) M.obj) :
    ((finCSingObjIsoSimp M m).hom (((finClassicalSingularNerve.{u}.obj M).map f.op).hom
      ((finCSingObjIsoSimp M n).inv σ))).1 =
      fun x : FinMetricSimplex m.len 1 ↦ σ.1 ⟨f.toOrderHom x.val⟩ := by
  have hmap := scFunctor_obj_map (finSingularNerve.{u}.obj M).obj f
  change ((finCSingObjIsoSimp M m).hom (((scFunctor.{0, u} unitInterval).obj
    (finSingularNerve.{u}.obj M).obj).map f.op ((finCSingObjIsoSimp M n).inv σ))).1 = _
  rw [hmap]
  let p := (finCSingObjIsoSimp M n).inv σ
  have hy : (usvalSliceMap (finSingularNerve.{u}.obj M).obj f).hom.hom.app (op p.1.1) p.2.1 =
      LiftBotVal.val p.1.2 (ULift.up (finMetricSimplexFunctor.{u}.map (f ×ₘ 𝟙 p.1) ≫
        finSingularNerveGet p.2.1)) := by
    have h0 := usvalEquivUSValNoBot_inverse_obj_map_val unitInterval
      (finSingularNerveNoBot.{u}.obj M).obj f le_rfl p.1.2 p.1.2
      (ULift.up (finSingularNerveGet p.2.1))
    exact (congrArg (fun t ↦ (usvalSliceMap (finSingularNerve.{u}.obj M).obj f).hom.hom.app
      (op p.1.1) t) (finSingularNerveMk_get p.2.1).symm).trans (h0.trans (by congr 1))
  ext x
  exact finSingularNerve_trueLevel_eval hy x

/-- Simplicial transition action of `Fin(CSing_{-log})(M)` along `f : ⦋m⦌ ⟶ ⦋n⦌`:
`σ ↦ σ ∘ finMetricSimplexMap f` (`Prop:CSing`, `sections/EPMetAndMetRe.tex:953`). -/
theorem finCSing_map_apply (M : FinEPMetCat.{u}) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : LipSet (FinMetricSimplex n 1) M.obj) :
    ((finCSingObjIso M m).hom (((finClassicalSingularNerve.{u}.obj M).map f.op).hom
      ((finCSingObjIso M n).inv σ))).1 =
      fun x : FinMetricSimplex m 1 ↦ σ.1 (finMetricSimplexMap f x) :=
  finCSing_map_apply_simp M f σ

/-- Morphism action of `Fin(CSing_{-log})(g)` for `g : M ⟶ N`: `σ ↦ g ∘ σ` (`Prop:CSing`). -/
theorem finClassicalSingularNerve_map_apply {M N : FinEPMetCat.{u}} (g : M ⟶ N) (n : ℕ)
    (σ : LipSet (FinMetricSimplex n 1) M.obj) :
    ((finCSingObjIso N n).hom ((((finClassicalSingularNerve.{u}.map g).app (op ⦋n⦌)).hom)
      ((finCSingObjIso M n).inv σ))).1 = fun x : FinMetricSimplex n 1 ↦ g.hom (σ.1 x) := by
  have hmap := scFunctor_map_app (finSingularNerve.{u}.map g).hom ⦋n⦌
  change ((finCSingObjIsoSimp N ⦋n⦌).hom ((((scFunctor.{0, u} unitInterval).map
    (finSingularNerve.{u}.map g).hom).app (op ⦋n⦌)) ((finCSingObjIsoSimp M ⦋n⦌).inv σ))).1 = _
  rw [hmap]
  let p := (finCSingObjIsoSimp M ⦋n⦌).inv σ
  have hy : (usvalSliceNatApp (finSingularNerve.{u}.map g).hom ⦋n⦌).hom.hom.app (op p.1.1)
        p.2.1 =
      LiftBotVal.val p.1.2 (ULift.up (finSingularNerveGet p.2.1 ≫ g)) := by
    have h0 := usvalEquivUSValNoBot_inverse_map_app_val unitInterval
      (finSingularNerveNoBot.{u}.map g).hom ⦋n⦌ p.1.2 (ULift.up (finSingularNerveGet p.2.1))
    exact (congrArg (fun k ↦ (usvalSliceNatApp (finSingularNerve.{u}.map g).hom ⦋n⦌).hom.hom.app
      (op p.1.1) k) (finSingularNerveMk_get p.2.1).symm).trans h0
  ext x
  exact finSingularNerve_trueLevel_eval hy x

end FinClassicalSingularNerveSection

/-! ## One-Skeleton Description (`Rem:OneSkeleton`) -/

section OneSkeletonSection

/-- Pairs `(x, y)` in `M` with finite extended distance `edist x y ≠ ⊤` (`Rem:OneSkeleton`). -/
abbrev FiniteDistPair (M : FinEPMetCat.{u}) : Type u :=
  { p : M.obj × M.obj // edist p.1 p.2 ≠ ⊤ }

/-- A map `σ : FinMetricSimplex 1 1 → M.obj` is `c`-Lipschitz iff `edist (σ ⟨1⟩) (σ ⟨0⟩) ≤ c`
(`Rem:OneSkeleton`). -/
theorem lipschitzWith_finMetricSimplex_one_iff (M : FinEPMetCat.{u})
    (σ : FinMetricSimplex 1 1 → M.obj) (c : ℝ≥0) :
    LipschitzWith c σ ↔ edist (σ ⟨1⟩) (σ ⟨0⟩) ≤ (c : ℝ≥0∞) := by
  constructor
  · intro h
    simpa [finMetricSimplex_edist_eq] using h ⟨1⟩ ⟨0⟩
  · intro h ⟨i⟩ ⟨j⟩
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => simp
    | ⟨1, _⟩, ⟨1, _⟩ => simp
    | ⟨1, _⟩, ⟨0, _⟩ => simpa [finMetricSimplex_edist_eq] using h
    | ⟨0, _⟩, ⟨1, _⟩ => simpa [finMetricSimplex_edist_eq, edist_comm] using h

/-- Best Lipschitz constant of `σ : FinMetricSimplex 1 1 → M.obj` equals
`(edist (σ ⟨1⟩) (σ ⟨0⟩)).toNNReal` (`Rem:OneSkeleton`). -/
theorem bestLipConst_finMetricSimplex_one (M : FinEPMetCat.{u})
    (σ : LipSet (FinMetricSimplex 1 1) M.obj) :
    bestLipConst (FinMetricSimplex 1 1) M.obj σ.1 = (edist (σ.1 ⟨1⟩) (σ.1 ⟨0⟩)).toNNReal := by
  obtain ⟨c₀, hc₀⟩ := σ.2
  have hfin : edist (σ.1 ⟨1⟩) (σ.1 ⟨0⟩) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top
      ((lipschitzWith_finMetricSimplex_one_iff M σ.1 c₀).mp hc₀)
  refine le_antisymm ?_ ?_
  · refine bestLipConst_le ((lipschitzWith_finMetricSimplex_one_iff M σ.1 _).mpr ?_)
    rw [ENNReal.coe_toNNReal hfin]
  · refine le_bestLipConst σ.2 fun c hc ↦ ?_
    have hle := (lipschitzWith_finMetricSimplex_one_iff M σ.1 c).mp hc
    exact ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal hfin).symm ▸ hle)

/-- Explicit bijection `Lip(Fin(Δ^{1, 1}), M) ≃ FiniteDistPair M` sending `σ ↦ (σ ⟨1⟩, σ ⟨0⟩)`
(`Rem:OneSkeleton`). -/
def lipOneSimplexEquivFiniteDistPair (M : FinEPMetCat.{u}) :
    LipSet (FinMetricSimplex 1 1) M.obj ≃ FiniteDistPair M where
  toFun σ := ⟨(σ.1 ⟨1⟩, σ.1 ⟨0⟩), by
    obtain ⟨c, hc⟩ := σ.2
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top
      ((lipschitzWith_finMetricSimplex_one_iff M σ.1 c).mp hc)⟩
  invFun p := ⟨fun i ↦ if i.val = 1 then p.1.1 else p.1.2,
    ⟨(edist p.1.1 p.1.2).toNNReal, (lipschitzWith_finMetricSimplex_one_iff M _ _).mpr (by
      change edist (if (1 : Fin 2) = 1 then p.1.1 else p.1.2)
          (if (0 : Fin 2) = 1 then p.1.1 else p.1.2) ≤ _
      simp [ENNReal.coe_toNNReal p.2])⟩⟩
  left_inv σ := Subtype.ext <| funext fun ⟨i⟩ ↦ by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  right_inv _ := Subtype.ext (Prod.ext rfl rfl)

/-- Underlying carrier bijection of an isomorphism in `CValCat L`. -/
def cvalIsoToEquiv {L : Type u} [PartialOrder L] [OrderBot L] {X Y : CValCat.{u, v} L}
    (i : X ≅ Y) : X.carrier ≃ Y.carrier where
  toFun := i.hom.toFun
  invFun := i.inv.toFun
  left_inv x := congrArg (fun f : X ⟶ X ↦ f.toFun x) i.hom_inv_id
  right_inv y := congrArg (fun f : Y ⟶ Y ↦ f.toFun y) i.inv_hom_id

private theorem cvalIso_val_eq {L : Type u} [PartialOrder L] [OrderBot L] {X Y : CValCat.{u, v} L}
    (i : X ≅ Y) (x : X.carrier) : X.val x = Y.val (i.hom.toFun x) :=
  le_antisymm (i.hom.val_le' x) (by
    have h := i.inv.val_le' (i.hom.toFun x)
    have hx : i.inv.toFun (i.hom.toFun x) = x :=
      congrArg (fun f : X ⟶ X ↦ f.toFun x) i.hom_inv_id
    rwa [hx] at h)

/-- `Rem:OneSkeleton`: explicit bijection between the 1-simplices of `Fin(CSing_{-log})(M)` and
pairs `(x, y)` in `M` with `edist x y ≠ ⊤`, sending `σ ↦ (σ ⟨1⟩, σ ⟨0⟩)`. -/
def finCSingOneSkeletonEquiv (M : FinEPMetCat.{u}) :
    ((finClassicalSingularNerve.{u}.obj M).obj (op ⦋1⦌)).obj.carrier ≃ FiniteDistPair M :=
  (cvalIsoToEquiv (finCSingObjIso M 1)).trans (lipOneSimplexEquivFiniteDistPair M)

/-- Evaluation formula for `finCSingOneSkeletonEquiv`: `p ↦ (σ ⟨1⟩, σ ⟨0⟩)` where `σ` is the
corresponding Lipschitz 1-simplex (`Rem:OneSkeleton`). -/
theorem finCSingOneSkeletonEquiv_apply (M : FinEPMetCat.{u})
    (p : ((finClassicalSingularNerve.{u}.obj M).obj (op ⦋1⦌)).obj.carrier) :
    (finCSingOneSkeletonEquiv M p).1 =
      (((finCSingObjIso M 1).hom p).1 ⟨1⟩, ((finCSingObjIso M 1).hom p).1 ⟨0⟩) := rfl

/-- `Rem:OneSkeleton`: the membership strength of every 1-simplex `p` in `Fin(CSing_{-log})(M)_1`
equals `exp(-edist x y)` where `(x, y) = finCSingOneSkeletonEquiv M p`. -/
theorem finCSingOneSkeleton_strength (M : FinEPMetCat.{u})
    (p : ((finClassicalSingularNerve.{u}.obj M).obj (op ⦋1⦌)).obj.carrier) :
    (CFuzCat.strength (X := ((finClassicalSingularNerve.{u}.obj M).obj (op ⦋1⦌)).obj) p : ℝ) =
      Real.exp (-(edist (finCSingOneSkeletonEquiv M p).1.1
        (finCSingOneSkeletonEquiv M p).1.2).toReal) := by
  let X := ((finClassicalSingularNerve.{u}.obj M).obj (op ⦋1⦌)).obj
  let σ : LipSet (FinMetricSimplex 1 1) M.obj := (finCSingObjIso M 1).hom.toFun p
  have hstr : (CFuzCat.strength (X := X) p : ℝ) =
      (CFuzCat.strength (X := lipClassicalFuzzySet (FinMetricSimplex 1 1) M.obj) σ : ℝ) := by
    rw [CFuzCat.strength_def, CFuzCat.strength_def, cvalIso_val_eq (finCSingObjIso M 1) p]
  exact hstr.trans ((lipClassicalFuzzySet_strength (FinMetricSimplex 1 1) M.obj σ).trans
    (by rw [bestLipConst_finMetricSimplex_one]; rfl))

/-- `Rem:OneSkeleton` (inverse form): for any finite-distance pair `q = ⟨(x, y), h⟩`, the
corresponding 1-simplex in `Fin(CSing_{-log})(M)_1` has membership strength `exp(-edist x y)`. -/
theorem finCSingOneSkeleton_symm_strength (M : FinEPMetCat.{u}) (q : FiniteDistPair M) :
    (CFuzCat.strength (X := ((finClassicalSingularNerve.{u}.obj M).obj (op ⦋1⦌)).obj)
      ((finCSingOneSkeletonEquiv M).symm q) : ℝ) =
      Real.exp (-(edist q.1.1 q.1.2).toReal) := by
  rw [finCSingOneSkeleton_strength, (finCSingOneSkeletonEquiv M).apply_symm_apply]

end OneSkeletonSection

end

end Papers.arxiv_2603_03375
