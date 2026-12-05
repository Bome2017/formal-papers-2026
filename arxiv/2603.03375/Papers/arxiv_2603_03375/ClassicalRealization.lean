module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Wegmann, "The Theory behind UMAP?",
   arXiv:2603.03375 (v1), https://arxiv.org/abs/2603.03375v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03375.MetricRealization

/-!
# Classical Metric Realization and Spivak's Metric Realization (Sections 4.3–4.4)

Formalizes Sections 4.3–4.4 of David Wegmann, *"The Theory behind UMAP?"* (`arXiv:2603.03375v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `classicalMetricRealization`, `cmetReQuotientObj`, `classicalMetricRealizationNatIsoQuotient`,
  `bestLipConst`, `lipClassicalNormedSet`, `classicalSingularNerve`,
  `classicalMetricRealizationAdj`, `csingObjIso`, `csingNatIso`, `classicalYoneda`,
  `classicalYonedaNatIso`: classical metric realization, best Lipschitz constants, classical
  singular nerve, and classical Yoneda embedding.
* `spivakSimplexFunctor`, `spivakMetricRealization`, `spivakSingularNerve`,
  `classicalSpivakMetricRealization`, `classicalSpivakQuotientFunctor`,
  `classicalSpivakMetricRealizationIsoClassicalMetricRealization`: Spivak's `-log` metric
  realization and comparison with normed realization.

## Source correspondence

* `Not:Simplex`, `Prop:CMetRe`, `Def:Lipschitz`, `Prop:CSing`, `Prop:ClassicalYoneda`
  (`sections/EPMetAndMetRe.tex:439–666`)
* `Def:MetReSpivak`, unlabelled Proposition for `CMetRe_{-log}`
  (`sections/EPMetAndMetRe.tex:688–698`, `classicalSpivakMetricRealizationNatIsoQuotient`),
  `Lem:SpivakRelationship` (`sections/EPMetAndMetRe.tex:668–724`)

## Formalization Notes

* Erratum 13 (`Prop:CMetRe` proof, `sections/EPMetAndMetRe.tex:530–532`): claims `ψ` identifies
  generators via `[ι_{n, ‖S(f)(s)‖, s}(T(f, id)(x))]`, which is ill-typed when
  `‖S(f)(s)‖ < ‖s‖` because then `s ∉ M(S_n)^{≤ ‖S(f)(s)‖}`; repaired in `cmetRePsi` by
  first rescaling along `(𝟙 ⦋m⦌, ‖S(f)(s)‖ ≤ ‖s‖)` to `[ι_{m, ‖s‖, S(f)(s)}(x)]` and then
  applying `(f, id_{‖s‖})`.
* Erratum 14 (`Def:Lipschitz` prose, `sections/EPMetAndMetRe.tex:581`): claims the infimum of
  Lipschitz constants is always itself a Lipschitz constant on arbitrary extended pseudometric
  spaces; when `edist x y = ⊤` and `0 < edist (f x) (f y) < ⊤`, every `c > 0` is a Lipschitz
  constant so `bestLipConst M N f = 0`, which fails under `0 * ⊤ = 0`, explaining the finite
  extended-distance hypothesis `∀ x y : M, edist x y ≠ ⊤` in
  `lipschitzWith_bestLipConst_of_ne_top`.
* `Prop:CSing` proof (`sections/EPMetAndMetRe.tex:606–607`): characterizes exact levels via
  `bestLipConst` (`sInf`) without assuming pairwise attainment on infinite metric spaces
  (`ErrataWitnesses.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2603_03375

open CategoryTheory CategoryTheory.Limits Convexity Metric Opposite
open scoped CategoryTheory.Prod NNReal ENNReal Simplicial

universe u v w

noncomputable section

/-- Local instance witnessing `0 ≤ (1 : ℝ)` for `Set.Icc` complete-lattice instances on
`unitInterval`. -/
local instance instFactZeroLeOneClassicalRealization : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

private lemma metricSimplex_id_map {n : ℕ} {a : ℝ≥0} (x : MetricSimplex n a) :
    (⟨StdSimplex.map (𝟙 ⦋n⦌ : ⦋n⦌ ⟶ ⦋n⦌).toOrderHom x.toSimplex⟩ : MetricSimplex n a) = x :=
  MetricSimplex.ext (by rw [SimplexCategory.id_toOrderHom]; exact x.toSimplex.map_id)

/-! ## Section 4.3: Classical Metric Realization (`CMetRe`, `Prop:CMetRe`) -/

section ClassicalMetricRealizationSection

/-- Classical metric realization `CMetRe := MetRe ∘ SM : SimpCNSetCat ⥤ EPMetCat`
(`Prop:CMetRe`). -/
def classicalMetricRealization : SimpCNSetCat.{u} ⥤ EPMetCat.{u} :=
  (equivSimpCNSetSNSet.{u}).functor ⋙ metricRealization.{u}

/-- Index `(n, s)` ranging over all `n`-simplices `s ∈ S_n` (`Not:Simplex`, `Prop:CMetRe`). -/
abbrev CMetReIndex (S : SimpCNSetCat.{u}) : Type u := Σ n : ℕ, (S.obj (op ⦋n⦌)).carrier

/-- Metric simplex summand `Δ^s = Δ^{n, ‖s‖}` for `q = ⟨n, s⟩` (`Not:Simplex`, `Prop:CMetRe`). -/
abbrev CMetReSummand (S : SimpCNSetCat.{u}) (q : CMetReIndex S) : Type u :=
  ULift.{u} (MetricSimplex q.1 (CNSetCat.norm (X := S.obj (op ⦋q.1⦌)) q.2))

/-- Disjoint union `∐_{s ∈ S} Δ^s` prior to quotienting (`Prop:CMetRe`). -/
abbrev CMetRePre (S : SimpCNSetCat.{u}) : Type u := SigmaPseudoEMetric (CMetReSummand S)

/-- Generating relation `ι_{S(f)(s)}(x) ~_C ι_s(G(f)(x))` (`Prop:CMetRe`). -/
inductive CMetReRel (S : SimpCNSetCat.{u}) : CMetRePre S → CMetRePre S → Prop where
  | rel {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : (S.obj (op ⦋n⦌)).carrier)
      (x : MetricSimplex m (CNSetCat.norm (X := S.obj (op ⦋m⦌)) (S.map f.op s))) :
      CMetReRel S (SigmaPseudoEMetric.mk ⟨m, S.map f.op s⟩ (ULift.up x))
        (SigmaPseudoEMetric.mk ⟨n, s⟩ (ULift.up ⟨StdSimplex.map f.toOrderHom x.toSimplex⟩))

/-- Equivalence relation `~_C` generated by `CMetReRel S` (`Prop:CMetRe`). -/
def cmetReSetoid (S : SimpCNSetCat.{u}) : Setoid (CMetRePre S) :=
  Relation.EqvGen.setoid (CMetReRel S)

/-- Explicit quotient extended pseudometric space `(∐_{s ∈ S} Δ^s) / ~_C` (`Prop:CMetRe`). -/
abbrev CMetReQuotient (S : SimpCNSetCat.{u}) : Type u := QuotPseudoEMetric (cmetReSetoid S)

/-- Quotient space `CMetReQuotient S` as an object of `EPMetCat.{u}` (`Prop:CMetRe`). -/
def cmetReQuotientObj (S : SimpCNSetCat.{u}) : EPMetCat.{u} :=
  PseudoEMetricCat.of (CMetReQuotient S)

/-- Canonical class `[ι_s(x)]` in `CMetReQuotient S` (`Not:Simplex`, `Prop:CMetRe`). -/
def cmetReMk (S : SimpCNSetCat.{u}) (n : ℕ) (s : (S.obj (op ⦋n⦌)).carrier)
    (x : MetricSimplex n (CNSetCat.norm (X := S.obj (op ⦋n⦌)) s)) : CMetReQuotient S :=
  QuotPseudoEMetric.mk (cmetReSetoid S) (SigmaPseudoEMetric.mk ⟨n, s⟩ (ULift.up x))

private theorem cmetReMk_congr {S : SimpCNSetCat.{u}} {n : ℕ}
    {s t : (S.obj (op ⦋n⦌)).carrier} (hst : s = t) (y : StdSimplex ℝ (Fin (n + 1))) :
    cmetReMk S n s ⟨y⟩ = cmetReMk S n t ⟨y⟩ := by subst hst; rfl

/-- Generating relation in `CMetReQuotient S`: `[ι_{S(f)(s)}(x)] = [ι_s(G(f)(x))]`. -/
theorem cmetReMk_rel (S : SimpCNSetCat.{u}) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (s : (S.obj (op ⦋n⦌)).carrier)
    (x : MetricSimplex m (CNSetCat.norm (X := S.obj (op ⦋m⦌)) (S.map f.op s))) :
    cmetReMk S m (S.map f.op s) x = cmetReMk S n s ⟨StdSimplex.map f.toOrderHom x.toSimplex⟩ :=
  QuotPseudoEMetric.sound (Relation.EqvGen.rel _ _ (CMetReRel.rel f s x))

/-- Soundness principle for functions out of `CMetRePre S` respecting `CMetReRel S`. -/
theorem cmetReLift_sound {S : SimpCNSetCat.{u}} {β : Sort*} (g : CMetRePre S → β)
    (hg : ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : (S.obj (op ⦋n⦌)).carrier)
      (x : MetricSimplex m (CNSetCat.norm (X := S.obj (op ⦋m⦌)) (S.map f.op s))),
      g (SigmaPseudoEMetric.mk ⟨m, S.map f.op s⟩ (ULift.up x)) =
        g (SigmaPseudoEMetric.mk ⟨n, s⟩ (ULift.up ⟨StdSimplex.map f.toOrderHom x.toSimplex⟩)))
    {p q : CMetRePre S} (hpq : (cmetReSetoid S).r p q) : g p = g q := by
  induction hpq with
  | rel _ _ h => cases h with | rel f s x => exact hg f s x
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

/-- Non-expansive map `[ι_s(x)] ↦ [ι_{α_n(s)}(x)]` induced by `α : S ⟶ S'` (`Prop:CMetRe`). -/
def cmetReQuotientMap {S S' : SimpCNSetCat.{u}} (α : S ⟶ S') :
    cmetReQuotientObj S ⟶ cmetReQuotientObj S' :=
  let pre : NonExpansiveMap (CMetRePre S) (CMetReQuotient S') :=
    QuotPseudoEMetric.compMk (cmetReSetoid S') (SigmaPseudoEMetric.descMap fun q ↦
      (SigmaPseudoEMetric.mkMap (CMetReSummand S') ⟨q.1, α.app (op ⦋q.1⦌) q.2⟩).comp
        (uliftMetricSimplexScale
          ((cnsetHom_val_le_iff (α.app (op ⦋q.1⦌))).mp (α.app (op ⦋q.1⦌)).val_le' q.2)))
  PseudoEMetricCat.ofHom <| QuotPseudoEMetric.liftMap pre fun _ _ hpq ↦
    cmetReLift_sound pre (fun {m n} f s x ↦ by
      change cmetReMk S' m (α.app (op ⦋m⦌) (S.map f.op s)) ⟨x.toSimplex⟩ =
        cmetReMk S' n (α.app (op ⦋n⦌) s) ⟨StdSimplex.map f.toOrderHom x.toSimplex⟩
      exact (cmetReMk_congr (ConcreteCategory.congr_hom (α.naturality f.op) s) x.toSimplex).trans
        (cmetReMk_rel S' f (α.app (op ⦋n⦌) s) ⟨x.toSimplex⟩)) hpq

/-- Evaluation of `cmetReQuotientMap` on representatives (`Prop:CMetRe`). -/
@[simp] theorem cmetReQuotientMap_cmetReMk {S S' : SimpCNSetCat.{u}} (α : S ⟶ S') (n : ℕ)
    (s : (S.obj (op ⦋n⦌)).carrier)
    (x : MetricSimplex n (CNSetCat.norm (X := S.obj (op ⦋n⦌)) s)) :
    cmetReQuotientMap α (cmetReMk S n s x) = cmetReMk S' n (α.app (op ⦋n⦌) s) ⟨x.toSimplex⟩ :=
  rfl

/-- Explicit classical quotient functor `SimpCNSetCat.{u} ⥤ EPMetCat.{u}` (`Prop:CMetRe`). -/
def cmetReQuotientFunctor : SimpCNSetCat.{u} ⥤ EPMetCat.{u} where
  obj := cmetReQuotientObj
  map := cmetReQuotientMap
  map_id S := by
    ext q; induction q using QuotPseudoEMetric.ind with | h p =>
    induction p using SigmaPseudoEMetric.induction with | h i x =>
    rcases i with ⟨_, _⟩; cases x; rfl
  map_comp α β := by
    ext q; induction q using QuotPseudoEMetric.ind with | h p =>
    induction p using SigmaPseudoEMetric.induction with | h i x =>
    rcases i with ⟨_, _⟩; cases x; rfl

/-- Evaluation of `cmetReQuotientFunctor.map` on representatives (`Prop:CMetRe`). -/
@[simp] theorem cmetReQuotientFunctor_map_cmetReMk {S S' : SimpCNSetCat.{u}} (α : S ⟶ S')
    (n : ℕ) (s : (S.obj (op ⦋n⦌)).carrier)
    (x : MetricSimplex n (CNSetCat.norm (X := S.obj (op ⦋n⦌)) s)) :
    cmetReQuotientFunctor.map α (cmetReMk S n s x) =
      cmetReMk S' n (α.app (op ⦋n⦌) s) ⟨x.toSimplex⟩ := rfl

/-- In `M(X, ‖·‖)(a)`, every section element has norm at most `a`. -/
theorem norm_le_of_mSection {X : CNSetCat.{u}} {a : ℝ≥0}
    (ms : MSection X (nonBotENNRealDualEquivNNReal.symm a).1) :
    CNSetCat.norm (mSectionGet (nonBotENNRealDualEquivNNReal.symm a).2 ms) ≤ a := by
  simpa only [CNSetCat.norm_def, nonBotENNRealDualEquivNNReal.apply_symm_apply] using
    nonBotENNRealDualEquivNNReal_le_iff.mp (mSectionGet_le _ ms)

/-- Inequality `(nonBotENNRealDualEquivNNReal.symm (CNSetCat.norm s)).1 ≤ (X.val s).1`. -/
theorem mSectionOfNorm_le {X : CNSetCat.{u}} (s : X.carrier) :
    (nonBotENNRealDualEquivNNReal.symm (CNSetCat.norm s)).1 ≤ (X.val s).1 :=
  le_of_eq (congrArg Subtype.val (nonBotENNRealDualEquivNNReal.symm_apply_apply (X.val s)))

/-- Canonical section of `M(X, ‖·‖)` at level `‖s‖` given by `s` itself. -/
def mSectionOfNorm {X : CNSetCat.{u}} (s : X.carrier) :
    MSection X (nonBotENNRealDualEquivNNReal.symm (CNSetCat.norm s)).1 :=
  MSection.elem (nonBotENNRealDualEquivNNReal.symm (CNSetCat.norm s)).2 s (mSectionOfNorm_le s)

private theorem mSectionGet_mSectionMap {L : Type u} [PartialOrder L] [OrderBot L]
    {X Y : CValCat.{u, v} L} (f : X ⟶ Y) {a : L} (ha : a ≠ ⊥) (s : MSection X a) :
    mSectionGet ha (mSectionMap f a s) = f (mSectionGet ha s) := by
  cases s with
  | bot h => exact False.elim (ha h)
  | elem _ _ _ => rfl

private theorem sm_map_dualHom (S : SimpCNSetCat.{u}) {m n : ℕ} {a b : ℝ≥0}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (hab : a ≤ b) (s : (S.obj (op ⦋n⦌)).carrier)
    (hs : (nonBotENNRealDualEquivNNReal.symm a).1 ≤ ((S.obj (op ⦋n⦌)).val s).1) :
    ((equivSimpCNSetSNSet.{u}).functor.obj S).obj.map (f ×ₘ dualHomOfLE hab).op
        (MSection.elem (nonBotENNRealDualEquivNNReal.symm a).2 s hs) =
      MSection.elem (nonBotENNRealDualEquivNNReal.symm b).2 (S.map f.op s)
        (((leOfHom (dualHomOfLE hab)).trans hs).trans ((S.map f.op).val_le' s)) :=
  smFunctor_obj_map_elem isTotallyConnected_ennreal_dual S f
    (leOfHom (dualHomOfLE hab)) _ _ s hs

/-- Quotient comparison map `φ̃ : MetReQuotient (SM S) ⟶ CMetReQuotient S` (`Prop:CMetRe`). -/
def cmetRePhi (S : SimpCNSetCat.{u}) :
    metReQuotientObj ((equivSimpCNSetSNSet.{u}).functor.obj S) ⟶ cmetReQuotientObj S :=
  let S' := (equivSimpCNSetSNSet.{u}).functor.obj S
  let pre : NonExpansiveMap (MetRePre S') (CMetReQuotient S) :=
    QuotPseudoEMetric.compMk (cmetReSetoid S) (SigmaPseudoEMetric.descMap fun q ↦
      (SigmaPseudoEMetric.mkMap (CMetReSummand S)
        ⟨q.1, mSectionGet (nonBotENNRealDualEquivNNReal.symm q.2.1).2 q.2.2⟩).comp
        (uliftMetricSimplexScale (norm_le_of_mSection q.2.2)))
  PseudoEMetricCat.ofHom <| QuotPseudoEMetric.liftMap pre fun _ _ hpq ↦
    metReLift_sound pre (fun {m n a b} f hab ms x ↦ by
      let A := nonBotENNRealDualEquivNNReal.symm a; let s := mSectionGet A.2 ms
      have hmap_ms := (congrArg (S'.obj.map (f ×ₘ dualHomOfLE hab).op)
        (mSection_elem_get A.2 ms).symm).trans (sm_map_dualHom S f hab s (mSectionGet_le A.2 ms))
      have hget : mSectionGet (nonBotENNRealDualEquivNNReal.symm b).2
          (S'.obj.map (f ×ₘ dualHomOfLE hab).op ms) = S.map f.op s := by rw [hmap_ms]; rfl
      exact (cmetReMk_congr hget x.toSimplex).trans (cmetReMk_rel S f s ⟨x.toSimplex⟩)) hpq

/-- Evaluation of `cmetRePhi` on representatives (`Prop:CMetRe`). -/
@[simp] theorem cmetRePhi_metReMk (S : SimpCNSetCat.{u}) (n : ℕ) (a : ℝ≥0)
    (ms : ((equivSimpCNSetSNSet.{u}).functor.obj S).obj.obj
      (op (⦋n⦌, (nonBotENNRealDualEquivNNReal.symm a).1))) (x : MetricSimplex n a) :
    cmetRePhi S (metReMk _ n a ms x) =
      cmetReMk S n (mSectionGet (nonBotENNRealDualEquivNNReal.symm a).2 ms) ⟨x.toSimplex⟩ := rfl

/-- Inverse quotient comparison map `ψ̃ : CMetReQuotient S ⟶ MetReQuotient (SM S)`
(`Prop:CMetRe`), transporting along `𝟙 ⦋m⦌` from `‖S(f)(s)‖` to `‖s‖` and then along `f`. -/
def cmetRePsi (S : SimpCNSetCat.{u}) :
    cmetReQuotientObj S ⟶ metReQuotientObj ((equivSimpCNSetSNSet.{u}).functor.obj S) :=
  let S' := (equivSimpCNSetSNSet.{u}).functor.obj S
  let pre : NonExpansiveMap (CMetRePre S) (MetReQuotient S') :=
    QuotPseudoEMetric.compMk (metReSetoid S') (SigmaPseudoEMetric.descMap fun q ↦
      SigmaPseudoEMetric.mkMap (MetReSummand S') ⟨q.1, CNSetCat.norm q.2, mSectionOfNorm q.2⟩)
  PseudoEMetricCat.ofHom <| QuotPseudoEMetric.liftMap pre fun _ _ hpq ↦
    cmetReLift_sound pre (fun {m n} f s x ↦ by
      let a := CNSetCat.norm (X := S.obj (op ⦋m⦌)) (S.map f.op s)
      let b := CNSetCat.norm (X := S.obj (op ⦋n⦌)) s
      have hab : a ≤ b := (cnsetHom_val_le_iff (S.map f.op)).mp (S.map f.op).val_le' s
      let xb : MetricSimplex m b := ⟨x.toSimplex⟩
      have hid : S.map (𝟙 ⦋m⦌).op (S.map f.op s) = S.map f.op s := by rw [op_id, S.map_id]; rfl
      have h1 : S'.obj.map (𝟙 ⦋m⦌ ×ₘ dualHomOfLE hab).op (mSectionOfNorm (S.map f.op s)) =
          S'.obj.map (f ×ₘ dualHomOfLE le_rfl).op (mSectionOfNorm s) :=
        (sm_map_dualHom S (𝟙 ⦋m⦌) hab (S.map f.op s) (mSectionOfNorm_le _)).trans
          ((by congr 1 : MSection.elem _ (S.map (𝟙 ⦋m⦌).op (S.map f.op s)) _ =
            MSection.elem _ (S.map f.op s) _).trans
              (sm_map_dualHom S f le_rfl s (mSectionOfNorm_le s)).symm)
      have hstep1 := (metReMk_rel S' (𝟙 ⦋m⦌) hab (mSectionOfNorm (S.map f.op s)) xb).trans
        (congrArg (metReMk S' m a (mSectionOfNorm (S.map f.op s))) (metricSimplex_id_map x))
      exact hstep1.symm.trans ((congrArg (fun t ↦ metReMk S' m b t xb) h1).trans
        (metReMk_rel S' f le_rfl (mSectionOfNorm s) xb))) hpq

/-- Evaluation of `cmetRePsi` on representatives (`Prop:CMetRe`). -/
@[simp] theorem cmetRePsi_cmetReMk (S : SimpCNSetCat.{u}) (n : ℕ) (s : (S.obj (op ⦋n⦌)).carrier)
    (x : MetricSimplex n (CNSetCat.norm (X := S.obj (op ⦋n⦌)) s)) :
    cmetRePsi S (cmetReMk S n s x) =
      metReMk ((equivSimpCNSetSNSet.{u}).functor.obj S) n (CNSetCat.norm s)
        (mSectionOfNorm s) x := rfl

/-- Explicit quotient isomorphism `metReQuotientObj (SM S) ≅ cmetReQuotientObj S`
(`Prop:CMetRe`). -/
def cmetReQuotientIso (S : SimpCNSetCat.{u}) :
    metReQuotientObj ((equivSimpCNSetSNSet.{u}).functor.obj S) ≅ cmetReQuotientObj S where
  hom := cmetRePhi S
  inv := cmetRePsi S
  hom_inv_id := by
    ext q; induction q using QuotPseudoEMetric.ind with | h p =>
    induction p using SigmaPseudoEMetric.induction with | h i x =>
    rcases i with ⟨n, a, ms⟩; cases x with | up x =>
    let S' := (equivSimpCNSetSNSet.{u}).functor.obj S
    let A := nonBotENNRealDualEquivNNReal.symm a; let s := mSectionGet A.2 ms
    have hba : CNSetCat.norm (X := S.obj (op ⦋n⦌)) s ≤ a := norm_le_of_mSection ms
    have hid : S.map (𝟙 ⦋n⦌).op s = s := by rw [op_id, S.map_id]; rfl
    have hms : S'.obj.map (𝟙 ⦋n⦌ ×ₘ dualHomOfLE hba).op (mSectionOfNorm s) = ms :=
      (sm_map_dualHom S (𝟙 ⦋n⦌) hba s (mSectionOfNorm_le s)).trans
        ((by congr 1 : MSection.elem A.2 (S.map (𝟙 ⦋n⦌).op s) _ =
          MSection.elem A.2 s (mSectionGet_le A.2 ms)).trans (mSection_elem_get A.2 ms))
    exact (hms ▸ ((metReMk_rel S' (𝟙 ⦋n⦌) hba (mSectionOfNorm s) x).trans
      (congrArg (metReMk S' n (CNSetCat.norm s) (mSectionOfNorm s))
        (metricSimplex_id_map ⟨x.toSimplex⟩)))).symm
  inv_hom_id := by
    ext q; induction q using QuotPseudoEMetric.ind with | h p =>
    induction p using SigmaPseudoEMetric.induction with | h i x =>
    rcases i with ⟨_, _⟩; cases x with | up x => cases x; rfl

/-- Natural isomorphism `classicalMetricRealization ≅ cmetReQuotientFunctor` (`Prop:CMetRe`). -/
def classicalMetricRealizationNatIsoQuotient :
    classicalMetricRealization.{u} ≅ cmetReQuotientFunctor.{u} :=
  (Functor.isoWhiskerLeft (equivSimpCNSetSNSet.{u}).functor
      metricRealizationNatIsoQuotient.{u}).trans <|
    NatIso.ofComponents cmetReQuotientIso fun {S S'} α ↦ by
      ext q; induction q using QuotPseudoEMetric.ind with | h p =>
      induction p using SigmaPseudoEMetric.induction with | h i x =>
      rcases i with ⟨n, a, ms⟩; cases x with | up x =>
      exact cmetReMk_congr (mSectionGet_mSectionMap (α.app (op ⦋n⦌)) _ ms) x.toSimplex

end ClassicalMetricRealizationSection

/-! ## Section 4.3: Lipschitz Maps and Best Lipschitz Constant (`Def:Lipschitz`) -/

section LipschitzMapsSection

/-- A nonnegative real `c` is a Lipschitz constant for `f : M → N` (`Def:Lipschitz`). -/
def IsLipschitzConst (M : Type u) (N : Type v) [PseudoEMetricSpace M] [PseudoEMetricSpace N]
    (f : M → N) (c : ℝ≥0) : Prop := LipschitzWith c f

/-- Characterization of `IsLipschitzConst` via pairwise extended distances (`Def:Lipschitz`). -/
theorem isLipschitzConst_iff (M : Type u) (N : Type v) [PseudoEMetricSpace M]
    [PseudoEMetricSpace N] (f : M → N) (c : ℝ≥0) :
    IsLipschitzConst M N f c ↔ ∀ x y : M, edist (f x) (f y) ≤ (c : ℝ≥0∞) * edist x y := Iff.rfl

/-- Best Lipschitz constant `inf { c : ℝ≥0 | LipschitzWith c f }` (`Def:Lipschitz`). -/
def bestLipConst (M : Type u) (N : Type v) [PseudoEMetricSpace M] [PseudoEMetricSpace N]
    (f : M → N) : ℝ≥0 := sInf (Set.ofPred fun c : ℝ≥0 ↦ LipschitzWith c f)

/-- Definitional formula for `bestLipConst`. -/
theorem bestLipConst_def (M : Type u) (N : Type v) [PseudoEMetricSpace M] [PseudoEMetricSpace N]
    (f : M → N) : bestLipConst M N f = sInf (Set.ofPred fun c : ℝ≥0 ↦ LipschitzWith c f) := rfl

/-- Any Lipschitz constant `c` of `f` bounds `bestLipConst M N f` above. -/
theorem bestLipConst_le {M : Type u} {N : Type v} [PseudoEMetricSpace M] [PseudoEMetricSpace N]
    {f : M → N} {c : ℝ≥0} (hc : LipschitzWith c f) : bestLipConst M N f ≤ c :=
  csInf_le (OrderBot.bddBelow _) hc

/-- Lower bound criterion for `bestLipConst M N f` when `f` is Lipschitz. -/
theorem le_bestLipConst {M : Type u} {N : Type v} [PseudoEMetricSpace M] [PseudoEMetricSpace N]
    {f : M → N} (hne : ∃ c : ℝ≥0, LipschitzWith c f)
    {a : ℝ≥0} (ha : ∀ c : ℝ≥0, LipschitzWith c f → a ≤ c) : a ≤ bestLipConst M N f :=
  le_csInf hne ha

/-- Whenever `M` has finite extended distances (`∀ x y, edist x y ≠ ⊤`) and `f` is Lipschitz,
`bestLipConst M N f` is itself a Lipschitz constant for `f` (`Def:Lipschitz`). -/
theorem lipschitzWith_bestLipConst_of_ne_top {M : Type u} {N : Type v} [PseudoEMetricSpace M]
    [PseudoEMetricSpace N] {f : M → N} (hfin : ∀ x y : M, edist x y ≠ ⊤)
    (hne : ∃ c : ℝ≥0, LipschitzWith c f) : LipschitzWith (bestLipConst M N f) f := by
  intro x y; obtain ⟨c₀, hc₀⟩ := id hne
  rcases eq_or_ne (edist x y) 0 with hd0 | hd0
  · simpa [hd0] using (by simpa [hd0] using hc₀ x y : edist (f x) (f y) ≤ 0)
  · let r : ℝ≥0∞ := edist (f x) (f y) / edist x y
    have hr_le : ∀ c ∈ (Set.ofPred fun c : ℝ≥0 ↦ LipschitzWith c f), r ≤ (c : ℝ≥0∞) :=
      fun c hc ↦ ENNReal.div_le_of_le_mul' (by rw [mul_comm]; exact hc x y)
    have hr_top : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hr_le c₀ hc₀)
    have hcoe : r ≤ (bestLipConst M N f : ℝ≥0∞) := by
      have hr_nn : r.toNNReal ≤ bestLipConst M N f := le_bestLipConst hne fun c hc ↦
        ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal hr_top).symm ▸ hr_le c hc)
      simpa only [ENNReal.coe_toNNReal hr_top] using ENNReal.coe_le_coe.mpr hr_nn
    exact (ENNReal.div_mul_cancel hd0 (hfin x y)).symm.le.trans (mul_le_mul' hcoe le_rfl)

/-- `MetricSimplex n a → M` is `1`-Lipschitz iff `MetricSimplex n 1 → M` is `a`-Lipschitz. -/
theorem lipschitzWith_one_metricSimplex_iff {n : ℕ} {a : ℝ≥0} {M : Type v} [PseudoEMetricSpace M]
    (f : StdSimplex ℝ (Fin (n + 1)) → M) :
    LipschitzWith 1 (fun x : MetricSimplex n a ↦ f x.toSimplex) ↔
      LipschitzWith a (fun x : MetricSimplex n 1 ↦ f x.toSimplex) := by
  constructor <;> intro h x y <;> simpa [metricSimplex_edist_eq] using h ⟨x.toSimplex⟩ ⟨y.toSimplex⟩

/-- Scaling of `LipschitzWith` between `MetricSimplex n a` and `MetricSimplex n 1`. -/
theorem lipschitzWith_metricSimplex_iff {n : ℕ} {a c : ℝ≥0} {M : Type v} [PseudoEMetricSpace M]
    (f : StdSimplex ℝ (Fin (n + 1)) → M) :
    LipschitzWith c (fun x : MetricSimplex n a ↦ f x.toSimplex) ↔
      LipschitzWith (c * a) (fun x : MetricSimplex n 1 ↦ f x.toSimplex) := by
  constructor <;> intro h x y <;>
    simpa [metricSimplex_edist_eq, mul_assoc] using h ⟨x.toSimplex⟩ ⟨y.toSimplex⟩

/-- Relating `bestLipConst` on `MetricSimplex n 1` and `MetricSimplex n a` (`a ≠ 0`). -/
theorem bestLipConst_scale {n : ℕ} {a : ℝ≥0} (ha : a ≠ 0) {M : Type v} [PseudoEMetricSpace M]
    (f : StdSimplex ℝ (Fin (n + 1)) → M) :
    bestLipConst (MetricSimplex n 1) M (fun x ↦ f x.toSimplex) =
      a * bestLipConst (MetricSimplex n a) M (fun x ↦ f x.toSimplex) := by
  by_cases hne : ∃ c : ℝ≥0, LipschitzWith c (fun x : MetricSimplex n a ↦ f x.toSimplex)
  · obtain ⟨c, hc⟩ := id hne
    have hne1 : ∃ k : ℝ≥0, LipschitzWith k (fun x : MetricSimplex n 1 ↦ f x.toSimplex) :=
      ⟨c * a, (lipschitzWith_metricSimplex_iff f).mp hc⟩
    have h1 := (lipschitzWith_metricSimplex_iff f).mp
      (lipschitzWith_bestLipConst_of_ne_top metricSimplex_edist_ne_top hne)
    rw [mul_comm] at h1; refine le_antisymm (bestLipConst_le h1) ?_
    have hdiv : LipschitzWith (bestLipConst (MetricSimplex n 1) M (fun x ↦ f x.toSimplex) / a)
        (fun x : MetricSimplex n a ↦ f x.toSimplex) := by
      rw [lipschitzWith_metricSimplex_iff, div_mul_cancel₀ _ ha]
      exact lipschitzWith_bestLipConst_of_ne_top metricSimplex_edist_ne_top hne1
    exact (mul_le_mul' le_rfl (bestLipConst_le hdiv)).trans_eq (mul_div_cancel₀ _ ha)
  · have hne1 : ¬ ∃ c : ℝ≥0, LipschitzWith c (fun x : MetricSimplex n 1 ↦ f x.toSimplex) := by
      rintro ⟨c, hc⟩; exact hne ⟨c / a, (lipschitzWith_metricSimplex_iff f).mpr
        (by rwa [div_mul_cancel₀ _ ha])⟩
    have h0a : (Set.ofPred fun c : ℝ≥0 ↦
        LipschitzWith c (fun x : MetricSimplex n a ↦ f x.toSimplex)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun c hc ↦ hne ⟨c, hc⟩
    have h01 : (Set.ofPred fun c : ℝ≥0 ↦
        LipschitzWith c (fun x : MetricSimplex n 1 ↦ f x.toSimplex)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun c hc ↦ hne1 ⟨c, hc⟩
    simp [bestLipConst, h0a, h01]

/-- A map `σ : MetricSimplex n 1 → M` lifts to `MetricSimplex n a → M` (`1`-Lipschitz) iff
it is Lipschitz continuous with `bestLipConst ≤ a`. -/
theorem bestLipConst_le_iff_lipschitzWith_one {n : ℕ} {a : ℝ≥0} {M : Type v} [PseudoEMetricSpace M]
    (σ : MetricSimplex n 1 → M) :
    ((∃ c : ℝ≥0, LipschitzWith c σ) ∧ bestLipConst (MetricSimplex n 1) M σ ≤ a) ↔
      LipschitzWith 1 (fun x : MetricSimplex n a ↦ σ ⟨x.toSimplex⟩) := by
  constructor
  · rintro ⟨hne, hle⟩; exact (lipschitzWith_one_metricSimplex_iff (fun x ↦ σ ⟨x⟩)).mpr
      ((lipschitzWith_bestLipConst_of_ne_top metricSimplex_edist_ne_top hne).weaken hle)
  · intro h; have ha := (lipschitzWith_one_metricSimplex_iff (fun x ↦ σ ⟨x⟩)).mp h
    exact ⟨⟨a, ha⟩, bestLipConst_le ha⟩

/-- Type of Lipschitz continuous maps `M → N` (`Def:Lipschitz`). -/
abbrev LipSet (M : Type u) (N : Type v) [PseudoEMetricSpace M] [PseudoEMetricSpace N] :
    Type (max u v) := { f : M → N // ∃ c : ℝ≥0, LipschitzWith c f }

/-- Classical normed set `Lip(M, N)` normed by `bestLipConst` (`Def:Lipschitz`). -/
def lipClassicalNormedSet (M : Type u) (N : Type v) [PseudoEMetricSpace M]
    [PseudoEMetricSpace N] : CNSetCat.{max u v} :=
  CNSetCat.of (LipSet M N) (fun f ↦ bestLipConst M N f.1)

/-- Norm on `lipClassicalNormedSet` is `bestLipConst` (`Def:Lipschitz`). -/
@[simp] theorem lipClassicalNormedSet_norm (M : Type u) (N : Type v) [PseudoEMetricSpace M]
    [PseudoEMetricSpace N] (f : LipSet M N) :
    CNSetCat.norm (X := lipClassicalNormedSet M N) f = bestLipConst M N f.1 := rfl

end LipschitzMapsSection

/-! ## Section 4.3: Classical Singular Nerve and Classical Yoneda (`Prop:CSing`,
`Prop:ClassicalYoneda`) -/

section ClassicalSingularNerveAndYoneda

private theorem liftToTrueLevel_usvalNoBot {T₀ : USValNoBotCat.{0, u} ENNRealᵒᵈ}
    {n : SimplexCategory} {A : NonBot ENNRealᵒᵈ}
    {y : (usvalSliceVal ((usvalEquivUSValNoBot.{0, u} ENNRealᵒᵈ).inverse.obj T₀)
      n).obj.obj.obj (op A.1)}
    {φ₀ : T₀.obj.obj (op (n, A))} (hy : y = LiftBotVal.val A.2 φ₀) :
    let T := (usvalEquivUSValNoBot.{0, u} ENNRealᵒᵈ).inverse.obj T₀
    let l := liftToTrueLevel (usvalSliceVal T n) A y
    T₀.obj.map (𝟙 n ×ₘ homOfLE (show A ≤ l.1 from le_trueLevel _ A y)).op
        (liftBotValGet l.1.2 l.2.1) = φ₀ := by
  intro T l
  have h1 := usvalEquivUSValNoBot_inverse_obj_map_val ENNRealᵒᵈ T₀ (𝟙 n)
    (le_trueLevel (usvalSliceVal T n) A y) l.1.2 A.2 (liftBotValGet l.1.2 l.2.1)
  have h2 : T.obj.map (𝟙 n ×ₘ homOfLE (le_trueLevel (usvalSliceVal T n) A y)).op
      (LiftBotVal.val l.1.2 (liftBotValGet l.1.2 l.2.1)) = y :=
    (congrArg (T.obj.map (𝟙 n ×ₘ homOfLE _).op) (val_liftBotValGet l.1.2 l.2.1)).trans
      (liftToTrueLevel_res_eq (usvalSliceVal T n) A y)
  exact liftBotVal_val_inj (h1.symm.trans (h2.trans hy))

/-- Classical singular nerve `CSing := SC ∘ Sing : EPMetCat ⥤ SimpCNSetCat` (`Prop:CSing`). -/
def classicalSingularNerve : EPMetCat.{u} ⥤ SimpCNSetCat.{u} :=
  singularNerve.{u} ⋙ (equivSimpCNSetSNSet.{u}).inverse

/-- Adjunction `classicalMetricRealization ⊣ classicalSingularNerve` (`Prop:CSing`). -/
def classicalMetricRealizationAdj :
    classicalMetricRealization.{u} ⊣ classicalSingularNerve.{u} :=
  (equivSimpCNSetSNSet.{u}).toAdjunction.comp metricRealizationAdj.{u}

/-- Construct a section of `singularNerve.obj M` at `(n, A.1)` from `T(n, A) ⟶ M`. -/
def singularNerveMk {M : EPMetCat.{u}} {n : SimplexCategory} {A : NonBot ENNRealᵒᵈ}
    (φ : metricSimplexFunctor.{u}.obj (n, A) ⟶ M) :
    (usvalSliceVal (singularNerve.{u}.obj M) n).obj.obj.obj (op A.1) :=
  LiftBotVal.val A.2 (ULift.up φ)

/-- Extract the underlying morphism `T(n, A) ⟶ M` from a section of `singularNerve.obj M`. -/
def singularNerveGet {M : EPMetCat.{u}} {n : SimplexCategory} {A : NonBot ENNRealᵒᵈ}
    (x : (usvalSliceVal (singularNerve.{u}.obj M) n).obj.obj.obj (op A.1)) :
    metricSimplexFunctor.{u}.obj (n, A) ⟶ M := (liftBotValGet A.2 x).down

private theorem singularNerveMk_get {M : EPMetCat.{u}} {n : SimplexCategory}
    {A : NonBot ENNRealᵒᵈ}
    (x : (usvalSliceVal (singularNerve.{u}.obj M) n).obj.obj.obj (op A.1)) :
    singularNerveMk (singularNerveGet x) = x := val_liftBotValGet A.2 x

private theorem res_singularNerveMk {M : EPMetCat.{u}} {n : SimplexCategory}
    {A B : NonBot ENNRealᵒᵈ} (h : A.1 ≤ B.1)
    (φ : metricSimplexFunctor.{u}.obj (n, B) ⟶ M) :
    res (usvalSliceVal (singularNerve.{u}.obj M) n).obj.obj h (singularNerveMk φ) =
      singularNerveMk (metricSimplexFunctor.{u}.map (𝟙 n ×ₘ homOfLE h) ≫ φ) :=
  usvalEquivUSValNoBot_inverse_obj_map_val ENNRealᵒᵈ (singularNerveNoBot.{u}.obj M)
    (𝟙 n) h B.2 A.2 (ULift.up φ)

/-- Extract the underlying `MetricSimplex n.len 1 → M` map from a morphism out of `T(n, A)`. -/
def simplexMorToFun {M : EPMetCat.{u}} {n : SimplexCategory} {A : NonBot ENNRealᵒᵈ}
    (φ : metricSimplexFunctor.{u}.obj (n, A) ⟶ M) : MetricSimplex n.len 1 → M :=
  fun x ↦ φ (ULift.up ⟨x.toSimplex⟩)

/-- Underlying simplex maps of `T(n, A) ⟶ M` are `nonBotENNRealDualEquivNNReal A`-Lipschitz. -/
theorem lipschitzWith_simplexMorToFun {M : EPMetCat.{u}} {n : SimplexCategory}
    {A : NonBot ENNRealᵒᵈ} (φ : metricSimplexFunctor.{u}.obj (n, A) ⟶ M) :
    LipschitzWith (nonBotENNRealDualEquivNNReal A) (simplexMorToFun φ) := fun x y ↦ by
  have h : edist (φ (ULift.up ⟨x.toSimplex⟩)) (φ (ULift.up ⟨y.toSimplex⟩)) ≤
      edist (ULift.up.{u} (MetricSimplex.mk (a := nonBotENNRealDualEquivNNReal A) x.toSimplex))
        (ULift.up.{u} (MetricSimplex.mk (a := nonBotENNRealDualEquivNNReal A) y.toSimplex)) :=
    PseudoEMetricCat.nonExpansive φ _ _
  rw [ulift_metricSimplex_edist_eq] at h
  simpa only [simplexMorToFun, metricSimplex_edist_eq, ENNReal.coe_one, one_mul] using h

/-- Lift a Lipschitz map `σ : MetricSimplex n.len 1 → M` with `bestLipConst ≤ a` to `T(n, A) ⟶ M`.
-/
def funToSimplexMor {M : EPMetCat.{u}} {n : SimplexCategory} {A : NonBot ENNRealᵒᵈ}
    (σ : LipSet (MetricSimplex n.len 1) M)
    (hle : bestLipConst (MetricSimplex n.len 1) M σ.1 ≤ nonBotENNRealDualEquivNNReal A) :
    metricSimplexFunctor.{u}.obj (n, A) ⟶ M :=
  PseudoEMetricCat.ofHom
    { toFun := fun x ↦ σ.1 ⟨x.down.toSimplex⟩
      lipschitzWith_one' := fun x y ↦ by
        have h1 := (bestLipConst_le_iff_lipschitzWith_one σ.1).mp ⟨σ.2, hle⟩
        simpa [ULift.edist_eq] using h1 ⟨x.down.toSimplex⟩ ⟨y.down.toSimplex⟩ }

/-- `exactLevel` characterization for `singularNerve M` at `(n, A)` via `bestLipConst`
(`Prop:CSing`). -/
theorem exactLevel_singularNerve_iff (M : EPMetCat.{u}) (n : SimplexCategory)
    (A : NonBot ENNRealᵒᵈ)
    (x : (usvalSliceVal (singularNerve.{u}.obj M) n).obj.obj.obj (op A.1)) :
    x ∈ exactLevel (usvalSliceVal (singularNerve.{u}.obj M) n) A ↔
      bestLipConst (MetricSimplex n.len 1) M (simplexMorToFun (singularNerveGet x)) =
        nonBotENNRealDualEquivNNReal A := by
  let φ := singularNerveGet x; let σ := simplexMorToFun φ
  have hσ_le := bestLipConst_le (lipschitzWith_simplexMorToFun φ)
  constructor
  · intro hx; refine le_antisymm hσ_le ?_; by_contra hlt; have hlt' := lt_of_not_ge hlt
    let B := nonBotENNRealDualEquivNNReal.symm (bestLipConst (MetricSimplex n.len 1) M σ)
    have hAB : A.1 < B.1 := Subtype.coe_lt_coe.mpr
      ((nonBotENNRealDualEquivNNReal_le_iff (a := A) (b := B)).mpr
        (by simpa [B] using hlt'.le) |>.lt_of_ne fun h ↦
          hlt'.ne (by have h' := congrArg nonBotENNRealDualEquivNNReal h; simpa [B] using h'.symm))
    let ψ : metricSimplexFunctor.{u}.obj (n, B) ⟶ M :=
      funToSimplexMor ⟨σ, ⟨nonBotENNRealDualEquivNNReal A, lipschitzWith_simplexMorToFun φ⟩⟩
        (le_of_eq (nonBotENNRealDualEquivNNReal.apply_symm_apply _).symm)
    refine hx hAB (singularNerveMk ψ) ?_
    rw [res_singularNerveMk (A := A) (B := B) hAB.le ψ, ← singularNerveMk_get x]
    congr 1; apply PseudoEMetricCat.hom_ext; intro p
    refine congrArg φ (ULift.ext (MetricSimplex.ext ?_))
    change StdSimplex.map (𝟙 n : n ⟶ n).toOrderHom p.down.toSimplex = p.down.toSimplex
    rw [SimplexCategory.id_toOrderHom]; exact p.down.toSimplex.map_id
  · intro heq B hAB y hy
    have hB_ne : B ≠ ⊥ := fun hbot ↦ (hAB.trans_eq hbot).not_ge bot_le
    let B' : NonBot ENNRealᵒᵈ := ⟨B, hB_ne⟩; let ψ := singularNerveGet (A := B') y
    rw [← singularNerveMk_get (A := B') y, ← singularNerveMk_get x,
      res_singularNerveMk (A := A) (B := B') hAB.le ψ] at hy
    have hdown := congrArg ULift.down (liftBotVal_val_inj hy)
    have hfun : σ = simplexMorToFun ψ := by
      ext p; have hp := congrArg (fun k : metricSimplexFunctor.{u}.obj (n, A) ⟶ M ↦
        k (ULift.up ⟨p.toSimplex⟩)) hdown
      change ψ (ULift.up ⟨StdSimplex.map (𝟙 n : n ⟶ n).toOrderHom p.toSimplex⟩) =
        φ (ULift.up ⟨p.toSimplex⟩) at hp
      simpa [σ, simplexMorToFun, SimplexCategory.id_toOrderHom] using hp.symm
    have hlip_B := hfun ▸ bestLipConst_le (lipschitzWith_simplexMorToFun ψ)
    have hlt_B : nonBotENNRealDualEquivNNReal B' < nonBotENNRealDualEquivNNReal A :=
      lt_of_le_of_ne (nonBotENNRealDualEquivNNReal_le_iff.mp hAB.le) fun he ↦
        hAB.ne (congrArg Subtype.val (nonBotENNRealDualEquivNNReal.injective he.symm))
    exact hlt_B.not_ge (heq ▸ hlip_B)

/-- Levelwise isomorphism `CSing(M)_n ≅ Lip(Δ^{n.len, 1}, M)` in `CNSetCat` (`Prop:CSing`). -/
def csingObjIsoSimp (M : EPMetCat.{u}) (n : SimplexCategory) :
    (classicalSingularNerve.{u}.obj M).obj (op n) ≅
      lipClassicalNormedSet (MetricSimplex n.len 1) M :=
  CValCat.isoMk
    { toFun := fun p ↦
        let φ := singularNerveGet p.2.1
        ⟨simplexMorToFun φ, ⟨nonBotENNRealDualEquivNNReal p.1, lipschitzWith_simplexMorToFun φ⟩⟩
      invFun := fun σ ↦
        let b := bestLipConst (MetricSimplex n.len 1) M σ.1
        let A := nonBotENNRealDualEquivNNReal.symm b
        let φ := funToSimplexMor σ (nonBotENNRealDualEquivNNReal.apply_symm_apply b).ge
        ⟨A, ⟨singularNerveMk φ, (exactLevel_singularNerve_iff M n A _).mpr
          (show bestLipConst _ _ (simplexMorToFun φ) = nonBotENNRealDualEquivNNReal A from
            (nonBotENNRealDualEquivNNReal.apply_symm_apply b).symm)⟩⟩
      left_inv := fun ⟨A, ⟨x, hx⟩⟩ ↦ by
        let φ := singularNerveGet x
        let σ : LipSet (MetricSimplex n.len 1) M :=
          ⟨simplexMorToFun φ, ⟨nonBotENNRealDualEquivNNReal A, lipschitzWith_simplexMorToFun φ⟩⟩
        have hA : nonBotENNRealDualEquivNNReal.symm
            (bestLipConst (MetricSimplex n.len 1) M σ.1) = A := by
          rw [(exactLevel_singularNerve_iff M n A x).mp hx]
          exact nonBotENNRealDualEquivNNReal.symm_apply_apply A
        have hgen : ∀ (B : NonBot ENNRealᵒᵈ) (_hBA : B = A)
            (hle : bestLipConst (MetricSimplex n.len 1) M σ.1 ≤ nonBotENNRealDualEquivNNReal B)
            (hB : singularNerveMk (funToSimplexMor σ hle) ∈
              exactLevel (usvalSliceVal (singularNerve.{u}.obj M) n) B),
            (⟨B, ⟨singularNerveMk (funToSimplexMor σ hle), hB⟩⟩ :
              ((classicalSingularNerve.{u}.obj M).obj (op n)).carrier) = ⟨A, ⟨x, hx⟩⟩ := by
          intro B _ hle hB; subst B; refine congrArg (Sigma.mk _) (Subtype.ext ?_)
          exact (congrArg singularNerveMk (PseudoEMetricCat.hom_ext fun _ ↦ rfl)).trans
            (singularNerveMk_get x)
        exact hgen _ hA _ _
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl }
    fun ⟨A, ⟨x, hx⟩⟩ ↦ by
      change nonBotENNRealDualEquivNNReal.symm
        (bestLipConst (MetricSimplex n.len 1) M (simplexMorToFun (singularNerveGet x))) = A
      rw [(exactLevel_singularNerve_iff M n A x).mp hx]
      exact nonBotENNRealDualEquivNNReal.symm_apply_apply A

/-- Levelwise isomorphism `CSing(M)_n ≅ Lip(Δ^{n, 1}, M)` in `CNSetCat` (`eq:CSingObjObj`). -/
def csingObjIso (M : EPMetCat.{u}) (n : ℕ) :
    (classicalSingularNerve.{u}.obj M).obj (op ⦋n⦌) ≅
      lipClassicalNormedSet (MetricSimplex n 1) M := csingObjIsoSimp M ⦋n⦌

private theorem singularNerve_trueLevel_eval {M : EPMetCat.{u}} {n : SimplexCategory}
    {A : NonBot ENNRealᵒᵈ}
    {y : (usvalSliceVal (singularNerve.{u}.obj M) n).obj.obj.obj (op A.1)}
    {φ₀ : metricSimplexFunctor.{u}.obj (n, A) ⟶ M}
    (hy : y = LiftBotVal.val A.2 (ULift.up φ₀)) (x : MetricSimplex n.len 1) :
    simplexMorToFun (singularNerveGet (liftToTrueLevel
      (usvalSliceVal (singularNerve.{u}.obj M) n) A y).2.1) x =
      φ₀ (ULift.up ⟨x.toSimplex⟩) := by
  have hl := liftToTrueLevel_usvalNoBot (T₀ := singularNerveNoBot.{u}.obj M) hy
  have hx := congrArg (fun k : (singularNerveNoBot.{u}.obj M).obj.obj (op (n, A)) ↦
    (ULift.down k : metricSimplexFunctor.{u}.obj (n, A) ⟶ M) (ULift.up ⟨x.toSimplex⟩)) hl
  change (singularNerveGet (liftToTrueLevel (usvalSliceVal (singularNerve.{u}.obj M) n) A y).2.1)
      (metricSimplexFunctor.{u}.map (𝟙 n ×ₘ homOfLE _) (ULift.up ⟨x.toSimplex⟩)) =
    φ₀ (ULift.up ⟨x.toSimplex⟩) at hx
  rw [metricSimplexFunctor_map_apply, SimplexCategory.id_toOrderHom, OrderHom.id_coe,
    StdSimplex.map_id] at hx
  exact hx

private theorem csing_map_apply_simp (M : EPMetCat.{u}) {m n : SimplexCategory} (f : m ⟶ n)
    (σ : LipSet (MetricSimplex n.len 1) M) :
    ((csingObjIsoSimp M m).hom ((classicalSingularNerve.{u}.obj M).map f.op
      ((csingObjIsoSimp M n).inv σ))).1 =
      fun x : MetricSimplex m.len 1 ↦ σ.1 ⟨StdSimplex.map f.toOrderHom x.toSimplex⟩ := by
  have hmap := scFunctor_obj_map (singularNerve.{u}.obj M) f
  change ((csingObjIsoSimp M m).hom (((scFunctor.{0, u} ENNRealᵒᵈ).obj
    (singularNerve.{u}.obj M)).map f.op ((csingObjIsoSimp M n).inv σ))).1 = _
  rw [hmap]; let p := (csingObjIsoSimp M n).inv σ
  have hy : (usvalSliceMap (singularNerve.{u}.obj M) f).hom.hom.app (op p.1.1) p.2.1 =
      LiftBotVal.val p.1.2 (ULift.up (metricSimplexFunctor.{u}.map (f ×ₘ 𝟙 p.1) ≫
        singularNerveGet p.2.1)) := by
    have h0 := usvalEquivUSValNoBot_inverse_obj_map_val ENNRealᵒᵈ (singularNerveNoBot.{u}.obj M)
      f le_rfl p.1.2 p.1.2 (ULift.up (singularNerveGet p.2.1))
    exact (congrArg (fun t ↦ (usvalSliceMap (singularNerve.{u}.obj M) f).hom.hom.app
      (op p.1.1) t) (singularNerveMk_get p.2.1).symm).trans (h0.trans (by congr 1))
  ext x; exact singularNerve_trueLevel_eval hy x

/-- Simplicial action of `CSing(M)` along `f : ⦋m⦌ ⟶ ⦋n⦌`: `σ ↦ σ ∘ G(f)` (`eq:CSingObjMorph`). -/
theorem csing_map_apply (M : EPMetCat.{u}) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : LipSet (MetricSimplex n 1) M) :
    ((csingObjIso M m).hom ((classicalSingularNerve.{u}.obj M).map f.op
      ((csingObjIso M n).inv σ))).1 =
      fun x : MetricSimplex m 1 ↦ σ.1 ⟨StdSimplex.map f.toOrderHom x.toSimplex⟩ :=
  csing_map_apply_simp M f σ

private theorem classicalSingularNerve_map_apply_simp {M N : EPMetCat.{u}} (g : M ⟶ N)
    (n : SimplexCategory) (σ : LipSet (MetricSimplex n.len 1) M) :
    ((csingObjIsoSimp N n).hom (((classicalSingularNerve.{u}.map g).app (op n))
      ((csingObjIsoSimp M n).inv σ))).1 = fun x : MetricSimplex n.len 1 ↦ g (σ.1 x) := by
  have hmap := scFunctor_map_app (singularNerve.{u}.map g) n
  change ((csingObjIsoSimp N n).hom ((((scFunctor.{0, u} ENNRealᵒᵈ).map
    (singularNerve.{u}.map g)).app (op n)) ((csingObjIsoSimp M n).inv σ))).1 = _
  rw [hmap]; let p := (csingObjIsoSimp M n).inv σ
  have hy : (usvalSliceNatApp (singularNerve.{u}.map g) n).hom.hom.app (op p.1.1) p.2.1 =
      LiftBotVal.val p.1.2 (ULift.up (singularNerveGet p.2.1 ≫ g)) := by
    have h0 := usvalEquivUSValNoBot_inverse_map_app_val ENNRealᵒᵈ
      (singularNerveNoBot.{u}.map g) n p.1.2 (ULift.up (singularNerveGet p.2.1))
    exact (congrArg (fun k ↦ (usvalSliceNatApp (singularNerve.{u}.map g) n).hom.hom.app
      (op p.1.1) k) (singularNerveMk_get p.2.1).symm).trans h0
  ext x; exact singularNerve_trueLevel_eval hy x

/-- Morphism action of `CSing(g)` for `g : M ⟶ N`: `σ ↦ g ∘ σ` (`eq:CSingMorph`). -/
theorem classicalSingularNerve_map_apply {M N : EPMetCat.{u}} (g : M ⟶ N) (n : ℕ)
    (σ : LipSet (MetricSimplex n 1) M) :
    ((csingObjIso N n).hom (((classicalSingularNerve.{u}.map g).app (op ⦋n⦌))
      ((csingObjIso M n).inv σ))).1 = fun x : MetricSimplex n 1 ↦ g (σ.1 x) :=
  classicalSingularNerve_map_apply_simp g ⦋n⦌ σ

/-- Explicit Lipschitz-simplex model of the classical singular nerve (`Prop:CSing`). -/
def classicalSingularNerveModel : EPMetCat.{u} ⥤ SimpCNSetCat.{u} where
  obj M :=
    { obj := fun n ↦ lipClassicalNormedSet (MetricSimplex n.unop.len 1) M
      map := fun {n m} f ↦
        { toFun := fun σ ↦
            ⟨fun x ↦ σ.1 ⟨StdSimplex.map f.unop.toOrderHom x.toSimplex⟩,
              let ⟨c, hc⟩ := σ.2; ⟨c, fun x y ↦ (hc _ _).trans (mul_le_mul' le_rfl (by
                rw [metricSimplex_edist_eq, metricSimplex_edist_eq]
                exact mul_le_mul' le_rfl (edist_toPiLpOne_stdSimplexMap_le _ _ _)))⟩⟩
          val_le' := (cnsetHom_val_le_iff _).mpr fun σ ↦ le_bestLipConst σ.2 fun c hc ↦
            bestLipConst_le fun x y ↦ (hc _ _).trans (mul_le_mul' le_rfl (by
              rw [metricSimplex_edist_eq, metricSimplex_edist_eq]
              exact mul_le_mul' le_rfl (edist_toPiLpOne_stdSimplexMap_le _ _ _))) }
      map_id n := by
        apply CValHom.ext; funext σ; apply Subtype.ext; funext x
        change σ.1 ⟨StdSimplex.map (𝟙 n.unop : n.unop ⟶ n.unop).toOrderHom x.toSimplex⟩ = σ.1 x
        rw [SimplexCategory.id_toOrderHom, OrderHom.id_coe, StdSimplex.map_id]
      map_comp f g := by
        apply CValHom.ext; funext σ; apply Subtype.ext; funext x
        change σ.1 ⟨StdSimplex.map (g.unop ≫ f.unop).toOrderHom x.toSimplex⟩ =
          σ.1 ⟨StdSimplex.map f.unop.toOrderHom (StdSimplex.map g.unop.toOrderHom x.toSimplex)⟩
        rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, StdSimplex.map_comp] }
  map {M N} g :=
    { app := fun _ ↦
        { toFun := fun σ ↦ ⟨fun x ↦ g (σ.1 x),
            let ⟨c, hc⟩ := σ.2; ⟨c, fun x y ↦ (g.hom.edist_le _ _).trans (hc x y)⟩⟩
          val_le' := (cnsetHom_val_le_iff _).mpr fun σ ↦ le_bestLipConst σ.2 fun c hc ↦
            bestLipConst_le fun x y ↦ (g.hom.edist_le _ _).trans (hc x y) } }

/-- Natural isomorphism `classicalSingularNerve ≅ classicalSingularNerveModel` (`Prop:CSing`). -/
def csingNatIso : classicalSingularNerve.{u} ≅ classicalSingularNerveModel.{u} :=
  NatIso.ofComponents
    (fun M ↦ NatIso.ofComponents
      (fun n ↦ eqToIso (congrArg (classicalSingularNerve.{u}.obj M).obj (op_unop n).symm) ≪≫
        csingObjIsoSimp M n.unop)
      fun {n m} f ↦ by
        rcases n with ⟨n⟩; rcases m with ⟨m⟩; apply CValHom.ext; funext p
        have hp : p = (csingObjIsoSimp M n).inv ((csingObjIsoSimp M n).hom p) :=
          (ConcreteCategory.congr_hom (csingObjIsoSimp M n).hom_inv_id p).symm
        dsimp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp,
          ConcreteCategory.hom_ofHom]
        apply Subtype.ext; rw [hp]
        exact csing_map_apply_simp M f.unop ((csingObjIsoSimp M n).hom p))
    fun {M N} g ↦ by
      ext ⟨n⟩ p
      have hp : p = (csingObjIsoSimp M n).inv ((csingObjIsoSimp M n).hom p) :=
        (ConcreteCategory.congr_hom (csingObjIsoSimp M n).hom_inv_id p).symm
      dsimp only [NatTrans.comp_app, NatIso.ofComponents_hom_app, Iso.trans_hom, eqToIso_refl,
        Iso.refl_hom, Category.id_comp]
      apply Subtype.ext; rw [hp]
      exact classicalSingularNerve_map_apply_simp g n ((csingObjIsoSimp M n).hom p)

/-- Classical Yoneda embedding `Cy := SC ∘ y : Δ × NonBot ENNRealᵒᵈ ⥤ SimpCNSetCat`
(`Prop:ClassicalYoneda`). -/
def classicalYoneda : SimplexCategory × NonBot ENNRealᵒᵈ ⥤ SimpCNSetCat.{u} :=
  usvalYoneda.{0, u} ENNRealᵒᵈ isTotallyConnected_ennreal_dual ⋙ scFunctor.{0, u} ENNRealᵒᵈ

/-- Construct a section of `usvalYoneda.obj (m, A)` at `(n, B.1)` from `(n, B) ⟶ (m, A)`. -/
def yonedaMk {m n : SimplexCategory} {A B : NonBot ENNRealᵒᵈ} (h : (n, B) ⟶ (m, A)) :
    (usvalSliceVal ((usvalYoneda.{0, u} ENNRealᵒᵈ
      isTotallyConnected_ennreal_dual).obj (m, A)) n).obj.obj.obj (op B.1) :=
  LiftBotVal.val B.2 (ULift.up h)

/-- Extract the underlying morphism `(n, B) ⟶ (m, A)` from a section of `usvalYoneda`. -/
def yonedaGet {m n : SimplexCategory} {A B : NonBot ENNRealᵒᵈ}
    (x : (usvalSliceVal ((usvalYoneda.{0, u} ENNRealᵒᵈ
      isTotallyConnected_ennreal_dual).obj (m, A)) n).obj.obj.obj (op B.1)) :
    (n, B) ⟶ (m, A) := (liftBotValGet B.2 x).down

private theorem yonedaMk_get {m n : SimplexCategory} {A B : NonBot ENNRealᵒᵈ}
    (x : (usvalSliceVal ((usvalYoneda.{0, u} ENNRealᵒᵈ
      isTotallyConnected_ennreal_dual).obj (m, A)) n).obj.obj.obj (op B.1)) :
    yonedaMk.{u} (yonedaGet x) = x := val_liftBotValGet B.2 x

private theorem res_yonedaMk {m n : SimplexCategory} {A B C : NonBot ENNRealᵒᵈ}
    (h : B.1 ≤ C.1) (φ : (n, C) ⟶ (m, A)) :
    res (usvalSliceVal ((usvalYoneda.{0, u} ENNRealᵒᵈ
      isTotallyConnected_ennreal_dual).obj (m, A)) n).obj.obj h (yonedaMk.{u} φ) =
      yonedaMk.{u} ((𝟙 n ×ₘ homOfLE (show B ≤ C from h)) ≫ φ) :=
  usvalEquivUSValNoBot_inverse_obj_map_val ENNRealᵒᵈ
    ((usvalYonedaNoBot.{0, u} ENNRealᵒᵈ isTotallyConnected_ennreal_dual).obj (m, A))
    (𝟙 n) h C.2 B.2 (ULift.up φ)

/-- `exactLevel` characterization for `usvalYoneda` at `(m, A)` and `(n, B)`
(`Prop:ClassicalYoneda`). -/
theorem exactLevel_yoneda_iff (A : NonBot ENNRealᵒᵈ) (m n : SimplexCategory) (B : NonBot ENNRealᵒᵈ)
    (x : (usvalSliceVal ((usvalYoneda.{0, u} ENNRealᵒᵈ
      isTotallyConnected_ennreal_dual).obj (m, A)) n).obj.obj.obj (op B.1)) :
    x ∈ exactLevel (usvalSliceVal ((usvalYoneda.{0, u} ENNRealᵒᵈ
      isTotallyConnected_ennreal_dual).obj (m, A)) n) B ↔ B = A := by
  have hBA : B ≤ A := leOfHom (yonedaGet x).2; constructor
  · intro hx; by_contra hne
    have hlt : B.1 < A.1 := lt_of_le_of_ne hBA fun h ↦ hne (Subtype.ext h)
    refine hx hlt (yonedaMk.{u} ((yonedaGet x).1 ×ₘ 𝟙 A)) ?_
    rw [res_yonedaMk (B := B) (C := A) hlt.le, ← yonedaMk_get x]
    congr 1; exact Prod.hom_ext (Category.id_comp _) (Subsingleton.elim _ _)
  · rintro rfl C hAC y _
    have hC_ne : C ≠ ⊥ := fun hbot ↦ (hAC.trans_eq hbot).not_ge bot_le
    exact hAC.not_ge (leOfHom (yonedaGet (B := ⟨C, hC_ne⟩) y).2)

/-- Levelwise isomorphism `Cy(m, A)_n ≅ (ULift (n ⟶ m), const A)` in `CNSetCat.{u}`
(`eq:CyObj`). -/
def classicalYonedaObjULiftIso (A : NonBot ENNRealᵒᵈ) (m n : SimplexCategory) :
    (classicalYoneda.{u}.obj (m, A)).obj (op n) ≅
      CNSetCat.of (ULift.{u} (n ⟶ m)) (fun _ ↦ nonBotENNRealDualEquivNNReal A) :=
  CValCat.isoMk
    { toFun := fun p ↦ ULift.up (yonedaGet p.2.1).1
      invFun := fun f ↦ ⟨A, ⟨yonedaMk.{u} (f.down ×ₘ 𝟙 A),
        (exactLevel_yoneda_iff A m n A _).mpr rfl⟩⟩
      left_inv := fun ⟨B, ⟨x, hx⟩⟩ ↦ by
        obtain rfl : B = A := (exactLevel_yoneda_iff A m n B x).mp hx
        refine congrArg (Sigma.mk _) (Subtype.ext ?_)
        have hmk : yonedaMk.{u} ((yonedaGet x).1 ×ₘ 𝟙 B) = x := by
          rw [← yonedaMk_get x]; congr 1
        exact hmk
      right_inv := fun ⟨_⟩ ↦ rfl }
    fun ⟨B, ⟨x, hx⟩⟩ ↦ by
      obtain rfl : B = A := (exactLevel_yoneda_iff A m n B x).mp hx
      exact nonBotENNRealDualEquivNNReal.symm_apply_apply _

/-- Universe-`0` isomorphism `Cy([m], A)_n ≅ (⦋n⦌ ⟶ ⦋m⦌, const A)` (`eq:CyObj`). -/
def classicalYonedaObjIso (A : NonBot ENNRealᵒᵈ) (m n : ℕ) :
    (classicalYoneda.{0}.obj (⦋m⦌, A)).obj (op ⦋n⦌) ≅
      CNSetCat.of (⦋n⦌ ⟶ ⦋m⦌) (fun _ ↦ nonBotENNRealDualEquivNNReal A) :=
  (classicalYonedaObjULiftIso.{0} A ⦋m⦌ ⦋n⦌).trans (CValCat.isoMk Equiv.ulift fun _ ↦ rfl)

private theorem classicalYoneda_obj_map_u (A : NonBot ENNRealᵒᵈ)
    {m n k : SimplexCategory} (f : k ⟶ n) (h : n ⟶ m) :
    ((classicalYonedaObjULiftIso.{u} A m k).hom ((classicalYoneda.{u}.obj (m, A)).map f.op
        ((classicalYonedaObjULiftIso.{u} A m n).inv (ULift.up h)))).down = f ≫ h := by
  have hmap := scFunctor_obj_map
    ((usvalYoneda.{0, u} ENNRealᵒᵈ isTotallyConnected_ennreal_dual).obj (m, A)) f
  change ((classicalYonedaObjULiftIso.{u} A m k).hom (((scFunctor.{0, u} ENNRealᵒᵈ).obj
    ((usvalYoneda.{0, u} ENNRealᵒᵈ isTotallyConnected_ennreal_dual).obj (m, A))).map f.op
      ((classicalYonedaObjULiftIso.{u} A m n).inv (ULift.up h)))).down = _
  rw [hmap]; let p := (classicalYonedaObjULiftIso.{u} A m n).inv (ULift.up h)
  have hy : (usvalSliceMap ((usvalYoneda.{0, u} ENNRealᵒᵈ
        isTotallyConnected_ennreal_dual).obj (m, A)) f).hom.hom.app (op p.1.1) p.2.1 =
      LiftBotVal.val p.1.2 (ULift.up ((f ×ₘ 𝟙 p.1) ≫ yonedaGet p.2.1)) := by
    have h0 := usvalEquivUSValNoBot_inverse_obj_map_val ENNRealᵒᵈ
      ((usvalYonedaNoBot.{0, u} ENNRealᵒᵈ isTotallyConnected_ennreal_dual).obj (m, A))
      f le_rfl p.1.2 p.1.2 (ULift.up (yonedaGet p.2.1))
    exact (congrArg (fun t ↦ (usvalSliceMap ((usvalYoneda.{0, u} ENNRealᵒᵈ
      isTotallyConnected_ennreal_dual).obj (m, A)) f).hom.hom.app (op p.1.1) t)
      (yonedaMk_get p.2.1).symm).trans (h0.trans (by congr 1))
  exact (Category.id_comp _).symm.trans (congrArg (fun φ : (k, p.1) ⟶ (m, A) ↦ φ.1)
    (congrArg ULift.down (liftToTrueLevel_usvalNoBot hy)))

private theorem classicalYoneda_map_app_u {A B : NonBot ENNRealᵒᵈ} (hAB : A ≤ B)
    {m n k : SimplexCategory} (g : m ⟶ n) (h : k ⟶ m) :
    ((classicalYonedaObjULiftIso.{u} B n k).hom
        (((classicalYoneda.{u}.map (g ×ₘ homOfLE hAB)).app (op k))
          ((classicalYonedaObjULiftIso.{u} A m k).inv (ULift.up h)))).down = h ≫ g := by
  have hmap := scFunctor_map_app
    ((usvalYoneda.{0, u} ENNRealᵒᵈ isTotallyConnected_ennreal_dual).map (g ×ₘ homOfLE hAB)) k
  change ((classicalYonedaObjULiftIso.{u} B n k).hom ((((scFunctor.{0, u} ENNRealᵒᵈ).map
    ((usvalYoneda.{0, u} ENNRealᵒᵈ isTotallyConnected_ennreal_dual).map
      (g ×ₘ homOfLE hAB))).app (op k))
        ((classicalYonedaObjULiftIso.{u} A m k).inv (ULift.up h)))).down = _
  rw [hmap]; let p := (classicalYonedaObjULiftIso.{u} A m k).inv (ULift.up h)
  have hy : (usvalSliceNatApp ((usvalYoneda.{0, u} ENNRealᵒᵈ
        isTotallyConnected_ennreal_dual).map (g ×ₘ homOfLE hAB)) k).hom.hom.app
          (op p.1.1) p.2.1 =
      LiftBotVal.val p.1.2 (ULift.up (yonedaGet p.2.1 ≫ (g ×ₘ homOfLE hAB))) := rfl
  exact (Category.id_comp _).symm.trans (congrArg (fun φ : (k, p.1) ⟶ (n, B) ↦ φ.1)
    (congrArg ULift.down (liftToTrueLevel_usvalNoBot hy)))

/-- Simplicial action formula `Cy([m], A)(f)(h) = f ≫ h` (`eq:CyObjMorph`). -/
theorem classicalYoneda_obj_map_apply (A : NonBot ENNRealᵒᵈ) {m n k : ℕ}
    (f : ⦋k⦌ ⟶ ⦋n⦌) (h : ⦋n⦌ ⟶ ⦋m⦌) :
    (classicalYonedaObjIso A m k).hom
        ((classicalYoneda.{0}.obj (⦋m⦌, A)).map f.op ((classicalYonedaObjIso A m n).inv h)) =
      f ≫ h := classicalYoneda_obj_map_u.{0} A f h

/-- Morphism action formula `Cy(g, *)(h) = h ≫ g` (`eq:CyMorph`). -/
theorem classicalYoneda_map_app_apply {A B : NonBot ENNRealᵒᵈ} (hAB : A ≤ B) {m n k : ℕ}
    (g : ⦋m⦌ ⟶ ⦋n⦌) (h : ⦋k⦌ ⟶ ⦋m⦌) :
    (classicalYonedaObjIso B n k).hom
        (((classicalYoneda.{0}.map (g ×ₘ homOfLE hAB)).app (op ⦋k⦌))
          ((classicalYonedaObjIso A m k).inv h)) = h ≫ g :=
  classicalYoneda_map_app_u.{0} hAB g h

/-- Explicit model of the classical Yoneda embedding (`Prop:ClassicalYoneda`). -/
def classicalYonedaModel : SimplexCategory × NonBot ENNRealᵒᵈ ⥤ SimpCNSetCat.{u} where
  obj p :=
    { obj := fun n ↦
        CNSetCat.of (ULift.{u} (n.unop ⟶ p.1)) (fun _ ↦ nonBotENNRealDualEquivNNReal p.2)
      map := fun f ↦
        { toFun := fun h ↦ ULift.up (f.unop ≫ h.down), val_le' := fun _ ↦ le_rfl }
      map_id _ := by apply CValHom.ext; funext ⟨h⟩; apply ULift.ext; exact Category.id_comp h
      map_comp f g := by
        apply CValHom.ext; funext ⟨h⟩; apply ULift.ext; simp only [unop_comp]
        change (g.unop ≫ f.unop) ≫ h = g.unop ≫ (f.unop ≫ h); exact Category.assoc _ _ _ }
  map {p q} φ :=
    { app := fun _ ↦
        { toFun := fun h ↦ ULift.up (h.down ≫ φ.1)
          val_le' := fun _ ↦ by
            change nonBotENNRealDualEquivNNReal.symm (nonBotENNRealDualEquivNNReal p.2) ≤
              nonBotENNRealDualEquivNNReal.symm (nonBotENNRealDualEquivNNReal q.2)
            rw [nonBotENNRealDualEquivNNReal.symm_apply_apply,
              nonBotENNRealDualEquivNNReal.symm_apply_apply]
            exact leOfHom φ.2 }
      naturality := fun {X Y} f ↦ by
        apply CValHom.ext; funext ⟨h⟩; apply ULift.ext
        exact (Category.assoc f.unop h φ.1).symm }
  map_id p := NatTrans.ext (funext fun _ ↦
    CValHom.ext (funext fun ⟨h⟩ ↦ ULift.ext (Category.comp_id h)))
  map_comp {p q r} φ ψ := NatTrans.ext (funext fun _ ↦
    CValHom.ext (funext fun ⟨h⟩ ↦ ULift.ext (Category.assoc h φ.1 ψ.1)))

/-- Natural isomorphism `classicalYoneda ≅ classicalYonedaModel` (`Prop:ClassicalYoneda`). -/
def classicalYonedaNatIso : classicalYoneda.{u} ≅ classicalYonedaModel.{u} :=
  NatIso.ofComponents
    (fun ⟨m, A⟩ ↦ NatIso.ofComponents
      (fun n ↦ eqToIso (congrArg (classicalYoneda.{u}.obj (m, A)).obj (op_unop n).symm) ≪≫
        classicalYonedaObjULiftIso.{u} A m n.unop)
      fun {n k} f ↦ by
        rcases n with ⟨n⟩; rcases k with ⟨k⟩; apply CValHom.ext; funext p
        have hp : p = (classicalYonedaObjULiftIso.{u} A m n).inv
            ((classicalYonedaObjULiftIso.{u} A m n).hom p) :=
          (ConcreteCategory.congr_hom (classicalYonedaObjULiftIso.{u} A m n).hom_inv_id p).symm
        dsimp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp,
          ConcreteCategory.hom_ofHom]
        apply ULift.ext; rw [hp]
        exact classicalYoneda_obj_map_u.{u} A f.unop
          ((classicalYonedaObjULiftIso.{u} A m n).hom p).down)
    fun {p q} φ ↦ by
      rcases p with ⟨m, A⟩; rcases q with ⟨n, B⟩; ext ⟨k⟩ x
      have hx : x = (classicalYonedaObjULiftIso.{u} A m k).inv
          ((classicalYonedaObjULiftIso.{u} A m k).hom x) :=
        (ConcreteCategory.congr_hom (classicalYonedaObjULiftIso.{u} A m k).hom_inv_id x).symm
      dsimp only [NatTrans.comp_app, NatIso.ofComponents_hom_app, Iso.trans_hom, eqToIso_refl,
        Iso.refl_hom, Category.id_comp]
      apply ULift.ext; rw [hx, show φ = φ.1 ×ₘ homOfLE (leOfHom φ.2) from
        Prod.hom_ext rfl (Subsingleton.elim _ _)]
      exact classicalYoneda_map_app_u.{u} (leOfHom φ.2) φ.1
        ((classicalYonedaObjULiftIso.{u} A m k).hom x).down

end ClassicalSingularNerveAndYoneda

/-! ## Section 4.4: Spivak's Metric Realization (`Def:MetReSpivak`, `Lem:SpivakRelationship`) -/

section SpivakMetricRealizationSection

/-- Order-isomorphism functor `NonBot unitInterval ⥤ NonBot ENNRealᵒᵈ` induced by `-log`. -/
def negLogNonBotFunctor : NonBot unitInterval ⥤ NonBot ENNRealᵒᵈ where
  obj := localeIsoMapNonBot negLogDualLocaleIso
  map h := homOfLE (localeIsoMapNonBot_mono negLogDualLocaleIso (leOfHom h))

/-- Inverse order-isomorphism functor `NonBot ENNRealᵒᵈ ⥤ NonBot unitInterval` via `exp(-·)`. -/
def expNegNonBotFunctor : NonBot ENNRealᵒᵈ ⥤ NonBot unitInterval where
  obj := localeIsoMapNonBot negLogDualLocaleIso.symm
  map h := homOfLE (localeIsoMapNonBot_mono negLogDualLocaleIso.symm (leOfHom h))

/-- Nonnegative scale `-log(μ(s)) ∈ ℝ≥0` of an element `s` in a classical fuzzy set. -/
def spivakSimplexScale {X : CFuzCat.{u}} (s : X.carrier) : ℝ≥0 :=
  ⟨-Real.log (CFuzCat.strength s : ℝ),
    neg_nonneg.mpr (Real.log_nonpos (CFuzCat.strength s).2.1.le (CFuzCat.strength s).2.2)⟩

/-- Equality `-log(μ(s)) = ‖s‖_{CVal(i)(X)}` under `classicalFuzzyNormIso`
(`Lem:SpivakRelationship`). -/
theorem spivakSimplexScale_eq_norm (X : CFuzCat.{u}) (s : X.carrier) :
    spivakSimplexScale s = CNSetCat.norm (X := classicalFuzzyNormIso.hom.toFunctor.obj X) s :=
  NNReal.coe_inj.mp (classicalFuzzyNormIso_hom_norm X s).symm

/-- Reparametrized simplex functor `T' := T ∘ (id × -log) : Δ × (0, 1] ⥤ EPMetCat`
(`Def:MetReSpivak`). -/
def spivakSimplexFunctor : SimplexCategory × NonBot unitInterval ⥤ EPMetCat.{u} :=
  Functor.prod (𝟭 SimplexCategory) negLogNonBotFunctor ⋙ metricSimplexFunctor.{u}

/-- Condition (1) of `Cor:SimplicialKanExt` for `spivakSimplexFunctor`. -/
theorem spivakSimplexFunctor_isLevelwiseEpi : IsLevelwiseEpi spivakSimplexFunctor.{u} :=
  fun n _ _ h ↦ metricSimplexFunctor_isLevelwiseEpi n
    (localeIsoMapNonBot_mono negLogDualLocaleIso h)

/-- Condition (2) of `Cor:SimplicialKanExt` for `spivakSimplexFunctor`. -/
theorem spivakSimplexFunctor_hasUniqueCoverGluing :
    HasUniqueCoverGluing isTotallyConnected_unitInterval spivakSimplexFunctor.{u} := by
  intro n ι a c hc E f hcomp
  let a' := negLogNonBotFunctor.obj a; let c' : ι → NonBot ENNRealᵒᵈ :=
    fun i ↦ negLogNonBotFunctor.obj (c i)
  have hc' : IsBottomlessCover a' c' :=
    (congrArg negLogDualOrderIso hc).trans (negLogDualOrderIso.map_iSup _)
  refine metricSimplexFunctor_hasUniqueCoverGluing.{u} n a' c' hc' E f fun i j ↦ ?_
  let mij : NonBot unitInterval :=
    ⟨(c i).1 ⊓ (c j).1, isTotallyConnected_unitInterval (c i).2 (c j).2⟩
  let mij' : NonBot ENNRealᵒᵈ :=
    ⟨(c' i).1 ⊓ (c' j).1, isTotallyConnected_ennreal_dual (c' i).2 (c' j).2⟩
  have hij : negLogNonBotFunctor.obj mij = mij' :=
    Subtype.ext (map_inf negLogDualOrderIso (c i).1 (c j).1)
  have hme : metricSimplexFunctor.{u}.map ((Functor.prod (𝟭 _) negLogNonBotFunctor).map
        (𝟙 n ×ₘ homOfLE (show mij ≤ c i from inf_le_left))) ≫ f i =
      metricSimplexFunctor.{u}.map ((Functor.prod (𝟭 _) negLogNonBotFunctor).map
        (𝟙 n ×ₘ homOfLE (show mij ≤ c j from inf_le_right))) ≫ f j := hcomp i j
  have hm1 : (Functor.prod (𝟭 SimplexCategory) negLogNonBotFunctor).map
        (𝟙 n ×ₘ homOfLE (show mij ≤ c i from inf_le_left)) =
      (𝟙 n ×ₘ eqToHom hij) ≫ (𝟙 n ×ₘ homOfLE (show mij' ≤ c' i from inf_le_left)) :=
    Prod.hom_ext (Category.id_comp _).symm (Subsingleton.elim _ _)
  have hm2 : (Functor.prod (𝟭 SimplexCategory) negLogNonBotFunctor).map
        (𝟙 n ×ₘ homOfLE (show mij ≤ c j from inf_le_right)) =
      (𝟙 n ×ₘ eqToHom hij) ≫ (𝟙 n ×ₘ homOfLE (show mij' ≤ c' j from inf_le_right)) :=
    Prod.hom_ext (Category.id_comp _).symm (Subsingleton.elim _ _)
  rw [hm1, hm2, metricSimplexFunctor.{u}.map_comp, metricSimplexFunctor.{u}.map_comp] at hme
  have hepi : Epi (metricSimplexFunctor.{u}.map (𝟙 n ×ₘ eqToHom hij)) := by
    rw [show (𝟙 n ×ₘ eqToHom hij) = 𝟙 n ×ₘ homOfLE hij.le from
      Prod.hom_ext rfl (Subsingleton.elim _ _)]
    exact metricSimplexFunctor_isLevelwiseEpi n hij.le
  exact (cancel_epi _).mp ((Category.assoc _ _ _).symm.trans (hme.trans (Category.assoc _ _ _)))

/-- Pointwise left Kan extension existence for `spivakSimplexFunctor` (`Def:MetReSpivak`). -/
theorem hasPointwiseLeftKanExtension_spivakSimplex :
    (usvalYonedaNoBot.{0, u} unitInterval
      isTotallyConnected_unitInterval).HasPointwiseLeftKanExtension spivakSimplexFunctor.{u} :=
  hasPointwiseLeftKanExtension_usvalYonedaNoBot_of_hasCoproducts.{0, 0, u + 1, u}
    isTotallyConnected_unitInterval spivakSimplexFunctor.{u}

/-- Bottomless Spivak metric realization `SFuzNoBotCat ⥤ EPMetCat` (`Def:MetReSpivak`). -/
def spivakMetricRealizationNoBot : SFuzNoBotCat.{u} ⥤ EPMetCat.{u} :=
  @simplicialLanNoBot unitInterval _ isTotallyConnected_unitInterval EPMetCat.{u} _
    spivakSimplexFunctor.{u} hasPointwiseLeftKanExtension_spivakSimplex.{u}

/-- Bottomless Spivak singular nerve `EPMetCat ⥤ SFuzNoBotCat` (`Def:MetReSpivak`). -/
def spivakSingularNerveNoBot : EPMetCat.{u} ⥤ SFuzNoBotCat.{u} :=
  simplicialNerveNoBot.{0, 0, u + 1, u} isTotallyConnected_unitInterval spivakSimplexFunctor.{u}
    spivakSimplexFunctor_isLevelwiseEpi spivakSimplexFunctor_hasUniqueCoverGluing

/-- Bottomless Spivak adjunction (`Def:MetReSpivak`). -/
def spivakMetricRealizationNoBotAdj :
    spivakMetricRealizationNoBot.{u} ⊣ spivakSingularNerveNoBot.{u} :=
  @simplicialKanAdjunctionNoBot unitInterval _ isTotallyConnected_unitInterval EPMetCat.{u} _
    spivakSimplexFunctor.{u} spivakSimplexFunctor_isLevelwiseEpi
    spivakSimplexFunctor_hasUniqueCoverGluing hasPointwiseLeftKanExtension_spivakSimplex.{u}

/-- Spivak's metric realization `MetRe_{-log} : SFuzCat ⥤ EPMetCat` (`Def:MetReSpivak`). -/
def spivakMetricRealization : SFuzCat.{u} ⥤ EPMetCat.{u} :=
  @simplicialLan unitInterval _ isTotallyConnected_unitInterval EPMetCat.{u} _
    spivakSimplexFunctor.{u} hasPointwiseLeftKanExtension_spivakSimplex.{u}

/-- Spivak singular nerve `Sing_{-log} : EPMetCat ⥤ SFuzCat` (`Def:MetReSpivak`). -/
def spivakSingularNerve : EPMetCat.{u} ⥤ SFuzCat.{u} :=
  simplicialNerve.{0, 0, u + 1, u} isTotallyConnected_unitInterval spivakSimplexFunctor.{u}
    spivakSimplexFunctor_isLevelwiseEpi spivakSimplexFunctor_hasUniqueCoverGluing

/-- Adjunction `MetRe_{-log} ⊣ Sing_{-log}` (`Def:MetReSpivak`). -/
def spivakMetricRealizationAdj : spivakMetricRealization.{u} ⊣ spivakSingularNerve.{u} :=
  let _ := hasPointwiseLeftKanExtension_spivakSimplex.{u}
  simplicialKanAdjunction.{0, 0, u + 1, u} isTotallyConnected_unitInterval
    spivakSimplexFunctor.{u} spivakSimplexFunctor_isLevelwiseEpi
    spivakSimplexFunctor_hasUniqueCoverGluing

/-- `spivakMetricRealization` is a genuine left Kan extension (`Def:MetReSpivak`). -/
theorem isLeftKanExtension_spivakMetricRealization :
    spivakMetricRealization.{u}.IsLeftKanExtension
      (@simplicialLanUnit unitInterval _ isTotallyConnected_unitInterval EPMetCat.{u} _
        spivakSimplexFunctor.{u} hasPointwiseLeftKanExtension_spivakSimplex.{u}) :=
  @isLeftKanExtension_simplicialLan unitInterval _ isTotallyConnected_unitInterval EPMetCat.{u} _
    spivakSimplexFunctor.{u} hasPointwiseLeftKanExtension_spivakSimplex.{u}

/-- Classical variant of Spivak's metric realization `CMetRe_{-log} := MetRe_{-log} ∘ SM`
(`Sec:SpivakMetRe`). -/
def classicalSpivakMetricRealization : SimpCFuzCat.{u} ⥤ EPMetCat.{u} :=
  (equivSimpCFuzSFuz.{u}).functor ⋙ spivakMetricRealization.{u}

/-- Simplicial translation functor `CVal(i) : SimpCFuzCat ⥤ SimpCNSetCat` induced by
`classicalFuzzyNormIso` (`Lem:SpivakRelationship`). -/
abbrev cfuzToCNSetFunctor : SimpCFuzCat.{u} ⥤ SimpCNSetCat.{u} :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ CFuzCat.{u} CNSetCat.{u}).obj
    classicalFuzzyNormIso.{u}.hom.toFunctor

/-- Bottomless simplicial valued sets are preserved by pulling back along an order-isomorphism
functor `F : NonBot L₁ ⥤ NonBot L₂`. -/
theorem isUSValNoBot_precomp_localeIso {L₁ L₂ : Type w} [Order.Frame L₁] [Order.Frame L₂]
    (htc₁ : IsTotallyConnected L₁) (e : L₁ ≃o L₂) (F : NonBot L₁ ⥤ NonBot L₂)
    (hF : ∀ a : NonBot L₁, (F.obj a).1 = e a.1) (T : USValNoBotCat.{w, u} L₂) :
    IsUSValNoBot (L := L₁) ((Functor.prod (𝟭 SimplexCategory) F).op ⋙ T.obj) := by
  intro n; refine ⟨fun {ι} a c hc x hx ↦ ?_, fun a₁ a₂ h ↦ (T.property n).2 (leOfHom (F.map
    (homOfLE h)))⟩
  let b := F.obj a; let d : ι → NonBot L₂ := fun i ↦ F.obj (c i)
  have hd : IsBottomlessCover b d := by
    rw [isBottomlessCover_iff, hF a, hc, e.map_iSup]; exact iSup_congr fun i ↦ (hF (c i)).symm
  refine (T.property n).1 b d hd x fun i j hij ↦ ?_
  have hij' : (c i).1 ⊓ (c j).1 ≠ ⊥ := htc₁ (c i).2 (c j).2
  have hcomp := hx i j hij'
  let mij : NonBot L₁ := ⟨(c i).1 ⊓ (c j).1, hij'⟩
  let mij' : NonBot L₂ := ⟨(d i).1 ⊓ (d j).1, hij⟩
  have hinf : F.obj mij = mij' := Subtype.ext <|
    (hF mij).trans ((map_inf e (c i).1 (c j).1).trans (congrArg₂ (· ⊓ ·) (hF _).symm (hF _).symm))
  change T.obj.map ((Functor.prod (𝟭 SimplexCategory) F).map
      (𝟙 n ×ₘ homOfLE (show mij ≤ c i from inf_le_left))).op (x i) =
    T.obj.map ((Functor.prod (𝟭 SimplexCategory) F).map
      (𝟙 n ×ₘ homOfLE (show mij ≤ c j from inf_le_right))).op (x j) at hcomp
  have h1 : (Functor.prod (𝟭 SimplexCategory) F).map (𝟙 n ×ₘ homOfLE (show mij ≤ c i from
        inf_le_left)) = (𝟙 n ×ₘ eqToHom hinf) ≫ (𝟙 n ×ₘ homOfLE (show mij' ≤ d i from
          inf_le_left)) := Prod.hom_ext (Category.id_comp _).symm (Subsingleton.elim _ _)
  have h2 : (Functor.prod (𝟭 SimplexCategory) F).map (𝟙 n ×ₘ homOfLE (show mij ≤ c j from
        inf_le_right)) = (𝟙 n ×ₘ eqToHom hinf) ≫ (𝟙 n ×ₘ homOfLE (show mij' ≤ d j from
          inf_le_right)) := Prod.hom_ext (Category.id_comp _).symm (Subsingleton.elim _ _)
  rw [h1, h2, op_comp, op_comp, T.obj.map_comp, T.obj.map_comp] at hcomp
  have hinj : Function.Injective (T.obj.map (𝟙 n ×ₘ eqToHom hinf).op) := by
    rw [show 𝟙 n ×ₘ eqToHom hinf = 𝟙 n ×ₘ homOfLE hinf.le from
      Prod.hom_ext rfl (Subsingleton.elim _ _)]
    exact (T.property n).2 hinf.le
  exact hinj hcomp

/-- Natural isomorphism `X ≅ G.op ⋙ F.op ⋙ X` when `F ∘ G = id` on objects and morphisms. -/
def precompProdIso {P : Type*} [Category* P] {Q : Type*} [Category* Q]
    {F : P ⥤ Q} {G : Q ⥤ P}
    (hfg : ∀ q : Q, F.obj (G.obj q) = q)
    (hnat : ∀ {p q : Q} (φ : p ⟶ q), F.map (G.map φ) ≫ eqToHom (hfg q) = eqToHom (hfg p) ≫ φ)
    (X : Qᵒᵖ ⥤ Type u) : X ≅ G.op ⋙ F.op ⋙ X where
  hom := { app := fun q ↦ X.map (eqToHom (hfg q.unop)).op
           naturality := fun {p q} φ ↦ by
             dsimp; rw [← X.map_comp, ← X.map_comp]
             exact congrArg X.map (Quiver.Hom.unop_inj (by
               simpa only [unop_comp, Quiver.Hom.unop_op] using (hnat φ.unop).symm)) }
  inv := { app := fun q ↦ X.map (eqToHom (hfg q.unop).symm).op
           naturality := fun {p q} φ ↦ by
             dsimp; rw [← X.map_comp, ← X.map_comp]
             refine congrArg X.map (Quiver.Hom.unop_inj ?_)
             simpa [Category.assoc] using congrArg
               (fun k ↦ eqToHom (hfg q.unop).symm ≫ k ≫ eqToHom (hfg p.unop).symm) (hnat φ.unop) }
  hom_inv_id := NatTrans.ext (funext fun q ↦ by
    dsimp; rw [← X.map_comp]; exact (congrArg X.map (Quiver.Hom.unop_inj (by simp))).trans
      (X.map_id _))
  inv_hom_id := NatTrans.ext (funext fun q ↦ by
    dsimp; rw [← X.map_comp]; exact (congrArg X.map (Quiver.Hom.unop_inj (by simp))).trans
      (X.map_id _))

/-- Equivalence `SFuzNoBotCat.{u} ≌ SNSetNoBotCat.{u}` induced by `-log` and `exp(-·)`. -/
@[implicit_reducible]
def sfuzNoBotEquivSNSetNoBot : SFuzNoBotCat.{u} ≌ SNSetNoBotCat.{u} where
  functor :=
    { obj := fun S ↦ ⟨(Functor.prod (𝟭 SimplexCategory) expNegNonBotFunctor).op ⋙ S.obj,
        isUSValNoBot_precomp_localeIso isTotallyConnected_ennreal_dual negLogDualOrderIso.symm
          expNegNonBotFunctor (fun a ↦ localeHomFun_negLogDualLocaleIso_inv a.1) S⟩
      map := fun α ↦ ObjectProperty.homMk
        (Functor.whiskerLeft (Functor.prod (𝟭 SimplexCategory) expNegNonBotFunctor).op α.hom) }
  inverse :=
    { obj := fun T ↦ ⟨(Functor.prod (𝟭 SimplexCategory) negLogNonBotFunctor).op ⋙ T.obj,
        isUSValNoBot_precomp_localeIso isTotallyConnected_unitInterval negLogDualOrderIso
          negLogNonBotFunctor (fun a ↦ localeHomFun_negLogDualLocaleIso_hom a.1) T⟩
      map := fun α ↦ ObjectProperty.homMk
        (Functor.whiskerLeft (Functor.prod (𝟭 SimplexCategory) negLogNonBotFunctor).op α.hom) }
  unitIso := NatIso.ofComponents
    (fun S ↦
      let F := Functor.prod (𝟭 SimplexCategory) expNegNonBotFunctor
      let G := Functor.prod (𝟭 SimplexCategory) negLogNonBotFunctor
      let i := precompProdIso (F := F) (G := G)
        (fun p ↦ Prod.ext rfl (localeIsoMapNonBot_symm_apply negLogDualLocaleIso p.2))
        (fun _ ↦ Prod.hom_ext (by dsimp [F, G]; simp) (Subsingleton.elim _ _)) S.obj
      ⟨ObjectProperty.homMk i.hom, ObjectProperty.homMk i.inv,
        ObjectProperty.hom_ext _ i.hom_inv_id, ObjectProperty.hom_ext _ i.inv_hom_id⟩)
    fun α ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ (α.hom.naturality _).symm))
  counitIso := NatIso.ofComponents
    (fun T ↦
      let F := Functor.prod (𝟭 SimplexCategory) negLogNonBotFunctor
      let G := Functor.prod (𝟭 SimplexCategory) expNegNonBotFunctor
      let i := precompProdIso (F := F) (G := G)
        (fun p ↦ Prod.ext rfl (localeIsoMapNonBot_apply_symm negLogDualLocaleIso p.2))
        (fun _ ↦ Prod.hom_ext (by dsimp [F, G]; simp) (Subsingleton.elim _ _)) T.obj
      ⟨ObjectProperty.homMk i.inv, ObjectProperty.homMk i.hom,
        ObjectProperty.hom_ext _ i.inv_hom_id, ObjectProperty.hom_ext _ i.hom_inv_id⟩)
    fun α ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ (α.hom.naturality _).symm))
  functor_unitIso_comp S := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ by
    change S.obj.map _ ≫ S.obj.map _ = 𝟙 _
    rw [← S.obj.map_comp]
    exact (congrArg S.obj.map (Quiver.Hom.unop_inj (Prod.hom_ext (by simp)
      (Subsingleton.elim _ _)))).trans (S.obj.map_id _)))

/-- Natural isomorphism `spivakMetricRealizationNoBot ≅ sfuzNoBotEquivSNSetNoBot.functor ⋙`
`metricRealizationNoBot` via uniqueness of left adjoints (`Lem:SpivakRelationship`). -/
def spivakMetricRealizationNoBotIso :
    spivakMetricRealizationNoBot.{u} ≅
      sfuzNoBotEquivSNSetNoBot.{u}.functor ⋙ metricRealizationNoBot.{u} :=
  have hsing : spivakSingularNerveNoBot.{u} ≅
      singularNerveNoBot.{u} ⋙ sfuzNoBotEquivSNSetNoBot.{u}.inverse :=
    NatIso.ofComponents
      (fun _ ↦ ⟨ObjectProperty.homMk
          { app := fun _ ↦ ↾fun (φ : ULift _) ↦ ULift.up φ.down
            naturality := fun {_ _} _ ↦ by ext _; dsimp [spivakSimplexFunctor]; rfl },
        ObjectProperty.homMk
          { app := fun _ ↦ ↾fun (φ : ULift _) ↦ ULift.up φ.down
            naturality := fun {_ _} _ ↦ by ext _; dsimp [spivakSimplexFunctor]; rfl },
        ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ rfl)),
        ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ rfl))⟩)
      fun _ ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ rfl))
  Adjunction.leftAdjointUniq spivakMetricRealizationNoBotAdj.{u}
    ((sfuzNoBotEquivSNSetNoBot.{u}.toAdjunction.comp metricRealizationNoBotAdj.{u}).ofNatIsoRight
      hsing.symm)

/-- Convert an `MSection` at `exp(-A)` to an `MSection` at `A` under `classicalFuzzyNormIso`. -/
def msectionExpToNorm {X : CFuzCat.{u}} {A : NonBot ENNRealᵒᵈ} :
    MSection X (expNegNonBotFunctor.obj A).1 →
      MSection (classicalFuzzyNormIso.hom.toFunctor.obj X) A.1 := fun s ↦
  match s with
  | MSection.bot h => False.elim ((expNegNonBotFunctor.obj A).2 h)
  | MSection.elem _ v hv => MSection.elem A.2 v (negLogDualOrderIso.symm_apply_le.mp hv)

/-- Convert an `MSection` at `A` under `classicalFuzzyNormIso` to `exp(-A)`. -/
def msectionNormToExp {X : CFuzCat.{u}} {A : NonBot ENNRealᵒᵈ} :
    MSection (classicalFuzzyNormIso.hom.toFunctor.obj X) A.1 →
      MSection X (expNegNonBotFunctor.obj A).1 := fun s ↦
  match s with
  | MSection.bot h => False.elim (A.2 h)
  | MSection.elem _ v hv => MSection.elem (expNegNonBotFunctor.obj A).2 v
      (negLogDualOrderIso.symm_apply_le.mpr hv)

private theorem msectionExpToNorm_nat {X Y : CFuzCat.{u}} (f : X ⟶ Y)
    {A B : NonBot ENNRealᵒᵈ} (h : B ≤ A) (s : MSection X (expNegNonBotFunctor.obj A).1) :
    msectionExpToNorm (mSectionMap f _ (mSectionRes X (leOfHom (expNegNonBotFunctor.map
        (homOfLE h))) s)) =
      mSectionMap (classicalFuzzyNormIso.hom.toFunctor.map f) B.1
        (mSectionRes _ (Subtype.coe_le_coe.mpr h) (msectionExpToNorm s)) := by
  cases s with
  | bot hb => exact False.elim ((expNegNonBotFunctor.obj A).2 hb)
  | elem ha v hv =>
    have hL := mSectionRes_elem_of_ne_bot X (leOfHom (expNegNonBotFunctor.map (homOfLE h)))
      ha (expNegNonBotFunctor.obj B).2 v hv
    have hR := mSectionRes_elem_of_ne_bot (classicalFuzzyNormIso.hom.toFunctor.obj X)
      (Subtype.coe_le_coe.mpr h) A.2 B.2 v (negLogDualOrderIso.symm_apply_le.mp hv)
    dsimp only [msectionExpToNorm] at hR ⊢
    rw [hL, hR]; rfl

private theorem msectionNormToExp_nat {X Y : CFuzCat.{u}} (f : X ⟶ Y)
    {A B : NonBot ENNRealᵒᵈ} (h : B ≤ A)
    (s : MSection (classicalFuzzyNormIso.hom.toFunctor.obj X) A.1) :
    msectionNormToExp (mSectionMap (classicalFuzzyNormIso.hom.toFunctor.map f) B.1
        (mSectionRes _ (Subtype.coe_le_coe.mpr h) s)) =
      mSectionMap f _ (mSectionRes X (leOfHom (expNegNonBotFunctor.map (homOfLE h)))
        (msectionNormToExp s)) := by
  cases s with
  | bot hb => exact False.elim (A.2 hb)
  | elem ha v hv =>
    have hL := mSectionRes_elem_of_ne_bot (classicalFuzzyNormIso.hom.toFunctor.obj X)
      (Subtype.coe_le_coe.mpr h) ha B.2 v hv
    have hR := mSectionRes_elem_of_ne_bot X (leOfHom (expNegNonBotFunctor.map (homOfLE h)))
      (expNegNonBotFunctor.obj A).2 (expNegNonBotFunctor.obj B).2 v
      (negLogDualOrderIso.symm_apply_le.mpr hv)
    dsimp only [msectionNormToExp] at hR ⊢
    rw [hL, hR]; rfl

/-- Natural isomorphism comparing classical fuzzy sets with normed sets at the bottomless sheaf
level (`Lem:SpivakRelationship`). -/
def smCFuzNoBotIso :
    (equivSimpCFuzSFuz.{u}).functor ⋙ sfuzEquivSFuzNoBot.{u}.functor ⋙
        sfuzNoBotEquivSNSetNoBot.{u}.functor ≅
      cfuzToCNSetFunctor.{u} ⋙ (equivSimpCNSetSNSet.{u}).functor ⋙
        snsetEquivSNSetNoBot.{u}.functor :=
  NatIso.ofComponents
    (fun S ↦
      { hom := ObjectProperty.homMk
          { app := fun ⟨⟨n, A⟩⟩ ↦ ↾(msectionExpToNorm (X := S.obj (op n)) (A := A))
            naturality := fun {p q} φ ↦ ConcreteCategory.hom_ext _ _ fun s ↦ by
              rcases p with ⟨⟨n₁, A₁⟩⟩; rcases q with ⟨⟨n₂, A₂⟩⟩
              let S_fuz := (equivSimpCFuzSFuz.{u}).functor.obj S
              let S_nset := (equivSimpCNSetSNSet.{u}).functor.obj (cfuzToCNSetFunctor.obj S)
              let f := φ.unop.1; let hA := leOfHom φ.unop.2
              let hExp := localeIsoMapNonBot_mono negLogDualLocaleIso.symm hA
              have hL0 : ((sfuzEquivSFuzNoBot.{u}.functor.obj S_fuz).obj.map
                    ((Functor.prod (𝟭 SimplexCategory) expNegNonBotFunctor).map φ.unop).op) s =
                  mSectionMap (S.map f.op) (expNegNonBotFunctor.obj A₂).1
                    (mSectionRes (S.obj (op n₁))
                      (leOfHom (expNegNonBotFunctor.map (homOfLE hA))) s) := by
                have heq : (Functor.prod (𝟭 SimplexCategory) expNegNonBotFunctor).map φ.unop =
                    f ×ₘ homOfLE hExp := Prod.hom_ext rfl (Subsingleton.elim _ _)
                rw [heq]
                exact (ConcreteCategory.congr_hom (usvalEquivUSValNoBot_functor_obj_map
                    unitInterval S_fuz f hExp) s).trans
                  (smFunctor_obj_map_apply isTotallyConnected_unitInterval S f
                    (Subtype.coe_le_coe.mpr hExp) s)
              have hR0 : ((snsetEquivSNSetNoBot.{u}.functor.obj S_nset).obj.map φ)
                    (msectionExpToNorm s) =
                  mSectionMap (classicalFuzzyNormIso.hom.toFunctor.map (S.map f.op)) A₂.1
                    (mSectionRes _ (Subtype.coe_le_coe.mpr hA) (msectionExpToNorm s)) := by
                have heq : φ = (f ×ₘ homOfLE hA).op :=
                  Quiver.Hom.unop_inj (Prod.hom_ext rfl (Subsingleton.elim _ _))
                rw [heq]
                exact (ConcreteCategory.congr_hom (usvalEquivUSValNoBot_functor_obj_map
                    ENNRealᵒᵈ S_nset f hA) (msectionExpToNorm s)).trans
                  (smFunctor_obj_map_apply isTotallyConnected_ennreal_dual
                    (cfuzToCNSetFunctor.obj S) f (Subtype.coe_le_coe.mpr hA)
                    (msectionExpToNorm s))
              exact (congrArg msectionExpToNorm hL0).trans
                ((msectionExpToNorm_nat (S.map f.op) hA s).trans hR0.symm) }
        inv := ObjectProperty.homMk
          { app := fun ⟨⟨n, A⟩⟩ ↦ ↾(msectionNormToExp (X := S.obj (op n)) (A := A))
            naturality := fun {p q} φ ↦ ConcreteCategory.hom_ext _ _ fun s ↦ by
              rcases p with ⟨⟨n₁, A₁⟩⟩; rcases q with ⟨⟨n₂, A₂⟩⟩
              let S_fuz := (equivSimpCFuzSFuz.{u}).functor.obj S
              let S_nset := (equivSimpCNSetSNSet.{u}).functor.obj (cfuzToCNSetFunctor.obj S)
              let f := φ.unop.1; let hA := leOfHom φ.unop.2
              let hExp := localeIsoMapNonBot_mono negLogDualLocaleIso.symm hA
              have hL0 : ((snsetEquivSNSetNoBot.{u}.functor.obj S_nset).obj.map φ) s =
                  mSectionMap (classicalFuzzyNormIso.hom.toFunctor.map (S.map f.op)) A₂.1
                    (mSectionRes _ (Subtype.coe_le_coe.mpr hA) s) := by
                have heq : φ = (f ×ₘ homOfLE hA).op :=
                  Quiver.Hom.unop_inj (Prod.hom_ext rfl (Subsingleton.elim _ _))
                rw [heq]
                exact (ConcreteCategory.congr_hom (usvalEquivUSValNoBot_functor_obj_map
                    ENNRealᵒᵈ S_nset f hA) s).trans
                  (smFunctor_obj_map_apply isTotallyConnected_ennreal_dual
                    (cfuzToCNSetFunctor.obj S) f (Subtype.coe_le_coe.mpr hA) s)
              have hR0 : ((sfuzEquivSFuzNoBot.{u}.functor.obj S_fuz).obj.map
                    ((Functor.prod (𝟭 SimplexCategory) expNegNonBotFunctor).map φ.unop).op)
                    (msectionNormToExp s) =
                  mSectionMap (S.map f.op) (expNegNonBotFunctor.obj A₂).1
                    (mSectionRes (S.obj (op n₁))
                      (leOfHom (expNegNonBotFunctor.map (homOfLE hA))) (msectionNormToExp s)) := by
                have heq : (Functor.prod (𝟭 SimplexCategory) expNegNonBotFunctor).map φ.unop =
                    f ×ₘ homOfLE hExp := Prod.hom_ext rfl (Subsingleton.elim _ _)
                rw [heq]
                exact (ConcreteCategory.congr_hom (usvalEquivUSValNoBot_functor_obj_map
                    unitInterval S_fuz f hExp) (msectionNormToExp s)).trans
                  (smFunctor_obj_map_apply isTotallyConnected_unitInterval S f
                    (Subtype.coe_le_coe.mpr hExp) (msectionNormToExp s))
              exact (congrArg msectionNormToExp hL0).trans
                ((msectionNormToExp_nat (S.map f.op) hA s).trans hR0.symm) }
        hom_inv_id := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨⟨_, A⟩⟩ ↦
          ConcreteCategory.hom_ext _ _ fun s ↦ by
            cases s with
            | bot hb => exact False.elim ((expNegNonBotFunctor.obj A).2 hb)
            | elem _ _ _ => rfl))
        inv_hom_id := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨⟨_, A⟩⟩ ↦
          ConcreteCategory.hom_ext _ _ fun s ↦ by
            cases s with
            | bot hb => exact False.elim (A.2 hb)
            | elem _ _ _ => rfl)) })
    fun {S T} α ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨⟨n, A⟩⟩ ↦
      ConcreteCategory.hom_ext _ _ fun s ↦ by
        rcases (s : MSection (S.obj (op n)) (expNegNonBotFunctor.obj A).1) with h | ⟨_, _, _⟩
        · exact False.elim ((expNegNonBotFunctor.obj A).2 h)
        · rfl))

/-- `Lem:SpivakRelationship`: Spivak's classical metric realization is naturally isomorphic to
classical metric realization composed with `CVal(i)` (`cfuzToCNSetFunctor`). -/
def classicalSpivakMetricRealizationIsoClassicalMetricRealization :
    classicalSpivakMetricRealization.{u} ≅
      cfuzToCNSetFunctor.{u} ⋙ classicalMetricRealization.{u} :=
  (Functor.isoWhiskerLeft (equivSimpCFuzSFuz.{u}).functor
      (Functor.isoWhiskerLeft sfuzEquivSFuzNoBot.{u}.functor
        spivakMetricRealizationNoBotIso.{u})).trans
    (Functor.isoWhiskerRight smCFuzNoBotIso.{u} metricRealizationNoBot.{u})

/-- Metric simplex summand `Δ^{n, -log(μ(s))}` in Spivak's classical realization
(`Sec:SpivakMetRe`). -/
abbrev CMetReSpivakSummand (S : SimpCFuzCat.{u}) (q : Σ n : ℕ, (S.obj (op ⦋n⦌)).carrier) :
    Type u :=
  ULift.{u} (MetricSimplex q.1 (spivakSimplexScale (X := S.obj (op ⦋q.1⦌)) q.2))

/-- Disjoint union `∐_{s ∈ S} Δ^{n, -log(μ(s))}` prior to quotienting (`Sec:SpivakMetRe`). -/
abbrev CMetReSpivakPre (S : SimpCFuzCat.{u}) : Type u :=
  SigmaPseudoEMetric (CMetReSpivakSummand S)

/-- Generating relation `ι_{S(f)(s)}(x) ~_C ι_s(G(f)(x))` for `CMetRe_{-log}` (`Sec:SpivakMetRe`).
-/
inductive CMetReSpivakRel (S : SimpCFuzCat.{u}) :
    CMetReSpivakPre S → CMetReSpivakPre S → Prop where
  | rel {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : (S.obj (op ⦋n⦌)).carrier)
      (x : MetricSimplex m (spivakSimplexScale (X := S.obj (op ⦋m⦌)) (S.map f.op s))) :
      CMetReSpivakRel S (SigmaPseudoEMetric.mk ⟨m, S.map f.op s⟩ (ULift.up x))
        (SigmaPseudoEMetric.mk ⟨n, s⟩ (ULift.up ⟨StdSimplex.map f.toOrderHom x.toSimplex⟩))

/-- Equivalence relation `~_C` for `CMetRe_{-log}` (`Sec:SpivakMetRe`). -/
def cmetReSpivakSetoid (S : SimpCFuzCat.{u}) : Setoid (CMetReSpivakPre S) :=
  Relation.EqvGen.setoid (CMetReSpivakRel S)

/-- Explicit quotient space `(∐_{s ∈ S} Δ^{n, -log(μ(s))}) / ~_C` (`Sec:SpivakMetRe`). -/
def classicalSpivakQuotientObj (S : SimpCFuzCat.{u}) : EPMetCat.{u} :=
  PseudoEMetricCat.of (QuotPseudoEMetric (cmetReSpivakSetoid S))

/-- Canonical class `[ι_s(x)]` in `classicalSpivakQuotientObj S` (`Sec:SpivakMetRe`). -/
def cmetReSpivakMk (S : SimpCFuzCat.{u}) (n : ℕ) (s : (S.obj (op ⦋n⦌)).carrier)
    (x : MetricSimplex n (spivakSimplexScale (X := S.obj (op ⦋n⦌)) s)) :
    classicalSpivakQuotientObj S :=
  QuotPseudoEMetric.mk (cmetReSpivakSetoid S) (SigmaPseudoEMetric.mk ⟨n, s⟩ (ULift.up x))

/-- Explicit quotient functor `CMetRe_{-log}` on `SimpCFuzCat.{u}` (`Sec:SpivakMetRe`). -/
def classicalSpivakQuotientFunctor : SimpCFuzCat.{u} ⥤ EPMetCat.{u} where
  obj := classicalSpivakQuotientObj
  map {S S'} α :=
    let pre : NonExpansiveMap (CMetReSpivakPre S) (QuotPseudoEMetric (cmetReSpivakSetoid S')) :=
      QuotPseudoEMetric.compMk (cmetReSpivakSetoid S')
        (SigmaPseudoEMetric.descMap fun q ↦
          (SigmaPseudoEMetric.mkMap (CMetReSpivakSummand S') ⟨q.1, α.app (op ⦋q.1⦌) q.2⟩).comp
            (uliftMetricSimplexScale (NNReal.coe_le_coe.mp (neg_le_neg (Real.log_le_log
              (CFuzCat.strength (X := S.obj (op ⦋q.1⦌)) q.2).2.1
              ((cfuzHom_val_le_iff (α.app (op ⦋q.1⦌))).mp (α.app (op ⦋q.1⦌)).val_le' q.2))))))
    PseudoEMetricCat.ofHom <| QuotPseudoEMetric.liftMap pre fun _ _ hpq ↦ by
      induction hpq with
      | rel _ _ h =>
        cases h with | rel f s x =>
        have hnat := ConcreteCategory.congr_hom (α.naturality f.op) s
        have hcongr : ∀ {t : (S'.obj (op ⦋_⦌)).carrier}, α.app _ (S.map f.op s) = t → ∀ y,
            cmetReSpivakMk S' _ (α.app _ (S.map f.op s)) ⟨y⟩ = cmetReSpivakMk S' _ t ⟨y⟩ := by
          rintro _ rfl _; rfl
        change cmetReSpivakMk S' _ (α.app _ (S.map f.op s)) ⟨x.toSimplex⟩ =
          cmetReSpivakMk S' _ (α.app _ s) ⟨StdSimplex.map f.toOrderHom x.toSimplex⟩
        rw [hcongr hnat x.toSimplex]
        exact QuotPseudoEMetric.sound (Relation.EqvGen.rel _ _
          (CMetReSpivakRel.rel f (α.app (op ⦋_⦌) s) ⟨x.toSimplex⟩))
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  map_id S := by
    ext q; induction q using QuotPseudoEMetric.ind with | h p =>
    induction p using SigmaPseudoEMetric.induction with | h i x =>
    rcases i with ⟨_, _⟩; cases x; rfl
  map_comp α β := by
    ext q; induction q using QuotPseudoEMetric.ind with | h p =>
    induction p using SigmaPseudoEMetric.induction with | h i x =>
    rcases i with ⟨_, _⟩; cases x; rfl

/-- Explicit natural isomorphism `classicalSpivakQuotientFunctor ≅`
`cfuzToCNSetFunctor ⋙ cmetReQuotientFunctor`, witnessing the equality of quotient formulas
(`Lem:SpivakRelationship`). -/
def classicalSpivakQuotientIso :
    classicalSpivakQuotientFunctor.{u} ≅ cfuzToCNSetFunctor.{u} ⋙ cmetReQuotientFunctor.{u} :=
  NatIso.ofComponents
    (fun S ↦
      { hom :=
          let pre : NonExpansiveMap (CMetReSpivakPre S)
              (CMetReQuotient (cfuzToCNSetFunctor.obj S)) :=
            QuotPseudoEMetric.compMk _ (SigmaPseudoEMetric.descMap fun q ↦
              (SigmaPseudoEMetric.mkMap (CMetReSummand (cfuzToCNSetFunctor.obj S)) q).comp
                (uliftMetricSimplexScale (spivakSimplexScale_eq_norm _ q.2).ge))
          PseudoEMetricCat.ofHom <| QuotPseudoEMetric.liftMap pre fun _ _ hpq ↦ by
            induction hpq with
            | rel _ _ h =>
              cases h with | rel f s x =>
              exact cmetReMk_rel (cfuzToCNSetFunctor.obj S) f s ⟨x.toSimplex⟩
            | refl _ => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
        inv :=
          let pre : NonExpansiveMap (CMetRePre (cfuzToCNSetFunctor.obj S))
              (QuotPseudoEMetric (cmetReSpivakSetoid S)) :=
            QuotPseudoEMetric.compMk _ (SigmaPseudoEMetric.descMap fun q ↦
              (SigmaPseudoEMetric.mkMap (CMetReSpivakSummand S) q).comp
                (uliftMetricSimplexScale (spivakSimplexScale_eq_norm _ q.2).le))
          PseudoEMetricCat.ofHom <| QuotPseudoEMetric.liftMap pre fun _ _ hpq ↦
            cmetReLift_sound pre (fun {m n} f s x ↦ QuotPseudoEMetric.sound
              (Relation.EqvGen.rel _ _ (CMetReSpivakRel.rel f s ⟨x.toSimplex⟩))) hpq
        hom_inv_id := by
          ext q; induction q using QuotPseudoEMetric.ind with | h p =>
          induction p using SigmaPseudoEMetric.induction with | h i x =>
          rcases i with ⟨_, _⟩; cases x with | up x => cases x; rfl
        inv_hom_id := by
          ext q; induction q using QuotPseudoEMetric.ind with | h p =>
          induction p using SigmaPseudoEMetric.induction with | h i x =>
          rcases i with ⟨_, _⟩; cases x with | up x => cases x; rfl })
    fun {S S'} α ↦ by
      ext q; induction q using QuotPseudoEMetric.ind with | h p =>
      induction p using SigmaPseudoEMetric.induction with | h i x =>
      rcases i with ⟨_, _⟩; cases x; rfl

/-- On each `S : SimpCFuzCat`, `CMetRe_{-log}(S)` and `CMetRe(CVal(i)(S))` have identically scaled
simplices (`-log(μ(s)) = ‖s‖`) and isomorphic quotient spaces (`Lem:SpivakRelationship`). -/
theorem classicalSpivakQuotientEq (S : SimpCFuzCat.{u}) :
    (∀ n (s : (S.obj (op ⦋n⦌)).carrier),
        spivakSimplexScale (X := S.obj (op ⦋n⦌)) s =
          CNSetCat.norm (X := (cfuzToCNSetFunctor.obj S).obj (op ⦋n⦌)) s) ∧
      Nonempty (classicalSpivakQuotientObj S ≅ cmetReQuotientObj (cfuzToCNSetFunctor.obj S)) :=
  ⟨fun n s ↦ spivakSimplexScale_eq_norm (S.obj (op ⦋n⦌)) s, ⟨classicalSpivakQuotientIso.app S⟩⟩

/-- Natural isomorphism `classicalSpivakMetricRealization ≅ classicalSpivakQuotientFunctor`
(`Sec:SpivakMetRe`). -/
def classicalSpivakMetricRealizationNatIsoQuotient :
    classicalSpivakMetricRealization.{u} ≅ classicalSpivakQuotientFunctor.{u} :=
  classicalSpivakMetricRealizationIsoClassicalMetricRealization.{u}.trans <|
    (Functor.isoWhiskerLeft cfuzToCNSetFunctor.{u}
        classicalMetricRealizationNatIsoQuotient.{u}).trans
      classicalSpivakQuotientIso.{u}.symm

end SpivakMetricRealizationSection

end

end Papers.arxiv_2603_03375
