module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasileios Aravantinos-Sotiropoulos, Panagis
   Karazeris, Joshua Wrigley, "Locales in presheaf toposes vs. presheaves of locales",
   arXiv:2606.21273 (v1), https://arxiv.org/abs/2606.21273v1. Original paper copyright (c) 2026
   the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.FormalTopology.BasicCover
public import PaperLib.Order.Frame.Subframe
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.WeakLimits.WeakPullbacks
public import Mathlib.Order.Category.PartOrd
import Mathlib.Order.ULift

/-!
# Free Internal Suplattice on a Presheaf of Suplattices

This module formalizes internal suplattices in a presheaf topos `[Cᵒᵖ, Set]` over a small category
`C` and constructs the free internal suplattice functor `𝔷` left adjoint to the forgetful functor
to presheaves of suplattices, under standard Lean axioms.

An internal suplattice `M : InternalSupLat C` consists of a presheaf of suplattices
`M.presheaf : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}` whose restriction homomorphisms `M(f)` admit left
adjoints `Σ_f ⊣ M(f)` satisfying the Beck–Chevalley condition on weak pullback squares. When `C`
has genuine pullbacks, we prove that the Beck–Chevalley condition on weak pullback squares is
equivalent to the Beck–Chevalley condition on genuine pullback squares. We also exhibit a concrete
counterexample on the two-object poset category `ULift.{u} Bool` showing that the forgetful functor
`forgetInternalSupLat` is not full.

Given any presheaf of suplattices `L`, its free internal suplattice `𝔷L` has sections `ZCarrier L a`
consisting of lax-compatible arrow-indexed families `(u_f)_{f : b ⟶ a}` with
`L(g)(u_f) ≤ u_{g ≫ f}`, ordered componentwise, with restriction along `r : b ⟶ a` by
postcomposition `h ↦ h ≫ r` and internal existential quantification `Σ_r` by supremum over
factorizations `f ≫ r = g`. When `C` has weak pullbacks, `zSupLatFunctor C` is left adjoint to
`forgetInternalSupLat C`. Finally, we connect this adjunction to the Henry–Townsend universal
property turning lax natural transformations into strict natural transformations via right-adjoint
mates.

## Main declarations

- `IsWeakPullbackSq`, `isWeakPullbackSq_weakPullback`, `isWeakPullbackSq_of_isPullback`,
  `hasWeakPullbacks_of_groupoid`: proposition-level weak pullback squares and bridges to Mathlib
  weak pullbacks, genuine pullbacks, and groupoids.
- `InternalSupLat`, `InternalSupLat.Hom`, `forgetInternalSupLat`,
  `beckChevalley_weak_iff_isPullback`, `InternalSupLat.ofIsPullback`,
  `not_full_forgetInternalSupLat_bool`: category of internal suplattices in `[Cᵒᵖ, Set]`,
  equivalence between weak-pullback and pullback Beck–Chevalley under `HasPullbacks C`, and
  non-fullness of `forgetInternalSupLat` on `ULift.{u} Bool`.
- `ZCarrier`, `zRestrict`, `zPresheaf`, `zSigma`, `gc_zSigma_zRestrict`, `zSigma_beckChevalley`,
  `zInternalSupLatObj`, `zInternalSupLatMap`, `zSupLatFunctor`,
  `val_rightAdjoint_zInternalSupLatMap`: the free internal suplattice construction `𝔷` and explicit
  componentwise right adjoints of `𝔷φ`.
- `zSupLatUnit`, `zSupLatExtend`, `zSupLatCounit`, `zSupLatAdjunction`: unit, universal extension,
  counit, and bundled adjunction `zSupLatFunctor C ⊣ forgetInternalSupLat C`.
- `forgetSupLatToPos`, `LaxPosNatTrans`, `laxToStrictPosEquiv`, `LaxSInfNatTrans`,
  `StrictSInfNatTrans`, `laxToStrictSInfEquiv`, `mateLaxSInfOfNatTrans`, `mateLaxPosOfNatTrans`,
  `sigma_comm_iff_rightAdjoint_natural`, `rightAdjointStrictSInf`, `rightAdjointPosNatTrans`,
  `laxToStrictSInfEquiv_mateLaxSInfOfNatTrans`, `laxToStrictPosEquiv_mateLaxPosOfNatTrans`:
  lax-to-strict universal property of `𝔷` and mate comparison with `zSupLatAdjunction`.

## Source correspondence

- `internal_frames.tex`:
  - Section 2 intro (lines 218–235): `IsWeakPullbackSq`, `InternalSupLat`, `InternalSupLat.Hom`,
    `forgetInternalSupLat`, `beckChevalley_weak_iff_isPullback`, `InternalSupLat.ofIsPullback`,
    `not_full_forgetInternalSupLat_bool`.
  - Section 2.1 (lines 240–303): `ZCarrier`, `zRestrict`, `zPresheaf`, `zSigma`,
    `gc_zSigma_zRestrict`, `zSigma_beckChevalley`, `zInternalSupLatObj`, `zInternalSupLatMap`,
    `zSupLatFunctor`.
  - Remark 2.1 (lines 304–326): `val_rightAdjoint_zInternalSupLatMap`.
  - Theorem 2.2 & counit formula (lines 330–412): `zSupLatUnit`, `zCarrier_eq_iSup_zSigma_unit`,
    `zSupLatExtend`, `zSupLatUnit_comp_zSupLatExtend`, `zSupLatExtend_unique`, `zSupLatCounit`,
    `zSupLatCounit_app_apply`, `zSupLatAdjunction`.
  - Remark 2.3 (lines 413–444): `LaxPosNatTrans`, `laxToStrictPosEquiv`, `LaxSInfNatTrans`,
    `StrictSInfNatTrans`, `laxToStrictSInfEquiv`, `mateLaxSInfOfNatTrans`, `mateLaxPosOfNatTrans`,
    `sigma_comm_iff_rightAdjoint_natural`, `rightAdjointStrictSInf`, `rightAdjointPosNatTrans`,
    `laxToStrictSInfEquiv_mateLaxSInfOfNatTrans`, `laxToStrictPosEquiv_mateLaxPosOfNatTrans`,
    `val_rightAdjoint_zSupLatExtend_app`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Papers.arxiv_2606_21273

/-! ### Part 1: Weak pullback squares and bridges to pullbacks and groupoids -/

section WeakPullbacks
variable {C : Type u} [SmallCategory C]

/-- A square `p ≫ r = q ≫ s` in a small category `C` is a weak pullback square if every commuting
cone `(f : w ⟶ b, g : w ⟶ c)` with `f ≫ r = g ≫ s` admits a (not necessarily unique) mediating
morphism `k : w ⟶ d` satisfying `k ≫ p = f` and `k ≫ q = g`. -/
def IsWeakPullbackSq {d b c a : C} (p : d ⟶ b) (q : d ⟶ c) (r : b ⟶ a) (s : c ⟶ a) : Prop :=
  p ≫ r = q ≫ s ∧
    ∀ ⦃w : C⦄ (f : w ⟶ b) (g : w ⟶ c), f ≫ r = g ≫ s → ∃ k : w ⟶ d, k ≫ p = f ∧ k ≫ q = g

theorem isWeakPullbackSq_def {d b c a : C} (p : d ⟶ b) (q : d ⟶ c) (r : b ⟶ a) (s : c ⟶ a) :
    IsWeakPullbackSq p q r s =
      (p ≫ r = q ≫ s ∧ ∀ ⦃w : C⦄ (f : w ⟶ b) (g : w ⟶ c),
        f ≫ r = g ≫ s → ∃ k : w ⟶ d, k ≫ p = f ∧ k ≫ q = g) := rfl

theorem isWeakPullbackSq_iff {d b c a : C} {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a} {s : c ⟶ a} :
    IsWeakPullbackSq p q r s ↔
      p ≫ r = q ≫ s ∧ ∀ ⦃w : C⦄ (f : w ⟶ b) (g : w ⟶ c),
        f ≫ r = g ≫ s → ∃ k : w ⟶ d, k ≫ p = f ∧ k ≫ q = g := Iff.rfl

/-- Commutativity `p ≫ r = q ≫ s` of a weak pullback square. -/
@[reassoc] theorem IsWeakPullbackSq.w {d b c a : C} {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a}
    {s : c ⟶ a} (h : IsWeakPullbackSq p q r s) : p ≫ r = q ≫ s := h.1

/-- Existence of a mediating morphism into a weak pullback square. -/
theorem IsWeakPullbackSq.exists_lift {d b c a : C} {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a}
    {s : c ⟶ a} (h : IsWeakPullbackSq p q r s) {w : C} (f : w ⟶ b) (g : w ⟶ c)
    (hfg : f ≫ r = g ≫ s) : ∃ k : w ⟶ d, k ≫ p = f ∧ k ≫ q = g := h.2 f g hfg

/-- Symmetry of weak pullback squares under transposing horizontal and vertical morphisms. -/
theorem IsWeakPullbackSq.symm {d b c a : C} {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a} {s : c ⟶ a}
    (h : IsWeakPullbackSq p q r s) : IsWeakPullbackSq q p s r :=
  ⟨h.w.symm, fun _ f g hfg ↦ let ⟨k, hkp, hkq⟩ := h.exists_lift g f hfg.symm; ⟨k, hkq, hkp⟩⟩

theorem IsWeakPullbackSq.id_horiz {b a : C} (f : b ⟶ a) : IsWeakPullbackSq (𝟙 b) f f (𝟙 a) :=
  ⟨by simp, fun _ g _ hgh ↦ ⟨g, Category.comp_id g, by simpa using hgh⟩⟩

theorem IsWeakPullbackSq.id_vert {c a : C} (s : c ⟶ a) : IsWeakPullbackSq s (𝟙 c) (𝟙 a) s :=
  (IsWeakPullbackSq.id_horiz s).symm

/-- When `HasWeakPullback r s` holds, Mathlib's `weakPullback r s` forms a weak pullback square. -/
theorem isWeakPullbackSq_weakPullback_of_hasWeakPullback {b c a : C} (r : b ⟶ a) (s : c ⟶ a)
    [HasWeakPullback r s] :
    IsWeakPullbackSq (weakPullback.fst r s) (weakPullback.snd r s) r s :=
  ⟨weakPullback.condition, fun _ f g hfg ↦ weakPullback.exists_lift r s f g hfg⟩

/-- In a category with weak pullbacks, `weakPullback.fst r s` and `weakPullback.snd r s` form a
weak pullback square over `(r, s)`. -/
theorem isWeakPullbackSq_weakPullback [HasWeakPullbacks C] {b c a : C} (r : b ⟶ a) (s : c ⟶ a) :
    IsWeakPullbackSq (weakPullback.fst r s) (weakPullback.snd r s) r s :=
  isWeakPullbackSq_weakPullback_of_hasWeakPullback r s

/-- Every genuine pullback square `CategoryTheory.IsPullback p q r s` is a weak pullback square. -/
theorem isWeakPullbackSq_of_isPullback {d b c a : C} {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a}
    {s : c ⟶ a} (h : IsPullback p q r s) : IsWeakPullbackSq p q r s :=
  ⟨h.w, fun _ f g hfg ↦ h.exists_lift f g hfg⟩

/-- In a category with pullbacks, `pullback.fst r s` and `pullback.snd r s` form a weak pullback
square over `(r, s)`. -/
theorem isWeakPullbackSq_pullback [HasPullbacks C] {b c a : C} (r : b ⟶ a) (s : c ⟶ a) :
    IsWeakPullbackSq (pullback.fst r s) (pullback.snd r s) r s :=
  isWeakPullbackSq_of_isPullback (IsPullback.of_hasPullback r s)

end WeakPullbacks

private theorem isPullback_groupoid {G : Type u} [Groupoid.{u} G] {b c a : G}
    (r : b ⟶ a) (s : c ⟶ a) :
    IsPullback (𝟙 b) (r ≫ CategoryTheory.inv s) r s :=
  IsPullback.of_horiz_isIso ⟨by simp⟩

private theorem hasWeakLimit_cospan_of_groupoid {G : Type u} [Groupoid.{u} G] {b c a : G}
    (r : b ⟶ a) (s : c ⟶ a) : HasWeakLimit (cospan r s) := by
  have _ : HasPullback r s := (isPullback_groupoid r s).hasPullback
  infer_instance

/-- Every small groupoid has weak pullbacks. -/
theorem hasWeakPullbacks_of_groupoid (G : Type u) [Groupoid.{u} G] : HasWeakPullbacks G where
  hasWeakLimit F := by
    have _ : HasWeakLimit (cospan (F.map WalkingCospan.Hom.inl) (F.map WalkingCospan.Hom.inr)) :=
      hasWeakLimit_cospan_of_groupoid _ _
    exact hasWeakLimit_of_iso (diagramIsoCospan F).symm

/-! ### Part 2: Internal suplattices in a presheaf topos -/

/-- An internal suplattice in the presheaf topos `[Cᵒᵖ, Set]`: a presheaf of suplattices `presheaf`
equipped with left adjoints `sigma f ⊣ presheaf.map f.op` along all morphisms `f : b ⟶ a` in `C`
satisfying the Beck–Chevalley condition on weak pullback squares. -/
@[ext]
structure InternalSupLat (C : Type u) [SmallCategory C] : Type (u + 1) where
  /-- The underlying presheaf of suplattices. -/
  presheaf : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}
  /-- The internal indexed supremum maps `Σ_f : L(b) → L(a)` along `f : b ⟶ a`. -/
  sigma : ∀ ⦃b a : C⦄, (b ⟶ a) → presheaf.obj (op b) → presheaf.obj (op a)
  /-- Left adjointness `Σ_f ⊣ L(f)` for every morphism `f : b ⟶ a`. -/
  gc : ∀ ⦃b a : C⦄ (f : b ⟶ a), GaloisConnection (sigma f) (presheaf.map f.op).hom
  /-- The Beck–Chevalley condition `L(s)(Σ_r u) = Σ_q(L(p) u)` on every weak pullback square. -/
  beckChevalley : ∀ ⦃d b c a : C⦄ {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a} {s : c ⟶ a},
    IsWeakPullbackSq p q r s → ∀ u : presheaf.obj (op b),
      (presheaf.map s.op).hom (sigma r u) = sigma q ((presheaf.map p.op).hom u)

section BeckChevalleyEquivalence
variable {C : Type u} [SmallCategory C]

/-- Left adjoints `sigma f ⊣ (P.map f.op).hom` compose covariantly:
`sigma (g ≫ f) u = sigma f (sigma g u)`. -/
theorem sigma_comp_of_gc (P : Cᵒᵖ ⥤ FormalTopology.SupLat.{u})
    (sigma : ∀ ⦃b a : C⦄, (b ⟶ a) → P.obj (op b) → P.obj (op a))
    (gc : ∀ ⦃b a : C⦄ (f : b ⟶ a), GaloisConnection (sigma f) (P.map f.op).hom)
    {c b a : C} (g : c ⟶ b) (f : b ⟶ a) (u : P.obj (op c)) :
    sigma (g ≫ f) u = sigma f (sigma g u) :=
  (gc (g ≫ f)).l_unique ((gc g).compose (gc f)) fun w ↦ by
    change (P.map (g ≫ f).op).hom w = (P.map g.op).hom ((P.map f.op).hom w)
    rw [op_comp, P.map_comp, FormalTopology.SupLat.hom_comp, sSupHom.comp_apply]

/-- On any commuting square `p ≫ r = q ≫ s`, left adjointness `sigma ⊣ P.map` yields the lax
Beck–Chevalley inequality `sigma q (P(p) u) ≤ P(s) (sigma r u)`. -/
theorem sigma_map_le_map_sigma_of_comm (P : Cᵒᵖ ⥤ FormalTopology.SupLat.{u})
    (sigma : ∀ ⦃b a : C⦄, (b ⟶ a) → P.obj (op b) → P.obj (op a))
    (gc : ∀ ⦃b a : C⦄ (f : b ⟶ a), GaloisConnection (sigma f) (P.map f.op).hom)
    {d b c a : C} {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a} {s : c ⟶ a} (hw : p ≫ r = q ≫ s)
    (u : P.obj (op b)) :
    sigma q ((P.map p.op).hom u) ≤ (P.map s.op).hom (sigma r u) := by
  rw [gc q]
  have hcomm : (P.map q.op).hom ((P.map s.op).hom (sigma r u)) =
      (P.map p.op).hom ((P.map r.op).hom (sigma r u)) := by
    rw [← sSupHom.comp_apply, ← FormalTopology.SupLat.hom_comp, ← P.map_comp, ← op_comp, ← hw,
      op_comp, P.map_comp, FormalTopology.SupLat.hom_comp, sSupHom.comp_apply]
  rw [hcomm]
  exact OrderHomClass.mono (P.map p.op).hom ((gc r).le_u_l u)

/-- When `C` has pullbacks, the Beck–Chevalley condition holds on all weak pullback squares if and
only if it holds on all genuine pullback squares `CategoryTheory.IsPullback`. -/
theorem beckChevalley_weak_iff_isPullback [HasPullbacks C]
    (P : Cᵒᵖ ⥤ FormalTopology.SupLat.{u})
    (sigma : ∀ ⦃b a : C⦄, (b ⟶ a) → P.obj (op b) → P.obj (op a))
    (gc : ∀ ⦃b a : C⦄ (f : b ⟶ a), GaloisConnection (sigma f) (P.map f.op).hom) :
    (∀ ⦃d b c a : C⦄ {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a} {s : c ⟶ a},
      IsWeakPullbackSq p q r s → ∀ u : P.obj (op b),
        (P.map s.op).hom (sigma r u) = sigma q ((P.map p.op).hom u)) ↔
    (∀ ⦃d b c a : C⦄ {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a} {s : c ⟶ a},
      IsPullback p q r s → ∀ u : P.obj (op b),
        (P.map s.op).hom (sigma r u) = sigma q ((P.map p.op).hom u)) := by
  refine ⟨fun hweak d b c a p q r s hpb u ↦ hweak (isWeakPullbackSq_of_isPullback hpb) u,
    fun hpb d' b c a p' q' r s hweak u ↦ ?_⟩
  refine le_antisymm ?_ (sigma_map_le_map_sigma_of_comm P sigma gc hweak.w u)
  have hispb : IsPullback (pullback.fst r s) (pullback.snd r s) r s :=
    IsPullback.of_hasPullback r s
  obtain ⟨m, hmp, hmq⟩ := hweak.exists_lift (pullback.fst r s) (pullback.snd r s) hispb.w
  rw [hpb hispb u, ← hmp, ← hmq, sigma_comp_of_gc P sigma gc m q']
  have hmap : (P.map (m ≫ p').op).hom u = (P.map m.op).hom ((P.map p'.op).hom u) := by
    rw [op_comp, P.map_comp, FormalTopology.SupLat.hom_comp, sSupHom.comp_apply]
  rw [hmap]
  exact (gc q').monotone_l ((gc m).l_u_le _)

end BeckChevalleyEquivalence

namespace InternalSupLat
section BasicAPI
variable {C : Type u} [SmallCategory C]

/-- Construct an `InternalSupLat C` from the Beck–Chevalley condition on genuine pullback squares
when `C` has pullbacks. -/
def ofIsPullback [HasPullbacks C] (presheaf : Cᵒᵖ ⥤ FormalTopology.SupLat.{u})
    (sigma : ∀ ⦃b a : C⦄, (b ⟶ a) → presheaf.obj (op b) → presheaf.obj (op a))
    (gc : ∀ ⦃b a : C⦄ (f : b ⟶ a), GaloisConnection (sigma f) (presheaf.map f.op).hom)
    (beckChevalley : ∀ ⦃d b c a : C⦄ {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a} {s : c ⟶ a},
      IsPullback p q r s → ∀ u : presheaf.obj (op b),
        (presheaf.map s.op).hom (sigma r u) = sigma q ((presheaf.map p.op).hom u)) :
    InternalSupLat C where
  presheaf := presheaf
  sigma := sigma
  gc := gc
  beckChevalley := by exact (beckChevalley_weak_iff_isPullback presheaf sigma gc).mpr beckChevalley

theorem ofIsPullback_def [HasPullbacks C] (presheaf : Cᵒᵖ ⥤ FormalTopology.SupLat.{u})
    (sigma : ∀ ⦃b a : C⦄, (b ⟶ a) → presheaf.obj (op b) → presheaf.obj (op a))
    (gc : ∀ ⦃b a : C⦄ (f : b ⟶ a), GaloisConnection (sigma f) (presheaf.map f.op).hom)
    (bc : ∀ ⦃d b c a : C⦄ {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a} {s : c ⟶ a},
      IsPullback p q r s → ∀ u : presheaf.obj (op b),
        (presheaf.map s.op).hom (sigma r u) = sigma q ((presheaf.map p.op).hom u)) :
    (ofIsPullback presheaf sigma gc bc).presheaf = presheaf := rfl

@[simp, grind =] theorem ofIsPullback_presheaf [HasPullbacks C]
    (presheaf : Cᵒᵖ ⥤ FormalTopology.SupLat.{u})
    (sigma : ∀ ⦃b a : C⦄, (b ⟶ a) → presheaf.obj (op b) → presheaf.obj (op a))
    (gc : ∀ ⦃b a : C⦄ (f : b ⟶ a), GaloisConnection (sigma f) (presheaf.map f.op).hom)
    (bc : ∀ ⦃d b c a : C⦄ {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a} {s : c ⟶ a},
      IsPullback p q r s → ∀ u : presheaf.obj (op b),
        (presheaf.map s.op).hom (sigma r u) = sigma q ((presheaf.map p.op).hom u)) :
    (ofIsPullback presheaf sigma gc bc).presheaf = presheaf := rfl

@[simp, grind =] theorem ofIsPullback_sigma [HasPullbacks C]
    (presheaf : Cᵒᵖ ⥤ FormalTopology.SupLat.{u})
    (sigma : ∀ ⦃b a : C⦄, (b ⟶ a) → presheaf.obj (op b) → presheaf.obj (op a))
    (gc : ∀ ⦃b a : C⦄ (f : b ⟶ a), GaloisConnection (sigma f) (presheaf.map f.op).hom)
    (bc : ∀ ⦃d b c a : C⦄ {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a} {s : c ⟶ a},
      IsPullback p q r s → ∀ u : presheaf.obj (op b),
        (presheaf.map s.op).hom (sigma r u) = sigma q ((presheaf.map p.op).hom u))
    {b a : C} (f : b ⟶ a) :
    (ofIsPullback presheaf sigma gc bc).sigma f = sigma f := rfl

/-- An internal suplattice is uniquely determined by its underlying presheaf of suplattices, since
each `sigma f` is uniquely determined as the left adjoint of `(presheaf.map f.op).hom`. -/
theorem ext_presheaf {M₁ M₂ : InternalSupLat C} (h : M₁.presheaf = M₂.presheaf) : M₁ = M₂ := by
  rcases M₁ with ⟨P₁, s₁, gc₁, bc₁⟩
  rcases M₂ with ⟨P₂, s₂, gc₂, bc₂⟩
  dsimp only at h
  subst h
  congr
  funext b a f u
  exact (gc₁ f).l_unique (gc₂ f) fun _ ↦ rfl

/-- Bundle `M.sigma f` as a supremum-preserving homomorphism `sSupHom`. -/
def sigmaSupHom (M : InternalSupLat C) {b a : C} (f : b ⟶ a) :
    sSupHom (M.presheaf.obj (op b)) (M.presheaf.obj (op a)) where
  toFun := M.sigma f
  map_sSup' S := by rw [(M.gc f).l_sSup, sSup_image]

theorem sigmaSupHom_def (M : InternalSupLat C) {b a : C} (f : b ⟶ a) :
    ⇑(M.sigmaSupHom f) = M.sigma f := rfl

@[simp, grind =] theorem sigmaSupHom_apply (M : InternalSupLat C) {b a : C} (f : b ⟶ a)
    (u : M.presheaf.obj (op b)) : M.sigmaSupHom f u = M.sigma f u := rfl

theorem sigma_le_iff (M : InternalSupLat C) {b a : C} (f : b ⟶ a)
    {u : M.presheaf.obj (op b)} {v : M.presheaf.obj (op a)} :
    M.sigma f u ≤ v ↔ u ≤ (M.presheaf.map f.op).hom v := M.gc f u v

theorem le_map_sigma (M : InternalSupLat C) {b a : C} (f : b ⟶ a)
    (u : M.presheaf.obj (op b)) : u ≤ (M.presheaf.map f.op).hom (M.sigma f u) := (M.gc f).le_u_l u

theorem sigma_map_le (M : InternalSupLat C) {b a : C} (f : b ⟶ a)
    (v : M.presheaf.obj (op a)) : M.sigma f ((M.presheaf.map f.op).hom v) ≤ v := (M.gc f).l_u_le v

@[simp, grind =] theorem sigma_bot (M : InternalSupLat C) {b a : C} (f : b ⟶ a) :
    M.sigma f ⊥ = ⊥ := (M.gc f).l_bot

@[simp, grind =] theorem sigma_sup (M : InternalSupLat C) {b a : C} (f : b ⟶ a)
    (u v : M.presheaf.obj (op b)) : M.sigma f (u ⊔ v) = M.sigma f u ⊔ M.sigma f v := (M.gc f).l_sup

theorem sigma_sSup (M : InternalSupLat C) {b a : C} (f : b ⟶ a)
    (S : Set (M.presheaf.obj (op b))) : M.sigma f (sSup S) = sSup (M.sigma f '' S) :=
  map_sSup (M.sigmaSupHom f) S

theorem sigma_iSup (M : InternalSupLat C) {b a : C} (f : b ⟶ a) {ι : Sort*}
    (u : ι → M.presheaf.obj (op b)) : M.sigma f (⨆ i, u i) = ⨆ i, M.sigma f (u i) :=
  map_iSup (M.sigmaSupHom f) u

theorem sigma_mono (M : InternalSupLat C) {b a : C} (f : b ⟶ a) : Monotone (M.sigma f) :=
  (M.gc f).monotone_l

@[simp, grind =] theorem sigma_id (M : InternalSupLat C) (a : C) (u : M.presheaf.obj (op a)) :
    M.sigma (𝟙 a) u = u :=
  (M.gc (𝟙 a)).l_unique GaloisConnection.id fun v ↦ by
    rw [op_id, M.presheaf.map_id, FormalTopology.SupLat.hom_id, sSupHom.id_apply]; rfl

theorem sigma_comp (M : InternalSupLat C) {c b a : C} (g : c ⟶ b) (f : b ⟶ a)
    (u : M.presheaf.obj (op c)) : M.sigma (g ≫ f) u = M.sigma f (M.sigma g u) :=
  sigma_comp_of_gc M.presheaf M.sigma M.gc g f u

end BasicAPI

/-! ### Morphisms, category structure, and forgetful functor on `InternalSupLat` -/

section Category
variable {C : Type u} [SmallCategory C]

/-- A morphism of internal suplattices `L → M`: a natural transformation of underlying presheaves
of suplattices commuting with the internal indexed supremum maps `sigma f`. -/
@[ext]
structure Hom (L M : InternalSupLat C) : Type u where
  /-- The underlying natural transformation of presheaves of suplattices. -/
  natTrans : L.presheaf ⟶ M.presheaf
  /-- Commutation with internal indexed suprema along every `f : b ⟶ a`. -/
  map_sigma : ∀ ⦃b a : C⦄ (f : b ⟶ a) (u : L.presheaf.obj (op b)),
    (natTrans.app (op a)).hom (L.sigma f u) = M.sigma f ((natTrans.app (op b)).hom u)

instance instCategory : Category.{u} (InternalSupLat C) where
  Hom := Hom
  id L := { natTrans := 𝟙 L.presheaf, map_sigma := by intro _ _ _ _; simp }
  comp φ ψ :=
    { natTrans := φ.natTrans ≫ ψ.natTrans
      map_sigma := by intro _ _ _ _; simp [φ.map_sigma, ψ.map_sigma] }

@[ext] theorem hom_ext {L M : InternalSupLat C} {φ ψ : L ⟶ M}
    (h : ∀ (a : C) (u : L.presheaf.obj (op a)),
      (φ.natTrans.app (op a)).hom u = (ψ.natTrans.app (op a)).hom u) : φ = ψ :=
  Hom.ext <| NatTrans.ext <| funext fun a ↦ FormalTopology.SupLat.ext (h a.unop)

@[simp, grind =] theorem id_natTrans (L : InternalSupLat C) :
    (𝟙 L : L ⟶ L).natTrans = 𝟙 L.presheaf := rfl

@[simp, grind =] theorem comp_natTrans {L M N : InternalSupLat C} (φ : L ⟶ M) (ψ : M ⟶ N) :
    (φ ≫ ψ).natTrans = φ.natTrans ≫ ψ.natTrans := rfl

@[simp, grind =] theorem id_app_apply (L : InternalSupLat C) (a : C) (u : L.presheaf.obj (op a)) :
    ((𝟙 L : L ⟶ L).natTrans.app (op a)).hom u = u := rfl

@[simp, grind =] theorem comp_app_apply {L M N : InternalSupLat C} (φ : L ⟶ M) (ψ : M ⟶ N) (a : C)
    (u : L.presheaf.obj (op a)) :
    ((φ ≫ ψ).natTrans.app (op a)).hom u =
      (ψ.natTrans.app (op a)).hom ((φ.natTrans.app (op a)).hom u) := rfl

end Category
end InternalSupLat

/-- The forgetful functor `U : InternalSupLat C ⥤ (Cᵒᵖ ⥤ FormalTopology.SupLat.{u})` sending an
internal suplattice to its underlying presheaf of suplattices. -/
def forgetInternalSupLat (C : Type u) [SmallCategory C] :
    InternalSupLat C ⥤ (Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) where
  obj M := M.presheaf
  map φ := φ.natTrans

theorem forgetInternalSupLat_def (C : Type u) [SmallCategory C] :
    (forgetInternalSupLat C).obj = InternalSupLat.presheaf := rfl

@[grind =] theorem forgetInternalSupLat_obj {C : Type u} [SmallCategory C]
    (M : InternalSupLat C) : (forgetInternalSupLat C).obj M = M.presheaf := rfl

@[simp, grind =] theorem forgetInternalSupLat_map {C : Type u} [SmallCategory C]
    {L M : InternalSupLat C} (φ : L ⟶ M) : (forgetInternalSupLat C).map φ = φ.natTrans := rfl

/-- The forgetful functor `forgetInternalSupLat C` is faithful. -/
instance instFaithfulForgetInternalSupLat (C : Type u) [SmallCategory C] :
    (forgetInternalSupLat C).Faithful where
  map_injective h := InternalSupLat.Hom.ext h

section NonFullWitness

private abbrev BoolTopElem (a : ULift.{u} Bool) : Type u :=
  { _z : PUnit.{u + 1} // a = ULift.up true }

private theorem eq_up_true_of_hom_bool {b a : ULift.{u} Bool} (f : b ⟶ a)
    (hb : b = ULift.up true) : a = ULift.up true := by
  have hle : b.down ≤ a.down := f.down.down
  subst hb
  cases a with | up av =>
  cases av with
  | false => exact absurd hle (by decide)
  | true => rfl

private theorem eq_up_true_of_isWeakPullbackSq_bool
    {d b c a : ULift.{u} Bool} {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a} {s : c ⟶ a}
    (h : IsWeakPullbackSq p q r s) (hb : b = ULift.up true) (hc : c = ULift.up true) :
    d = ULift.up true := by
  have hwb : (ULift.up true : ULift.{u} Bool) ≤ b := by subst hb; exact le_rfl
  have hwc : (ULift.up true : ULift.{u} Bool) ≤ c := by subst hc; exact le_rfl
  obtain ⟨k, -, -⟩ := h.exists_lift (homOfLE hwb) (homOfLE hwc) (Subsingleton.elim _ _)
  have hwd : true ≤ d.down := k.down.down
  cases d with | up dv =>
  cases dv with
  | false => exact absurd hwd (by decide)
  | true => rfl

private def boolConstInternalSupLat : InternalSupLat (ULift.{u} Bool) where
  presheaf :=
    { obj := fun _ ↦ FormalTopology.SupLat.of (Set PUnit.{u + 1})
      map := fun _ ↦ 𝟙 (FormalTopology.SupLat.of (Set PUnit.{u + 1})) }
  sigma _ _ _ u := u
  gc _ _ _ _ _ := Iff.rfl
  beckChevalley := by intro _ _ _ _ _ _ _ _ _ _; rfl

private def boolSkyscraperPresheaf : (ULift.{u} Bool)ᵒᵖ ⥤ FormalTopology.SupLat.{u} where
  obj x := FormalTopology.SupLat.of (Set (BoolTopElem x.unop))
  map {x y} _ := FormalTopology.SupLat.ofHom
    ⟨fun U ↦ { _z : BoolTopElem y.unop |
        ∃ hx : x.unop = ULift.up true, (⟨PUnit.unit, hx⟩ : BoolTopElem x.unop) ∈ U }, by
      intro S
      refine Set.ext fun ⟨⟨⟩, _⟩ ↦ ?_
      simp only [Set.sSup_eq_sUnion, Set.mem_sUnion, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hx, t, ht, hmem⟩ ↦ ⟨_, ⟨t, ht, rfl⟩, hx, hmem⟩,
        fun ⟨_, ⟨t, ht, rfl⟩, hx, hmem⟩ ↦ ⟨hx, t, ht, hmem⟩⟩⟩
  map_id _ := by
    refine FormalTopology.SupLat.ext fun U ↦ Set.ext fun ⟨⟨⟩, hx⟩ ↦ ?_
    exact ⟨fun ⟨_, hU⟩ ↦ hU, fun hU ↦ ⟨hx, hU⟩⟩
  map_comp {_ _ _} _ g := by
    refine FormalTopology.SupLat.ext fun U ↦ Set.ext fun ⟨⟨⟩, hz⟩ ↦ ?_
    exact ⟨fun ⟨hx, hU⟩ ↦ ⟨eq_up_true_of_hom_bool g.unop hz, hx, hU⟩,
      fun ⟨_, hx, hU⟩ ↦ ⟨hx, hU⟩⟩

private def boolSkyscraperInternalSupLat : InternalSupLat (ULift.{u} Bool) where
  presheaf := boolSkyscraperPresheaf
  sigma {b a} _ (V : Set (BoolTopElem b)) :=
    ({ _z : BoolTopElem a |
      ∃ hb : b = ULift.up true, (⟨PUnit.unit, hb⟩ : BoolTopElem b) ∈ V } : Set (BoolTopElem a))
  gc {b a} f (V : Set (BoolTopElem b)) (U : Set (BoolTopElem a)) := by
    refine ⟨fun h ⟨⟨⟩, hb⟩ hv ↦ ?_, fun h ⟨⟨⟩, _⟩ ⟨_, hv⟩ ↦ (h hv).2⟩
    have ha : a = ULift.up true := eq_up_true_of_hom_bool f hb
    exact ⟨ha, @h ⟨PUnit.unit, ha⟩ ⟨hb, hv⟩⟩
  beckChevalley {_ _ _ _} _ _ r _ hsq (V : Set _) := by
    refine Set.ext fun ⟨⟨⟩, hc⟩ ↦ ?_
    exact ⟨fun ⟨_, hb, hv⟩ ↦ ⟨eq_up_true_of_isWeakPullbackSq_bool hsq hb hc, hb, hv⟩,
      fun ⟨_, hb, hv⟩ ↦ ⟨eq_up_true_of_hom_bool r hb, hb, hv⟩⟩

/-- The forgetful functor `forgetInternalSupLat (ULift.{u} Bool)` is not full: a natural
transformation of presheaves of suplattices need not commute with internal indexed suprema. -/
theorem not_full_forgetInternalSupLat_bool :
    ¬ (forgetInternalSupLat (ULift.{u} Bool)).Full := by
  intro hfull
  let φ : (forgetInternalSupLat (ULift.{u} Bool)).obj boolConstInternalSupLat ⟶
      (forgetInternalSupLat (ULift.{u} Bool)).obj boolSkyscraperInternalSupLat :=
    { app := fun x ↦ FormalTopology.SupLat.ofHom
        ⟨fun U ↦ { _z : BoolTopElem x.unop | PUnit.unit ∈ U }, by
          intro S
          refine Set.ext fun ⟨⟨⟩, _⟩ ↦ ?_
          simp only [Set.sSup_eq_sUnion, Set.mem_sUnion, Set.mem_image, Set.mem_ofPred_eq]
          exact ⟨fun ⟨t, ht, hmem⟩ ↦ ⟨_, ⟨t, ht, rfl⟩, hmem⟩,
            fun ⟨_, ⟨t, ht, rfl⟩, hmem⟩ ↦ ⟨t, ht, hmem⟩⟩⟩
      naturality := by
        intro _ _ f
        refine FormalTopology.SupLat.ext fun U ↦ Set.ext fun ⟨⟨⟩, hy⟩ ↦ ?_
        exact ⟨fun hU ↦ ⟨eq_up_true_of_hom_bool f.unop hy, hU⟩, fun ⟨_, hU⟩ ↦ hU⟩ }
  obtain ⟨ψ, hψ⟩ := (forgetInternalSupLat (ULift.{u} Bool)).map_surjective φ
  let r : (ULift.up false : ULift.{u} Bool) ⟶ ULift.up true :=
    homOfLE (show (ULift.up false : ULift.{u} Bool) ≤ ULift.up true by decide)
  let univSet : boolConstInternalSupLat.presheaf.obj (op (ULift.up false)) :=
    (Set.univ : Set PUnit.{u + 1})
  have hcomm := ψ.map_sigma r univSet
  have hψ' : ψ.natTrans = φ := hψ
  rw [hψ'] at hcomm
  have hcomm' :
      ({ _z : BoolTopElem (ULift.up true) | PUnit.unit ∈ (Set.univ : Set PUnit.{u + 1}) } :
        Set (BoolTopElem (ULift.up true))) =
      { _z : BoolTopElem (ULift.up true) |
        ∃ hb : ULift.up false = ULift.up true, PUnit.unit ∈ (Set.univ : Set PUnit.{u + 1}) } :=
    hcomm
  have hmem := Set.ext_iff.mp hcomm' (⟨PUnit.unit, rfl⟩ : BoolTopElem (ULift.up true))
  obtain ⟨hfalse, -⟩ := hmem.mp trivial
  exact Bool.false_ne_true (congrArg ULift.down hfalse)

end NonFullWitness

/-! ### Part 3: Free internal suplattice construction `𝔷` -/

section ZConstruction
variable {C : Type u} [SmallCategory C]

/-- Sections `(𝔷L)(a)` of the free internal suplattice on a presheaf of suplattices `L` at `a : C`:
families `u_f ∈ L(b)` indexed by arrows `f : b ⟶ a` satisfying the lax compatibility inequality
`L(g)(u_f) ≤ u_{g ≫ f}` for every `g : c ⟶ b`. -/
structure ZCarrier (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) (a : C) : Type u where
  /-- The component `u_f ∈ L(b)` indexed by `f : b ⟶ a`. -/
  val : ∀ ⦃b : C⦄, (b ⟶ a) → L.obj (op b)
  /-- Lax compatibility `L(g)(u_f) ≤ u_{g ≫ f}` along precomposition `g : c ⟶ b`. -/
  lax_compat : ∀ ⦃b c : C⦄ (f : b ⟶ a) (g : c ⟶ b),
    (L.map g.op).hom (val f) ≤ val (g ≫ f)

namespace ZCarrier
variable {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} {a : C}

@[ext] theorem ext {u v : ZCarrier L a} (h : ∀ ⦃b : C⦄ (f : b ⟶ a), u.val f = v.val f) : u = v := by
  cases u; cases v; congr; funext _ f; exact h f

instance instPartialOrder : PartialOrder (ZCarrier L a) where
  le u v := ∀ ⦃b : C⦄ (f : b ⟶ a), u.val f ≤ v.val f
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ huv hvw _ f := (huv f).trans (hvw f)
  le_antisymm _ _ huv hvu := ext fun _ f ↦ le_antisymm (huv f) (hvu f)

@[grind =] theorem le_iff {u v : ZCarrier L a} :
    u ≤ v ↔ ∀ ⦃b : C⦄ (f : b ⟶ a), u.val f ≤ v.val f := Iff.rfl

instance instCompleteLattice : CompleteLattice (ZCarrier L a) where
  __ := instPartialOrder
  bot := { val := fun _ _ ↦ ⊥, lax_compat := by intro _ _ _ _; simp }
  bot_le _ _ _ := bot_le
  top := { val := fun _ _ ↦ ⊤, lax_compat := by intro _ _ _ _; exact le_top }
  le_top _ _ _ := le_top
  sup u v :=
    { val := fun _ f ↦ u.val f ⊔ v.val f
      lax_compat := by
        intro _ _ f g; rw [map_sup]; exact sup_le_sup (u.lax_compat f g) (v.lax_compat f g) }
  le_sup_left _ _ _ _ := le_sup_left
  le_sup_right _ _ _ _ := le_sup_right
  sup_le _ _ _ hu hv _ f := sup_le (hu f) (hv f)
  inf u v :=
    { val := fun _ f ↦ u.val f ⊓ v.val f
      lax_compat := by
        intro _ _ f g
        exact le_inf
          ((OrderHomClass.mono (L.map g.op).hom inf_le_left).trans (u.lax_compat f g))
          ((OrderHomClass.mono (L.map g.op).hom inf_le_right).trans (v.lax_compat f g)) }
  inf_le_left _ _ _ _ := inf_le_left
  inf_le_right _ _ _ _ := inf_le_right
  le_inf _ _ _ hu hv _ f := le_inf (hu f) (hv f)
  sSup S :=
    { val := fun _ f ↦ sSup ((fun u : ZCarrier L a ↦ u.val f) '' S)
      lax_compat := by
        intro _ _ f g; rw [map_sSup]; refine sSup_le ?_
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact (u.lax_compat f g).trans
          (le_sSup (s := (fun v : ZCarrier L a ↦ v.val (g ≫ f)) '' S) ⟨u, hu, rfl⟩) }
  isLUB_sSup S :=
    ⟨fun u hu _ f ↦ le_sSup (s := (fun v : ZCarrier L a ↦ v.val f) '' S) ⟨u, hu, rfl⟩,
     fun _ hu _ f ↦ sSup_le <| by rintro _ ⟨v, hv, rfl⟩; exact hu hv f⟩
  sInf S :=
    { val := fun _ f ↦ sInf ((fun u : ZCarrier L a ↦ u.val f) '' S)
      lax_compat := by
        intro _ _ f g; refine le_sInf ?_; rintro _ ⟨u, hu, rfl⟩
        exact (OrderHomClass.mono (L.map g.op).hom
          (sInf_le (s := (fun v : ZCarrier L a ↦ v.val f) '' S) ⟨u, hu, rfl⟩)).trans
          (u.lax_compat f g) }
  isGLB_sInf S :=
    ⟨fun u hu _ f ↦ sInf_le (s := (fun v : ZCarrier L a ↦ v.val f) '' S) ⟨u, hu, rfl⟩,
     fun _ hu _ f ↦ le_sInf <| by rintro _ ⟨v, hv, rfl⟩; exact hu hv f⟩

@[simp, grind =] theorem val_bot {b : C} (f : b ⟶ a) : (⊥ : ZCarrier L a).val f = ⊥ := rfl
@[simp, grind =] theorem val_top {b : C} (f : b ⟶ a) : (⊤ : ZCarrier L a).val f = ⊤ := rfl
@[simp, grind =] theorem val_sup (u v : ZCarrier L a) {b : C} (f : b ⟶ a) :
    (u ⊔ v).val f = u.val f ⊔ v.val f := rfl
@[simp, grind =] theorem val_inf (u v : ZCarrier L a) {b : C} (f : b ⟶ a) :
    (u ⊓ v).val f = u.val f ⊓ v.val f := rfl
@[simp, grind =] theorem val_sSup (S : Set (ZCarrier L a)) {b : C} (f : b ⟶ a) :
    (sSup S).val f = ⨆ u ∈ S, u.val f := sSup_image
@[simp, grind =] theorem val_sInf (S : Set (ZCarrier L a)) {b : C} (f : b ⟶ a) :
    (sInf S).val f = ⨅ u ∈ S, u.val f := sInf_image

@[simp, grind =] theorem val_iSup {ι : Sort*} (u : ι → ZCarrier L a) {b : C} (f : b ⟶ a) :
    (⨆ i, u i).val f = ⨆ i, (u i).val f := by
  change sSup ((fun x : ZCarrier L a ↦ x.val f) '' Set.range u) =
    sSup (Set.range fun i ↦ (u i).val f)
  rw [← Set.range_comp]; rfl

@[simp, grind =] theorem val_iInf {ι : Sort*} (u : ι → ZCarrier L a) {b : C} (f : b ⟶ a) :
    (⨅ i, u i).val f = ⨅ i, (u i).val f := by
  change sInf ((fun x : ZCarrier L a ↦ x.val f) '' Set.range u) =
    sInf (Set.range fun i ↦ (u i).val f)
  rw [← Set.range_comp]; rfl

end ZCarrier

/-- Transition homomorphism `(𝔷L)(r) : sSupHom (ZCarrier L a) (ZCarrier L b)` along `r : b ⟶ a`,
acting on components by `(h : c ⟶ b) ↦ u.val (h ≫ r)`. -/
def zRestrict (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) {b a : C} (r : b ⟶ a) :
    sSupHom (ZCarrier L a) (ZCarrier L b) where
  toFun u :=
    { val := fun _ h ↦ u.val (h ≫ r)
      lax_compat := by intro _ _ h g; simpa [Category.assoc] using u.lax_compat (h ≫ r) g }
  map_sSup' S := by
    refine ZCarrier.ext fun c h ↦ ?_
    let fn : ZCarrier L a → ZCarrier L b := fun u ↦
      { val := fun _ k ↦ u.val (k ≫ r)
        lax_compat := fun {_ _} k g ↦ by simpa [Category.assoc] using u.lax_compat (k ≫ r) g }
    change sSup ((fun u : ZCarrier L a ↦ u.val (h ≫ r)) '' S) =
      sSup ((fun v : ZCarrier L b ↦ v.val h) '' (fn '' S))
    rw [← Set.image_comp]; rfl

theorem zRestrict_def (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) {b a : C} (r : b ⟶ a)
    (u : ZCarrier L a) {c : C} (h : c ⟶ b) : (zRestrict L r u).val h = u.val (h ≫ r) := rfl

@[simp, grind =] theorem val_zRestrict (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) {b a : C} (r : b ⟶ a)
    (u : ZCarrier L a) {c : C} (h : c ⟶ b) : (zRestrict L r u).val h = u.val (h ≫ r) := rfl

@[simp] theorem zRestrict_id (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) (a : C) :
    zRestrict L (𝟙 a) = sSupHom.id (ZCarrier L a) := by
  refine DFunLike.ext _ _ fun u ↦ ZCarrier.ext fun _ h ↦ ?_; simp

@[simp] theorem zRestrict_comp (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) {c b a : C} (g : c ⟶ b)
    (r : b ⟶ a) : zRestrict L (g ≫ r) = (zRestrict L g).comp (zRestrict L r) := by
  refine DFunLike.ext _ _ fun u ↦ ZCarrier.ext fun _ h ↦ ?_; simp [Category.assoc]

/-- The underlying presheaf of suplattices `𝔷L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}`. -/
def zPresheaf (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) : Cᵒᵖ ⥤ FormalTopology.SupLat.{u} where
  obj a := FormalTopology.SupLat.of (ZCarrier L a.unop)
  map r := FormalTopology.SupLat.ofHom (zRestrict L r.unop)
  map_id _ := by refine FormalTopology.SupLat.ext fun _ ↦ ZCarrier.ext fun _ _ ↦ ?_; simp
  map_comp _ _ := by
    refine FormalTopology.SupLat.ext fun _ ↦ ZCarrier.ext fun _ _ ↦ ?_; simp [Category.assoc]

theorem zPresheaf_def (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) :
    (zPresheaf L).obj = (fun a ↦ FormalTopology.SupLat.of (ZCarrier L a.unop)) := rfl

@[grind =] theorem zPresheaf_obj (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) (a : C) :
    (zPresheaf L).obj (op a) = FormalTopology.SupLat.of (ZCarrier L a) := rfl

@[simp, grind =] theorem zPresheaf_map (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) {b a : C}
    (r : b ⟶ a) : ((zPresheaf L).map r.op).hom = zRestrict L r := rfl

/-- Internal indexed supremum `Σ_r^{𝔷L} : ZCarrier L b → ZCarrier L a` along `r : b ⟶ a`, sending
`u` to `(⨆ (f : c ⟶ b) (_ : f ≫ r = g), u.val f)_{g : c ⟶ a}`. -/
def zSigma (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) {b a : C} (r : b ⟶ a) (u : ZCarrier L b) :
    ZCarrier L a where
  val _ g := ⨆ (f : _ ⟶ b) (_ : f ≫ r = g), u.val f
  lax_compat := by
    intro c d g k
    rw [map_iSup]; refine iSup_le fun f ↦ ?_
    rw [map_iSup]; refine iSup_le fun hfr ↦ (u.lax_compat f k).trans ?_
    have hkfr : (k ≫ f) ≫ r = k ≫ g := by rw [Category.assoc, hfr]
    exact le_iSup₂ (f := fun (f' : d ⟶ b) (_ : f' ≫ r = k ≫ g) ↦ u.val f') (k ≫ f) hkfr

theorem zSigma_def (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) {b a : C} (r : b ⟶ a)
    (u : ZCarrier L b) {c : C} (g : c ⟶ a) :
    (zSigma L r u).val g = ⨆ (f : c ⟶ b) (_ : f ≫ r = g), u.val f := rfl

@[simp, grind =] theorem val_zSigma (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) {b a : C} (r : b ⟶ a)
    (u : ZCarrier L b) {c : C} (g : c ⟶ a) :
    (zSigma L r u).val g = ⨆ (f : c ⟶ b) (_ : f ≫ r = g), u.val f := rfl

/-- Galois connection `zSigma L r ⊣ zRestrict L r` for every `r : b ⟶ a`. -/
theorem gc_zSigma_zRestrict (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) {b a : C} (r : b ⟶ a) :
    GaloisConnection (zSigma L r) (zRestrict L r) := by
  intro u v
  refine ⟨fun huv c f ↦ ?_, fun huv c g ↦ ?_⟩
  · have hfg := huv (f ≫ r)
    rw [val_zSigma] at hfg
    exact (le_iSup₂ (f := fun (f' : c ⟶ b) (_ : f' ≫ r = f ≫ r) ↦ u.val f') f rfl).trans hfg
  · rw [val_zSigma]
    exact iSup₂_le fun f hfr ↦ by simpa [hfr] using huv f

/-- Beck–Chevalley identity `zRestrict L s (zSigma L r u) = zSigma L q (zRestrict L p u)` for every
weak pullback square `IsWeakPullbackSq p q r s`. -/
theorem zSigma_beckChevalley (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) {d b c a : C}
    {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a} {s : c ⟶ a} (hpq : IsWeakPullbackSq p q r s)
    (u : ZCarrier L b) :
    zRestrict L s (zSigma L r u) = zSigma L q (zRestrict L p u) := by
  refine ZCarrier.ext fun w h ↦ ?_
  simp only [val_zRestrict, val_zSigma]
  refine le_antisymm (iSup₂_le fun g hgh ↦ ?_) (iSup₂_le fun k hkq ↦ ?_)
  · obtain ⟨k, hkp, hkq⟩ := hpq.exists_lift g h hgh
    rw [← hkp]
    exact le_iSup₂ (f := fun (k' : w ⟶ d) (_ : k' ≫ q = h) ↦ u.val (k' ≫ p)) k hkq
  · have hkp : (k ≫ p) ≫ r = h ≫ s := by rw [Category.assoc, hpq.w, ← Category.assoc, hkq]
    exact le_iSup₂ (f := fun (g : w ⟶ b) (_ : g ≫ r = h ≫ s) ↦ u.val g) (k ≫ p) hkp

/-- The free internal suplattice `𝔷L : InternalSupLat C` associated to a presheaf of suplattices
`L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}`. -/
def zInternalSupLatObj (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) : InternalSupLat C where
  presheaf := zPresheaf L
  sigma _ _ r := zSigma L r
  gc := by intro _ _ r; exact gc_zSigma_zRestrict L r
  beckChevalley := by intro _ _ _ _ _ _ _ _ hpq u; exact zSigma_beckChevalley L hpq u

theorem zInternalSupLatObj_def (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) :
    (zInternalSupLatObj L).presheaf = zPresheaf L := rfl

@[grind =] theorem zInternalSupLatObj_presheaf (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) :
    (zInternalSupLatObj L).presheaf = zPresheaf L := rfl

@[simp, grind =] theorem zInternalSupLatObj_sigma (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u})
    {b a : C} (r : b ⟶ a) (u : ZCarrier L b) :
    (zInternalSupLatObj L).sigma r u = zSigma L r u := rfl

/-- Componentwise suplattice homomorphism `ZCarrier L a → ZCarrier M a` induced by `φ : L ⟶ M`. -/
def zMapSupHom {L M : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} (φ : L ⟶ M) (a : C) :
    sSupHom (ZCarrier L a) (ZCarrier M a) where
  toFun u :=
    { val := fun b f ↦ (φ.app (op b)).hom (u.val f)
      lax_compat := by
        intro b c f g
        have hnat := congrArg (fun k ↦ k.hom (u.val f)) (φ.naturality g.op)
        simp only [FormalTopology.SupLat.hom_comp, sSupHom.comp_apply] at hnat
        rw [← hnat]
        exact OrderHomClass.mono (φ.app (op c)).hom (u.lax_compat f g) }
  map_sSup' S := by
    refine ZCarrier.ext fun b f ↦ ?_
    let fn : ZCarrier L a → ZCarrier M a := fun u ↦
      { val := fun d h ↦ (φ.app (op d)).hom (u.val h)
        lax_compat := fun {d e} h g ↦ by
          have hnat := congrArg (fun k ↦ k.hom (u.val h)) (φ.naturality g.op)
          simp only [FormalTopology.SupLat.hom_comp, sSupHom.comp_apply] at hnat
          rw [← hnat]
          exact OrderHomClass.mono (φ.app (op e)).hom (u.lax_compat h g) }
    change (φ.app (op b)).hom (sSup ((fun u : ZCarrier L a ↦ u.val f) '' S)) =
      sSup ((fun v : ZCarrier M a ↦ v.val f) '' (fn '' S))
    rw [map_sSup, ← Set.image_comp, ← Set.image_comp]; rfl

@[simp, grind =] theorem val_zMapSupHom {L M : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} (φ : L ⟶ M) (a : C)
    (u : ZCarrier L a) {b : C} (f : b ⟶ a) :
    (zMapSupHom φ a u).val f = (φ.app (op b)).hom (u.val f) := rfl

/-- Action `𝔷φ : zInternalSupLatObj L ⟶ zInternalSupLatObj M` of `𝔷` on a natural transformation
`φ : L ⟶ M` of presheaves of suplattices. -/
def zInternalSupLatMap {L M : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} (φ : L ⟶ M) :
    zInternalSupLatObj L ⟶ zInternalSupLatObj M where
  natTrans :=
    { app := fun a ↦ FormalTopology.SupLat.ofHom (zMapSupHom φ a.unop)
      naturality := by
        intro _ _ _
        refine FormalTopology.SupLat.ext fun _ ↦ ZCarrier.ext fun _ _ ↦ rfl }
  map_sigma := by
    intro b a r (u : ZCarrier L b)
    refine ZCarrier.ext fun c g ↦ ?_
    change (φ.app (op c)).hom ((zSigma L r u).val g) = (zSigma M r (zMapSupHom φ b u)).val g
    rw [val_zSigma, val_zSigma, map_iSup₂]
    rfl

theorem zInternalSupLatMap_def {L M : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} (φ : L ⟶ M) (a : C) :
    ((zInternalSupLatMap φ).natTrans.app (op a)).hom = zMapSupHom φ a := rfl

@[simp, grind =] theorem val_zInternalSupLatMap_app {L M : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}}
    (φ : L ⟶ M) (a : C) (u : ZCarrier L a) {b : C} (f : b ⟶ a) :
    (((zInternalSupLatMap φ).natTrans.app (op a)).hom u : ZCarrier M a).val f =
      (φ.app (op b)).hom (u.val f) := rfl

@[simp] theorem zInternalSupLatMap_id (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) :
    zInternalSupLatMap (𝟙 L) = 𝟙 (zInternalSupLatObj L) := by
  refine InternalSupLat.hom_ext fun a (u : ZCarrier L a) ↦ ?_
  exact ZCarrier.ext fun ⦃_⦄ _ ↦ rfl

@[simp] theorem zInternalSupLatMap_comp {L M N : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} (φ : L ⟶ M)
    (ψ : M ⟶ N) :
    zInternalSupLatMap (φ ≫ ψ) = zInternalSupLatMap φ ≫ zInternalSupLatMap ψ := by
  refine InternalSupLat.hom_ext fun a (u : ZCarrier L a) ↦ ?_
  exact ZCarrier.ext fun ⦃_⦄ _ ↦ rfl

end ZConstruction

/-- The free internal suplattice functor
`𝔷 : (Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) ⥤ InternalSupLat C`. -/
def zSupLatFunctor (C : Type u) [SmallCategory C] :
    (Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) ⥤ InternalSupLat C where
  obj := zInternalSupLatObj
  map := zInternalSupLatMap

theorem zSupLatFunctor_def (C : Type u) [SmallCategory C] :
    (zSupLatFunctor C).obj = zInternalSupLatObj := rfl

@[grind =] theorem zSupLatFunctor_obj {C : Type u} [SmallCategory C]
    (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) : (zSupLatFunctor C).obj L = zInternalSupLatObj L := rfl

@[simp, grind =] theorem zSupLatFunctor_map {C : Type u} [SmallCategory C]
    {L M : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} (φ : L ⟶ M) :
    (zSupLatFunctor C).map φ = zInternalSupLatMap φ := rfl

/-- Explicit componentwise formula for the right adjoint of `(𝔷φ)^a`:
`((𝔷φ)^a_* v)_f = (φ^b)_* (v_f)` for every `f : b ⟶ a`. -/
@[simp, grind =]
theorem val_rightAdjoint_zInternalSupLatMap {C : Type u} [SmallCategory C]
    {L M : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} (φ : L ⟶ M) (a : C) (v : ZCarrier M a) {b : C}
    (f : b ⟶ a) :
    ((((zInternalSupLatMap φ).natTrans.app (op a)).hom).rightAdjoint v : ZCarrier L a).val f =
      (φ.app (op b)).hom.rightAdjoint (v.val f) := by
  let radj : ZCarrier M a → ZCarrier L a := fun w ↦
    { val := fun d h ↦ (φ.app (op d)).hom.rightAdjoint (w.val h)
      lax_compat := by
        intro d _ h g
        rw [sSupHom.le_rightAdjoint_iff]
        have hnat := congrArg
          (fun k ↦ k.hom ((φ.app (op d)).hom.rightAdjoint (w.val h))) (φ.naturality g.op)
        simp only [FormalTopology.SupLat.hom_comp, sSupHom.comp_apply] at hnat
        rw [hnat]
        exact (OrderHomClass.mono (M.map g.op).hom
          ((φ.app (op d)).hom.apply_rightAdjoint_le (w.val h))).trans (w.lax_compat h g) }
  have hgc : GaloisConnection (zMapSupHom φ a) radj := fun _ _ ↦
    ⟨fun huw d h ↦ (φ.app (op d)).hom.le_rightAdjoint_iff.mpr (huw h),
     fun huw d h ↦ (φ.app (op d)).hom.le_rightAdjoint_iff.mp (huw h)⟩
  have heq : (zMapSupHom φ a).rightAdjoint v = radj v :=
    (zMapSupHom φ a).gc.u_unique hgc fun _ ↦ rfl
  exact congrArg (fun z : ZCarrier L a ↦ z.val f) heq

/-! ### Part 4: Free internal suplattice adjunction `𝔷 ⊣ U` -/

/-- Sectionwise unit suplattice homomorphism `η_L^a : L(a) → ZCarrier L a` sending `x` to
`((L.map f.op).hom x)_{f : b ⟶ a}`. -/
def zUnitSupHom {C : Type u} [SmallCategory C] (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) (a : C) :
    sSupHom (L.obj (op a)) (ZCarrier L a) where
  toFun x :=
    { val := fun _ f ↦ (L.map f.op).hom x
      lax_compat := by
        intro _ _ f g
        rw [← sSupHom.comp_apply, ← FormalTopology.SupLat.hom_comp, ← L.map_comp, ← op_comp] }
  map_sSup' S := by
    refine ZCarrier.ext fun _ f ↦ ?_
    let fn : L.obj (op a) → ZCarrier L a := fun x ↦
      { val := fun _ g ↦ (L.map g.op).hom x
        lax_compat := fun {_ _} g k ↦ by
          rw [← sSupHom.comp_apply, ← FormalTopology.SupLat.hom_comp, ← L.map_comp, ← op_comp] }
    change (L.map f.op).hom (sSup S) = sSup ((fun v : ZCarrier L a ↦ v.val f) '' (fn '' S))
    rw [map_sSup, ← Set.image_comp]; rfl

@[simp, grind =] theorem val_zUnitSupHom {C : Type u} [SmallCategory C]
    (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) (a : C) (x : L.obj (op a)) {b : C} (f : b ⟶ a) :
    (zUnitSupHom L a x).val f = (L.map f.op).hom x := rfl

/-- Unit natural transformation `η : 𝟭 _ ⟶ zSupLatFunctor C ⋙ forgetInternalSupLat C`. -/
def zSupLatUnit (C : Type u) [SmallCategory C] :
    𝟭 (Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) ⟶ zSupLatFunctor C ⋙ forgetInternalSupLat C where
  app L :=
    { app := fun a ↦ FormalTopology.SupLat.ofHom (zUnitSupHom L a.unop)
      naturality := by
        intro a' b' r'
        cases a' with | op a =>
        cases b' with | op b =>
        rcases r' with ⟨r⟩
        refine FormalTopology.SupLat.ext fun x ↦ ZCarrier.ext fun _ h ↦ ?_
        change (L.map h.op).hom ((L.map r.op).hom x) = (L.map (h ≫ r).op).hom x
        rw [op_comp, L.map_comp, FormalTopology.SupLat.hom_comp, sSupHom.comp_apply] }
  naturality := by
    intro L M φ
    ext a' x
    cases a' with | op a =>
    refine ZCarrier.ext fun b f ↦ ?_
    change (M.map f.op).hom ((φ.app (op a)).hom x) = (φ.app (op b)).hom ((L.map f.op).hom x)
    have hnat := congrArg (fun k ↦ k.hom x) (φ.naturality f.op)
    simp only [FormalTopology.SupLat.hom_comp, sSupHom.comp_apply] at hnat
    exact hnat.symm

theorem zSupLatUnit_def {C : Type u} [SmallCategory C] (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u})
    (a : C) : (((zSupLatUnit C).app L).app (op a)).hom = zUnitSupHom L a := rfl

@[grind =] theorem val_zSupLatUnit_app {C : Type u} [SmallCategory C]
    (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) (a : C) (x : L.obj (op a)) {b : C} (f : b ⟶ a) :
    ((((zSupLatUnit C).app L).app (op a)).hom x : ZCarrier L a).val f = (L.map f.op).hom x := rfl

section AdjunctionLemmas
variable {C : Type u} [SmallCategory C]

/-- Canonical internal-supremum presentation of every element `u : ZCarrier L a` from the unit:
`⨆ (b : C) (g : b ⟶ a), zSigma L g (η_L^b (u.val g)) = u`. -/
theorem zCarrier_eq_iSup_zSigma_unit (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) {a : C}
    (u : ZCarrier L a) :
    (⨆ (b : C) (g : b ⟶ a),
      zSigma L g (zUnitSupHom L b (u.val g))) = u := by
  refine ZCarrier.ext fun c f ↦ ?_
  rw [ZCarrier.val_iSup]
  simp_rw [ZCarrier.val_iSup, val_zSigma, val_zUnitSupHom]
  refine le_antisymm (iSup_le fun _ ↦ iSup_le fun g ↦ iSup₂_le fun h hhg ↦
    (u.lax_compat g h).trans (by rw [hhg])) ?_
  have hid : (L.map (𝟙 c).op).hom (u.val f) = u.val f := by
    rw [op_id, L.map_id, FormalTopology.SupLat.hom_id, sSupHom.id_apply]
  refine hid ▸ le_iSup_of_le c (le_iSup_of_le f ?_)
  exact le_iSup₂ (f := fun (h : c ⟶ c) (_ : h ≫ f = f) ↦ (L.map h.op).hom (u.val f))
    (𝟙 c) (Category.id_comp f)

/-- Sectionwise suplattice homomorphism `ZCarrier L a → M(a)` extending `φ : L ⟶ U(M)` by
`u ↦ ⨆ (b : C) (f : b ⟶ a), M.sigma f (φ^b (u.val f))`. -/
def zExtendSupHom {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} {M : InternalSupLat C}
    (φ : L ⟶ (forgetInternalSupLat C).obj M) (a : C) :
    sSupHom (ZCarrier L a) (M.presheaf.obj (op a)) :=
  let φ' : L ⟶ M.presheaf := φ
  { toFun := fun u ↦ ⨆ (b : C) (f : b ⟶ a), M.sigma f ((φ'.app (op b)).hom (u.val f))
    map_sSup' := fun S ↦ by
      rw [sSup_image]
      simp_rw [ZCarrier.val_sSup, map_iSup₂, ← M.sigmaSupHom_apply, map_iSup₂, M.sigmaSupHom_apply]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun b ↦ iSup_le fun f ↦ iSup_le fun u ↦ iSup_le fun hu ↦ ?_
        exact le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le b
          (le_iSup (fun f' : b ⟶ a ↦ M.sigma f' ((φ'.app (op b)).hom (u.val f'))) f)))
      · refine iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun b ↦ iSup_le fun f ↦ ?_
        exact le_iSup_of_le b (le_iSup_of_le f (le_iSup_of_le u
          (le_iSup (fun _ : u ∈ S ↦ M.sigma f ((φ'.app (op b)).hom (u.val f))) hu))) }

@[simp, grind =] theorem zExtendSupHom_apply {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}}
    {M : InternalSupLat C} (φ : L ⟶ (forgetInternalSupLat C).obj M) (a : C) (u : ZCarrier L a) :
    zExtendSupHom φ a u = ⨆ (b : C) (f : b ⟶ a), M.sigma f ((φ.app (op b)).hom (u.val f)) := rfl

/-- Universal extension `φ̄ : (zSupLatFunctor C).obj L ⟶ M` of
`φ : L ⟶ (forgetInternalSupLat C).obj M` in a category `C` with weak pullbacks. -/
def zSupLatExtend [HasWeakPullbacks C] {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}}
    {M : InternalSupLat C} (φ : L ⟶ (forgetInternalSupLat C).obj M) :
    (zSupLatFunctor C).obj L ⟶ M :=
  let φ' : L ⟶ M.presheaf := φ
  { natTrans :=
      { app := fun a ↦ FormalTopology.SupLat.ofHom (zExtendSupHom φ a.unop)
        naturality := by
          intro a' b' r'
          cases a' with | op a =>
          cases b' with | op b =>
          let r : b ⟶ a := r'.unop
          refine FormalTopology.SupLat.ext fun (u : ZCarrier L a) ↦ ?_
          change (⨆ (c : C) (g : c ⟶ b), M.sigma g ((φ'.app (op c)).hom (u.val (g ≫ r)))) =
            (M.presheaf.map r.op).hom
              (⨆ (d : C) (f : d ⟶ a), M.sigma f ((φ'.app (op d)).hom (u.val f)))
          simp_rw [map_iSup]
          refine le_antisymm ?_ ?_
          · refine iSup_le fun c ↦ iSup_le fun g ↦ ?_
            have hle := M.le_map_sigma r (M.sigma g ((φ'.app (op c)).hom (u.val (g ≫ r))))
            rw [← M.sigma_comp g r] at hle
            exact hle.trans (le_iSup_of_le c (le_iSup
              (fun f : c ⟶ a ↦ (M.presheaf.map r.op).hom
                (M.sigma f ((φ'.app (op c)).hom (u.val f)))) (g ≫ r)))
          · refine iSup_le fun d ↦ iSup_le fun f ↦ ?_
            let k : weakPullback f r ⟶ d := weakPullback.fst f r
            let g : weakPullback f r ⟶ b := weakPullback.snd f r
            have hbc := M.beckChevalley (isWeakPullbackSq_weakPullback f r)
              ((φ'.app (op d)).hom (u.val f))
            rw [hbc]
            have hnat := congrArg (fun m ↦ m.hom (u.val f)) (φ'.naturality k.op)
            simp only [FormalTopology.SupLat.hom_comp, sSupHom.comp_apply] at hnat
            rw [← hnat]
            have hcompat : (L.map k.op).hom (u.val f) ≤ u.val (g ≫ r) := by
              have hcond : k ≫ f = g ≫ r := weakPullback.condition
              exact (u.lax_compat f k).trans (by rw [hcond])
            exact (M.sigma_mono g (OrderHomClass.mono (φ'.app _).hom hcompat)).trans
              (le_iSup_of_le (weakPullback f r) (le_iSup
                (fun g' : weakPullback f r ⟶ b ↦
                  M.sigma g' ((φ'.app (op (weakPullback f r))).hom (u.val (g' ≫ r)))) g)) }
    map_sigma := by
      intro b a r (u : ZCarrier L b)
      change (⨆ (d : C) (f : d ⟶ a),
          M.sigma f ((φ'.app (op d)).hom ((zSigma L r u).val f))) =
        M.sigma r (⨆ (d : C) (g : d ⟶ b), M.sigma g ((φ'.app (op d)).hom (u.val g)))
      rw [← M.sigmaSupHom_apply, map_iSup]
      simp_rw [val_zSigma, map_iSup₂, ← M.sigmaSupHom_apply, map_iSup₂, map_iSup,
        M.sigmaSupHom_apply]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun d ↦ iSup_le fun f ↦ iSup_le fun g ↦ iSup_le fun hgr ↦ ?_
        subst hgr; rw [M.sigma_comp g r]
        exact le_iSup_of_le d (le_iSup
          (fun g' : d ⟶ b ↦ M.sigma r (M.sigma g' ((φ'.app (op d)).hom (u.val g')))) g)
      · refine iSup_le fun d ↦ iSup_le fun g ↦ ?_
        rw [← M.sigma_comp g r]
        exact le_iSup_of_le d (le_iSup_of_le (g ≫ r) (le_iSup_of_le g
          (le_iSup (fun _ : g ≫ r = g ≫ r ↦
            M.sigma (g ≫ r) ((φ'.app (op d)).hom (u.val g))) rfl))) }

theorem zSupLatExtend_def [HasWeakPullbacks C] {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}}
    {M : InternalSupLat C} (φ : L ⟶ (forgetInternalSupLat C).obj M) (a : C) :
    ((zSupLatExtend φ).natTrans.app (op a)).hom = zExtendSupHom φ a := rfl

@[grind =] theorem zSupLatExtend_app_apply [HasWeakPullbacks C]
    {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} {M : InternalSupLat C}
    (φ : L ⟶ (forgetInternalSupLat C).obj M) (a : C) (u : ZCarrier L a) :
    ((zSupLatExtend φ).natTrans.app (op a)).hom u =
      ⨆ (b : C) (f : b ⟶ a), M.sigma f ((φ.app (op b)).hom (u.val f)) := rfl

/-- Extending `φ : L ⟶ U(M)` along `zSupLatUnit` recovers `φ`. -/
theorem zSupLatUnit_comp_zSupLatExtend [HasWeakPullbacks C]
    {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} {M : InternalSupLat C}
    (φ : L ⟶ (forgetInternalSupLat C).obj M) :
    (zSupLatUnit C).app L ≫ (forgetInternalSupLat C).map (zSupLatExtend φ) = φ := by
  let φ' : L ⟶ M.presheaf := φ
  ext a' x
  cases a' with | op a =>
  change (⨆ (b : C) (f : b ⟶ a), M.sigma f ((φ'.app (op b)).hom ((L.map f.op).hom x))) =
    (φ'.app (op a)).hom x
  refine le_antisymm (iSup_le fun b ↦ iSup_le fun f ↦ ?_) ?_
  · have hnat := congrArg (fun k ↦ k.hom x) (φ'.naturality f.op)
    simp only [FormalTopology.SupLat.hom_comp, sSupHom.comp_apply] at hnat
    rw [hnat]
    exact M.sigma_map_le f ((φ'.app (op a)).hom x)
  · have hid : M.sigma (𝟙 a) ((φ'.app (op a)).hom ((L.map (𝟙 a).op).hom x)) =
        (φ'.app (op a)).hom x := by
      rw [op_id, L.map_id, FormalTopology.SupLat.hom_id, sSupHom.id_apply]
      exact M.sigma_id a ((φ'.app (op a)).hom x)
    exact hid ▸ le_iSup_of_le a (le_iSup
      (fun f : a ⟶ a ↦ M.sigma f ((φ'.app (op a)).hom ((L.map f.op).hom x))) (𝟙 a))

/-- Uniqueness of the internal suplattice morphism `ψ : (zSupLatFunctor C).obj L ⟶ M` extending
`φ` along `zSupLatUnit`. -/
theorem zSupLatExtend_unique [HasWeakPullbacks C] {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}}
    {M : InternalSupLat C} {φ : L ⟶ (forgetInternalSupLat C).obj M}
    {ψ : (zSupLatFunctor C).obj L ⟶ M}
    (hψ : (zSupLatUnit C).app L ≫ (forgetInternalSupLat C).map ψ = φ) :
    ψ = zSupLatExtend φ := by
  refine InternalSupLat.hom_ext fun a (u : ZCarrier L a) ↦ ?_
  let ψa : sSupHom (ZCarrier L a) (M.presheaf.obj (op a)) := (ψ.natTrans.app (op a)).hom
  change ψa u = zExtendSupHom φ a u
  rw [zExtendSupHom_apply]
  conv_lhs => rw [← zCarrier_eq_iSup_zSigma_unit L (u := u)]
  rw [map_iSup]
  refine iSup_congr fun b ↦ ?_
  rw [map_iSup]
  refine iSup_congr fun g ↦ ?_
  have hsig := ψ.map_sigma g (zUnitSupHom L b (u.val g))
  change ψa (zSigma L g (zUnitSupHom L b (u.val g))) =
    M.sigma g ((ψ.natTrans.app (op b)).hom (zUnitSupHom L b (u.val g))) at hsig
  rw [hsig]
  have happ := congrArg (fun η ↦ (η.app (op b)).hom (u.val g)) hψ
  exact congrArg (M.sigma g) happ

/-- Universal property equivalence `(ψ = zSupLatExtend φ) ↔ (η_L ≫ U(ψ) = φ)`. -/
theorem eq_zSupLatExtend_iff [HasWeakPullbacks C] {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}}
    {M : InternalSupLat C} (φ : L ⟶ (forgetInternalSupLat C).obj M)
    (ψ : (zSupLatFunctor C).obj L ⟶ M) :
    ψ = zSupLatExtend φ ↔ (zSupLatUnit C).app L ≫ (forgetInternalSupLat C).map ψ = φ :=
  ⟨fun h ↦ h ▸ zSupLatUnit_comp_zSupLatExtend φ, zSupLatExtend_unique⟩

end AdjunctionLemmas

/-- Counit natural transformation `ε : forgetInternalSupLat C ⋙ zSupLatFunctor C ⟶ 𝟭 _` of the
free internal suplattice adjunction. -/
def zSupLatCounit (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    forgetInternalSupLat C ⋙ zSupLatFunctor C ⟶ 𝟭 (InternalSupLat C) where
  app M := zSupLatExtend (𝟙 ((forgetInternalSupLat C).obj M))
  naturality := by
    intro M N α
    let α' : (forgetInternalSupLat C).obj M ⟶ (forgetInternalSupLat C).obj N :=
      (forgetInternalSupLat C).map α
    have h₁ : (zSupLatUnit C).app ((forgetInternalSupLat C).obj M) ≫
        (forgetInternalSupLat C).map
          ((zSupLatFunctor C).map α' ≫ zSupLatExtend (𝟙 ((forgetInternalSupLat C).obj N))) =
        α' := by
      rw [(forgetInternalSupLat C).map_comp, ← Category.assoc]
      have hnat := (zSupLatUnit C).naturality α'
      simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
      rw [← hnat, Category.assoc, zSupLatUnit_comp_zSupLatExtend, Category.comp_id]
    have h₂ : (zSupLatUnit C).app ((forgetInternalSupLat C).obj M) ≫
        (forgetInternalSupLat C).map
          (zSupLatExtend (𝟙 ((forgetInternalSupLat C).obj M)) ≫ α) = α' := by
      rw [(forgetInternalSupLat C).map_comp, ← Category.assoc, zSupLatUnit_comp_zSupLatExtend]
      exact Category.id_comp α'
    exact (zSupLatExtend_unique h₁).trans (zSupLatExtend_unique h₂).symm

theorem zSupLatCounit_def (C : Type u) [SmallCategory C] [HasWeakPullbacks C]
    (M : InternalSupLat C) :
    (zSupLatCounit C).app M = zSupLatExtend (𝟙 ((forgetInternalSupLat C).obj M)) := rfl

/-- Explicit counit formula `ε_M^a (u) = ⨆ (b : C) (f : b ⟶ a), M.sigma f (u.val f)`. -/
@[grind =] theorem zSupLatCounit_app_apply {C : Type u} [SmallCategory C]
    [HasWeakPullbacks C] (M : InternalSupLat C) (a : C) (u : ZCarrier M.presheaf a) :
    (((zSupLatCounit C).app M).natTrans.app (op a)).hom u =
      ⨆ (b : C) (f : b ⟶ a), M.sigma f (u.val f) := rfl

/-- The free internal suplattice adjunction `zSupLatFunctor C ⊣ forgetInternalSupLat C` over any
small category `C` with weak pullbacks. -/
def zSupLatAdjunction (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    zSupLatFunctor C ⊣ forgetInternalSupLat C where
  unit := zSupLatUnit C
  counit := zSupLatCounit C
  left_triangle_components L := by
    let ηL : L ⟶ (forgetInternalSupLat C).obj ((zSupLatFunctor C).obj L) :=
      (zSupLatUnit C).app L
    have h₁ : (zSupLatUnit C).app L ≫
        (forgetInternalSupLat C).map
          ((zSupLatFunctor C).map ηL ≫ (zSupLatCounit C).app ((zSupLatFunctor C).obj L)) = ηL := by
      rw [(forgetInternalSupLat C).map_comp, ← Category.assoc]
      have hnat := (zSupLatUnit C).naturality ηL
      simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
      rw [← hnat, Category.assoc, zSupLatCounit_def, zSupLatUnit_comp_zSupLatExtend,
        Category.comp_id]
    have h₂ : (zSupLatUnit C).app L ≫
        (forgetInternalSupLat C).map (𝟙 ((zSupLatFunctor C).obj L)) = ηL := by
      rw [(forgetInternalSupLat C).map_id]
      exact Category.comp_id ηL
    exact (zSupLatExtend_unique h₁).trans (zSupLatExtend_unique h₂).symm
  right_triangle_components M := zSupLatUnit_comp_zSupLatExtend (𝟙 ((forgetInternalSupLat C).obj M))

theorem zSupLatAdjunction_def (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    (zSupLatAdjunction C).unit = zSupLatUnit C ∧
      (zSupLatAdjunction C).counit = zSupLatCounit C := ⟨rfl, rfl⟩

@[simp, grind =] theorem zSupLatAdjunction_unit (C : Type u) [SmallCategory C]
    [HasWeakPullbacks C] : (zSupLatAdjunction C).unit = zSupLatUnit C := rfl

@[simp, grind =] theorem zSupLatAdjunction_counit (C : Type u) [SmallCategory C]
    [HasWeakPullbacks C] : (zSupLatAdjunction C).counit = zSupLatCounit C := rfl

@[grind =] theorem zSupLatAdjunction_homEquiv_apply {C : Type u} [SmallCategory C]
    [HasWeakPullbacks C] {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} {M : InternalSupLat C}
    (ψ : (zSupLatFunctor C).obj L ⟶ M) :
    (zSupLatAdjunction C).homEquiv L M ψ =
      (zSupLatUnit C).app L ≫ (forgetInternalSupLat C).map ψ := rfl

@[grind =] theorem zSupLatAdjunction_homEquiv_symm_apply {C : Type u} [SmallCategory C]
    [HasWeakPullbacks C] {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} {M : InternalSupLat C}
    (φ : L ⟶ (forgetInternalSupLat C).obj M) :
    ((zSupLatAdjunction C).homEquiv L M).symm φ = zSupLatExtend φ := by
  refine zSupLatExtend_unique ?_
  change (zSupLatAdjunction C).homEquiv L M (((zSupLatAdjunction C).homEquiv L M).symm φ) = φ
  exact Equiv.apply_symm_apply _ φ

/-! ### Part 5: Lax-to-strict universal property of `𝔷` and mate comparison -/

/-- Forgetful functor `FormalTopology.SupLat.{u} ⥤ PartOrd.{u}` sending a suplattice to its
underlying partially ordered set and a `sSupHom` to its underlying `OrderHom`. -/
def forgetSupLatToPos : FormalTopology.SupLat.{u} ⥤ PartOrd.{u} where
  obj X := PartOrd.of X
  map f := PartOrd.ofHom ⟨f.hom, OrderHomClass.mono f.hom⟩

theorem forgetSupLatToPos_def (X : FormalTopology.SupLat.{u}) :
    forgetSupLatToPos.obj X = PartOrd.of X := rfl

@[grind =] theorem forgetSupLatToPos_obj (X : FormalTopology.SupLat.{u}) :
    forgetSupLatToPos.obj X = PartOrd.of X := rfl

@[simp, grind =] theorem forgetSupLatToPos_map_apply {X Y : FormalTopology.SupLat.{u}} (f : X ⟶ Y)
    (x : X) : (forgetSupLatToPos.map f).hom x = f.hom x := rfl

section LaxToStrictMates
variable {C : Type u} [SmallCategory C]

/-- A lax natural transformation `F ⇝ G` between poset-valued presheaves `F, G : Cᵒᵖ ⥤ PartOrd.{u}`,
consisting of monotone components `app a : F(a) →o G(a)` satisfying `G(r)(app a x) ≤ app b (F(r) x)`
for every `r : b ⟶ a`. -/
@[ext]
structure LaxPosNatTrans (F G : Cᵒᵖ ⥤ PartOrd.{u}) : Type u where
  /-- Component monotone map at `a : C`. -/
  app : ∀ a : C, F.obj (op a) →o G.obj (op a)
  /-- Lax naturality `G(r)(app a x) ≤ app b (F(r) x)` along `r : b ⟶ a`. -/
  lax_naturality : ∀ ⦃b a : C⦄ (r : b ⟶ a) (x : F.obj (op a)),
    (G.map r.op).hom (app a x) ≤ app b ((F.map r.op).hom x)

/-- Henry–Townsend lax-to-strict universal bijection: lax natural transformations
`F ⇝ (L ⋙ forgetSupLatToPos)` correspond bijectively to strict natural transformations
`F ⟶ (zPresheaf L ⋙ forgetSupLatToPos)`. -/
def laxToStrictPosEquiv (F : Cᵒᵖ ⥤ PartOrd.{u}) (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) :
    LaxPosNatTrans F (L ⋙ forgetSupLatToPos) ≃ (F ⟶ zPresheaf L ⋙ forgetSupLatToPos) where
  toFun α :=
    { app := fun a' ↦ PartOrd.ofHom
        { toFun := fun x ↦
            ({ val := fun b f ↦ α.app b ((F.map f.op).hom x)
               lax_compat := by
                 intro b c f g
                 have hlax := α.lax_naturality g ((F.map f.op).hom x)
                 have heq : (F.map g.op).hom ((F.map f.op).hom x) = (F.map (g ≫ f).op).hom x := by
                   rw [op_comp, F.map_comp]; rfl
                 exact heq ▸ hlax } : ZCarrier L a'.unop)
          monotone' := fun _ _ hxy _ f ↦ (α.app _).monotone ((F.map f.op).hom.monotone hxy) }
      naturality := by
        intro a' b' r'
        cases a' with | op a =>
        cases b' with | op b =>
        rcases r' with ⟨r⟩
        refine PartOrd.ext fun x ↦ ZCarrier.ext fun c h ↦ ?_
        change α.app c ((F.map h.op).hom ((F.map r.op).hom x)) =
          α.app c ((F.map (h ≫ r).op).hom x)
        rw [op_comp, F.map_comp]; rfl }
  invFun β :=
    { app := fun a ↦
        { toFun := fun x ↦ (((β.app (op a)).hom x : ZCarrier L a)).val (𝟙 a)
          monotone' := fun _ _ hxy ↦ (β.app (op a)).hom.monotone hxy (𝟙 a) }
      lax_naturality := by
        intro b a r x
        have hcompat := (((β.app (op a)).hom x : ZCarrier L a)).lax_compat (𝟙 a) r
        rw [Category.comp_id] at hcompat
        have hnat := congrArg (fun k ↦ (k.hom x : ZCarrier L b).val (𝟙 b)) (β.naturality r.op)
        have hnat' : (((β.app (op b)).hom ((F.map r.op).hom x) : ZCarrier L b)).val (𝟙 b) =
            (((β.app (op a)).hom x : ZCarrier L a)).val (𝟙 b ≫ r) := hnat
        rw [Category.id_comp] at hnat'
        exact hcompat.trans hnat'.symm.le }
  left_inv α := by
    ext a x
    change α.app a ((F.map (𝟙 a).op).hom x) = α.app a x
    rw [op_id, F.map_id]; rfl
  right_inv β := by
    ext a' x
    cases a' with | op a =>
    refine ZCarrier.ext fun b f ↦ ?_
    have hnat := congrArg (fun k ↦ (k.hom x : ZCarrier L b).val (𝟙 b)) (β.naturality f.op)
    have hnat' : (((β.app (op b)).hom ((F.map f.op).hom x) : ZCarrier L b)).val (𝟙 b) =
        (((β.app (op a)).hom x : ZCarrier L a)).val (𝟙 b ≫ f) := hnat
    rwa [Category.id_comp] at hnat'

@[grind =] theorem val_laxToStrictPosEquiv_app {F : Cᵒᵖ ⥤ PartOrd.{u}}
    {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} (α : LaxPosNatTrans F (L ⋙ forgetSupLatToPos))
    (a : C) (x : F.obj (op a)) {b : C} (f : b ⟶ a) :
    (((laxToStrictPosEquiv F L α).app (op a)).hom x : ZCarrier L a).val f =
      α.app b ((F.map f.op).hom x) := rfl

@[grind =] theorem laxToStrictPosEquiv_symm_app {F : Cᵒᵖ ⥤ PartOrd.{u}}
    {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} (β : F ⟶ zPresheaf L ⋙ forgetSupLatToPos)
    (a : C) (x : F.obj (op a)) :
    ((laxToStrictPosEquiv F L).symm β).app a x =
      (((β.app (op a)).hom x : ZCarrier L a)).val (𝟙 a) := rfl

/-- A lax natural transformation `P ⇝ Q` whose components `app a : sInfHom (P a) (Q a)` preserve all
infima (equivalently, admit `sSupHom` left adjoints). -/
@[ext]
structure LaxSInfNatTrans (P Q : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) : Type u where
  /-- Component `sInfHom` at `a : C`. -/
  app : ∀ a : C, sInfHom (P.obj (op a)) (Q.obj (op a))
  /-- Lax naturality `Q(r)(app a x) ≤ app b (P(r) x)` along `r : b ⟶ a`. -/
  lax_naturality : ∀ ⦃b a : C⦄ (r : b ⟶ a) (x : P.obj (op a)),
    (Q.map r.op).hom (app a x) ≤ app b ((P.map r.op).hom x)

/-- A strict natural transformation `P → Q` whose components `app a : sInfHom (P a) (Q a)` preserve
all infima (equivalently, admit `sSupHom` left adjoints). -/
@[ext]
structure StrictSInfNatTrans (P Q : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) : Type u where
  /-- Component `sInfHom` at `a : C`. -/
  app : ∀ a : C, sInfHom (P.obj (op a)) (Q.obj (op a))
  /-- Strict naturality `Q(r)(app a x) = app b (P(r) x)` along `r : b ⟶ a`. -/
  naturality : ∀ ⦃b a : C⦄ (r : b ⟶ a) (x : P.obj (op a)),
    (Q.map r.op).hom (app a x) = app b ((P.map r.op).hom x)

/-- When `M` is an internal suplattice (so every `M(f)` is a right adjoint and hence preserves
`sInf`), `LaxSInfNatTrans M.presheaf L` corresponds bijectively to
`StrictSInfNatTrans M.presheaf (zPresheaf L)`. -/
def laxToStrictSInfEquiv (M : InternalSupLat C) (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) :
    LaxSInfNatTrans M.presheaf L ≃ StrictSInfNatTrans M.presheaf (zPresheaf L) where
  toFun α :=
    { app := fun a ↦
        { toFun := fun x : M.presheaf.obj (op a) ↦
            ({ val := fun b f ↦ α.app b ((M.presheaf.map f.op).hom x)
               lax_compat := by
                 intro b c f g
                 have hlax := α.lax_naturality g ((M.presheaf.map f.op).hom x)
                 simpa [op_comp, M.presheaf.map_comp] using hlax } : ZCarrier L a)
          map_sInf' := by
            intro S
            refine ZCarrier.ext fun b f ↦ ?_
            let g : M.presheaf.obj (op a) → ZCarrier L a := fun x ↦
              { val := fun d h ↦ α.app d ((M.presheaf.map h.op).hom x)
                lax_compat := fun {d e} h k ↦ by
                  have hlax := α.lax_naturality k ((M.presheaf.map h.op).hom x)
                  simpa [op_comp, M.presheaf.map_comp] using hlax }
            change α.app b ((M.presheaf.map f.op).hom (sInf S)) =
              sInf ((fun u : ZCarrier L a ↦ u.val f) '' (g '' S))
            rw [(M.gc f).u_sInf, ← sInf_image, map_sInf, ← Set.image_comp, ← Set.image_comp]
            rfl }
      naturality := by
        intro b a r x
        refine ZCarrier.ext fun c h ↦ ?_
        have hcomp : (M.presheaf.map (h ≫ r).op).hom x =
            (M.presheaf.map h.op).hom ((M.presheaf.map r.op).hom x) := by
          rw [op_comp, M.presheaf.map_comp, FormalTopology.SupLat.hom_comp, sSupHom.comp_apply]
        exact congrArg (α.app c) hcomp }
  invFun β :=
    { app := fun a ↦
        { toFun := fun x ↦ (β.app a x : ZCarrier L a).val (𝟙 a)
          map_sInf' := by
            intro S
            rw [map_sInf]
            let βa : M.presheaf.obj (op a) → ZCarrier L a := fun x ↦ β.app a x
            change sInf ((fun u : ZCarrier L a ↦ u.val (𝟙 a)) '' (βa '' S)) = _
            rw [← Set.image_comp]; rfl }
      lax_naturality := by
        intro b a r x
        have hcompat := (β.app a x : ZCarrier L a).lax_compat (𝟙 a) r
        rw [Category.comp_id] at hcompat
        have hnat := congrArg (fun z : ZCarrier L b ↦ z.val (𝟙 b)) (β.naturality r x)
        have hnat' : (β.app a x : ZCarrier L a).val (𝟙 b ≫ r) =
            (β.app b ((M.presheaf.map r.op).hom x) : ZCarrier L b).val (𝟙 b) := hnat
        rw [Category.id_comp] at hnat'
        exact hcompat.trans hnat'.le }
  left_inv α := by
    ext a x
    change α.app a ((M.presheaf.map (𝟙 a).op).hom x) = α.app a x
    rw [op_id, M.presheaf.map_id, FormalTopology.SupLat.hom_id, sSupHom.id_apply]
  right_inv β := by
    ext a x
    refine ZCarrier.ext fun b f ↦ ?_
    have hnat := congrArg (fun z : ZCarrier L b ↦ z.val (𝟙 b)) (β.naturality f x)
    have hnat' : (β.app a x : ZCarrier L a).val (𝟙 b ≫ f) =
        (β.app b ((M.presheaf.map f.op).hom x) : ZCarrier L b).val (𝟙 b) := hnat
    rw [Category.id_comp] at hnat'
    exact hnat'.symm

@[simp, grind =] theorem val_laxToStrictSInfEquiv_app (M : InternalSupLat C)
    (L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}) (α : LaxSInfNatTrans M.presheaf L) (a : C)
    (x : M.presheaf.obj (op a)) {b : C} (f : b ⟶ a) :
    ((laxToStrictSInfEquiv M L α).app a x : ZCarrier L a).val f =
      α.app b ((M.presheaf.map f.op).hom x) := rfl

/-- Right-adjoint mate `φ_* : LaxSInfNatTrans M.presheaf L` of a natural transformation
`φ : L ⟶ (forgetInternalSupLat C).obj M`. -/
def mateLaxSInfOfNatTrans {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} {M : InternalSupLat C}
    (φ : L ⟶ (forgetInternalSupLat C).obj M) : LaxSInfNatTrans M.presheaf L :=
  let φ' : L ⟶ M.presheaf := φ
  { app := fun a ↦ (φ'.app (op a)).hom.rightAdjoint
    lax_naturality := fun {b a} r y ↦ by
      rw [(φ'.app (op b)).hom.le_rightAdjoint_iff]
      have hnat := congrArg
        (fun k ↦ k.hom ((φ'.app (op a)).hom.rightAdjoint y)) (φ'.naturality r.op)
      simp only [FormalTopology.SupLat.hom_comp, sSupHom.comp_apply] at hnat
      rw [hnat]
      exact OrderHomClass.mono (M.presheaf.map r.op).hom
        ((φ'.app (op a)).hom.apply_rightAdjoint_le y) }

@[simp, grind =] theorem mateLaxSInfOfNatTrans_app_apply {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}}
    {M : InternalSupLat C} (φ : L ⟶ (forgetInternalSupLat C).obj M) (a : C)
    (y : M.presheaf.obj (op a)) :
    (mateLaxSInfOfNatTrans φ).app a y = (φ.app (op a)).hom.rightAdjoint y := rfl

/-- Right-adjoint mate
`φ_* : LaxPosNatTrans (M.presheaf ⋙ forgetSupLatToPos) (L ⋙ forgetSupLatToPos)`
of a natural transformation `φ : L ⟶ (forgetInternalSupLat C).obj M`. -/
def mateLaxPosOfNatTrans {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} {M : InternalSupLat C}
    (φ : L ⟶ (forgetInternalSupLat C).obj M) :
    LaxPosNatTrans (M.presheaf ⋙ forgetSupLatToPos) (L ⋙ forgetSupLatToPos) where
  app a :=
    { toFun := (mateLaxSInfOfNatTrans φ).app a
      monotone' := OrderHomClass.mono ((mateLaxSInfOfNatTrans φ).app a) }
  lax_naturality := by intro b a r y; exact (mateLaxSInfOfNatTrans φ).lax_naturality r y

@[grind =] theorem mateLaxPosOfNatTrans_app_apply {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}}
    {M : InternalSupLat C} (φ : L ⟶ (forgetInternalSupLat C).obj M) (a : C)
    (y : M.presheaf.obj (op a)) :
    (mateLaxPosOfNatTrans φ).app a y = (φ.app (op a)).hom.rightAdjoint y := rfl

/-- Total-mate equivalence for internal suplattices `N, M`: a family of suplattice homomorphisms
`ψ a : sSupHom (N a) (M a)` commutes with `sigma` along all `r : b ⟶ a` if and only if its right
adjoints `(ψ a).rightAdjoint` are strictly natural with respect to restrictions `N(r), M(r)`. -/
theorem sigma_comm_iff_rightAdjoint_natural (N M : InternalSupLat C)
    (ψ : ∀ a : C, sSupHom (N.presheaf.obj (op a)) (M.presheaf.obj (op a))) :
    (∀ ⦃b a : C⦄ (r : b ⟶ a) (u : N.presheaf.obj (op b)),
      ψ a (N.sigma r u) = M.sigma r (ψ b u)) ↔
    (∀ ⦃b a : C⦄ (r : b ⟶ a) (y : M.presheaf.obj (op a)),
      (N.presheaf.map r.op).hom ((ψ a).rightAdjoint y) =
        (ψ b).rightAdjoint ((M.presheaf.map r.op).hom y)) := by
  refine ⟨fun hsig b a r y ↦ eq_of_forall_le_iff fun u ↦ ?_,
    fun hradj b a r u ↦ eq_of_forall_ge_iff fun y ↦ ?_⟩
  · rw [← N.sigma_le_iff r, (ψ a).le_rightAdjoint_iff, hsig r u, M.sigma_le_iff r,
      ← (ψ b).le_rightAdjoint_iff]
  · rw [← (ψ a).le_rightAdjoint_iff, N.sigma_le_iff r, hradj r y,
      (ψ b).le_rightAdjoint_iff, ← M.sigma_le_iff r]

/-- Strict natural transformation of `sInf`-preserving homomorphisms formed by the componentwise
right adjoints of an internal suplattice morphism `ψ : N ⟶ M`. -/
def rightAdjointStrictSInf {N M : InternalSupLat C} (ψ : N ⟶ M) :
    StrictSInfNatTrans M.presheaf N.presheaf where
  app a := (ψ.natTrans.app (op a)).hom.rightAdjoint
  naturality := by
    intro b a r y
    exact (sigma_comm_iff_rightAdjoint_natural N M
      (fun c ↦ (ψ.natTrans.app (op c)).hom)).mp ψ.map_sigma r y

@[simp, grind =] theorem rightAdjointStrictSInf_app_apply {N M : InternalSupLat C} (ψ : N ⟶ M)
    (a : C) (y : M.presheaf.obj (op a)) :
    (rightAdjointStrictSInf ψ).app a y = (ψ.natTrans.app (op a)).hom.rightAdjoint y := rfl

/-- Strict natural transformation `M.presheaf ⋙ forgetSupLatToPos ⟶ N.presheaf ⋙ forgetSupLatToPos`
formed by the componentwise right adjoints of an internal suplattice morphism `ψ : N ⟶ M`. -/
def rightAdjointPosNatTrans {N M : InternalSupLat C} (ψ : N ⟶ M) :
    M.presheaf ⋙ forgetSupLatToPos ⟶ N.presheaf ⋙ forgetSupLatToPos where
  app a := PartOrd.ofHom ⟨(ψ.natTrans.app a).hom.rightAdjoint,
    OrderHomClass.mono (ψ.natTrans.app a).hom.rightAdjoint⟩
  naturality := by
    intro a' b' r'
    cases a' with | op a =>
    cases b' with | op b =>
    ext y
    exact ((rightAdjointStrictSInf ψ).naturality r'.unop y).symm

@[grind =] theorem rightAdjointPosNatTrans_app_apply {N M : InternalSupLat C} (ψ : N ⟶ M)
    (a : C) (y : M.presheaf.obj (op a)) :
    ((rightAdjointPosNatTrans ψ).app (op a)).hom y =
      (ψ.natTrans.app (op a)).hom.rightAdjoint y := rfl

/-- Explicit componentwise right-adjoint formula for `zSupLatExtend φ`:
`(((zSupLatExtend φ)^a)_* y)_f = (φ^b)_* (M(f) y)` for every `f : b ⟶ a`. -/
@[grind =]
theorem val_rightAdjoint_zSupLatExtend_app [HasWeakPullbacks C]
    {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} {M : InternalSupLat C}
    (φ : L ⟶ (forgetInternalSupLat C).obj M) (a : C) (y : M.presheaf.obj (op a)) {b : C}
    (f : b ⟶ a) :
    ((((zSupLatExtend φ).natTrans.app (op a)).hom).rightAdjoint y : ZCarrier L a).val f =
      (φ.app (op b)).hom.rightAdjoint ((M.presheaf.map f.op).hom y) := by
  let φ' : L ⟶ M.presheaf := φ
  let rhs : ZCarrier L a :=
    { val := fun d g ↦ (φ'.app (op d)).hom.rightAdjoint ((M.presheaf.map g.op).hom y)
      lax_compat := fun {d e} g k ↦ by
        have hlax := (mateLaxSInfOfNatTrans φ).lax_naturality k ((M.presheaf.map g.op).hom y)
        simpa [mateLaxSInfOfNatTrans, op_comp, M.presheaf.map_comp] using hlax }
  have heq : (zExtendSupHom φ a).rightAdjoint y = rhs := by
    refine eq_of_forall_le_iff fun u ↦ ?_
    rw [(zExtendSupHom φ a).le_rightAdjoint_iff, zExtendSupHom_apply, iSup_le_iff, ZCarrier.le_iff]
    refine forall_congr' fun d ↦ ?_
    rw [iSup_le_iff]
    refine forall_congr' fun g ↦ ?_
    change M.sigma g ((φ'.app (op d)).hom (u.val g)) ≤ y ↔
      u.val g ≤ (φ'.app (op d)).hom.rightAdjoint ((M.presheaf.map g.op).hom y)
    rw [M.sigma_le_iff g, ← (φ'.app (op d)).hom.le_rightAdjoint_iff]
  exact congrArg (fun z : ZCarrier L a ↦ z.val f) heq

/-- Comparison of the two universal properties of `𝔷` at the `sInfHom` level: transporting
`mateLaxSInfOfNatTrans φ` across `laxToStrictSInfEquiv` yields
`rightAdjointStrictSInf (zSupLatExtend φ)`. -/
theorem laxToStrictSInfEquiv_mateLaxSInfOfNatTrans [HasWeakPullbacks C]
    {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} {M : InternalSupLat C}
    (φ : L ⟶ (forgetInternalSupLat C).obj M) :
    laxToStrictSInfEquiv M L (mateLaxSInfOfNatTrans φ) =
      rightAdjointStrictSInf (zSupLatExtend φ) := by
  ext a y
  exact ZCarrier.ext fun ⦃_⦄ f ↦ (val_rightAdjoint_zSupLatExtend_app φ a y f).symm

/-- Comparison of the two universal properties of `𝔷` at the poset level: transporting the
right-adjoint mate `mateLaxPosOfNatTrans φ` of `φ : L ⟶ U(M)` across the Henry–Townsend
lax-to-strict bijection `laxToStrictPosEquiv` yields `rightAdjointPosNatTrans (zSupLatExtend φ)`. -/
theorem laxToStrictPosEquiv_mateLaxPosOfNatTrans [HasWeakPullbacks C]
    {L : Cᵒᵖ ⥤ FormalTopology.SupLat.{u}} {M : InternalSupLat C}
    (φ : L ⟶ (forgetInternalSupLat C).obj M) :
    laxToStrictPosEquiv (M.presheaf ⋙ forgetSupLatToPos) L (mateLaxPosOfNatTrans φ) =
      rightAdjointPosNatTrans (zSupLatExtend φ) := by
  ext a' y
  cases a' with | op a =>
  exact ZCarrier.ext fun ⦃_⦄ f ↦ (val_rightAdjoint_zSupLatExtend_app φ a y f).symm

end LaxToStrictMates

end Papers.arxiv_2606_21273
