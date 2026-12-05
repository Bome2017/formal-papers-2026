module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kishan Dayaram, Zurab Janelidze and Ronald
   Kerario, "On Proximity Subgroups of Groups", arXiv:2611.11185 (v1),
   https://arxiv.org/abs/2611.11185. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11185.Defs
public import Papers.arxiv_2611_11185.Forms
public import Papers.arxiv_2611_11185.ProximityForm
public import Mathlib.Data.List.TFAE
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The Unique Optimal Noetherian Form over Groups

This module formalizes Section 4 of Dayaram, Janelidze, and Kerario's paper *On proximity
subgroups of groups* (`arXiv:2611.11185v1`), establishing the optimality of the standard subgroup
form `GrpCat.noetherianForm`, its rigidity under full operators, uniqueness of the optimal
Noetherian form over `GrpCat`, the conormality equivalence, the coefficient characterization of
optimal proximity forms `U_L`, and the separating non-initiality example `D(G) = Subgroup G × 2`.

## Main declarations

- `Papers.arxiv_2611_11185.IsOptimalIn`: optimality of a Noetherian form over `GrpCat` with
  respect to Noetherian forms inducing the same embeddings and projections.
- `Papers.arxiv_2611_11185.subgroupForm_to_fullOperator`,
  `Papers.arxiv_2611_11185.subgroupForm_isOptimalIn`: canonical full operator from
  `GrpCat.noetherianForm` to any `NoetherianForm` over `GrpCat` and optimality of the subgroup
  form.
- `Papers.arxiv_2611_11185.subgroupForm_fullOperator_eq_id`: every full operator `S → S` over
  `GrpCat` is the identity (`lem:rigidity`).
- `Papers.arxiv_2611_11185.optimal_unique_iso`,
  `Papers.arxiv_2611_11185.isOptimalIn_of_formIso`,
  `Papers.arxiv_2611_11185.optimal_iff_formIso`: uniqueness of the optimal Noetherian form up to
  unique isomorphism (`thm:optimal`).
- `Papers.arxiv_2611_11185.optimal_tfae`: equivalence of optimality, isomorphism to `S`, and
  conormality of all clusters (`cor:conormal`).
- `Papers.arxiv_2611_11185.proximity_optimal_iff_two`: `U_L` is optimal iff `L ≅ twoMCL`
  (`cor:optimalcoefficient`).
- `Papers.arxiv_2611_11185.subgroupForm_no_proper_subform`,
  `Papers.arxiv_2611_11185.fullOperator_isIso_of_section`,
  `Papers.arxiv_2611_11185.productBoolForm`,
  `Papers.arxiv_2611_11185.productBoolForm_ker`,
  `Papers.arxiv_2611_11185.productBoolForm_im`,
  `Papers.arxiv_2611_11185.productBoolForm_isEmpty_morphism`: absence of proper Noetherian
  subforms of `S` and the Noetherian form `D(G) = Subgroup G × 2` admitting no morphism from `S`
  in `NFCat GrpCat` (`rem:D_example`).

## Source correspondence

Corresponds to Section 4 (lines 683--758) of `paper.tex`
(`lem:rigidity`, `eq:fulloperator`, `thm:optimal`, `cor:conormal`, `cor:optimalcoefficient`,
`rem:D_example`).
-/

public section

namespace Papers.arxiv_2611_11185

open CategoryTheory

/-! ### Optimality of Noetherian forms and optimality of `S` -/

/-- A Noetherian form `F` over `GrpCat.{u}` is optimal with respect to forms at fibre universe
`w'` when every Noetherian form `F' : NoetherianForm.{w'} GrpCat.{u}` inducing the same
embeddings and projections admits a full operator `F → F'`. -/
@[expose] def IsOptimalIn.{u, w, w'} (F : NoetherianForm.{w} GrpCat.{u}) : Prop :=
  ∀ (F' : NoetherianForm.{w'} GrpCat.{u}),
    ((∀ {G H : GrpCat.{u}} (f : G ⟶ H), F.IsEmbedding f ↔ F'.IsEmbedding f) ∧
      (∀ {G H : GrpCat.{u}} (f : G ⟶ H), F.IsProjection f ↔ F'.IsProjection f)) →
    Nonempty (FullOperator F.toSubgroupForm F'.toSubgroupForm)

lemma isOptimalIn_iff.{u, w, w'} (F : NoetherianForm.{w} GrpCat.{u}) :
    IsOptimalIn.{u, w, w'} F ↔
      ∀ (F' : NoetherianForm.{w'} GrpCat.{u}),
        ((∀ {G H : GrpCat.{u}} (f : G ⟶ H), F.IsEmbedding f ↔ F'.IsEmbedding f) ∧
          (∀ {G H : GrpCat.{u}} (f : G ⟶ H), F.IsProjection f ↔ F'.IsProjection f)) →
        Nonempty (FullOperator F.toSubgroupForm F'.toSubgroupForm) :=
  Iff.rfl

private lemma grp_isEmbeddingOf_subtype.{u, w'} (F' : NoetherianForm.{w'} GrpCat.{u})
    {G : GrpCat.{u}} (A : Subgroup G) :
    F'.IsEmbeddingOf (GrpCat.ofHom A.subtype) (F'.im (GrpCat.ofHom A.subtype)) := by
  have hmono : Mono (GrpCat.ofHom A.subtype) :=
    (GrpCat.mono_iff_injective (GrpCat.ofHom A.subtype)).mpr Subtype.coe_injective
  have hemb : F'.IsEmbedding (GrpCat.ofHom A.subtype) :=
    (grp_isEmbedding_iff_mono F' (GrpCat.ofHom A.subtype)).mpr hmono
  exact F'.isEmbeddingOf_im_of_ker_eq_bot ((F'.isEmbedding_iff_ker_eq_bot _).mp hemb)

private lemma dir_im_subtype_le_iff.{u, w'} (F' : NoetherianForm.{w'} GrpCat.{u})
    {G H : GrpCat.{u}} (f : G ⟶ H) (A : Subgroup G) (B : Subgroup H) :
    F'.dir f (F'.im (GrpCat.ofHom A.subtype)) ≤ F'.im (GrpCat.ofHom B.subtype) ↔
      A.map f.hom ≤ B := by
  have him : F'.dir f (F'.im (GrpCat.ofHom A.subtype)) = F'.im (GrpCat.ofHom A.subtype ≫ f) :=
    (F'.im_comp (GrpCat.ofHom A.subtype) f).symm
  rw [him]
  have hB := grp_isEmbeddingOf_subtype F' B
  constructor
  · intro hle
    obtain ⟨u, hu, -⟩ := hB.existsUnique (GrpCat.ofHom A.subtype ≫ f) hle
    rintro y ⟨a, ha, rfl⟩
    have hpt := congrArg (fun k : GrpCat.of A ⟶ H ↦ k.hom ⟨a, ha⟩) hu
    change (u.hom ⟨a, ha⟩ : H) = f.hom a at hpt
    rw [← hpt]
    exact (u.hom ⟨a, ha⟩).2
  · intro hle
    let g : GrpCat.of A ⟶ GrpCat.of B :=
      GrpCat.ofHom
        ((GrpCat.ofHom A.subtype ≫ f).hom.codRestrict B fun a ↦
          hle (Subgroup.mem_map.mpr ⟨a.1, a.2, rfl⟩))
    have hcomp : g ≫ GrpCat.ofHom B.subtype = GrpCat.ofHom A.subtype ≫ f := by
      ext a
      rfl
    rw [← hcomp, F'.im_comp]
    exact F'.dir_le_im (GrpCat.ofHom B.subtype) (F'.im g)

/-- The canonical full operator `A ↦ F'.im (A ↪ G)` from the subgroup form `S` to any
Noetherian form `F'` over `GrpCat`. -/
@[expose] def subgroupForm_to_fullOperator.{u, w'} (F' : NoetherianForm.{w'} GrpCat.{u}) :
    FullOperator GrpCat.noetherianForm.{u}.toSubgroupForm F'.toSubgroupForm where
  mapObj G A :=
    let A' : Subgroup G := A
    F'.im (GrpCat.ofHom A'.subtype)
  map_rel {G H} f {A B} h := by
    let A' : Subgroup G := A
    let B' : Subgroup H := B
    change A'.map f.hom ≤ B' at h
    exact (dir_im_subtype_le_iff F' f A' B').mpr h
  reflect_rel {G H} f {A B} h := by
    let A' : Subgroup G := A
    let B' : Subgroup H := B
    change A'.map f.hom ≤ B'
    exact (dir_im_subtype_le_iff F' f A' B').mp h

@[simp]
lemma subgroupForm_to_fullOperator_mapObj.{u, w'} (F' : NoetherianForm.{w'} GrpCat.{u})
    (G : GrpCat.{u}) (A : Subgroup G) :
    (subgroupForm_to_fullOperator F').mapObj G A = F'.im (GrpCat.ofHom A.subtype) :=
  rfl

/-- The standard subgroup form `GrpCat.noetherianForm` is optimal in `NoetherianForm GrpCat`. -/
theorem subgroupForm_isOptimalIn.{u, w'} :
    IsOptimalIn.{u, u, w'} GrpCat.noetherianForm.{u} :=
  fun F' _ ↦ ⟨subgroupForm_to_fullOperator F'⟩

/-! ### Lemma 4.1: Rigidity of the subgroup form (`lem:rigidity`) -/

private abbrev zGrp.{u} : GrpCat.{u} :=
  GrpCat.of (ULift.{u} (Multiplicative ℤ))

private abbrev cGrp.{u} (n : ℕ) : GrpCat.{u} :=
  GrpCat.of (ULift.{u} (Multiplicative (ZMod n)))

private def zGen.{u} : ULift.{u} (Multiplicative ℤ) :=
  ULift.up (Multiplicative.ofAdd (1 : ℤ))

private lemma zGen_zpow.{u} (k : ℤ) :
    zGen.{u} ^ k = ULift.up (Multiplicative.ofAdd k) := by
  apply ULift.down_injective
  change (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k
  rw [← ofAdd_zsmul]
  simp

private lemma zpowers_zGen_eq_top.{u} : Subgroup.zpowers zGen.{u} = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x⟩ _
  refine ⟨Multiplicative.toAdd x, ?_⟩
  dsimp only
  rw [zGen_zpow]
  rfl

private lemma subgroup_zGrp_eq_zpowers_nat.{u} (K : Subgroup (ULift.{u} (Multiplicative ℤ))) :
    ∃ n : ℕ, K = Subgroup.zpowers (zGen.{u} ^ (n : ℤ)) := by
  obtain ⟨i, hi⟩ := Subgroup.exists_zpowers_eq_of_zpowers_eq_top zpowers_zGen_eq_top.{u} K
  refine ⟨i.natAbs, ?_⟩
  rcases Int.natAbs_eq i with h | h
  · rw [← h, hi]
  · have h' : (i.natAbs : ℤ) = -i := by omega
    rw [← hi, h', zpow_neg, Subgroup.zpowers_inv]

private lemma subgroup_cGrp_prime_eq_bot_or_top.{u} {p : ℕ} (hp : p.Prime)
    (H : Subgroup (ULift.{u} (Multiplicative (ZMod p)))) : H = ⊥ ∨ H = ⊤ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard_c : Nat.card (ULift.{u} (Multiplicative (ZMod p))) = p := by
    rw [Nat.card_congr (Equiv.ulift.trans Multiplicative.toAdd), Nat.card_zmod]
  have hdvd : Nat.card H ∣ p := by
    have hsub := H.card_subgroup_dvd_card
    rw [hcard_c] at hsub
    exact hsub
  rcases hp.eq_one_or_self_of_dvd (Nat.card H) hdvd with h1 | hp'
  · left
    have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1).1
    rw [eq_bot_iff]
    intro x hx
    have hx1 : (⟨x, hx⟩ : H) = 1 := Subsingleton.elim _ _
    exact congrArg Subtype.val hx1
  · right
    have : Finite (ULift.{u} (Multiplicative (ZMod p))) :=
      (Equiv.finite_iff (Equiv.ulift.trans Multiplicative.toAdd)).mpr inferInstance
    have : Finite H := Subtype.finite
    exact Subgroup.eq_top_of_card_eq H (hp'.trans hcard_c.symm)

private lemma fullOperator_cGrp_prime_fix.{u}
    (T : FullOperator GrpCat.noetherianForm.{u}.toSubgroupForm
      GrpCat.noetherianForm.{u}.toSubgroupForm)
    {p : ℕ} (hp : p.Prime) (H : Subgroup (cGrp.{u} p)) :
    T.mapObj (cGrp.{u} p) H = H := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hne : (⊥ : Subgroup (cGrp.{u} p)) ≠ ⊤ := by
    intro h
    have hmem : ULift.up (Multiplicative.ofAdd (1 : ZMod p)) ∈ (⊥ : Subgroup (cGrp.{u} p)) := by
      rw [h]; trivial
    rw [Subgroup.mem_bot] at hmem
    have h10 : (1 : ZMod p) = 0 := congrArg (fun x ↦ Multiplicative.toAdd x.down) hmem
    have : Fact p.Prime := ⟨hp⟩
    exact one_ne_zero h10
  have hlt : T.mapObj (cGrp.{u} p) ⊥ < T.mapObj (cGrp.{u} p) ⊤ := by
    refine lt_of_le_of_ne ((T.mapObj_le_iff _ _ _).mpr bot_le) fun h ↦ ?_
    exact hne (T.mapObj_injective (cGrp.{u} p) h)
  have hbot : T.mapObj (cGrp.{u} p) ⊥ = ⊥ := by
    rcases subgroup_cGrp_prime_eq_bot_or_top hp (T.mapObj (cGrp.{u} p) ⊥) with h | h
    · exact h
    · exact absurd (h ▸ hlt) not_top_lt
  have htop : T.mapObj (cGrp.{u} p) ⊤ = ⊤ := by
    rcases subgroup_cGrp_prime_eq_bot_or_top hp (T.mapObj (cGrp.{u} p) ⊤) with h | h
    · exact absurd (h ▸ hlt) not_lt_bot
    · exact h
  rcases subgroup_cGrp_prime_eq_bot_or_top hp H with rfl | rfl
  · exact hbot
  · exact htop

private def zToC.{u} (n : ℕ) : zGrp.{u} ⟶ cGrp.{u} n :=
  GrpCat.ofHom
    { toFun := fun ⟨x⟩ ↦
        ULift.up (Multiplicative.ofAdd ((Multiplicative.toAdd x : ℤ) : ZMod n))
      map_one' := by
        apply ULift.down_injective
        change Multiplicative.ofAdd (((0 : ℤ) : ZMod n)) = 1
        simp
      map_mul' := fun ⟨x⟩ ⟨y⟩ ↦ by
        apply ULift.down_injective
        change Multiplicative.ofAdd (((Multiplicative.toAdd x + Multiplicative.toAdd y : ℤ) :
          ZMod n)) = Multiplicative.ofAdd ((Multiplicative.toAdd x : ℤ) : ZMod n) *
            Multiplicative.ofAdd ((Multiplicative.toAdd y : ℤ) : ZMod n)
        simp only [Int.cast_add, ofAdd_add] }

private lemma fullOperator_zGrp_top.{u}
    (T : FullOperator GrpCat.noetherianForm.{u}.toSubgroupForm
      GrpCat.noetherianForm.{u}.toSubgroupForm) :
    T.mapObj zGrp.{u} ⊤ = ⊤ := by
  obtain ⟨n, hn⟩ := subgroup_zGrp_eq_zpowers_nat.{u} (T.mapObj zGrp.{u} ⊤)
  have hn1 : n = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have : Fact p.Prime := ⟨hp⟩
    have hnot_le :
        ¬ ((⊤ : Subgroup zGrp.{u}).map (zToC p).hom ≤ (⊥ : Subgroup (cGrp.{u} p))) := by
      intro hle
      have hmem : (zToC p).hom zGen.{u} ∈ (⊥ : Subgroup (cGrp.{u} p)) :=
        hle (Subgroup.mem_map.mpr ⟨zGen.{u}, trivial, rfl⟩)
      rw [Subgroup.mem_bot] at hmem
      have h10 : (1 : ZMod p) = 0 := by
        simpa [zToC, zGen] using congrArg (fun x ↦ Multiplicative.toAdd x.down) hmem
      exact one_ne_zero h10
    have hT_le :
        GrpCat.noetherianForm.{u}.toSubgroupForm.dir (zToC p) (T.mapObj zGrp.{u} ⊤) ≤
          T.mapObj (cGrp.{u} p) ⊥ := by
      have hfix : (T.mapObj (cGrp.{u} p) ⊥ : Subgroup (cGrp.{u} p)) =
          (⊥ : Subgroup (cGrp.{u} p)) :=
        fullOperator_cGrp_prime_fix T hp ⊥
      change (T.mapObj zGrp.{u} ⊤ : Subgroup zGrp.{u}).map (zToC p).hom ≤
        (T.mapObj (cGrp.{u} p) ⊥ : Subgroup (cGrp.{u} p))
      rw [hfix, hn, Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le, Subgroup.mem_comap,
        Subgroup.mem_bot]
      apply ULift.down_injective
      change Multiplicative.ofAdd ((Multiplicative.toAdd (zGen.{u} ^ (n : ℤ)).down : ℤ) :
        ZMod p) = 1
      rw [zGen_zpow]
      change Multiplicative.ofAdd (((n : ℤ) : ZMod p)) = 1
      have hcast : ((n : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) p).mpr (Int.natCast_dvd_natCast.mpr hpdvd)
      rw [hcast]
      rfl
    have hle := T.reflect_rel (zToC p) hT_le
    change (⊤ : Subgroup zGrp.{u}).map (zToC p).hom ≤ (⊥ : Subgroup (cGrp.{u} p)) at hle
    exact hnot_le hle
  change (T.mapObj zGrp.{u} ⊤ : Subgroup zGrp.{u}) = (⊤ : Subgroup zGrp.{u})
  rw [hn, hn1, Nat.cast_one, zpow_one, zpowers_zGen_eq_top]

private def evalZGrp.{u} {G : GrpCat.{u}} (g : G) : zGrp.{u} ⟶ G :=
  GrpCat.ofHom
    { toFun := fun ⟨x⟩ ↦ g ^ (Multiplicative.toAdd x)
      map_one' := by simp
      map_mul' := fun ⟨x⟩ ⟨y⟩ ↦ by
        change g ^ (Multiplicative.toAdd x + Multiplicative.toAdd y) =
          g ^ Multiplicative.toAdd x * g ^ Multiplicative.toAdd y
        exact zpow_add g _ _ }

/-- Lemma 4.1 (`lem:rigidity`): Every full operator `S → S` over `GrpCat` is the identity. -/
theorem subgroupForm_fullOperator_eq_id.{u}
    (T : FullOperator GrpCat.noetherianForm.{u}.toSubgroupForm
      GrpCat.noetherianForm.{u}.toSubgroupForm) :
    T = FullOperator.id GrpCat.noetherianForm.{u}.toSubgroupForm := by
  ext G H
  let H' : Subgroup G := H
  let TH : Subgroup G := T.mapObj G H
  change TH = H'
  ext g
  have heval_mem (K : Subgroup G) :
      g ∈ K ↔ (⊤ : Subgroup zGrp.{u}).map (evalZGrp g).hom ≤ K := by
    constructor
    · rintro hg _ ⟨x, -, rfl⟩
      exact K.zpow_mem hg (Multiplicative.toAdd x.down)
    · intro hle
      have h1 : (evalZGrp g).hom zGen.{u} ∈ K :=
        hle (Subgroup.mem_map.mpr ⟨zGen.{u}, trivial, rfl⟩)
      simpa [evalZGrp, zGen] using h1
  have htop : (T.mapObj zGrp.{u} ⊤ : Subgroup zGrp.{u}) = ⊤ := fullOperator_zGrp_top T
  have hrel :
      (⊤ : Subgroup zGrp.{u}).map (evalZGrp g).hom ≤ H' ↔
        (⊤ : Subgroup zGrp.{u}).map (evalZGrp g).hom ≤ TH := by
    constructor
    · intro h
      have h' := T.map_rel (evalZGrp g) h
      change (T.mapObj zGrp.{u} ⊤ : Subgroup zGrp.{u}).map (evalZGrp g).hom ≤ TH at h'
      rwa [htop] at h'
    · intro h
      refine T.reflect_rel (evalZGrp g) ?_
      change (T.mapObj zGrp.{u} ⊤ : Subgroup zGrp.{u}).map (evalZGrp g).hom ≤ TH
      rwa [htop]
  rw [heval_mem TH, ← hrel, ← heval_mem H']

/-! ### Theorem 4.2: Uniqueness of the optimal Noetherian form (`thm:optimal`) -/

/-- Symmetry of a `FormIso` of subgroup forms. -/
@[expose] def FormIso.symm {C : Type*} [Category C]
    {F₁ : SubgroupForm C} {F₂ : SubgroupForm C} (e : FormIso F₁ F₂) :
    FormIso F₂ F₁ where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

@[simp]
lemma FormIso.symm_hom {C : Type*} [Category C]
    {F₁ : SubgroupForm C} {F₂ : SubgroupForm C} (e : FormIso F₁ F₂) :
    e.symm.hom = e.inv :=
  rfl

@[simp]
lemma FormIso.symm_inv {C : Type*} [Category C]
    {F₁ : SubgroupForm C} {F₂ : SubgroupForm C} (e : FormIso F₁ F₂) :
    e.symm.inv = e.hom :=
  rfl

private def formIsoToFullOp {C : Type*} [Category C]
    {F₁ : SubgroupForm C} {F₂ : SubgroupForm C} (e : FormIso F₁ F₂) :
    FullOperator F₁ F₂ where
  toFormOperator := e.hom
  reflect_rel {_ _} f {S T} h := by
    have h' := e.inv.map_rel f h
    have hS : e.inv.mapObj _ (e.hom.mapObj _ S) = S := by
      change (e.hom.comp e.inv).mapObj _ S = S
      rw [e.hom_inv_id, FormOperator.id_mapObj]
    have hT : e.inv.mapObj _ (e.hom.mapObj _ T) = T := by
      change (e.hom.comp e.inv).mapObj _ T = T
      rw [e.hom_inv_id, FormOperator.id_mapObj]
    rwa [hS, hT] at h'

private lemma formIsoToFullOp_mapObj {C : Type*} [Category C]
    {F₁ : SubgroupForm C} {F₂ : SubgroupForm C} (e : FormIso F₁ F₂)
    (X : C) (S : F₁.Sub X) :
    (formIsoToFullOp e).mapObj X S = e.hom.mapObj X S :=
  rfl

private lemma grp_same_emb_proj.{u, w, w'} (F₁ : NoetherianForm.{w} GrpCat.{u})
    (F₂ : NoetherianForm.{w'} GrpCat.{u}) :
    (∀ {G H : GrpCat.{u}} (f : G ⟶ H), F₁.IsEmbedding f ↔ F₂.IsEmbedding f) ∧
      (∀ {G H : GrpCat.{u}} (f : G ⟶ H), F₁.IsProjection f ↔ F₂.IsProjection f) :=
  ⟨fun f ↦ (grp_isEmbedding_iff_mono F₁ f).trans (grp_isEmbedding_iff_mono F₂ f).symm,
    fun f ↦ (grp_isProjection_iff_epi F₁ f).trans (grp_isProjection_iff_epi F₂ f).symm⟩

/-- Rigidity-based cancellation: any two full operators `S → F` and `F → S` over `GrpCat` are
mutually inverse full operators and yield a `FormIso F S`. -/
noncomputable def formIsoOfFullOperatorPair.{u, w} {F : SubgroupForm.{w} GrpCat.{u}}
    (a : FullOperator GrpCat.noetherianForm.{u}.toSubgroupForm F)
    (b : FullOperator F GrpCat.noetherianForm.{u}.toSubgroupForm) :
    FormIso F GrpCat.noetherianForm.{u}.toSubgroupForm :=
  let hba : a.comp b = FullOperator.id GrpCat.noetherianForm.{u}.toSubgroupForm :=
    subgroupForm_fullOperator_eq_id (a.comp b)
  let hab : b.comp a = FullOperator.id F := by
    ext G S
    apply b.mapObj_injective G
    change (b.comp (a.comp b)).mapObj G S = b.mapObj G S
    rw [hba]
    rfl
  FormIso.ofInverseFullOperators b a hab hba

private lemma formIso_to_subgroupForm_unique.{u, w} {F : SubgroupForm.{w} GrpCat.{u}}
    (e₁ e₂ : FormIso F GrpCat.noetherianForm.{u}.toSubgroupForm) : e₁ = e₂ := by
  have hcomp :
      (formIsoToFullOp e₁.symm).comp (formIsoToFullOp e₂) =
        FullOperator.id GrpCat.noetherianForm.{u}.toSubgroupForm :=
    subgroupForm_fullOperator_eq_id _
  have hhom : e₁.hom = e₂.hom := by
    ext G S
    have hpt := congrArg
      (fun T : FullOperator GrpCat.noetherianForm.{u}.toSubgroupForm
          GrpCat.noetherianForm.{u}.toSubgroupForm ↦
        T.mapObj G (e₁.hom.mapObj G S)) hcomp
    have hinv : e₁.inv.mapObj G (e₁.hom.mapObj G S) = S := by
      change (e₁.hom.comp e₁.inv).mapObj G S = S
      rw [e₁.hom_inv_id, FormOperator.id_mapObj]
    change e₂.hom.mapObj G (e₁.inv.mapObj G (e₁.hom.mapObj G S)) = e₁.hom.mapObj G S at hpt
    rw [hinv] at hpt
    exact hpt.symm
  have hinv : e₁.inv = e₂.inv := by
    ext G A
    have h1 : e₁.hom.mapObj G (e₁.inv.mapObj G A) = A := by
      change (e₁.inv.comp e₁.hom).mapObj G A = A
      rw [e₁.inv_hom_id, FormOperator.id_mapObj]
    have h2 :
        e₂.inv.mapObj G (e₂.hom.mapObj G (e₁.inv.mapObj G A)) = e₁.inv.mapObj G A := by
      change (e₂.hom.comp e₂.inv).mapObj G (e₁.inv.mapObj G A) = e₁.inv.mapObj G A
      rw [e₂.hom_inv_id, FormOperator.id_mapObj]
    rw [← hhom, h1] at h2
    exact h2.symm
  exact FormIso.ext hhom hinv

/-- Theorem 4.2 (`thm:optimal`): Any optimal Noetherian form over `GrpCat` is isomorphic to
`GrpCat.noetherianForm` via a unique `FormIso`. -/
@[instance_reducible] noncomputable def optimal_unique_iso.{u, w}
    (F : NoetherianForm.{w} GrpCat.{u}) (hF : IsOptimalIn.{u, w, u} F) :
    Unique (FormIso F.toSubgroupForm GrpCat.noetherianForm.{u}.toSubgroupForm) where
  default :=
    let b : FullOperator F.toSubgroupForm GrpCat.noetherianForm.{u}.toSubgroupForm :=
      Classical.choice
        (hF GrpCat.noetherianForm.{u} (grp_same_emb_proj F GrpCat.noetherianForm.{u}))
    formIsoOfFullOperatorPair (subgroupForm_to_fullOperator F) b
  uniq e := formIso_to_subgroupForm_unique e _

/-- If `F` is isomorphic to `GrpCat.noetherianForm`, then `F` is optimal at every fibre universe
`w'`. -/
theorem isOptimalIn_of_formIso.{u, w, w'} (F : NoetherianForm.{w} GrpCat.{u})
    (h : Nonempty (FormIso F.toSubgroupForm GrpCat.noetherianForm.{u}.toSubgroupForm)) :
    IsOptimalIn.{u, w, w'} F := by
  obtain ⟨e⟩ := h
  intro F' _
  exact ⟨e.toFullOperator.comp (subgroupForm_to_fullOperator F')⟩

/-- Theorem 4.2 (`thm:optimal`), characterization: `IsOptimalIn.{u, w, u} F` holds if and only if
`F` is isomorphic as a subgroup form to `GrpCat.noetherianForm.{u}`. -/
theorem optimal_iff_formIso.{u, w} (F : NoetherianForm.{w} GrpCat.{u}) :
    IsOptimalIn.{u, w, u} F ↔
      Nonempty (FormIso F.toSubgroupForm GrpCat.noetherianForm.{u}.toSubgroupForm) :=
  ⟨fun hF ↦ ⟨(optimal_unique_iso F hF).default⟩, isOptimalIn_of_formIso.{u, w, u} F⟩

/-! ### Corollary 4.3: Optimality, isomorphism to `S`, and conormality (`cor:conormal`) -/

private lemma formIso_map_top {C : Type*} [Category C]
    {F₁ : SubgroupForm C} {F₂ : SubgroupForm C} (e : FormIso F₁ F₂) (X : C) :
    e.hom.mapObj X ⊤ = ⊤ := by
  apply top_le_iff.mp
  have hle : F₁.dir (𝟙 X) (e.inv.mapObj X ⊤) ≤ ⊤ := by
    rw [F₁.dir_id]
    exact le_top
  have hrel := e.hom.map_rel (𝟙 X) hle
  rw [F₂.dir_id] at hrel
  have hid : e.hom.mapObj X (e.inv.mapObj X ⊤) = ⊤ := by
    change (e.inv.comp e.hom).mapObj X ⊤ = ⊤
    rw [e.inv_hom_id, FormOperator.id_mapObj]
  rwa [hid] at hrel

private lemma formIso_map_dir {C : Type*} [Category C]
    {F₁ : SubgroupForm C} {F₂ : SubgroupForm C} (e : FormIso F₁ F₂)
    {X Y : C} (f : X ⟶ Y) (A : F₁.Sub X) :
    e.hom.mapObj Y (F₁.dir f A) = F₂.dir f (e.hom.mapObj X A) := by
  let op := formIsoToFullOp e
  have hop : ∀ Z S, op.mapObj Z S = e.hom.mapObj Z S := formIsoToFullOp_mapObj e
  have hid : e.hom.mapObj Y (e.inv.mapObj Y (F₂.dir f (e.hom.mapObj X A))) =
      F₂.dir f (e.hom.mapObj X A) := by
    change (e.inv.comp e.hom).mapObj Y _ = _
    rw [e.inv_hom_id, FormOperator.id_mapObj]
  apply le_antisymm
  · have hle := op.reflect_rel f (S := A) (T := e.inv.mapObj Y (F₂.dir f (e.hom.mapObj X A)))
      (by rw [hop, hop, hid])
    have hmon := (op.mapObj_le_iff Y (F₁.dir f A) _).mpr hle
    rw [hop, hop, hid] at hmon
    exact hmon
  · exact e.hom.map_rel f le_rfl

private lemma formIso_map_im {C : Type*} [Category C]
    {F₁ : SubgroupForm C} {F₂ : SubgroupForm C} (e : FormIso F₁ F₂)
    {X Y : C} (f : X ⟶ Y) :
    e.hom.mapObj Y (F₁.im f) = F₂.im f := by
  rw [F₁.im_def, formIso_map_dir, formIso_map_top, ← F₂.im_def]

/-- Given a fibrewise surjective `FullOperator a : FullOperator F₁ F₂`, construct a
`FormIso F₁ F₂` whose forward operator is `a.toFormOperator`. -/
noncomputable def formIsoOfSurjectiveFullOperator {C : Type*} [Category C]
    {F₁ : SubgroupForm C} {F₂ : SubgroupForm C} (a : FullOperator F₁ F₂)
    (hsurj : ∀ (X : C) (S : F₂.Sub X), ∃ A : F₁.Sub X, a.mapObj X A = S) :
    FormIso F₁ F₂ := by
  let invMap : ∀ X : C, F₂.Sub X → F₁.Sub X := fun X S ↦ Classical.choose (hsurj X S)
  have hinv_spec : ∀ (X : C) (S : F₂.Sub X), a.mapObj X (invMap X S) = S :=
    fun X S ↦ Classical.choose_spec (hsurj X S)
  let b : FullOperator F₂ F₁ :=
    { mapObj := invMap
      map_rel := fun {X Y} f {S T} h ↦ by
        apply a.reflect_rel f
        rw [hinv_spec X S, hinv_spec Y T]
        exact h
      reflect_rel := fun {X Y} f {S T} h ↦ by
        have h' := a.map_rel f h
        rwa [hinv_spec X S, hinv_spec Y T] at h' }
  refine FormIso.ofInverseFullOperators a b ?_ ?_
  · ext X A
    apply a.mapObj_injective X
    exact hinv_spec X (a.mapObj X A)
  · ext X S
    exact hinv_spec X S

/-- Corollary 4.3 (`cor:conormal`): For a Noetherian form `F` over `GrpCat`, optimality,
isomorphism to the subgroup form, and conormality of every cluster are equivalent. -/
theorem optimal_tfae.{u, w} (F : NoetherianForm.{w} GrpCat.{u}) :
    List.TFAE
      [IsOptimalIn.{u, w, u} F,
       Nonempty (FormIso F.toSubgroupForm GrpCat.noetherianForm.{u}.toSubgroupForm),
       ∀ (G : GrpCat.{u}) (S : F.Sub G), F.IsConormal S] := by
  tfae_have 1 ↔ 2 := optimal_iff_formIso F
  tfae_have 2 → 3 := by
    rintro ⟨e⟩ G S
    let A : Subgroup G := e.hom.mapObj G S
    have hcon : GrpCat.noetherianForm.{u}.IsConormal A := GrpCat.noetherianForm_isConormal A
    rcases hcon with ⟨E, f, hf⟩
    refine ⟨E, f, ?_⟩
    apply (formIsoToFullOp e).mapObj_injective G
    rw [formIsoToFullOp_mapObj, formIsoToFullOp_mapObj, formIso_map_im e f]
    exact hf
  tfae_have 3 → 2 := by
    intro hcon
    let a := subgroupForm_to_fullOperator F
    have hsurj : ∀ (G : GrpCat.{u}) (S : F.Sub G), ∃ A : Subgroup G, a.mapObj G A = S := by
      intro G S
      obtain ⟨E, ι, hι⟩ := F.exists_embedding (hcon G S)
      have hmono : Mono ι := NoetherianForm.IsEmbeddingOf.mono hι
      have hinj : Function.Injective ι.hom := (GrpCat.mono_iff_injective ι).mp hmono
      let A : Subgroup G := ι.hom.range
      let e : GrpCat.of E ≅ GrpCat.of A := (MonoidHom.ofInjective hinj).toGrpIso
      have he : e.hom ≫ GrpCat.ofHom A.subtype = ι := by
        ext x
        rfl
      refine ⟨A, ?_⟩
      have ha : a.mapObj G A = F.im (GrpCat.ofHom A.subtype) :=
        subgroupForm_to_fullOperator_mapObj F G A
      have himA : F.im ι = F.im (GrpCat.ofHom A.subtype) := by
        rw [← he, F.im_comp, F.im_of_isIso, ← F.im_def]
      rw [ha, ← himA, NoetherianForm.IsEmbeddingOf.im_eq hι (hcon G S)]
    exact ⟨(formIsoOfSurjectiveFullOperator a hsurj).symm⟩
  tfae_finish

/-! ### Corollary 4.4: Optimal proximity forms (`cor:optimalcoefficient`) -/

private lemma twoMCL_eq_zero_or_top'.{w} (x : twoMCL.{w}) : x = 0 ∨ x = ⊤ := by
  rcases x with ⟨⟨b⟩⟩
  cases b
  · left; rfl
  · right; rfl

private noncomputable def isoTwoMCLOfTwoElem.{w} (L : MCLCat.{w})
    (h2 : ∀ x : L, x = 0 ∨ x = ⊤) : L ≅ twoMCL.{w} where
  hom :=
    { toFun := fun x ↦ by classical exact if x = 0 then 0 else ⊤
      map_sInf' := fun s ↦ by
        classical
        have hne : (⊤ : L) ≠ 0 := by rw [mcl_zero_eq_bot]; exact top_ne_bot
        by_cases h0 : (0 : L) ∈ s
        · have hs : sInf s = 0 := by
            apply le_antisymm
            · exact sInf_le h0
            · rw [mcl_zero_eq_bot]; exact bot_le
          have h0img :
              (0 : twoMCL.{w}) ∈ (fun x : L ↦ if x = 0 then (0 : twoMCL.{w}) else ⊤) '' s :=
            ⟨0, h0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h⟩
          have hs' : sInf ((fun x : L ↦ if x = 0 then (0 : twoMCL.{w}) else ⊤) '' s) = 0 := by
            apply le_antisymm
            · exact sInf_le h0img
            · rw [mcl_zero_eq_bot]; exact bot_le
          rw [hs, hs', ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · have hs : sInf s = ⊤ := by
            apply top_le_iff.mp
            refine le_sInf fun x hx ↦ ?_
            rcases h2 x with rfl | rfl
            · exact absurd hx h0
            · exact le_rfl
          have hs' : sInf ((fun x : L ↦ if x = 0 then (0 : twoMCL.{w}) else ⊤) '' s) = ⊤ := by
            apply top_le_iff.mp
            refine le_sInf ?_
            rintro _ ⟨x, hx, rfl⟩
            rcases h2 x with rfl | rfl
            · exact absurd hx h0
            · dsimp only
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          rw [hs, hs', ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      map_sup' := fun a b ↦ by
        classical
        rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
        · simp
        · simp [mcl_zero_eq_bot]
        · simp [mcl_zero_eq_bot]
        · simp
      map_zero' := by classical simp
      map_add' := fun a b ↦ by
        classical
        have hne : (⊤ : L) ≠ 0 := by rw [mcl_zero_eq_bot]; exact top_ne_bot
        rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
        · simp
        · simp [hne]
        · simp [hne]
        · simp [hne] }
  inv :=
    { toFun := fun x ↦ by classical exact if x = 0 then 0 else ⊤
      map_sInf' := fun s ↦ by
        classical
        have hne : (⊤ : twoMCL.{w}) ≠ 0 := by rw [mcl_zero_eq_bot]; exact top_ne_bot
        by_cases h0 : (0 : twoMCL.{w}) ∈ s
        · have hs : sInf s = 0 := by
            apply le_antisymm
            · exact sInf_le h0
            · rw [mcl_zero_eq_bot]; exact bot_le
          have h0img : (0 : L) ∈ (fun x : twoMCL.{w} ↦ if x = 0 then (0 : L) else ⊤) '' s :=
            ⟨0, h0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h⟩
          have hs' : sInf ((fun x : twoMCL.{w} ↦ if x = 0 then (0 : L) else ⊤) '' s) = 0 := by
            apply le_antisymm
            · exact sInf_le h0img
            · rw [mcl_zero_eq_bot]; exact bot_le
          rw [hs, hs', ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · have hs : sInf s = ⊤ := by
            apply top_le_iff.mp
            refine le_sInf fun x hx ↦ ?_
            rcases twoMCL_eq_zero_or_top' x with rfl | rfl
            · exact absurd hx h0
            · exact le_rfl
          have hs' : sInf ((fun x : twoMCL.{w} ↦ if x = 0 then (0 : L) else ⊤) '' s) = ⊤ := by
            apply top_le_iff.mp
            refine le_sInf ?_
            rintro _ ⟨x, hx, rfl⟩
            rcases twoMCL_eq_zero_or_top' x with rfl | rfl
            · exact absurd hx h0
            · dsimp only
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          rw [hs, hs', ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      map_sup' := fun a b ↦ by
        classical
        rcases twoMCL_eq_zero_or_top' a with rfl | rfl <;>
          rcases twoMCL_eq_zero_or_top' b with rfl | rfl
        · simp
        · simp [mcl_zero_eq_bot]
        · simp [mcl_zero_eq_bot]
        · simp
      map_zero' := by classical simp
      map_add' := fun a b ↦ by
        classical
        have hne : (⊤ : twoMCL.{w}) ≠ 0 := by rw [mcl_zero_eq_bot]; exact top_ne_bot
        rcases twoMCL_eq_zero_or_top' a with rfl | rfl <;>
          rcases twoMCL_eq_zero_or_top' b with rfl | rfl
        · simp
        · simp [hne]
        · simp [hne]
        · simp [hne] }
  hom_inv_id := by
    apply MCLHom.ext
    funext x
    classical
    have hne : (⊤ : twoMCL.{w}) ≠ 0 := by rw [mcl_zero_eq_bot]; exact top_ne_bot
    have hneL : (⊤ : L) ≠ 0 := by rw [mcl_zero_eq_bot]; exact top_ne_bot
    rcases h2 x with rfl | rfl
    · simp
    · simp [hne, hneL]
  inv_hom_id := by
    apply MCLHom.ext
    funext x
    classical
    have hne : (⊤ : twoMCL.{w}) ≠ 0 := by rw [mcl_zero_eq_bot]; exact top_ne_bot
    have hneL : (⊤ : L) ≠ 0 := by rw [mcl_zero_eq_bot]; exact top_ne_bot
    rcases twoMCL_eq_zero_or_top' x with rfl | rfl
    · simp
    · simp [hne, hneL]

/-- Corollary 4.4 (`cor:optimalcoefficient`): For a nontrivial additive MCL `L`, the proximity
Noetherian form `U_L` is optimal if and only if `L ≅ twoMCL` in `MCLCat`. -/
theorem proximity_optimal_iff_two.{u, w} (L : MCLCat.{w}) :
    IsOptimalIn.{u, max u w, u} (proximityNoetherianForm.{u, w} L) ↔
      Nonempty (L ≅ twoMCL.{w}) := by
  have htfae := optimal_tfae (proximityNoetherianForm.{u, w} L)
  have h02 := htfae.out 1 3
  rw [h02]
  constructor
  · intro hcon
    have h2 : ∀ a : L, a = 0 ∨ a = ⊤ := by
      intro a
      let G : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative (ZMod 2)))
      let ν : NormFiber L G := ⟨c2UliftNorm L a⟩
      obtain ⟨A, hA⟩ := (proximity_isConormal_iff L ν).mp (hcon G ν)
      let g : G := ULift.up (Multiplicative.ofAdd (1 : ZMod 2))
      have hval := congrArg (fun (η : NormFiber L G) ↦ η.toNorm g) hA
      have hνg : ν.toNorm g = a := c2Norm_gen L a
      rw [hνg] at hval
      by_cases hg : g ∈ A
      · left; exact hval.trans (charFiber_apply_mem L A hg)
      · right; exact hval.trans (charFiber_apply_not_mem L A hg)
    exact ⟨isoTwoMCLOfTwoElem L h2⟩
  · rintro ⟨e⟩ G ν
    have h2 : ∀ a : L, a = 0 ∨ a = ⊤ := by
      intro a
      rcases twoMCL_eq_zero_or_top' (e.hom.toFun a) with h | h
      · left
        have h' := congrArg e.inv.toFun h
        have hcomp : e.inv.toFun (e.hom.toFun a) = a :=
          congrArg (fun k : L ⟶ L ↦ k.toFun a) e.hom_inv_id
        rw [hcomp, e.inv.map_zero] at h'
        exact h'
      · right
        have h' := congrArg e.inv.toFun h
        have hcomp : e.inv.toFun (e.hom.toFun a) = a :=
          congrArg (fun k : L ⟶ L ↦ k.toFun a) e.hom_inv_id
        rw [hcomp, e.inv.map_top] at h'
        exact h'
    let ν' : NormFiber L G := ν
    have hchar : ν' = charFiber L (zeroSubgroup ν') := by
      ext g
      rcases h2 (ν'.toNorm g) with h | h
      · have hg : g ∈ zeroSubgroup ν' := (mem_zeroSubgroup ν' g).mpr h
        rw [h, charFiber_apply_mem L (zeroSubgroup ν') hg]
      · have hg : g ∉ zeroSubgroup ν' := by
          rw [mem_zeroSubgroup, h, mcl_zero_eq_bot]
          exact top_ne_bot
        rw [h, charFiber_apply_not_mem L (zeroSubgroup ν') hg]
    exact (proximity_isConormal_iff L ν').mpr ⟨zeroSubgroup ν', hchar⟩

/-! ### Remark 4.5: Proper subforms and the separating example `D(G) = Subgroup G × 2` -/

/-- Any `FullOperator` into `GrpCat.noetherianForm` that admits a section operator is an
isomorphism (every fibre map is bijective and yields a `FormIso`). -/
theorem fullOperator_isIso_of_section.{u, w} {F : SubgroupForm.{w} GrpCat.{u}}
    (i : FullOperator F GrpCat.noetherianForm.{u}.toSubgroupForm)
    (s : FormOperator GrpCat.noetherianForm.{u}.toSubgroupForm F)
    (hs : s.comp i.toFormOperator = FormOperator.id GrpCat.noetherianForm.{u}.toSubgroupForm) :
    Nonempty (FormIso F GrpCat.noetherianForm.{u}.toSubgroupForm) ∧
      ∀ G : GrpCat.{u}, Function.Bijective (i.mapObj G) := by
  have hsurj : ∀ (G : GrpCat.{u}) (A : Subgroup G), ∃ S : F.Sub G, i.mapObj G S = A := by
    intro G A
    refine ⟨s.mapObj G A, ?_⟩
    have hpt := congrArg (fun (op : FormOperator GrpCat.noetherianForm.{u}.toSubgroupForm
      GrpCat.noetherianForm.{u}.toSubgroupForm) ↦ op.mapObj G A) hs
    exact hpt
  exact ⟨⟨formIsoOfSurjectiveFullOperator i hsurj⟩,
    fun G ↦ ⟨i.mapObj_injective G, hsurj G⟩⟩

/-- Remark 4.5 (`rem:D_example`, L751): `GrpCat.noetherianForm` has no proper subform that is
itself a Noetherian form over `GrpCat`: any full operator `F → S` from a Noetherian form over
`GrpCat` is a fibrewise bijection and extends to a `FormIso F S`. -/
theorem subgroupForm_no_proper_subform.{u, w} (F : NoetherianForm.{w} GrpCat.{u})
    (i : FullOperator F.toSubgroupForm GrpCat.noetherianForm.{u}.toSubgroupForm) :
    Nonempty (FormIso F.toSubgroupForm GrpCat.noetherianForm.{u}.toSubgroupForm) ∧
      ∀ G : GrpCat.{u}, Function.Bijective (i.mapObj G) := by
  let a := subgroupForm_to_fullOperator F
  let e := formIsoOfFullOperatorPair a i
  have hbij : ∀ G : GrpCat.{u}, Function.Bijective (i.mapObj G) := by
    intro G
    refine ⟨i.mapObj_injective G, fun A ↦ ⟨a.mapObj G A, ?_⟩⟩
    change (a.comp i).mapObj G A = A
    rw [subgroupForm_fullOperator_eq_id (a.comp i), FullOperator.id_mapObj]
  exact ⟨⟨e⟩, hbij⟩

/-- The subgroup form `D(G) = Subgroup G × ULift Bool` with direct and inverse images acting
identically on the second coordinate (`rem:D_example`). -/
@[expose] noncomputable def productBoolSubgroupForm.{u} : SubgroupForm.{u} GrpCat.{u} where
  Sub G := Subgroup G × ULift.{u} Bool
  instLattice _ := inferInstance
  instBoundedOrder _ := inferInstance
  dir f S := (S.1.map f.hom, S.2)
  inv f T := (T.1.comap f.hom, T.2)
  gc f S T := by
    change (S.1.map f.hom, S.2) ≤ T ↔ S ≤ (T.1.comap f.hom, T.2)
    simp only [Prod.le_def, Subgroup.map_le_iff_le_comap]
  dir_id _ S := by ext <;> simp
  dir_comp f g S := by ext <;> simp [Subgroup.map_map]

@[simp]
lemma productBoolSubgroupForm_sub.{u} (G : GrpCat.{u}) :
    productBoolSubgroupForm.{u}.Sub G = (Subgroup G × ULift.{u} Bool) :=
  rfl

@[simp]
lemma productBoolSubgroupForm_dir.{u} {G H : GrpCat.{u}} (f : G ⟶ H)
    (S : Subgroup G × ULift.{u} Bool) :
    productBoolSubgroupForm.{u}.dir f S = (S.1.map f.hom, S.2) :=
  rfl

@[simp]
lemma productBoolSubgroupForm_inv.{u} {G H : GrpCat.{u}} (f : G ⟶ H)
    (T : Subgroup H × ULift.{u} Bool) :
    productBoolSubgroupForm.{u}.inv f T = (T.1.comap f.hom, T.2) :=
  rfl

private lemma productBoolSubgroupForm_im.{u} {G H : GrpCat.{u}} (f : G ⟶ H) :
    productBoolSubgroupForm.{u}.im f = (f.hom.range, ⊤) := by
  change ((⊤ : Subgroup G).map f.hom, (⊤ : ULift.{u} Bool)) = (f.hom.range, ⊤)
  rw [← MonoidHom.range_eq_map]

private lemma productBoolSubgroupForm_ker.{u} {G H : GrpCat.{u}} (f : G ⟶ H) :
    productBoolSubgroupForm.{u}.ker f = (f.hom.ker, ⊥) :=
  rfl

private lemma productBool_isEmbeddingOf_subtype.{u} {G : GrpCat.{u}} (A : Subgroup G) :
    productBoolSubgroupForm.{u}.IsEmbeddingOf (GrpCat.ofHom A.subtype) (A, ⊤) := by
  refine ⟨?_, fun {U} f hf ↦ ?_⟩
  · rw [productBoolSubgroupForm_im, GrpCat.hom_ofHom, Subgroup.range_subtype]
    exact le_rfl
  · rw [productBoolSubgroupForm_im] at hf
    have hle : f.hom.range ≤ A := (Prod.le_def.mp hf).1
    refine ⟨GrpCat.ofHom (f.hom.codRestrict A fun x ↦ hle ⟨x, rfl⟩), rfl, ?_⟩
    intro u hu
    ext x
    exact congrArg (fun k : U ⟶ G ↦ k x) hu

private lemma productBool_isProjectionOf_mk'.{u} {G : GrpCat.{u}} (N : Subgroup G) [N.Normal] :
    productBoolSubgroupForm.{u}.IsProjectionOf (GrpCat.ofHom (QuotientGroup.mk' N)) (N, ⊥) := by
  refine ⟨?_, fun {V} g hg ↦ ?_⟩
  · rw [productBoolSubgroupForm_ker, GrpCat.hom_ofHom, QuotientGroup.ker_mk']
    exact le_rfl
  · rw [productBoolSubgroupForm_ker] at hg
    have hle : N ≤ g.hom.ker := (Prod.le_def.mp hg).1
    refine ⟨GrpCat.ofHom (QuotientGroup.lift N g.hom fun x hx ↦ hle hx), rfl, ?_⟩
    intro v hv
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | H x => exact congrArg (fun k : G ⟶ V ↦ k x) hv

/-- The Noetherian form `D(G) = Subgroup G × ULift Bool` (`rem:D_example`). -/
@[expose] noncomputable def productBoolForm.{u} : NoetherianForm.{u} GrpCat.{u} :=
  NoetherianForm.mkOfSomeFactorization productBoolSubgroupForm.{u}
    (fun {G H} f B ↦ by
      let B' : Subgroup H × ULift.{u} Bool := B
      change ((B'.1.comap f.hom).map f.hom, B'.2) = B' ⊓ productBoolSubgroupForm.{u}.im f
      rw [productBoolSubgroupForm_im]
      apply Prod.ext
      · change (B'.1.comap f.hom).map f.hom = B'.1 ⊓ f.hom.range
        rw [Subgroup.map_comap_eq, inf_comm]
      · simp)
    (fun {G H} f A ↦ by
      let A' : Subgroup G × ULift.{u} Bool := A
      change ((A'.1.map f.hom).comap f.hom, A'.2) = A' ⊔ productBoolSubgroupForm.{u}.ker f
      rw [productBoolSubgroupForm_ker]
      apply Prod.ext
      · change (A'.1.map f.hom).comap f.hom = A'.1 ⊔ f.hom.ker
        exact Subgroup.comap_map_eq f.hom A'.1
      · simp)
    (fun {G} {S} hS ↦ by
      rcases hS with ⟨E, f, rfl⟩
      rw [productBoolSubgroupForm_im]
      exact ⟨GrpCat.of f.hom.range, GrpCat.ofHom f.hom.range.subtype,
        productBool_isEmbeddingOf_subtype f.hom.range⟩)
    (fun {G} {S} hS ↦ by
      rcases hS with ⟨H, f, rfl⟩
      rw [productBoolSubgroupForm_ker]
      exact ⟨GrpCat.of (G ⧸ f.hom.ker), GrpCat.ofHom (QuotientGroup.mk' f.hom.ker),
        productBool_isProjectionOf_mk' f.hom.ker⟩)
    (fun {G H} f ↦ by
      let h : GrpCat.of (G ⧸ f.hom.ker) ≅ GrpCat.of f.hom.range :=
        (QuotientGroup.quotientKerEquivRange f.hom).toGrpIso
      refine ⟨GrpCat.of f.hom.range, GrpCat.of (G ⧸ f.hom.ker),
        GrpCat.ofHom f.hom.range.subtype, GrpCat.ofHom (QuotientGroup.mk' f.hom.ker), h,
        ?_, ?_, ?_⟩
      · simpa [productBoolSubgroupForm_im] using productBool_isEmbeddingOf_subtype f.hom.range
      · simpa [productBoolSubgroupForm_ker] using productBool_isProjectionOf_mk' f.hom.ker
      · ext x
        rfl)
    (fun {G} {A B} hA hB ↦ by
      rcases hA with ⟨H₁, f₁, rfl⟩
      rcases hB with ⟨H₂, f₂, rfl⟩
      refine ⟨GrpCat.of (G ⧸ (f₁.hom.ker ⊔ f₂.hom.ker)),
        GrpCat.ofHom (QuotientGroup.mk' (f₁.hom.ker ⊔ f₂.hom.ker)), ?_⟩
      rw [productBoolSubgroupForm_ker, productBoolSubgroupForm_ker, productBoolSubgroupForm_ker]
      exact Prod.ext (by simp; rfl) (bot_sup_eq _))
    (fun {G} {A B} hA hB ↦ by
      rcases hA with ⟨E₁, f₁, rfl⟩
      rcases hB with ⟨E₂, f₂, rfl⟩
      refine ⟨GrpCat.of ↥(f₁.hom.range ⊓ f₂.hom.range),
        GrpCat.ofHom (f₁.hom.range ⊓ f₂.hom.range).subtype, ?_⟩
      rw [productBoolSubgroupForm_im, productBoolSubgroupForm_im, productBoolSubgroupForm_im]
      exact Prod.ext (by simp; rfl) (top_inf_eq _))

lemma productBoolForm_toSubgroupForm.{u} :
    productBoolForm.{u}.toSubgroupForm = productBoolSubgroupForm.{u} :=
  rfl

@[simp]
lemma productBoolForm_sub.{u} (G : GrpCat.{u}) :
    productBoolForm.{u}.Sub G = (Subgroup G × ULift.{u} Bool) :=
  rfl

@[simp]
lemma productBoolForm_dir.{u} {G H : GrpCat.{u}} (f : G ⟶ H) (S : Subgroup G × ULift.{u} Bool) :
    productBoolForm.{u}.dir f S = (S.1.map f.hom, S.2) :=
  rfl

@[simp]
lemma productBoolForm_inv.{u} {G H : GrpCat.{u}} (f : G ⟶ H) (T : Subgroup H × ULift.{u} Bool) :
    productBoolForm.{u}.inv f T = (T.1.comap f.hom, T.2) :=
  rfl

/-- Kernels in `productBoolForm` are `(f.hom.ker, ⊥)` (`rem:D_example`). -/
@[simp]
theorem productBoolForm_ker.{u} {G H : GrpCat.{u}} (f : G ⟶ H) :
    productBoolForm.{u}.ker f = (f.hom.ker, ⊥) :=
  rfl

/-- Images in `productBoolForm` are `(f.hom.range, ⊤)` (`rem:D_example`). -/
@[simp]
theorem productBoolForm_im.{u} {G H : GrpCat.{u}} (f : G ⟶ H) :
    productBoolForm.{u}.im f = (f.hom.range, ⊤) :=
  productBoolSubgroupForm_im f

/-- There is no morphism `GrpCat.noetherianForm ⟶ productBoolForm` in `NFCat GrpCat`, showing
that optimality does not assert initiality in `NFCat GrpCat` (`rem:D_example`). -/
theorem productBoolForm_isEmpty_morphism.{u} :
    IsEmpty (NoetherianFormMorphism GrpCat.noetherianForm.{u} productBoolForm.{u}) := by
  refine ⟨fun α ↦ ?_⟩
  let G : GrpCat.{u} := GrpCat.of PUnit.{u + 1}
  have hbot_top : (⊥ : Subgroup G) = ⊤ := by
    ext x
    simp [Subsingleton.elim x 1]
  have h1 : α.mapObj G (⊥ : Subgroup G) = (⊥ : Subgroup G × ULift.{u} Bool) :=
    map_bot (α.mapObj G)
  have h2 : α.mapObj G (⊤ : Subgroup G) = (⊤ : Subgroup G × ULift.{u} Bool) :=
    map_top (α.mapObj G)
  rw [hbot_top, h2] at h1
  have hbool :
      ((⊥ : Subgroup G × ULift.{u} Bool)).2 = ((⊤ : Subgroup G × ULift.{u} Bool)).2 :=
    congrArg Prod.snd h1.symm
  have hft : false = true := congrArg ULift.down hbool
  exact Bool.false_ne_true hft

end Papers.arxiv_2611_11185
