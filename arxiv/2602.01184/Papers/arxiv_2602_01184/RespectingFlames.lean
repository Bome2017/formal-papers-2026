/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "Well-order
   a flame", arXiv:2602.01184v1, https://arxiv.org/abs/2602.01184. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01184.Fillable
public import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Tactic.FinCases

/-!
# Flame Path Systems, Respecting Edge Sets, and Cardinal Order-Type Helper

Develops flame path systems (`IsFlamePathSystem`), path-system-respecting edge subsets
(`IsPRespecting`), arbitrary and chain unions of respecting flames, almost respecting edge subsets
(`IsAlmostPRespecting`) together with a concrete non-flame witness, and the cardinal initial-ordinal
characterization (`ordinal_type_eq_ord_of_card_lt`) for Jankó–Joó (*Well-order a flame*,
`arXiv:2602.01184v1`, Section 4).

## Main declarations

- **Flame path systems**: `IsFlamePathSystem`, `IsFlame.exists_isFlamePathSystem`.
- **Respecting edge sets and unions**: `IsPRespecting`, `isPRespecting_empty`,
  `IsPRespecting.isFlameIn`, `isPRespecting_sUnion`, `isPRespecting_iUnion`,
  `isFlameIn_sUnion_of_isPRespecting`.
- **Almost respecting edge sets**: `IsAlmostPRespecting`, `IsPRespecting.isAlmostPRespecting`,
  `IsAlmostPRespecting.of_finite`, `IsAlmostPRespecting.union_finite`,
  `IsAlmostPRespecting.insert`, `almostPRespecting_not_flame_witness`.
- **Cardinal order-type helper**: `ordinal_type_eq_ord_of_card_lt`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 4,
lines 636–650):
- Flame path systems $\mathcal{P}$ and $\mathcal{P}$-respecting flames (lines 636–643):
  `IsFlamePathSystem`, `IsFlame.exists_isFlamePathSystem`, `IsPRespecting`,
  `IsPRespecting.isFlameIn`.
- Chain union observation (lines 644–647): `isPRespecting_sUnion`, `isPRespecting_iUnion`,
  `isFlameIn_sUnion_of_isPRespecting`.
- Almost $\mathcal{P}$-respecting sets and non-flame remark (lines 648–650): `IsAlmostPRespecting`,
  `IsPRespecting.isAlmostPRespecting`, `IsAlmostPRespecting.of_finite`,
  `IsAlmostPRespecting.union_finite`, `IsAlmostPRespecting.insert`,
  `almostPRespecting_not_flame_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk
open scoped Cardinal

/-! ### 1. Flame Path Systems, Respecting Sets, and Almost Respecting Sets -/

section Respecting

variable {V E : Type*}

/-- A choice `P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)` witnesses a flame `G` rooted at `r`
if every `P e` is a simple path containing `e` and any two distinct edges with the same target are
assigned edge-disjoint paths. -/
def IsFlamePathSystem (G : DirectedMultigraph V E) (r : V)
    (P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)) : Prop :=
  (∀ e, (P e).IsPath ∧ e ∈ edgeSet (P e)) ∧
    ∀ ⦃e₁ e₂ : E⦄, e₁ ≠ e₂ → G.tgt e₁ = G.tgt e₂ → Disjoint (edgeSet (P e₁)) (edgeSet (P e₂))

theorem isFlamePathSystem_def (G : DirectedMultigraph V E) (r : V)
    (P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)) :
    IsFlamePathSystem G r P ↔
      (∀ e, (P e).IsPath ∧ e ∈ edgeSet (P e)) ∧
        ∀ ⦃e₁ e₂ : E⦄, e₁ ≠ e₂ → G.tgt e₁ = G.tgt e₂ → Disjoint (edgeSet (P e₁)) (edgeSet (P e₂)) :=
  Iff.rfl

theorem isFlamePathSystem_iff {G : DirectedMultigraph V E} {r : V}
    {P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)} :
    IsFlamePathSystem G r P ↔
      (∀ e, (P e).IsPath ∧ e ∈ edgeSet (P e)) ∧
        ∀ ⦃e₁ e₂ : E⦄, e₁ ≠ e₂ → G.tgt e₁ = G.tgt e₂ → Disjoint (edgeSet (P e₁)) (edgeSet (P e₂)) :=
  Iff.rfl

private theorem mem_castEnd {G : DirectedMultigraph V E} {r v₁ v₂ : V}
    (h : v₂ = v₁) {Ps : ∀ v, v ≠ r → Set (ArrowWalk G.ArrowHom r v)}
    {hv₁ : v₁ ≠ r} {hv₂ : v₂ ≠ r} {p : ArrowWalk G.ArrowHom r v₂}
    (hp : p ∈ Ps v₂ hv₂) : castEnd h p ∈ Ps v₁ hv₁ := by
  subst h; exact hp

/-- Every `r`-rooted flame admits a witnessing flame path system `P`. -/
theorem IsFlame.exists_isFlamePathSystem {G : DirectedMultigraph V E} {r : V}
    (hflame : IsFlame G r) :
    ∃ P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e), IsFlamePathSystem G r P := by
  classical
  have hcov_v : ∀ v : V, v ≠ r → ∃ Ps : Set (ArrowWalk G.ArrowHom r v),
      (∀ p ∈ Ps, p.IsPath) ∧ Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)) ∧
      inEdgesAt G Set.univ v ⊆ ⋃ p ∈ Ps, edgeSet p := fun v hv ↦ by
    obtain ⟨-, Ps, hP, hdisj, hcov⟩ := isCoverable_iff.mp (hflame.isCoverable_inEdgesAt v hv)
    exact ⟨Ps, hP, hdisj, hcov⟩
  choose Ps_of hP_of hdisj_of hcov_of using hcov_v
  have hex_e : ∀ e : E, ∃ p ∈ Ps_of (G.tgt e) (hflame.isRooted e), e ∈ edgeSet p := fun e ↦
    let ⟨p, hp, hep⟩ :=
      Set.mem_iUnion₂.mp (hcov_of (G.tgt e) (hflame.isRooted e) ⟨Set.mem_univ _, rfl⟩)
    ⟨p, hp, hep⟩
  let P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e) := fun e ↦ (hex_e e).choose
  refine ⟨P, fun e ↦ ⟨hP_of _ _ _ (hex_e e).choose_spec.1, (hex_e e).choose_spec.2⟩,
    fun e₁ e₂ hne ht ↦ ?_⟩
  have he₁_mem := (hex_e e₁).choose_spec.1
  have he₂_mem : castEnd ht.symm (P e₂) ∈ Ps_of (G.tgt e₁) (hflame.isRooted e₁) :=
    mem_castEnd ht.symm (hex_e e₂).choose_spec.1
  have hne_p : P e₁ ≠ castEnd ht.symm (P e₂) := fun heq ↦ by
    have he₁_in : e₁ ∈ edgeSet (P e₁) := (hex_e e₁).choose_spec.2
    have he₂_in : e₂ ∈ edgeSet (P e₁) := by
      rw [heq, edgeSet_castEnd]; exact (hex_e e₂).choose_spec.2
    exact hne (tgt_inj_on_isPath (hP_of _ _ _ he₁_mem) he₁_in he₂_in ht)
  have hdisj_v := hdisj_of (G.tgt e₁) (hflame.isRooted e₁) he₁_mem he₂_mem hne_p
  simpa only [edgeSet_castEnd] using hdisj_v

/-- An edge set `F ⊆ E` is `P`-**respecting** if `edgeSet (P e) ⊆ F` for every `e ∈ F`. -/
def IsPRespecting (G : DirectedMultigraph V E) {r : V}
    (P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)) (F : Set E) : Prop :=
  ∀ e ∈ F, edgeSet (P e) ⊆ F

theorem isPRespecting_def (G : DirectedMultigraph V E) {r : V}
    (P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)) (F : Set E) :
    IsPRespecting G P F ↔ ∀ e ∈ F, edgeSet (P e) ⊆ F := Iff.rfl

theorem isPRespecting_iff {G : DirectedMultigraph V E} {r : V}
    {P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)} {F : Set E} :
    IsPRespecting G P F ↔ ∀ e ∈ F, edgeSet (P e) ⊆ F := Iff.rfl

@[simp]
theorem isPRespecting_empty (G : DirectedMultigraph V E) {r : V}
    (P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)) :
    IsPRespecting G P ∅ := fun _ h ↦ h.elim

/-- Every `P`-respecting edge subset `F` forms a flame subdigraph `restrict G F` rooted at `r`. -/
theorem IsPRespecting.isFlameIn {G : DirectedMultigraph V E} {r : V}
    {P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)} {F : Set E}
    (hG : G.IsLoopless) (hr : G.IsRooted r) (hP : IsFlamePathSystem G r P)
    (hF : IsPRespecting G P F) : IsFlameIn G r F := by
  rw [isFlameIn_def, isFlame_iff]
  refine ⟨isLoopless_restrict hG F, isRooted_restrict hr F, fun v _ ↦ ⟨Set.Subset.rfl, ?_⟩⟩
  let F_v : Set E := inEdgesAt G F v
  let plift : F_v → ArrowWalk (restrict G F).ArrowHom r v := fun e ↦
    castEnd e.2.2 (liftRestrict (P e.1) (hF e.1 e.2.1))
  refine ⟨Set.range plift, ?_, ?_, ?_⟩
  · rintro _ ⟨e, rfl⟩
    dsimp only [plift]; rw [isPath_castEnd, isPath_liftRestrict]
    exact (hP.1 e.1).1
  · rintro _ ⟨e₁, rfl⟩ _ ⟨e₂, rfl⟩ hne
    dsimp only [plift]
    rw [edgeSet_castEnd, edgeSet_castEnd, disjoint_edgeSet_liftRestrict_iff]
    exact hP.2 (fun h ↦ hne (congrArg plift (Subtype.ext h))) (e₁.2.2.trans e₂.2.2.symm)
  · rintro ⟨e, heF⟩ ⟨_, het⟩
    let e₀ : F_v := ⟨e, ⟨heF, het⟩⟩
    refine Set.mem_iUnion₂.mpr ⟨plift e₀, ⟨e₀, rfl⟩, ?_⟩
    dsimp only [plift]
    rw [edgeSet_castEnd]
    have him : Subtype.val '' edgeSet (liftRestrict (P e) (hF e heF)) = edgeSet (P e) := by
      rw [← edgeSet_mapRestrict, mapRestrict_liftRestrict]
    obtain ⟨⟨a, ha⟩, ham, hae⟩ := him.symm ▸ (hP.1 e).2
    dsimp at hae; subst hae; exact ham

/-- The union of any family of `P`-respecting edge subsets is `P`-respecting. -/
theorem isPRespecting_sUnion {G : DirectedMultigraph V E} {r : V}
    {P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)} {ℱ : Set (Set E)}
    (h : ∀ F ∈ ℱ, IsPRespecting G P F) : IsPRespecting G P (⋃₀ ℱ) := by
  rintro e ⟨F, hF, heF⟩ a ha
  exact Set.mem_sUnion.mpr ⟨F, hF, h F hF e heF ha⟩

/-- The union of any indexed family of `P`-respecting edge subsets is `P`-respecting. -/
theorem isPRespecting_iUnion {G : DirectedMultigraph V E} {r : V}
    {P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)} {ι : Type*} {F : ι → Set E}
    (h : ∀ i, IsPRespecting G P (F i)) : IsPRespecting G P (⋃ i, F i) := by
  rw [← Set.sUnion_range]
  exact isPRespecting_sUnion fun _ ⟨i, hi⟩ ↦ hi ▸ h i

/-- The union of any family of `P`-respecting edge subsets is a `P`-respecting flame. -/
theorem isFlameIn_sUnion_of_isPRespecting {G : DirectedMultigraph V E} {r : V}
    {P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)} {ℱ : Set (Set E)}
    (hG : G.IsLoopless) (hr : G.IsRooted r) (hP : IsFlamePathSystem G r P)
    (hresp : ∀ F ∈ ℱ, IsPRespecting G P F) :
    IsPRespecting G P (⋃₀ ℱ) ∧ IsFlameIn G r (⋃₀ ℱ) :=
  let hU := isPRespecting_sUnion hresp
  ⟨hU, hU.isFlameIn hG hr hP⟩

/-- An edge set `F ⊆ E` is **almost `P`-respecting** if only finitely many `e ∈ F` satisfy
`¬ edgeSet (P e) ⊆ F`. -/
def IsAlmostPRespecting (G : DirectedMultigraph V E) {r : V}
    (P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)) (F : Set E) : Prop :=
  {e ∈ F | ¬ edgeSet (P e) ⊆ F}.Finite

theorem isAlmostPRespecting_def (G : DirectedMultigraph V E) {r : V}
    (P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)) (F : Set E) :
    IsAlmostPRespecting G P F ↔ {e ∈ F | ¬ edgeSet (P e) ⊆ F}.Finite := Iff.rfl

theorem isAlmostPRespecting_iff {G : DirectedMultigraph V E} {r : V}
    {P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)} {F : Set E} :
    IsAlmostPRespecting G P F ↔ {e ∈ F | ¬ edgeSet (P e) ⊆ F}.Finite := Iff.rfl

/-- Every `P`-respecting edge subset is almost `P`-respecting. -/
theorem IsPRespecting.isAlmostPRespecting {G : DirectedMultigraph V E} {r : V}
    {P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)} {F : Set E}
    (h : IsPRespecting G P F) : IsAlmostPRespecting G P F := by
  rw [isAlmostPRespecting_def]
  have hem : {e ∈ F | ¬ edgeSet (P e) ⊆ F} = ∅ := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    exact h e
  rw [hem]; exact Set.finite_empty

/-- Every finite edge subset is almost `P`-respecting. -/
theorem IsAlmostPRespecting.of_finite {G : DirectedMultigraph V E} {r : V}
    (P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)) {F : Set E} (hF : F.Finite) :
    IsAlmostPRespecting G P F :=
  hF.subset fun _ he ↦ he.1

/-- The union of an almost `P`-respecting edge subset with a finite edge subset is almost
`P`-respecting. -/
theorem IsAlmostPRespecting.union_finite {G : DirectedMultigraph V E} {r : V}
    {P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)} {F K : Set E}
    (hF : IsAlmostPRespecting G P F) (hK : K.Finite) :
    IsAlmostPRespecting G P (F ∪ K) := by
  refine (hF.union hK).subset ?_
  rintro e ⟨heFK, hnot⟩
  rcases heFK with heF | heK
  · exact Or.inl ⟨heF, fun hsub ↦ hnot (hsub.trans Set.subset_union_left)⟩
  · exact Or.inr heK

/-- Inserting a single edge into an almost `P`-respecting edge subset preserves the almost
`P`-respecting property. -/
theorem IsAlmostPRespecting.insert {G : DirectedMultigraph V E} {r : V}
    {P : ∀ e : E, ArrowWalk G.ArrowHom r (G.tgt e)} {F : Set E}
    (hF : IsAlmostPRespecting G P F) (g : E) :
    IsAlmostPRespecting G P (insert g F) := by
  rw [Set.insert_eq, Set.union_comm]
  exact hF.union_finite (Set.finite_singleton g)

/-- Concrete non-flame witness: on `fin3ParallelGraph` rooted at `0`, there is a witnessing flame
path system `P` for which the finite (hence almost `P`-respecting) singleton `{2}` is not a flame.
-/
theorem almostPRespecting_not_flame_witness :
    ∃ (P : ∀ e : Fin 4, ArrowWalk fin3ParallelGraph.ArrowHom (0 : Fin 3)
        (fin3ParallelGraph.tgt e)),
      IsFlamePathSystem fin3ParallelGraph (0 : Fin 3) P ∧
      IsAlmostPRespecting fin3ParallelGraph P ({2} : Set (Fin 4)) ∧
      ¬ IsFlameIn fin3ParallelGraph (0 : Fin 3) ({2} : Set (Fin 4)) := by
  let p0 : ArrowWalk fin3ParallelGraph.ArrowHom (0 : Fin 3) (fin3ParallelGraph.tgt 0) :=
    (nil 0).cons ⟨0, rfl, rfl⟩
  let p1 : ArrowWalk fin3ParallelGraph.ArrowHom (0 : Fin 3) (fin3ParallelGraph.tgt 1) :=
    (nil 0).cons ⟨1, rfl, rfl⟩
  let p2 : ArrowWalk fin3ParallelGraph.ArrowHom (0 : Fin 3) (fin3ParallelGraph.tgt 2) :=
    ((nil 0).cons ⟨0, rfl, rfl⟩).cons ⟨2, rfl, rfl⟩
  let p3 : ArrowWalk fin3ParallelGraph.ArrowHom (0 : Fin 3) (fin3ParallelGraph.tgt 3) :=
    ((nil 0).cons ⟨1, rfl, rfl⟩).cons ⟨3, rfl, rfl⟩
  let P : ∀ e : Fin 4, ArrowWalk fin3ParallelGraph.ArrowHom (0 : Fin 3)
      (fin3ParallelGraph.tgt e) := fun e ↦ match e with
    | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1 | ⟨2, _⟩ => p2 | ⟨3, _⟩ => p3
  have hP : IsFlamePathSystem fin3ParallelGraph (0 : Fin 3) P := by
    refine ⟨fun e ↦ ?_, fun e₁ e₂ hne ht ↦ ?_⟩
    · fin_cases e
      · exact ⟨by
          dsimp only [P, p0]
          rw [isPath_def, vertices_cons, vertices_nil]; decide, by simp [P, p0]⟩
      · exact ⟨by
          dsimp only [P, p1]
          rw [isPath_def, vertices_cons, vertices_nil]; decide, by simp [P, p1]⟩
      · exact ⟨by
          dsimp only [P, p2]
          rw [isPath_def, vertices_cons, vertices_cons, vertices_nil]; decide,
          by simp [P, p2]⟩
      · exact ⟨by
          dsimp only [P, p3]
          rw [isPath_def, vertices_cons, vertices_cons, vertices_nil]; decide,
          by simp [P, p3]⟩
    · fin_cases e₁ <;> fin_cases e₂ <;> first
        | exact (hne rfl).elim
        | exact (by decide : fin3ParallelGraph.tgt _ ≠ fin3ParallelGraph.tgt _) ht |>.elim
        | (rw [Set.disjoint_left]; intro a ha₁ ha₂
           simp only [P, p0, p1, p2, p3, edgeSet_cons, edgeSet_nil, Set.mem_insert_iff,
             Set.mem_empty_iff_false, or_false] at ha₁ ha₂
           rcases ha₁ with rfl | rfl <;> rcases ha₂ with h | h <;> cases h)
  refine ⟨P, hP, IsAlmostPRespecting.of_finite P (Set.finite_singleton _), fun hfl ↦ ?_⟩
  obtain ⟨Ps, hP_sub, -, hcov⟩ :=
    ((isFlameIn_iff fin3ParallelGraph (0 : Fin 3) {2}).mp hfl).2.2 (2 : Fin 3) (by decide)
  obtain ⟨p, hp, h2p⟩ := Set.mem_iUnion₂.mp (hcov (show (2 : Fin 4) ∈
    inEdgesAt fin3ParallelGraph ({2} : Set (Fin 4)) 2 by simp [fin3ParallelGraph_tgt]))
  obtain ⟨a, ha, hacut, -⟩ := isPath_exists_first_inCut_edge (hP_sub p hp).1
    (X := ({1, 2} : Set (Fin 3))) (by decide) (by decide)
  have ha2 : a = 2 := (hP_sub p hp).2 ha
  exact absurd (by decide : fin3ParallelGraph.src 2 ∈ ({1, 2} : Set (Fin 3))) (ha2 ▸ hacut.2.1)

end Respecting

/-! ### 2. Cardinal Order-Type Helper -/

section OrdinalTypeHelper

universe u

/-- Any well-order `lt : α → α → Prop` whose every proper initial segment `{y | lt y x}` has
cardinality strictly less than `#α` has order type equal to `(#α).ord`. -/
theorem ordinal_type_eq_ord_of_card_lt {α : Type u} {lt : α → α → Prop}
    (hwo : IsWellOrder α lt) (hlt : ∀ x : α, #{y : α | lt y x} < #α) :
    Ordinal.type lt = (#α).ord := by
  let := hwo
  refine le_antisymm ?_ (Cardinal.ord_le_type lt)
  obtain ⟨r, wr, hr⟩ := Cardinal.exists_ord_eq α
  let := wr
  rw [hr, Ordinal.type_le_iff']
  have hmem : ∀ x, Ordinal.typein lt x ∈ Set.Iio (Ordinal.type r) := fun x ↦ by
    have hcard : (Ordinal.typein lt x).card < #α := by
      rw [Ordinal.card_typein]
      exact hlt x
    rw [Set.mem_Iio, ← hr]
    exact Cardinal.lt_ord.mpr hcard
  refine ⟨⟨⟨fun x ↦ Ordinal.enum r ⟨Ordinal.typein lt x, hmem x⟩, ?_⟩, ?_⟩⟩
  · intro a b hab
    exact (Ordinal.typein lt).injective (congrArg Subtype.val ((Ordinal.enum r).injective hab))
  · intro a b
    change r (Ordinal.enum r ⟨Ordinal.typein lt a, hmem a⟩)
      (Ordinal.enum r ⟨Ordinal.typein lt b, hmem b⟩) ↔ lt a b
    rw [(Ordinal.enum r).map_rel_iff]
    exact (Ordinal.typein lt).map_rel_iff

end OrdinalTypeHelper

end Papers.arxiv_2602_01184
