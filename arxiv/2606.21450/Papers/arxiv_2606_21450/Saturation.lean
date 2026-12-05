module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Costa Martins, Tim Willemse,
   "Minimal and Canonical Quotients for Simulation Equivalences", arXiv:2606.21450,
   https://arxiv.org/abs/2606.21450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21450.Canonicity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Equiv.Fintype

/-!
# `τ`-Saturation, Coverable Transitions, and Minimal Covers

This module formalizes the saturation and cover machinery of Section 5 of Eduardo Costa Martins
and Tim A. C. Willemse, *"Minimal and Canonical Quotients for Simulation Equivalences"*
(`arXiv:2606.21450`):

- Proposition `prop:saturate` (`saturateStep_state_equiv`, `saturateStep_ltsEquiv`, and the
  general multi-transition `addTauTransitions_state_equiv`): `τ`-saturation preserves `≡_x` on
  every state;
- Coverable transitions (`Coverable`, `CoverableBy`), covers (`IsCoverOf`, `IsCover`), minimal
  covers (`IsMinimalCoverOf`, `IsMinimalCover`), and existence of minimal covers on finite LTSs;
- Counterexample (`prop_cover_max_counterexample`) and repaired Proposition `prop:cover_max`
  (`coverableBy_subset_of_simPreorder_of_isQuotient`), showing that `IsQuotient L.toLTS x` is
  needed for monotonicity of `CoverableBy` and deriving the maximal-elements characterization;
- Lemma `lem:desaturate_new` (`desaturate_new_tr`) and the exact transition characterization of
  minimal-cover saturation (`removeAllCovered_saturateWithCovers_tr_iff`).
-/

open Cslib Cslib.LTS

namespace Papers.arxiv_2606_21450

public section

universe u v

/-! ### `τ`-Saturation (Proposition `prop:saturate`) -/

section Saturation

variable {State : Type u} {State' : Type u} {Label : Type v} [HasTau Label]

/-- Single-step `τ`-saturation `L ∪ {(p, τ, q)}` (`main.tex:892-894`). -/
def saturateStep (L : PointedLTS State Label) (p q : State) : PointedLTS State Label :=
  L.addTransitions {(p, HasTau.τ, q)}

theorem saturateStep_init (L : PointedLTS State Label) (p q : State) :
    (saturateStep L p q).init = L.init :=
  L.addTransitions_init _

theorem saturateStep_tr_iff (L : PointedLTS State Label) (p q a b : State) (α : Label) :
    (saturateStep L p q).Tr a α b ↔ L.Tr a α b ∨ (a = p ∧ α = HasTau.τ ∧ b = q) := by
  simp [saturateStep, PointedLTS.addTransitions_tr_iff, Prod.mk.injEq]

theorem saturateStep_tauSTr_of_left {L : PointedLTS State Label} {p q a b : State}
    (h : L.toLTS.τSTr a b) : (saturateStep L p q).toLTS.τSTr a b := by
  induction h with
  | refl => exact τSTr.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih
      ((saturateStep_tr_iff L p q _ _ HasTau.τ).mpr (Or.inl hstep))

theorem sTr_tau_iff (lts : Cslib.LTS State Label) {a b : State} :
    lts.STr a HasTau.τ b ↔ lts.τSTr a b := by
  constructor
  · intro h
    cases h with
    | refl => exact τSTr.refl
    | tr h₁ htr h₂ => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.tail h₁ htr) h₂
  · intro h
    cases h with
    | refl => exact STr.refl
    | tail h₁ hstep => exact STr.tr h₁ hstep τSTr.refl

theorem sTr_ne_tau_iff (lts : Cslib.LTS State Label) {a b : State} {α : Label}
    (hα : α ≠ HasTau.τ) :
    lts.STr a α b ↔ ∃ r₁ r₂, lts.τSTr a r₁ ∧ lts.Tr r₁ α r₂ ∧ lts.τSTr r₂ b := by
  constructor
  · intro h
    cases h with
    | refl => exact absurd rfl hα
    | tr h₁ htr h₂ => exact ⟨_, _, h₁, htr, h₂⟩
  · rintro ⟨_, _, h₁, htr, h₂⟩
    exact STr.tr h₁ htr h₂

theorem sTr_comp_tau_left {lts : Cslib.LTS State Label} {a b c : State} {α : Label}
    (h₁ : lts.τSTr a b) (h₂ : lts.STr b α c) : lts.STr a α c := by
  cases h₂ with
  | refl => exact (sTr_tau_iff lts).mpr h₁
  | tr h₂₁ htr h₂₂ => exact STr.tr (Relation.ReflTransGen.trans h₁ h₂₁) htr h₂₂

theorem sTr_comp_tau_right {lts : Cslib.LTS State Label} {a b c : State} {α : Label}
    (h₁ : lts.STr a α b) (h₂ : lts.τSTr b c) : lts.STr a α c := by
  cases h₁ with
  | refl => exact (sTr_tau_iff lts).mpr h₂
  | tr h₁₁ htr h₁₂ => exact STr.tr h₁₁ htr (Relation.ReflTransGen.trans h₁₂ h₂)

theorem addTransitions_tauSTr_of_left {L : PointedLTS State Label}
    {T : Set (State × Label × State)} {a b : State} (h : L.toLTS.τSTr a b) :
    (L.addTransitions T).toLTS.τSTr a b := by
  induction h with
  | refl => exact τSTr.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih ((PointedLTS.addTransitions_tr_iff L T).mpr (Or.inl hstep))

theorem addTransitions_sTr_of_left {L : PointedLTS State Label}
    {T : Set (State × Label × State)} {a b : State} {α : Label} (h : L.toLTS.STr a α b) :
    (L.addTransitions T).toLTS.STr a α b := by
  cases h with
  | refl => exact STr.refl
  | tr h₁ htr h₂ =>
    exact STr.tr (addTransitions_tauSTr_of_left h₁)
      ((PointedLTS.addTransitions_tr_iff L T).mpr (Or.inl htr))
      (addTransitions_tauSTr_of_left h₂)

/-- Simultaneous `τ`-saturation: adding any set `T` of `τ`-transitions `(p, τ, q)` with
`q ⊑_x p` preserves `≡_x` on every state. -/
theorem addTauTransitions_state_equiv {L : PointedLTS State Label} {x : SimKind}
    {T : Set (State × Label × State)}
    (hT : ∀ t ∈ T, t.2.1 = HasTau.τ ∧ SimPreorder L.toLTS x t.2.2 t.1) (s : State) :
    CrossSimEquiv L.toLTS (L.addTransitions T).toLTS x s s := by
  let Lbar := L.addTransitions T
  let proj : State ⊕ State → State := Sum.elim id id
  let R : (State ⊕ State) → (State ⊕ State) → Prop :=
    fun a b => SimPreorder L.toLTS x (proj a) (proj b)
  have lift_sTr : ∀ (b : State ⊕ State) {α : Label} {t' : State},
      L.toLTS.STr (proj b) α t' →
      ∃ b', (disjointUnion L.toLTS Lbar.toLTS).STr b α b' ∧ proj b' = t' := by
    intro b α t' h
    cases b with
    | inl t => exact ⟨.inl t', disjointUnion_sTr_inl_iff.mpr ⟨t', rfl, h⟩, rfl⟩
    | inr t =>
      exact ⟨.inr t', disjointUnion_sTr_inr_iff.mpr
        ⟨t', rfl, addTransitions_sTr_of_left h⟩, rfl⟩
  have lift_τ : ∀ (b : State ⊕ State) {t' : State},
      L.toLTS.τSTr (proj b) t' →
      ∃ b', (disjointUnion L.toLTS Lbar.toLTS).τSTr b b' ∧ proj b' = t' := by
    intro b t' h
    cases b with
    | inl t => exact ⟨.inl t', disjointUnion_τSTr_inl_iff.mpr ⟨t', rfl, h⟩, rfl⟩
    | inr t =>
      exact ⟨.inr t', disjointUnion_τSTr_inr_iff.mpr
        ⟨t', rfl, addTransitions_tauSTr_of_left h⟩, rfl⟩
  have hweak : IsWeakSimulation (disjointUnion L.toLTS Lbar.toLTS) R := by
    rw [isWeakSimulation_iff]
    intro a b hab α a' htr
    cases a with
    | inl u =>
      cases a' with
      | inr _ => exact False.elim (disjointUnion_not_tr_inl_inr L.toLTS Lbar.toLTS _ _ _ htr)
      | inl u' =>
        have htrL : L.Tr u α u' := (disjointUnion_tr_inl_inl L.toLTS Lbar.toLTS).mp htr
        obtain ⟨t', ht', hu't'⟩ :=
          (isSim_simPreorder L.toLTS x).isWeakSimulation.step hab htrL
        obtain ⟨b', hb', hpb'⟩ := lift_sTr b ht'
        exact ⟨b', hb', by simpa [R, proj, hpb'] using hu't'⟩
    | inr u =>
      cases a' with
      | inl _ => exact False.elim (disjointUnion_not_tr_inr_inl L.toLTS Lbar.toLTS _ _ _ htr)
      | inr u' =>
        have htrB : Lbar.Tr u α u' := (disjointUnion_tr_inr_inr L.toLTS Lbar.toLTS).mp htr
        rcases (PointedLTS.addTransitions_tr_iff L T).mp htrB with htrL | hmem
        · obtain ⟨t', ht', hu't'⟩ :=
            (isSim_simPreorder L.toLTS x).isWeakSimulation.step hab htrL
          obtain ⟨b', hb', hpb'⟩ := lift_sTr b ht'
          exact ⟨b', hb', by simpa [R, proj, hpb'] using hu't'⟩
        · obtain ⟨hα, hu'u⟩ := hT (u, α, u') hmem
          dsimp only at hα hu'u
          subst hα
          exact ⟨b, STr.refl, simPreorder_trans hu'u hab⟩
  have hsim : IsSim (disjointUnion L.toLTS Lbar.toLTS) x R := by
    cases x with
    | weakSim => exact (isSim_weakSim_iff _ _).mpr hweak
    | coupledSim =>
      rw [isSim_coupledSim_iff, isCoupledSimulation_iff]
      refine ⟨hweak, fun a b hab => ?_⟩
      obtain ⟨t', ht', ht'a⟩ := (isSim_simPreorder L.toLTS .coupledSim).coupling hab
      obtain ⟨b', hb', hpb'⟩ := lift_τ b ht'
      exact ⟨b', hb', by simpa [R, proj, hpb'] using ht'a⟩
  exact (crossSimEquiv_iff _ _ _ _ _).mpr
    ((simEquiv_iff _ _ _ _).mpr
      ⟨(simPreorder_iff _ _ _ _).mpr ⟨R, hsim, simPreorder_refl L.toLTS x s⟩,
        (simPreorder_iff _ _ _ _).mpr ⟨R, hsim, simPreorder_refl L.toLTS x s⟩⟩)

theorem addTauTransitions_ltsEquiv {L : PointedLTS State Label} {x : SimKind}
    {T : Set (State × Label × State)}
    (hT : ∀ t ∈ T, t.2.1 = HasTau.τ ∧ SimPreorder L.toLTS x t.2.2 t.1) :
    LTSEquiv L (L.addTransitions T) x := by
  rw [ltsEquiv_iff, PointedLTS.addTransitions_init]
  exact addTauTransitions_state_equiv hT L.init

theorem addTauTransitions_noInert {L : PointedLTS State Label} {x : SimKind}
    {T : Set (State × Label × State)} (hni : NoInert L.toLTS x)
    (hT : ∀ t ∈ T, t.2.1 = HasTau.τ ∧ SimStrict L.toLTS x t.2.2 t.1) :
    NoInert (L.addTransitions T).toLTS x := by
  have hT_le : ∀ t ∈ T, t.2.1 = HasTau.τ ∧ SimPreorder L.toLTS x t.2.2 t.1 :=
    fun t ht => ⟨(hT t ht).1, (hT t ht).2.le⟩
  rw [noInert_iff]
  intro p q hin
  rcases (isInert_iff (L.addTransitions T).toLTS x p q).mp hin with ⟨htr, heqv⟩
  have heqvL : SimEquiv L.toLTS x p q :=
    (simEquiv_iff_of_crossSimEquiv (addTauTransitions_state_equiv hT_le p)
      (addTauTransitions_state_equiv hT_le q)).mpr heqv
  rcases (PointedLTS.addTransitions_tr_iff L T).mp htr with htrL | hmem
  · exact (noInert_iff L.toLTS x).mp hni p q ((isInert_iff L.toLTS x p q).mpr ⟨htrL, heqvL⟩)
  · exact (hT (p, HasTau.τ, q) hmem).2.not_ge heqvL.le

theorem addTauTransitions_isQuotient {L : PointedLTS State Label} {x : SimKind}
    {T : Set (State × Label × State)} (hq : IsQuotient L.toLTS x)
    (hT : ∀ t ∈ T, t.2.1 = HasTau.τ ∧ SimPreorder L.toLTS x t.2.2 t.1) :
    IsQuotient (L.addTransitions T).toLTS x := by
  rw [isQuotient_iff]
  intro p q heqv
  exact (isQuotient_iff L.toLTS x).mp hq p q
    ((simEquiv_iff_of_crossSimEquiv (addTauTransitions_state_equiv hT p)
      (addTauTransitions_state_equiv hT q)).mpr heqv)

omit [HasTau Label] in
theorem addTauTransitions_isFinite {L : PointedLTS State Label}
    {T : Set (State × Label × State)} (hL : L.IsFinite) (hT : T.Finite) :
    (L.addTransitions T).IsFinite :=
  hL.addTransitions hT

/-- Proposition `prop:saturate` (`main.tex:892-894`): `τ`-saturation preserves per-state `≡_x`. -/
theorem saturateStep_state_equiv {L : PointedLTS State Label} {x : SimKind} {p q : State}
    (hqp : SimPreorder L.toLTS x q p) (s : State) :
    CrossSimEquiv L.toLTS (saturateStep L p q).toLTS x s s :=
  addTauTransitions_state_equiv (T := {(p, HasTau.τ, q)})
    (fun t ht => by
      have ht' := Set.mem_singleton_iff.mp ht
      subst ht'
      exact ⟨rfl, hqp⟩) s

/-- Proposition `prop:saturate` (`main.tex:892-894`): `τ`-saturation preserves `LTSEquiv`. -/
theorem saturateStep_ltsEquiv {L : PointedLTS State Label} {x : SimKind} {p q : State}
    (hqp : SimPreorder L.toLTS x q p) :
    LTSEquiv L (saturateStep L p q) x := by
  rw [ltsEquiv_iff, saturateStep_init]
  exact saturateStep_state_equiv hqp L.init

theorem saturateStep_noInert {L : PointedLTS State Label} {x : SimKind} {p q : State}
    (hni : NoInert L.toLTS x) (hqp : SimStrict L.toLTS x q p) :
    NoInert (saturateStep L p q).toLTS x :=
  addTauTransitions_noInert hni (T := {(p, HasTau.τ, q)}) fun t ht => by
    have ht' := Set.mem_singleton_iff.mp ht
    subst ht'
    exact ⟨rfl, hqp⟩

theorem saturateStep_isQuotient {L : PointedLTS State Label} {x : SimKind} {p q : State}
    (hq : IsQuotient L.toLTS x) (hqp : SimPreorder L.toLTS x q p) :
    IsQuotient (saturateStep L p q).toLTS x :=
  addTauTransitions_isQuotient hq (T := {(p, HasTau.τ, q)}) fun t ht => by
    have ht' := Set.mem_singleton_iff.mp ht
    subst ht'
    exact ⟨rfl, hqp⟩

theorem saturateStep_isFinite {L : PointedLTS State Label} {p q : State} (hL : L.IsFinite) :
    (saturateStep L p q).IsFinite :=
  addTauTransitions_isFinite hL (Set.finite_singleton _)

end Saturation

/-! ### Coverable Transitions, Covers, and Proposition `prop:cover_max` -/

section Covers

variable {State : Type u} {State' : Type u} {Label : Type v} [HasTau Label]

/-- `CoverableBy L x p p'` is `CoverableBy((p, τ, p'))` (`main.tex:950`): the set of outgoing
transitions of `p` in `L` that become covered in `L ∪ {(p, τ, p')}`. -/
def CoverableBy (L : PointedLTS State Label) (x : SimKind) (p p' : State) :
    Set (State × Label × State) :=
  {t | t.1 = p ∧ L.Tr p t.2.1 t.2.2 ∧ IsCovered (saturateStep L p p').toLTS x p t.2.1 t.2.2}

theorem mem_coverableBy_iff (L : PointedLTS State Label) (x : SimKind) (p p' : State)
    (t : State × Label × State) :
    t ∈ CoverableBy L x p p' ↔
      t.1 = p ∧ L.Tr p t.2.1 t.2.2 ∧ IsCovered (saturateStep L p p').toLTS x p t.2.1 t.2.2 := by
  rfl

/-- `Coverable L x p` is `Coverable(p)` (`main.tex:898`): the set of outgoing transitions of `p`
in `L` that can be made covered by some strict `τ`-saturation step `(p, τ, p')` (`p' ⊏_x p`). -/
def Coverable (L : PointedLTS State Label) (x : SimKind) (p : State) :
    Set (State × Label × State) :=
  {t | ∃ p', SimStrict L.toLTS x p' p ∧ t ∈ CoverableBy L x p p'}

theorem mem_coverable_iff (L : PointedLTS State Label) (x : SimKind) (p : State)
    (t : State × Label × State) :
    t ∈ Coverable L x p ↔ ∃ p', SimStrict L.toLTS x p' p ∧ t ∈ CoverableBy L x p p' := by
  rfl

/-- `X` is a cover of `Y` at state `p` (`main.tex:952`): every element of `X` is a strict
`τ`-saturation candidate `(p, τ, p')` with `p' ⊏_x p`, and the union of `CoverableBy L x p p'`
over `X` contains `Y`. -/
def IsCoverOf (L : PointedLTS State Label) (x : SimKind) (p : State)
    (Y X : Set (State × Label × State)) : Prop :=
  (∀ t ∈ X, t.1 = p ∧ t.2.1 = HasTau.τ ∧ SimStrict L.toLTS x t.2.2 p) ∧
    Y ⊆ ⋃ t ∈ X, CoverableBy L x p t.2.2

theorem isCoverOf_iff (L : PointedLTS State Label) (x : SimKind) (p : State)
    (Y X : Set (State × Label × State)) :
    IsCoverOf L x p Y X ↔
      (∀ t ∈ X, t.1 = p ∧ t.2.1 = HasTau.τ ∧ SimStrict L.toLTS x t.2.2 p) ∧
        Y ⊆ ⋃ t ∈ X, CoverableBy L x p t.2.2 := by
  rfl

/-- `X` is a cover of state `p` iff `X` is a cover of `Coverable L x p` (`main.tex:952`). -/
def IsCover (L : PointedLTS State Label) (x : SimKind) (p : State)
    (X : Set (State × Label × State)) : Prop :=
  IsCoverOf L x p (Coverable L x p) X

theorem isCover_iff (L : PointedLTS State Label) (x : SimKind) (p : State)
    (X : Set (State × Label × State)) :
    IsCover L x p X ↔ IsCoverOf L x p (Coverable L x p) X := by
  rfl

/-- `X` is a minimal finite cover of `Y` at state `p`. -/
def IsMinimalCoverOf (L : PointedLTS State Label) (x : SimKind) (p : State)
    (Y X : Set (State × Label × State)) : Prop :=
  IsCoverOf L x p Y X ∧ X.Finite ∧
    ∀ X', IsCoverOf L x p Y X' → X'.Finite → X.ncard ≤ X'.ncard

theorem isMinimalCoverOf_iff (L : PointedLTS State Label) (x : SimKind) (p : State)
    (Y X : Set (State × Label × State)) :
    IsMinimalCoverOf L x p Y X ↔
      IsCoverOf L x p Y X ∧ X.Finite ∧
        ∀ X', IsCoverOf L x p Y X' → X'.Finite → X.ncard ≤ X'.ncard := by
  rfl

/-- `X` is a minimal cover of state `p` (`main.tex:952, 975`). -/
def IsMinimalCover (L : PointedLTS State Label) (x : SimKind) (p : State)
    (X : Set (State × Label × State)) : Prop :=
  IsMinimalCoverOf L x p (Coverable L x p) X

theorem isMinimalCover_iff (L : PointedLTS State Label) (x : SimKind) (p : State)
    (X : Set (State × Label × State)) :
    IsMinimalCover L x p X ↔ IsMinimalCoverOf L x p (Coverable L x p) X := by
  rfl

theorem IsCoverOf.mem_spec {L : PointedLTS State Label} {x : SimKind} {p : State}
    {Y X : Set (State × Label × State)} (h : IsCoverOf L x p Y X) {t : State × Label × State}
    (ht : t ∈ X) : t.1 = p ∧ t.2.1 = HasTau.τ ∧ SimStrict L.toLTS x t.2.2 p :=
  h.1 t ht

theorem IsCoverOf.subset {L : PointedLTS State Label} {x : SimKind} {p : State}
    {Y X : Set (State × Label × State)} (h : IsCoverOf L x p Y X) :
    Y ⊆ ⋃ t ∈ X, CoverableBy L x p t.2.2 :=
  h.2

theorem IsCover.mem_spec {L : PointedLTS State Label} {x : SimKind} {p : State}
    {X : Set (State × Label × State)} (h : IsCover L x p X) {t : State × Label × State}
    (ht : t ∈ X) : t.1 = p ∧ t.2.1 = HasTau.τ ∧ SimStrict L.toLTS x t.2.2 p :=
  h.1 t ht

theorem IsCover.subset {L : PointedLTS State Label} {x : SimKind} {p : State}
    {X : Set (State × Label × State)} (h : IsCover L x p X) :
    Coverable L x p ⊆ ⋃ t ∈ X, CoverableBy L x p t.2.2 :=
  h.2

theorem IsMinimalCoverOf.isCoverOf {L : PointedLTS State Label} {x : SimKind} {p : State}
    {Y X : Set (State × Label × State)} (h : IsMinimalCoverOf L x p Y X) :
    IsCoverOf L x p Y X :=
  h.1

theorem IsMinimalCoverOf.finite {L : PointedLTS State Label} {x : SimKind} {p : State}
    {Y X : Set (State × Label × State)} (h : IsMinimalCoverOf L x p Y X) : X.Finite :=
  h.2.1

theorem IsMinimalCoverOf.card_le {L : PointedLTS State Label} {x : SimKind} {p : State}
    {Y X : Set (State × Label × State)} (h : IsMinimalCoverOf L x p Y X)
    {X' : Set (State × Label × State)} (hX' : IsCoverOf L x p Y X') (hfin : X'.Finite) :
    X.ncard ≤ X'.ncard :=
  h.2.2 X' hX' hfin

theorem IsMinimalCover.isCover {L : PointedLTS State Label} {x : SimKind} {p : State}
    {X : Set (State × Label × State)} (h : IsMinimalCover L x p X) : IsCover L x p X :=
  h.1

theorem IsMinimalCover.finite {L : PointedLTS State Label} {x : SimKind} {p : State}
    {X : Set (State × Label × State)} (h : IsMinimalCover L x p X) : X.Finite :=
  h.2.1

theorem IsMinimalCover.card_le {L : PointedLTS State Label} {x : SimKind} {p : State}
    {X : Set (State × Label × State)} (h : IsMinimalCover L x p X)
    {X' : Set (State × Label × State)} (hX' : IsCover L x p X') (hfin : X'.Finite) :
    X.ncard ≤ X'.ncard :=
  h.2.2 X' hX' hfin

theorem isCoverOf_finite [Finite State] {L : PointedLTS State Label} {x : SimKind} {p : State}
    {Y X : Set (State × Label × State)} (hX : IsCoverOf L x p Y X) : X.Finite := by
  have hsub : X ⊆ (fun p' : State => (p, HasTau.τ, p')) '' Set.univ := by
    intro t ht
    obtain ⟨h1, h2, _⟩ := hX.1 t ht
    exact ⟨t.2.2, trivial, Prod.ext h1.symm (Prod.ext h2.symm rfl)⟩
  exact (Set.finite_univ.image _).subset hsub

/-- Every subset `Y ⊆ Coverable L x p` on a finite-state LTS admits a minimal cover. -/
theorem exists_isMinimalCoverOf [Finite State] {L : PointedLTS State Label} {x : SimKind}
    {p : State} {Y : Set (State × Label × State)} (hY : Y ⊆ Coverable L x p) :
    ∃ X, IsMinimalCoverOf L x p Y X := by
  classical
  let X₀ : Set (State × Label × State) :=
    {t | t.1 = p ∧ t.2.1 = HasTau.τ ∧ SimStrict L.toLTS x t.2.2 p}
  have hX₀ : IsCoverOf L x p Y X₀ := by
    refine ⟨fun t ht => ht, fun t ht => ?_⟩
    obtain ⟨p', hp'p, hcov⟩ := (mem_coverable_iff L x p t).mp (hY ht)
    exact Set.mem_iUnion₂.mpr ⟨(p, HasTau.τ, p'), ⟨rfl, rfl, hp'p⟩, hcov⟩
  have hEx : ∃ n : ℕ, ∃ X, IsCoverOf L x p Y X ∧ X.Finite ∧ X.ncard = n :=
    ⟨X₀.ncard, X₀, hX₀, isCoverOf_finite hX₀, rfl⟩
  let n := Nat.find hEx
  obtain ⟨X, hXc, hXfin, hXcard⟩ := Nat.find_spec hEx
  refine ⟨X, hXc, hXfin, fun X' hX'c hX'fin => ?_⟩
  rw [hXcard]
  exact Nat.find_min' hEx ⟨X', hX'c, hX'fin, rfl⟩

theorem exists_isMinimalCover [Finite State] {L : PointedLTS State Label} {x : SimKind}
    {p : State} : ∃ X, IsMinimalCover L x p X :=
  exists_isMinimalCoverOf Set.Subset.rfl

/-- Any minimal cover `Y` of `Yhat` satisfies `|Y| ≤ |Yhat|` (each element of `Y` uniquely covers
some element of `Yhat`, `main.tex:1124`). -/
theorem ncard_le_of_isMinimalCoverOf {L : PointedLTS State Label} {x : SimKind} {p : State}
    {Yhat Y : Set (State × Label × State)} (hY : IsMinimalCoverOf L x p Yhat Y)
    (hYhat_fin : Yhat.Finite) : Y.ncard ≤ Yhat.ncard := by
  classical
  have huniq : ∀ t ∈ Y, ∃ y ∈ Yhat,
      y ∈ CoverableBy L x p t.2.2 ∧ ∀ t' ∈ Y, t' ≠ t → y ∉ CoverableBy L x p t'.2.2 := by
    intro t ht
    by_contra hall
    push Not at hall
    have hcov' : IsCoverOf L x p Yhat (Y \ {t}) := by
      refine ⟨fun u hu => hY.1.1 u hu.1, fun y hy => ?_⟩
      obtain ⟨u, huY, hyu⟩ := Set.mem_iUnion₂.mp (hY.1.2 hy)
      by_cases hut : u = t
      · subst hut
        obtain ⟨u', hu'Y, hu'ne, hyu'⟩ := hall y hy hyu
        exact Set.mem_iUnion₂.mpr ⟨u', ⟨hu'Y, hu'ne⟩, hyu'⟩
      · exact Set.mem_iUnion₂.mpr ⟨u, ⟨huY, hut⟩, hyu⟩
    have hle := hY.2.2 (Y \ {t}) hcov' (hY.2.1.sdiff)
    have hlt : (Y \ {t}).ncard < Y.ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem ht]
      have hpos : 0 < Y.ncard := (Set.ncard_pos hY.2.1).mpr ⟨t, ht⟩
      omega
    omega
  let f : Y → Yhat := fun t => ⟨(huniq t.1 t.2).choose, (huniq t.1 t.2).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ hfeq
    by_contra hne
    have hspec₁ := (huniq t₁.1 t₁.2).choose_spec
    have hspec₂ := (huniq t₂.1 t₂.2).choose_spec
    have hval : (huniq t₁.1 t₁.2).choose = (huniq t₂.1 t₂.2).choose := congrArg Subtype.val hfeq
    have hmem : (huniq t₁.1 t₁.2).choose ∈ CoverableBy L x p t₂.1.2.2 := by
      rw [hval]
      exact hspec₂.2.1
    exact hspec₁.2.2 t₂.1 t₂.2 (fun h => hne (Subtype.ext h.symm)) hmem
  have : Finite Y := hY.2.1.to_subtype
  have : Finite Yhat := hYhat_fin.to_subtype
  rw [Set.ncard_def, Set.ncard_def]
  exact Nat.card_le_card_of_injective f hf_inj

/-- Helper: if a `τ`-path in `L ∪ {(p, τ, p')}` from `p` to `r` does not already exist in `L`,
then `p' ⇒^τ r` in `L`. -/
private theorem tauSTr_of_saturateStep_not_left {L : PointedLTS State Label} {p p' a b : State}
    (h : (saturateStep L p p').toLTS.τSTr a b) :
    L.toLTS.τSTr a b ∨ (L.toLTS.τSTr a p ∧ L.toLTS.τSTr p' b) := by
  induction h with
  | refl => exact Or.inl τSTr.refl
  | @tail c d _ hstep ih =>
    rcases (saturateStep_tr_iff L p p' c d HasTau.τ).mp hstep with htrL | ⟨rfl, _, rfl⟩
    · rcases ih with hac | ⟨hap, hp'c⟩
      · exact Or.inl (Relation.ReflTransGen.tail hac htrL)
      · exact Or.inr ⟨hap, Relation.ReflTransGen.tail hp'c htrL⟩
    · rcases ih with hap | ⟨hap, _⟩
      · exact Or.inr ⟨hap, τSTr.refl⟩
      · exact Or.inr ⟨hap, τSTr.refl⟩

/-- Repaired Proposition `prop:cover_max` (`main.tex:1149-1151`): on a quotient LTS without inert
or covered transitions, `p' ⊑_x p'' ⊏_x p` implies `CoverableBy(p, τ, p') ⊆ CoverableBy(p, τ, p'')`.
The hypothesis `IsQuotient L.toLTS x` is necessary (see `prop_cover_max_counterexample`). -/
theorem coverableBy_subset_of_simPreorder_of_isQuotient {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) (hnc : NoCovered L.toLTS x) (hq : IsQuotient L.toLTS x)
    {p p' p'' : State} (hp'p'' : SimPreorder L.toLTS x p' p'')
    (hp''p : SimStrict L.toLTS x p'' p) :
    CoverableBy L x p p' ⊆ CoverableBy L x p p'' := by
  have hp'p : SimStrict L.toLTS x p' p := simStrict_of_le_of_lt hp'p'' hp''p
  intro ⟨u, α, q⟩ ht
  rcases (mem_coverableBy_iff L x p p' (u, α, q)).mp ht with ⟨hu, hpq, hcov⟩
  dsimp only at hu hpq hcov
  subst hu
  refine (mem_coverableBy_iff L x u p'' (u, α, q)).mpr ⟨rfl, hpq, ?_⟩
  obtain ⟨r', q', hcov'⟩ := (isCovered_iff (saturateStep L u p').toLTS x u α q).mp hcov
  rcases (coveredBy_iff (saturateStep L u p').toLTS x u q r' q' α).mp hcov' with
    ⟨_, hr'q', hpr', hqq', hne⟩
  have hqq'_L : SimPreorder L.toLTS x q q' :=
    (simPreorder_iff_of_crossSimEquiv (saturateStep_state_equiv hp'p.le q)
      (saturateStep_state_equiv hp'p.le q')).mpr hqq'
  have hL''_eqv : ∀ s, CrossSimEquiv L.toLTS (saturateStep L u p'').toLTS x s s :=
    saturateStep_state_equiv hp''p.le
  rcases tauSTr_of_saturateStep_not_left hpr' with hpr'_L | ⟨_, hp'r'_L⟩
  · -- `L.τSTr u r'` holds; so `hr'q'` must be the added transition `(u, τ, p')`.
    rcases (saturateStep_tr_iff L u p' r' q' α).mp hr'q' with hr'q'_L | ⟨hr'u, hατ, hq'p'⟩
    · exfalso
      exact (noCovered_iff L.toLTS x).mp hnc u α q
        ((isCovered_iff L.toLTS x u α q).mpr
          ⟨r', q', (coveredBy_iff L.toLTS x u q r' q' α).mpr
            ⟨hpq, hr'q'_L, hpr'_L, hqq'_L, hne⟩⟩)
    · -- `r' = u`, `α = τ`, `q' = p'`, `q ≠ p'`, `q ⊑_x p' ⊑_x p''`.
      rw [hr'u, hq'p'] at hne
      rw [hq'p'] at hqq'_L
      subst hατ
      have hqp' : q ≠ p' := fun h => hne (Prod.ext rfl h)
      have hqp''_ne : q ≠ p'' := by
        intro h
        subst h
        exact hqp' ((isQuotient_iff L.toLTS x).mp hq q p'
          ((simEquiv_iff L.toLTS x q p').mpr ⟨hqq'_L, hp'p''⟩))
      refine (isCovered_iff (saturateStep L u p'').toLTS x u HasTau.τ q).mpr
        ⟨u, p'', (coveredBy_iff (saturateStep L u p'').toLTS x u q u p'' HasTau.τ).mpr ?_⟩
      refine ⟨(saturateStep_tr_iff L u p'' u q HasTau.τ).mpr (Or.inl hpq),
        (saturateStep_tr_iff L u p'' u p'' HasTau.τ).mpr (Or.inr ⟨rfl, rfl, rfl⟩),
        τSTr.refl,
        (simPreorder_iff_of_crossSimEquiv (hL''_eqv q) (hL''_eqv p'')).mp
          (simPreorder_trans hqq'_L hp'p''),
        fun h => hqp''_ne (Prod.mk.inj h).2⟩
  · -- `L.τSTr p' r'` holds; `hr'q'` must be in `L` (otherwise `r' = u` gives `u ⊑_x p'`).
    have hr'q'_L : L.Tr r' α q' := by
      rcases (saturateStep_tr_iff L u p' r' q' α).mp hr'q' with hL | ⟨rfl, _, _⟩
      · exact hL
      · exfalso
        exact hp'p.not_ge (simPreorder_of_tauSTr hp'r'_L)
    by_cases hα : α = HasTau.τ
    · subst hα
      have hq'r' : SimStrict L.toLTS x q' r' := simStrict_of_tau_tr_of_noInert hni hr'q'_L
      have hr'p' : SimPreorder L.toLTS x r' p' := simPreorder_of_tauSTr hp'r'_L
      have hqp''_lt : SimStrict L.toLTS x q p'' :=
        simStrict_of_lt_of_le (simStrict_of_le_of_lt hqq'_L (simStrict_of_lt_of_le hq'r' hr'p'))
          hp'p''
      have hqp''_ne : q ≠ p'' := fun h => by
        subst h
        exact simStrict_irrefl q hqp''_lt
      refine (isCovered_iff (saturateStep L u p'').toLTS x u HasTau.τ q).mpr
        ⟨u, p'', (coveredBy_iff (saturateStep L u p'').toLTS x u q u p'' HasTau.τ).mpr ?_⟩
      refine ⟨(saturateStep_tr_iff L u p'' u q HasTau.τ).mpr (Or.inl hpq),
        (saturateStep_tr_iff L u p'' u p'' HasTau.τ).mpr (Or.inr ⟨rfl, rfl, rfl⟩),
        τSTr.refl,
        (simPreorder_iff_of_crossSimEquiv (hL''_eqv q) (hL''_eqv p'')).mp hqp''_lt.le,
        fun h => hqp''_ne (Prod.mk.inj h).2⟩
    · have hsTr' : L.toLTS.STr p' α q' := STr.tr hp'r'_L hr'q'_L τSTr.refl
      obtain ⟨q'', hq''_sTr, hq'q''⟩ := simPreorder_sTr hp'p'' hsTr'
      rcases (sTr_ne_tau_iff L.toLTS hα).mp hq''_sTr with ⟨r₁, r₂, hp''r₁, hr₁r₂, hr₂q''⟩
      have hqr₂ : SimPreorder L.toLTS x q r₂ :=
        simPreorder_trans hqq'_L (simPreorder_trans hq'q'' (simPreorder_of_tauSTr hr₂q''))
      have hr₁p : SimStrict L.toLTS x r₁ u :=
        simStrict_of_le_of_lt (simPreorder_of_tauSTr hp''r₁) hp''p
      have hpr₁_ne : u ≠ r₁ := fun h => by
        subst h
        exact simStrict_irrefl u hr₁p
      have hpr₁_L'' : (saturateStep L u p'').toLTS.τSTr u r₁ :=
        Relation.ReflTransGen.head
          ((saturateStep_tr_iff L u p'' u p'' HasTau.τ).mpr (Or.inr ⟨rfl, rfl, rfl⟩))
          (addTransitions_tauSTr_of_left hp''r₁)
      refine (isCovered_iff (saturateStep L u p'').toLTS x u α q).mpr
        ⟨r₁, r₂, (coveredBy_iff (saturateStep L u p'').toLTS x u q r₁ r₂ α).mpr ?_⟩
      exact ⟨(saturateStep_tr_iff L u p'' u q α).mpr (Or.inl hpq),
        (saturateStep_tr_iff L u p'' r₁ r₂ α).mpr (Or.inl hr₁r₂),
        hpr₁_L'',
        (simPreorder_iff_of_crossSimEquiv (hL''_eqv q) (hL''_eqv r₂)).mp hqr₂,
        fun h => hpr₁_ne (Prod.mk.inj h).1⟩

/-- Consequence of repaired Proposition `prop:cover_max` (`main.tex:1144`): on a finite-state
quotient LTS without inert or covered transitions, it suffices to quantify over `MaxSet` of
strictly smaller states `p' ⊏_x p`. -/
theorem mem_coverable_iff_exists_max [Finite State] {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) (hnc : NoCovered L.toLTS x) (hq : IsQuotient L.toLTS x)
    (p : State) (t : State × Label × State) :
    t ∈ Coverable L x p ↔
      ∃ p' ∈ MaxSet L.toLTS x {s | SimStrict L.toLTS x s p}, t ∈ CoverableBy L x p p' := by
  constructor
  · intro ht
    obtain ⟨p', hp'p, hcov⟩ := (mem_coverable_iff L x p t).mp ht
    obtain ⟨p'', hp''_max, hp'p''⟩ :=
      exists_mem_maxSet_of_mem (lts := L.toLTS) (x := x)
        (Set.toFinite {s | SimStrict L.toLTS x s p}) hp'p
    have hp''p : SimStrict L.toLTS x p'' p := ((mem_maxSet_iff L.toLTS x _ p'').mp hp''_max).1
    exact ⟨p'', hp''_max,
      coverableBy_subset_of_simPreorder_of_isQuotient hni hnc hq hp'p'' hp''p hcov⟩
  · rintro ⟨p', hp'_max, hcov⟩
    exact (mem_coverable_iff L x p t).mpr
      ⟨p', ((mem_maxSet_iff L.toLTS x _ p').mp hp'_max).1, hcov⟩

/-- Counterexample showing that Proposition `prop:cover_max` (`main.tex:1149-1151`) fails for both
`x = weakSim` and `x = coupledSim` without `IsQuotient L.toLTS x`: a 3-state LTS `{0, 1, 2}` with
transitions `0 →^a 1` and `0 →^τ 2` has no inert or covered transitions and satisfies
`1 ⊑_x 2 ⊏_x 0`, yet `(0, τ, 2) ∈ CoverableBy(0, τ, 1)` while `(0, τ, 2) ∉ CoverableBy(0, τ, 2)`.
-/
theorem prop_cover_max_counterexample (x : SimKind) :
    ∃ (L : PointedLTS (Fin 3) Bool) (hτ : HasTau Bool),
      let _ := hτ
      L.IsFinite ∧
      NoInert L.toLTS x ∧
      NoCovered L.toLTS x ∧
      ∃ p p' p'' : Fin 3,
        SimPreorder L.toLTS x p' p'' ∧
        SimStrict L.toLTS x p'' p ∧
        ¬ (CoverableBy L x p p' ⊆ CoverableBy L x p p'') := by
  let hτ : HasTau Bool := ⟨false⟩
  let _ : HasTau Bool := hτ
  let L : PointedLTS (Fin 3) Bool :=
    { Tr := fun s α t => (s = 0 ∧ α = true ∧ t = 1) ∨ (s = 0 ∧ α = false ∧ t = 2)
      init := 0 }
  have h12_equiv : SimEquiv L.toLTS x 1 2 := by
    let R : Fin 3 → Fin 3 → Prop := fun a b => (a = 1 ∨ a = 2) ∧ (b = 1 ∨ b = 2)
    have hweak : IsWeakSimulation L.toLTS R := by
      rw [isWeakSimulation_iff]
      intro a b hab α a' htr
      rcases hab with ⟨ha | ha, _⟩ <;> subst ha <;> rcases htr with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;>
        exact absurd h0 (by decide)
    have hsim : IsSim L.toLTS x R := by
      cases x with
      | weakSim => exact (isSim_weakSim_iff L.toLTS R).mpr hweak
      | coupledSim =>
        rw [isSim_coupledSim_iff, isCoupledSimulation_iff]
        exact ⟨hweak, fun a b hab => ⟨b, τSTr.refl, hab.2, hab.1⟩⟩
    exact (simEquiv_iff L.toLTS x 1 2).mpr
      ⟨(simPreorder_iff L.toLTS x 1 2).mpr ⟨R, hsim, Or.inl rfl, Or.inr rfl⟩,
        (simPreorder_iff L.toLTS x 2 1).mpr ⟨R, hsim, Or.inr rfl, Or.inl rfl⟩⟩
  have h20_le : SimPreorder L.toLTS x 2 0 := by
    let R' : Fin 3 → Fin 3 → Prop := fun a b => a = 2 ∧ (b = 0 ∨ b = 2)
    have hweak' : IsWeakSimulation L.toLTS R' := by
      rw [isWeakSimulation_iff]
      intro a b hab α a' htr
      rcases hab with ⟨rfl, _⟩
      rcases htr with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> exact absurd h0 (by decide)
    have hsim' : IsSim L.toLTS x R' := by
      cases x with
      | weakSim => exact (isSim_weakSim_iff L.toLTS R').mpr hweak'
      | coupledSim =>
        rw [isSim_coupledSim_iff, isCoupledSimulation_iff]
        refine ⟨hweak', fun a b hab => ?_⟩
        rcases hab with ⟨rfl, rfl | rfl⟩
        · exact ⟨2, Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl, rfl⟩), rfl, Or.inr rfl⟩
        · exact ⟨2, τSTr.refl, rfl, Or.inr rfl⟩
    exact (simPreorder_iff L.toLTS x 2 0).mpr ⟨R', hsim', rfl, Or.inl rfl⟩
  have h02_not : ¬ SimPreorder L.toLTS x 0 2 := by
    intro h02
    obtain ⟨q, hq, _⟩ := (isSim_simPreorder L.toLTS x).isWeakSimulation.step h02
      (Or.inl ⟨rfl, rfl, rfl⟩ : L.Tr 0 true 1)
    rcases (sTr_ne_tau_iff L.toLTS (by decide : true ≠ HasTau.τ)).mp hq with
      ⟨r₁, r₂, h2r₁, hr₁r₂, _⟩
    have h2eq : r₁ = 2 := by
      rcases Relation.ReflTransGen.cases_head h2r₁ with rfl | ⟨_, hstep, _⟩
      · rfl
      · rcases hstep with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> exact absurd h0 (by decide)
    subst h2eq
    rcases hr₁r₂ with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> exact absurd h0 (by decide)
  have h20_lt : SimStrict L.toLTS x 2 0 := (simStrict_iff L.toLTS x 2 0).mpr ⟨h20_le, h02_not⟩
  have hni : NoInert L.toLTS x := by
    rw [noInert_iff]
    intro a b hin
    rcases (isInert_iff L.toLTS x a b).mp hin with ⟨htr, heqv⟩
    rcases htr with ⟨_, hα, _⟩ | ⟨rfl, _, rfl⟩
    · exact absurd hα (by decide)
    · exact h02_not heqv.le
  have hnc : NoCovered L.toLTS x := by
    rw [noCovered_iff]
    intro a α b hcov
    obtain ⟨a', b', hcov'⟩ := (isCovered_iff L.toLTS x a α b).mp hcov
    rcases (coveredBy_iff L.toLTS x a b a' b' α).mp hcov' with ⟨hab, ha'b', _, _, hne⟩
    rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases ha'b' with ⟨rfl, _, rfl⟩ | ⟨_, hα, _⟩
      · exact hne rfl
      · exact absurd hα (by decide)
    · rcases ha'b' with ⟨_, hα, _⟩ | ⟨rfl, _, rfl⟩
      · exact absurd hα (by decide)
      · exact hne rfl
  refine ⟨L, hτ, ⟨inferInstance, Set.toFinite _⟩, hni, hnc, 0, 1, 2, h12_equiv.le, h20_lt, ?_⟩
  intro hsub
  have h10_le : SimPreorder L.toLTS x 1 0 := simPreorder_trans h12_equiv.le h20_le
  have hmem1 : (0, HasTau.τ, 2) ∈ CoverableBy L x 0 1 := by
    refine (mem_coverableBy_iff L x 0 1 (0, HasTau.τ, 2)).mpr
      ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩, ?_⟩
    refine (isCovered_iff (saturateStep L 0 1).toLTS x 0 HasTau.τ 2).mpr
      ⟨0, 1, (coveredBy_iff (saturateStep L 0 1).toLTS x 0 2 0 1 HasTau.τ).mpr ?_⟩
    exact ⟨(saturateStep_tr_iff L 0 1 0 2 HasTau.τ).mpr (Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)),
      (saturateStep_tr_iff L 0 1 0 1 HasTau.τ).mpr (Or.inr ⟨rfl, rfl, rfl⟩),
      τSTr.refl,
      (simPreorder_iff_of_crossSimEquiv (saturateStep_state_equiv h10_le 2)
        (saturateStep_state_equiv h10_le 1)).mp h12_equiv.ge,
      by decide⟩
  have hmem2 := hsub hmem1
  have hcov2 := ((mem_coverableBy_iff L x 0 2 (0, HasTau.τ, 2)).mp hmem2).2.2
  have hsame : saturateStep L 0 2 = L := by
    ext a α b
    · rw [saturateStep_tr_iff]
      constructor
      · rintro (h | ⟨rfl, rfl, rfl⟩)
        · exact h
        · exact Or.inr ⟨rfl, rfl, rfl⟩
      · exact Or.inl
    · exact congrArg Fin.val (saturateStep_init L 0 2)
  rw [hsame] at hcov2
  exact (noCovered_iff L.toLTS x).mp hnc 0 HasTau.τ 2 hcov2

end Covers

/-! ### Lemma `lem:desaturate_new` -/

section DesaturateNew

variable {State : Type u} {Label : Type v} [HasTau Label]

theorem desaturateStep_sTr_of_right {L : PointedLTS State Label} {x : SimKind} {p q a b : State}
    {α : Label} (hcan : CanDesaturate L x p q) (h : (desaturateStep L p q).toLTS.STr a α b) :
    L.toLTS.STr a α b := by
  have htr_lift : ∀ {u v : State} {β : Label},
      (desaturateStep L p q).Tr u β v → L.toLTS.STr u β v := by
    intro u v β htr
    rcases ((desaturateStep_tr_iff L p q).mp htr).1 with hL | ⟨rfl, hqv⟩
    · exact STr.single hL
    · exact STr.tr (Relation.ReflTransGen.single ((canDesaturate_iff L x u q).mp hcan).1) hqv
        τSTr.refl
  have hτ_lift : ∀ {u v : State},
      (desaturateStep L p q).toLTS.τSTr u v → L.toLTS.τSTr u v := by
    intro u v hτ
    induction hτ with
    | refl => exact τSTr.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.trans ih ((sTr_tau_iff L.toLTS).mp (htr_lift hstep))
  cases h with
  | refl => exact STr.refl
  | tr h₁ htr h₂ =>
    exact sTr_comp_tau_left (hτ_lift h₁) (sTr_comp_tau_right (htr_lift htr) (hτ_lift h₂))

theorem DesaturateSteps.sTr_of_right {L Lbar : PointedLTS State Label} {x : SimKind}
    (hsteps : DesaturateSteps x L Lbar) {a b : State} {α : Label} (h : Lbar.toLTS.STr a α b) :
    L.toLTS.STr a α b := by
  rw [desaturateSteps_iff] at hsteps
  induction hsteps with
  | refl => exact h
  | tail _ hstep ih =>
    rcases (desaturateRel_iff x _ _).mp hstep with ⟨_, _, _, hcan, rfl⟩
    exact ih (desaturateStep_sTr_of_right hcan h)

theorem DesaturateSteps.tauSTr_of_right {L Lbar : PointedLTS State Label} {x : SimKind}
    (hsteps : DesaturateSteps x L Lbar) {a b : State} (h : Lbar.toLTS.τSTr a b) :
    L.toLTS.τSTr a b :=
  (sTr_tau_iff L.toLTS).mp (hsteps.sTr_of_right ((sTr_tau_iff _).mpr h))

/-- Lemma `lem:desaturate_new` (`main.tex:1060-1062`): every transition newly created by a sequence
of `τ`-desaturation steps from an inert-free LTS `L` comes from a `τ`-transition `p →^τ p'` of `L`
(`p' ≠ p`) with `p' ⇒^α q` in `L` that is no longer present in `Lbar`. -/
theorem desaturate_new_tr {L Lbar : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) (hsteps : DesaturateSteps x L Lbar)
    {p q : State} {α : Label} (hLbar : Lbar.Tr p α q) (hnotL : ¬ L.Tr p α q) :
    ∃ p' : State, p' ≠ p ∧ L.Tr p HasTau.τ p' ∧ L.toLTS.STr p' α q ∧ ¬ Lbar.Tr p HasTau.τ p' := by
  rw [desaturateSteps_iff] at hsteps
  induction hsteps generalizing p q α with
  | refl => exact absurd hLbar hnotL
  | @tail Lhat Lbar' hprev hstep ih =>
    have hprev' : DesaturateSteps x L Lhat := (desaturateSteps_iff x L Lhat).mpr hprev
    rcases (desaturateRel_iff x Lbar' Lhat).mp hstep with ⟨hniHat, u, v, hcan, rfl⟩
    have hprops := hprev'.props
    -- Helper: given `Lhat.Tr p τ v` (when `p = u`) and `L.STr v α q`, find `p'' ≠ p` with
    -- `L.Tr p τ p''`, `L.STr p'' α q`, and `¬ (desaturateStep Lhat p v).Tr p τ p''`.
    have resolve_uv : p = u → L.toLTS.STr v α q →
        ∃ p' : State, p' ≠ p ∧ L.Tr p HasTau.τ p' ∧ L.toLTS.STr p' α q ∧
          ¬ (desaturateStep Lhat u v).Tr p HasTau.τ p' := by
      intro hpu hvαq
      subst hpu
      by_cases hLpv : L.Tr p HasTau.τ v
      · refine ⟨v, fun hvp => ?_, hLpv, hvαq, ?_⟩
        · subst hvp
          exact (noInert_iff L.toLTS x).mp hni v v
            ((isInert_iff L.toLTS x v v).mpr ⟨hLpv, simEquiv_refl L.toLTS x v⟩)
        · rw [desaturateStep_tr_iff]
          rintro ⟨_, hne⟩
          exact hne rfl
      · obtain ⟨p'', hp''p, hLpp'', hLp''v, hnotHat⟩ :=
          ih ((canDesaturate_iff Lhat x p v).mp hcan).1 hLpv
        have hp''v_τ : L.toLTS.τSTr p'' v := (sTr_tau_iff L.toLTS).mp hLp''v
        refine ⟨p'', hp''p, hLpp'', sTr_comp_tau_left hp''v_τ hvαq, ?_⟩
        rw [desaturateStep_tr_iff]
        rintro ⟨hHat | ⟨_, hvp''⟩, _⟩
        · exact hnotHat hHat
        · have hstHat : SimStrict Lhat.toLTS x p'' v :=
            simStrict_of_tau_tr_of_noInert hniHat hvp''
          have hstL : SimStrict L.toLTS x p'' v := by
            rw [simStrict_iff] at hstHat ⊢
            exact ⟨(simPreorder_iff_of_crossSimEquiv (hprops.2.1 p'') (hprops.2.1 v)).mpr hstHat.1,
              fun h => hstHat.2
                ((simPreorder_iff_of_crossSimEquiv (hprops.2.1 v) (hprops.2.1 p'')).mp h)⟩
          exact hstL.not_ge (simPreorder_of_tauSTr hp''v_τ)
    rcases ((desaturateStep_tr_iff Lhat u v).mp hLbar).1 with hHat | ⟨hpu, hvαq⟩
    · obtain ⟨p', hp'p, hLpp', hLp'αq, hnotHat⟩ := ih hHat hnotL
      by_cases hbar : (desaturateStep Lhat u v).Tr p HasTau.τ p'
      · rcases ((desaturateStep_tr_iff Lhat u v).mp hbar).1 with hH | ⟨hpu, hvp'⟩
        · exact absurd hH hnotHat
        · have hLvp' : L.toLTS.τSTr v p' :=
            hprev'.tauSTr_of_right (Relation.ReflTransGen.single hvp')
          exact resolve_uv hpu (sTr_comp_tau_left hLvp' hLp'αq)
      · exact ⟨p', hp'p, hLpp', hLp'αq, hbar⟩
    · exact resolve_uv hpu (hprev'.sTr_of_right (STr.single hvαq))

end DesaturateNew

/-! ### Minimal-Cover Saturation (`saturateWithCovers`) -/

section SaturateWithCovers

variable {State : Type u} {Label : Type v} [HasTau Label]

/-- Parametric `L₆` and `L₇` given any choice of covers `X` on a reduced LTS `M`. -/
def saturateWithCovers (M : PointedLTS State Label)
    (X : State → Set (State × Label × State)) : PointedLTS State Label :=
  M.addTransitions (⋃ p, X p)

omit [HasTau Label] in
@[simp]
theorem saturateWithCovers_init (M : PointedLTS State Label)
    (X : State → Set (State × Label × State)) :
    (saturateWithCovers M X).init = M.init :=
  M.addTransitions_init _

/-- For any finite reduced LTS `M` and family of minimal covers `X p`, adding `⋃ p, X p` preserves
per-state `≡_x`, `NoInert`, `IsQuotient`, `IsFinite`, and yields an exact disjoint partition of
the transitions of `removeAllCovered (saturateWithCovers M X) x`. -/
theorem saturateWithCovers_state_equiv {M : PointedLTS State Label} {x : SimKind}
    {X : State → Set (State × Label × State)}
    (hX : ∀ p, IsMinimalCover M x p (X p)) (s : State) :
    CrossSimEquiv M.toLTS (saturateWithCovers M X).toLTS x s s :=
  addTauTransitions_state_equiv
    (fun t ht => by
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp ht
      rcases (hX p).1.1 t hp with ⟨ht1, ht2, hst⟩
      rw [ht1]
      exact ⟨ht2, hst.le⟩) s

theorem saturateWithCovers_noInert {M : PointedLTS State Label} {x : SimKind}
    (hni : NoInert M.toLTS x) {X : State → Set (State × Label × State)}
    (hX : ∀ p, IsMinimalCover M x p (X p)) :
    NoInert (saturateWithCovers M X).toLTS x :=
  addTauTransitions_noInert hni fun t ht => by
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp ht
    rcases (hX p).1.1 t hp with ⟨ht1, ht2, hst⟩
    rw [ht1]
    exact ⟨ht2, hst⟩

theorem saturateWithCovers_isQuotient {M : PointedLTS State Label} {x : SimKind}
    (hq : IsQuotient M.toLTS x) {X : State → Set (State × Label × State)}
    (hX : ∀ p, IsMinimalCover M x p (X p)) :
    IsQuotient (saturateWithCovers M X).toLTS x :=
  addTauTransitions_isQuotient hq fun t ht => by
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp ht
    rcases (hX p).1.1 t hp with ⟨ht1, ht2, hst⟩
    rw [ht1]
    exact ⟨ht2, hst.le⟩

theorem saturateWithCovers_isFinite [Finite State] {M : PointedLTS State Label} {x : SimKind}
    (hM : M.IsFinite) {X : State → Set (State × Label × State)}
    (hX : ∀ p, IsMinimalCover M x p (X p)) :
    (saturateWithCovers M X).IsFinite :=
  addTauTransitions_isFinite hM (Set.finite_iUnion fun p => (hX p).2.1)

/-- No transition in a minimal cover `X p` is already a transition of a reduced LTS `M`. -/
theorem not_tr_of_mem_isMinimalCover {M : PointedLTS State Label} {x : SimKind}
    (hnc : NoCovered M.toLTS x) {p : State} {X : Set (State × Label × State)}
    (hX : IsMinimalCover M x p X) {t : State × Label × State} (ht : t ∈ X) :
    ¬ M.Tr t.1 t.2.1 t.2.2 := by
  intro htr
  rcases hX.1.1 t ht with ⟨ht1, ht2, _⟩
  have hsame : saturateStep M p t.2.2 = M := by
    ext a α b
    · rw [saturateStep_tr_iff]
      constructor
      · rintro (h | ⟨rfl, rfl, rfl⟩)
        · exact h
        · simpa [ht1, ht2] using htr
      · exact Or.inl
    · exact saturateStep_init M p t.2.2
  have hempty : CoverableBy M x p t.2.2 = ∅ := by
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hu
    have hcov := ((mem_coverableBy_iff M x p t.2.2 u).mp hu).2.2
    rw [hsame] at hcov
    exact (noCovered_iff M.toLTS x).mp hnc p u.2.1 u.2.2 hcov
  have hcov' : IsCover M x p (X \ {t}) := by
    refine ⟨fun u hu => hX.1.1 u hu.1, fun y hy => ?_⟩
    obtain ⟨u, huX, hyu⟩ := Set.mem_iUnion₂.mp (hX.1.2 hy)
    by_cases hut : u = t
    · subst hut
      rw [hempty] at hyu
      exact False.elim hyu
    · exact Set.mem_iUnion₂.mpr ⟨u, ⟨huX, hut⟩, hyu⟩
  have hle := hX.2.2 (X \ {t}) hcov' hX.2.1.sdiff
  have hlt : (X \ {t}).ncard < X.ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem ht]
    have hpos : 0 < X.ncard := (Set.ncard_pos hX.2.1).mpr ⟨t, ht⟩
    omega
  omega

/-- On a reduced LTS `M` saturated by minimal covers `X`, a transition of `M` is covered in
`saturateWithCovers M X` iff it belongs to `Coverable M x p`. -/
theorem isCovered_saturateWithCovers_of_tr_iff {M : PointedLTS State Label} {x : SimKind}
    (hM : IsReduced M x) {X : State → Set (State × Label × State)}
    (hX : ∀ p, IsMinimalCover M x p (X p)) {p q : State} {α : Label} (htr : M.Tr p α q) :
    IsCovered (saturateWithCovers M X).toLTS x p α q ↔ (p, α, q) ∈ Coverable M x p := by
  let M₆ := saturateWithCovers M X
  have hM₆_eqv : ∀ s, CrossSimEquiv M.toLTS M₆.toLTS x s s := saturateWithCovers_state_equiv hX
  have hni₆ : NoInert M₆.toLTS x := saturateWithCovers_noInert hM.noInert hX
  constructor
  · intro hcov
    obtain ⟨r', q', hcov'⟩ := (isCovered_iff M₆.toLTS x p α q).mp hcov
    rcases (coveredBy_iff M₆.toLTS x p q r' q' α).mp hcov' with ⟨_, hr'q', hpr', hqq', hne⟩
    have hqq'_M : SimPreorder M.toLTS x q q' :=
      (simPreorder_iff_of_crossSimEquiv (hM₆_eqv q) (hM₆_eqv q')).mpr hqq'
    by_cases hpr_eq : p = r'
    · subst hpr_eq
      rcases (PointedLTS.addTransitions_tr_iff M _).mp hr'q' with htrM | hmem
      · exfalso
        exact (noCovered_iff M.toLTS x).mp hM.noCovered p α q
          ((isCovered_iff M.toLTS x p α q).mpr
            ⟨p, q', (coveredBy_iff M.toLTS x p q p q' α).mpr
              ⟨htr, htrM, τSTr.refl, hqq'_M, hne⟩⟩)
      · obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hmem
        rcases (hX u).1.1 (p, α, q') hu with ⟨hpu, hα, hq'u⟩
        dsimp only at hpu hα hq'u
        subst hpu; subst hα
        refine (mem_coverable_iff M x p (p, HasTau.τ, q)).mpr ⟨q', hq'u, ?_⟩
        refine (mem_coverableBy_iff M x p q' (p, HasTau.τ, q)).mpr ⟨rfl, htr, ?_⟩
        refine (isCovered_iff (saturateStep M p q').toLTS x p HasTau.τ q).mpr
          ⟨p, q', (coveredBy_iff (saturateStep M p q').toLTS x p q p q' HasTau.τ).mpr ?_⟩
        exact ⟨(saturateStep_tr_iff M p q' p q HasTau.τ).mpr (Or.inl htr),
          (saturateStep_tr_iff M p q' p q' HasTau.τ).mpr (Or.inr ⟨rfl, rfl, rfl⟩),
          τSTr.refl,
          (simPreorder_iff_of_crossSimEquiv (saturateStep_state_equiv hq'u.le q)
            (saturateStep_state_equiv hq'u.le q')).mp hqq'_M,
          hne⟩
    · -- `p ≠ r'`, so extract the first `τ`-step `p →^τ p₁ ⇒^τ r'` in `M₆`.
      rcases Relation.ReflTransGen.cases_head hpr' with rfl | ⟨p₁, hpp₁, hp₁r'⟩
      · exact absurd rfl hpr_eq
      · have hp₁p : SimStrict M.toLTS x p₁ p := by
          have hst := simStrict_of_tau_tr_of_noInert hni₆ hpp₁
          rw [simStrict_iff] at hst ⊢
          exact ⟨(simPreorder_iff_of_crossSimEquiv (hM₆_eqv p₁) (hM₆_eqv p)).mpr hst.1,
            fun h => hst.2 ((simPreorder_iff_of_crossSimEquiv (hM₆_eqv p) (hM₆_eqv p₁)).mp h)⟩
        have hM₆_sTr : M₆.toLTS.STr p₁ α q' := STr.tr hp₁r' hr'q' τSTr.refl
        -- Transfer `M₆.STr p₁ α q'` to `M.STr p₁ α q''` with `q' ⊑_x q''`.
        obtain ⟨q'', hq''_sTr, hq'q''⟩ :
            ∃ q'', M.toLTS.STr p₁ α q'' ∧ SimPreorder M.toLTS x q' q'' := by
          have hpre : SimPreorder (disjointUnion M.toLTS M₆.toLTS) x (.inr p₁) (.inl p₁) :=
            ((crossSimEquiv_iff M.toLTS M₆.toLTS x p₁ p₁).mp (hM₆_eqv p₁)).ge
          have hs : (disjointUnion M.toLTS M₆.toLTS).STr (.inr p₁) α (.inr q') :=
            disjointUnion_sTr_inr_iff.mpr ⟨q', rfl, hM₆_sTr⟩
          obtain ⟨w, hw, hq'w⟩ := simPreorder_sTr hpre hs
          obtain ⟨q'', rfl, hq''_sTr⟩ := disjointUnion_sTr_inl_iff.mp hw
          have hq'q'' : SimPreorder M.toLTS x q' q'' := by
            have h1 := ((crossSimEquiv_iff M.toLTS M₆.toLTS x q' q').mp (hM₆_eqv q')).le
            exact simPreorder_disjointUnion_inl_iff.mp (simPreorder_trans h1 hq'w)
          exact ⟨q'', hq''_sTr, hq'q''⟩
        refine (mem_coverable_iff M x p (p, α, q)).mpr ⟨p₁, hp₁p, ?_⟩
        refine (mem_coverableBy_iff M x p p₁ (p, α, q)).mpr ⟨rfl, htr, ?_⟩
        by_cases hα : α = HasTau.τ
        · subst hα
          have hq'p₁ : SimStrict M.toLTS x q' p₁ := by
            have hq'r' : SimStrict M₆.toLTS x q' r' := simStrict_of_tau_tr_of_noInert hni₆ hr'q'
            have hr'p₁ : SimPreorder M₆.toLTS x r' p₁ := simPreorder_of_tauSTr hp₁r'
            have hst := simStrict_of_lt_of_le hq'r' hr'p₁
            rw [simStrict_iff] at hst ⊢
            exact ⟨(simPreorder_iff_of_crossSimEquiv (hM₆_eqv q') (hM₆_eqv p₁)).mpr hst.1,
              fun h => hst.2 ((simPreorder_iff_of_crossSimEquiv (hM₆_eqv p₁) (hM₆_eqv q')).mp h)⟩
          have hqp₁ : SimStrict M.toLTS x q p₁ := simStrict_of_le_of_lt hqq'_M hq'p₁
          have hqp₁_ne : q ≠ p₁ := fun h => by
            subst h
            exact simStrict_irrefl q hqp₁
          refine (isCovered_iff (saturateStep M p p₁).toLTS x p HasTau.τ q).mpr
            ⟨p, p₁, (coveredBy_iff (saturateStep M p p₁).toLTS x p q p p₁ HasTau.τ).mpr ?_⟩
          exact ⟨(saturateStep_tr_iff M p p₁ p q HasTau.τ).mpr (Or.inl htr),
            (saturateStep_tr_iff M p p₁ p p₁ HasTau.τ).mpr (Or.inr ⟨rfl, rfl, rfl⟩),
            τSTr.refl,
            (simPreorder_iff_of_crossSimEquiv (saturateStep_state_equiv hp₁p.le q)
              (saturateStep_state_equiv hp₁p.le p₁)).mp hqp₁.le,
            fun h => hqp₁_ne (Prod.mk.inj h).2⟩
        · rcases (sTr_ne_tau_iff M.toLTS hα).mp hq''_sTr with ⟨r₁, r₂, hp₁r₁, hr₁r₂, hr₂q''⟩
          have hqr₂ : SimPreorder M.toLTS x q r₂ :=
            simPreorder_trans hqq'_M (simPreorder_trans hq'q'' (simPreorder_of_tauSTr hr₂q''))
          have hr₁p : SimStrict M.toLTS x r₁ p :=
            simStrict_of_le_of_lt (simPreorder_of_tauSTr hp₁r₁) hp₁p
          have hpr₁_ne : p ≠ r₁ := fun h => by
            subst h
            exact simStrict_irrefl p hr₁p
          have hpr₁_step : (saturateStep M p p₁).toLTS.τSTr p r₁ :=
            Relation.ReflTransGen.head
              ((saturateStep_tr_iff M p p₁ p p₁ HasTau.τ).mpr (Or.inr ⟨rfl, rfl, rfl⟩))
              (addTransitions_tauSTr_of_left hp₁r₁)
          refine (isCovered_iff (saturateStep M p p₁).toLTS x p α q).mpr
            ⟨r₁, r₂, (coveredBy_iff (saturateStep M p p₁).toLTS x p q r₁ r₂ α).mpr ?_⟩
          exact ⟨(saturateStep_tr_iff M p p₁ p q α).mpr (Or.inl htr),
            (saturateStep_tr_iff M p p₁ r₁ r₂ α).mpr (Or.inl hr₁r₂),
            hpr₁_step,
            (simPreorder_iff_of_crossSimEquiv (saturateStep_state_equiv hp₁p.le q)
              (saturateStep_state_equiv hp₁p.le r₂)).mp hqr₂,
            fun h => hpr₁_ne (Prod.mk.inj h).1⟩
  · intro hmem
    obtain ⟨t, htX, htcov⟩ := Set.mem_iUnion₂.mp ((hX p).1.2 hmem)
    rcases (hX p).1.1 t htX with ⟨ht1, ht2, hp'p⟩
    have hcov_step := ((mem_coverableBy_iff M x p t.2.2 (p, α, q)).mp htcov).2.2
    obtain ⟨r', q', hcov'⟩ := (isCovered_iff (saturateStep M p t.2.2).toLTS x p α q).mp hcov_step
    rcases (coveredBy_iff (saturateStep M p t.2.2).toLTS x p q r' q' α).mp hcov' with
      ⟨_, hr'q', hpr', hqq', hne⟩
    have lift_tr : ∀ {a b : State} {β : Label},
        (saturateStep M p t.2.2).Tr a β b → M₆.Tr a β b := by
      intro a b β h
      rcases (saturateStep_tr_iff M p t.2.2 a b β).mp h with hM' | ⟨ha, hβ, hb⟩
      · exact (PointedLTS.addTransitions_tr_iff M _).mpr (Or.inl hM')
      · refine (PointedLTS.addTransitions_tr_iff M _).mpr (Or.inr (Set.mem_iUnion.mpr ⟨p, ?_⟩))
        have heq : (a, β, b) = t :=
          Prod.ext (ha.trans ht1.symm) (Prod.ext (hβ.trans ht2.symm) hb)
        rw [heq]
        exact htX
    have lift_τ : ∀ {a b : State},
        (saturateStep M p t.2.2).toLTS.τSTr a b → M₆.toLTS.τSTr a b := by
      intro a b h
      induction h with
      | refl => exact τSTr.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (lift_tr hstep)
    have hqq'_M : SimPreorder M.toLTS x q q' :=
      (simPreorder_iff_of_crossSimEquiv (saturateStep_state_equiv hp'p.le q)
        (saturateStep_state_equiv hp'p.le q')).mpr hqq'
    refine (isCovered_iff M₆.toLTS x p α q).mpr
      ⟨r', q', (coveredBy_iff M₆.toLTS x p q r' q' α).mpr ?_⟩
    exact ⟨(PointedLTS.addTransitions_tr_iff M _).mpr (Or.inl htr),
      lift_tr hr'q', lift_τ hpr',
      (simPreorder_iff_of_crossSimEquiv (hM₆_eqv q) (hM₆_eqv q')).mp hqq'_M, hne⟩

/-- On a reduced LTS `M` saturated by minimal covers `X`, no transition in `X p` is covered in
`saturateWithCovers M X`. -/
theorem not_isCovered_saturateWithCovers_of_mem_cover {M : PointedLTS State Label} {x : SimKind}
    (hM : IsReduced M x) {X : State → Set (State × Label × State)}
    (hX : ∀ p, IsMinimalCover M x p (X p)) {p : State} {t : State × Label × State} (ht : t ∈ X p) :
    ¬ IsCovered (saturateWithCovers M X).toLTS x t.1 t.2.1 t.2.2 := by
  let M₆ := saturateWithCovers M X
  have hM₆_eqv : ∀ s, CrossSimEquiv M.toLTS M₆.toLTS x s s := saturateWithCovers_state_equiv hX
  have hni₆ : NoInert M₆.toLTS x := saturateWithCovers_noInert hM.noInert hX
  rcases (hX p).1.1 t ht with ⟨ht1, ht2, hp'p⟩
  intro hcov
  -- Extract a state `w` with `M₆.Tr p τ w`, `t.2.2 ⊑_x w ⊏_x p`, and `w ≠ t.2.2`.
  have hex_w : ∃ w : State, M₆.Tr p HasTau.τ w ∧ SimPreorder M.toLTS x t.2.2 w ∧
      SimStrict M.toLTS x w p ∧ w ≠ t.2.2 := by
    rw [ht1, ht2] at hcov
    obtain ⟨r', q', hcov'⟩ := (isCovered_iff M₆.toLTS x p HasTau.τ t.2.2).mp hcov
    rcases (coveredBy_iff M₆.toLTS x p t.2.2 r' q' HasTau.τ).mp hcov' with
      ⟨_, hr'q', hpr', htq', hne⟩
    have htq'_M : SimPreorder M.toLTS x t.2.2 q' :=
      (simPreorder_iff_of_crossSimEquiv (hM₆_eqv t.2.2) (hM₆_eqv q')).mpr htq'
    by_cases hpr_eq : p = r'
    · subst hpr_eq
      have hq'p : SimStrict M.toLTS x q' p := by
        have hst := simStrict_of_tau_tr_of_noInert hni₆ hr'q'
        rw [simStrict_iff] at hst ⊢
        exact ⟨(simPreorder_iff_of_crossSimEquiv (hM₆_eqv q') (hM₆_eqv p)).mpr hst.1,
          fun h => hst.2 ((simPreorder_iff_of_crossSimEquiv (hM₆_eqv p) (hM₆_eqv q')).mp h)⟩
      exact ⟨q', hr'q', htq'_M, hq'p, fun h => hne (Prod.ext rfl h.symm)⟩
    · rcases Relation.ReflTransGen.cases_head hpr' with rfl | ⟨p₁, hpp₁, hp₁r'⟩
      · exact absurd rfl hpr_eq
      · have hp₁p : SimStrict M.toLTS x p₁ p := by
          have hst := simStrict_of_tau_tr_of_noInert hni₆ hpp₁
          rw [simStrict_iff] at hst ⊢
          exact ⟨(simPreorder_iff_of_crossSimEquiv (hM₆_eqv p₁) (hM₆_eqv p)).mpr hst.1,
            fun h => hst.2 ((simPreorder_iff_of_crossSimEquiv (hM₆_eqv p) (hM₆_eqv p₁)).mp h)⟩
        have hq'p₁ : SimStrict M.toLTS x q' p₁ := by
          have hst := simStrict_of_lt_of_le (simStrict_of_tau_tr_of_noInert hni₆ hr'q')
            (simPreorder_of_tauSTr hp₁r')
          rw [simStrict_iff] at hst ⊢
          exact ⟨(simPreorder_iff_of_crossSimEquiv (hM₆_eqv q') (hM₆_eqv p₁)).mpr hst.1,
            fun h => hst.2 ((simPreorder_iff_of_crossSimEquiv (hM₆_eqv p₁) (hM₆_eqv q')).mp h)⟩
        have htp₁ : SimStrict M.toLTS x t.2.2 p₁ := simStrict_of_le_of_lt htq'_M hq'p₁
        exact ⟨p₁, hpp₁, htp₁.le, hp₁p, fun h => by
          rw [h] at htp₁
          exact simStrict_irrefl t.2.2 htp₁⟩
  obtain ⟨w, hM₆pw, htw, hwp, hwne⟩ := hex_w
  -- By repaired Proposition `prop:cover_max`, `CoverableBy M x p t.2.2 ⊆ CoverableBy M x p w`.
  have hsub : CoverableBy M x p t.2.2 ⊆ CoverableBy M x p w :=
    coverableBy_subset_of_simPreorder_of_isQuotient hM.noInert hM.noCovered hM.isQuotient htw hwp
  -- In either case (`M.Tr p τ w` or `(p, τ, w) ∈ X p`), `X p \ {t}` is still a cover of `p`!
  have hcov' : IsCover M x p (X p \ {t}) := by
    refine ⟨fun u hu => (hX p).1.1 u hu.1, fun y hy => ?_⟩
    obtain ⟨u, huX, hyu⟩ := Set.mem_iUnion₂.mp ((hX p).1.2 hy)
    by_cases hut : u = t
    · subst hut
      have hyw : y ∈ CoverableBy M x p w := hsub hyu
      rcases (PointedLTS.addTransitions_tr_iff M _).mp hM₆pw with hMpw | hmem
      · exfalso
        have hsame : saturateStep M p w = M := by
          ext a α b
          · rw [saturateStep_tr_iff]
            constructor
            · rintro (h | ⟨rfl, rfl, rfl⟩)
              · exact h
              · exact hMpw
            · exact Or.inl
          · exact saturateStep_init M p w
        have hcovw := ((mem_coverableBy_iff M x p w y).mp hyw).2.2
        rw [hsame] at hcovw
        exact (noCovered_iff M.toLTS x).mp hM.noCovered p y.2.1 y.2.2 hcovw
      · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hmem
        have hrp : r = p := ((hX r).1.1 (p, HasTau.τ, w) hr).1.symm
        subst hrp
        have hne_tw : (r, HasTau.τ, w) ≠ u := fun h => hwne (congrArg (fun z => z.2.2) h)
        exact Set.mem_iUnion₂.mpr ⟨(r, HasTau.τ, w), ⟨hr, hne_tw⟩, hyw⟩
    · exact Set.mem_iUnion₂.mpr ⟨u, ⟨huX, hut⟩, hyu⟩
  have hle := (hX p).2.2 (X p \ {t}) hcov' (hX p).2.1.sdiff
  have hlt : (X p \ {t}).ncard < (X p).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem ht]
    have hpos : 0 < (X p).ncard := (Set.ncard_pos (hX p).2.1).mpr ⟨t, ht⟩
    omega
  omega

/-- Exact transition characterization of `removeAllCovered (saturateWithCovers M X) x` for any
reduced LTS `M` and family of minimal covers `X`. -/
theorem removeAllCovered_saturateWithCovers_tr_iff {M : PointedLTS State Label} {x : SimKind}
    (hM : IsReduced M x) {X : State → Set (State × Label × State)}
    (hX : ∀ p, IsMinimalCover M x p (X p)) (p q : State) (α : Label) :
    (removeAllCovered (saturateWithCovers M X) x).Tr p α q ↔
      (M.Tr p α q ∧ (p, α, q) ∉ Coverable M x p) ∨ (p, α, q) ∈ X p := by
  rw [removeAllCovered_tr_iff, saturateWithCovers, PointedLTS.addTransitions_tr_iff]
  constructor
  · rintro ⟨hMtr | hXmem, hnotcov⟩
    · exact Or.inl ⟨hMtr, fun hmem =>
        hnotcov ((isCovered_saturateWithCovers_of_tr_iff hM hX hMtr).mpr hmem)⟩
    · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hXmem
      have hrp : r = p := ((hX r).1.1 (p, α, q) hr).1.symm
      subst hrp
      exact Or.inr hr
  · rintro (⟨hMtr, hnotcov⟩ | hmem)
    · exact ⟨Or.inl hMtr, fun hcov =>
        hnotcov ((isCovered_saturateWithCovers_of_tr_iff hM hX hMtr).mp hcov)⟩
    · exact ⟨Or.inr (Set.mem_iUnion.mpr ⟨p, hmem⟩),
        not_isCovered_saturateWithCovers_of_mem_cover hM hX hmem⟩

end SaturateWithCovers

end

end Papers.arxiv_2606_21450
