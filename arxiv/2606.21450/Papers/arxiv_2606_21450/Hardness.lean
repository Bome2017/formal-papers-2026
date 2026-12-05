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

public import Papers.arxiv_2606_21450.ComplexityDefs
public import Papers.arxiv_2606_21450.Minimality
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# NP-Hardness of Simulation Minimisation (Theorem `minhard`)

This module completes the proof of Theorem `minhard` (`main.tex:1162, 1405-1516`) of *Minimal and
Canonical Quotients for Simulation Equivalences* by Eduardo Costa Martins and Tim A. C. Willemse:
minimisation with respect to weak simulation equivalence (`SimKind.weakSim`) and coupled simulation
equivalence (`SimKind.coupledSim`) is `NP`-hard.

## Main results

* `Papers.arxiv_2606_21450.minLTS_conditions_and_minCover`: Conditions 1–5 and minimal cover
  extraction on any minimal LTS equivalent to the Set Cover reduction gadget
  (`main.tex:1449-1516`).
* `Papers.arxiv_2606_21450.mem_setCover_iff_mem_minimisationProblem`: exact membership
  equivalence for the reduction `setCoverToMinLTS x`.
* `Papers.arxiv_2606_21450.polyTimeReducible_setCover_minimisation`: polynomial-time many-one
  reduction from `Cslib.Complexity.SetCover` to `MinimisationProblem x`.
* `Papers.arxiv_2606_21450.minimisation_npHard`: **Theorem `minhard`** (`main.tex:1162,
  1405-1516`).
-/

namespace Papers.arxiv_2606_21450

open Cslib Cslib.LTS Cslib.Complexity

public section

/-! ### Minimal LTS structural properties (`IsQuotient`, `NoInert`, `NoCovered`) -/

private theorem remove_tau_selfLoop_tauSTr {State Label : Type*} [HasTau Label]
    (L : PointedLTS State Label) (p₀ : State) (a b : State) :
    (L.removeTransitions {(p₀, HasTau.τ, p₀)}).toLTS.τSTr a b ↔ L.toLTS.τSTr a b := by
  constructor
  · intro h
    induction h with
    | refl => exact τSTr.refl
    | @tail mid dst _ hstep ih =>
      exact Relation.ReflTransGen.tail ih ((L.removeTransitions_tr_iff _).mp hstep).1
  · intro h
    induction h with
    | refl => exact τSTr.refl
    | @tail mid dst _ hstep ih =>
      by_cases heq : mid = p₀ ∧ dst = p₀
      · rcases heq with ⟨rfl, rfl⟩; exact ih
      · refine Relation.ReflTransGen.tail ih ?_
        exact (L.removeTransitions_tr_iff _).mpr ⟨hstep, fun hmem => heq (by
          simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          exact ⟨hmem.1, hmem.2.2⟩)⟩

private theorem remove_tau_selfLoop_sTr {State Label : Type*} [HasTau Label]
    (L : PointedLTS State Label) (p₀ : State) (a b : State) (α : Label) :
    (L.removeTransitions {(p₀, HasTau.τ, p₀)}).toLTS.STr a α b ↔ L.toLTS.STr a α b := by
  by_cases hα : α = HasTau.τ
  · subst hα
    rw [sTr_tau_iff, sTr_tau_iff]
    exact remove_tau_selfLoop_tauSTr L p₀ a b
  · rw [sTr_ne_tau_iff _ hα, sTr_ne_tau_iff _ hα]
    constructor
    · rintro ⟨r₁, r₂, h1, hstep, h2⟩
      exact ⟨r₁, r₂, (remove_tau_selfLoop_tauSTr L p₀ a r₁).mp h1,
        ((L.removeTransitions_tr_iff _).mp hstep).1,
        (remove_tau_selfLoop_tauSTr L p₀ r₂ b).mp h2⟩
    · rintro ⟨r₁, r₂, h1, hstep, h2⟩
      refine ⟨r₁, r₂, (remove_tau_selfLoop_tauSTr L p₀ a r₁).mpr h1, ?_,
        (remove_tau_selfLoop_tauSTr L p₀ r₂ b).mpr h2⟩
      rw [PointedLTS.removeTransitions_tr_iff]
      refine ⟨hstep, fun hmem => ?_⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      exact hα hmem.2.1

private theorem remove_tau_selfLoop_ltsEquiv {State Label : Type*} [HasTau Label]
    (L : PointedLTS State Label) (p₀ : State) (x : SimKind) :
    LTSEquiv (L.removeTransitions {(p₀, HasTau.τ, p₀)}) L x := by
  let L' := L.removeTransitions {(p₀, HasTau.τ, p₀)}
  let R : (State ⊕ State) → (State ⊕ State) → Prop := fun a b =>
    (∃ s, a = Sum.inl s ∧ b = Sum.inr s) ∨ (∃ s, a = Sum.inr s ∧ b = Sum.inl s)
  have hweak : IsWeakSimulation (disjointUnion L'.toLTS L.toLTS) R := by
    rw [isWeakSimulation_iff]
    intro a b hab α a' htr
    rcases hab with ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩
    · cases a' with
      | inl s' =>
        have hs' : L'.Tr s α s' := (disjointUnion_tr_inl_inl L'.toLTS L.toLTS).mp htr
        have hst : L.toLTS.STr s α s' :=
          (remove_tau_selfLoop_sTr L p₀ s s' α).mp (STr.single hs')
        exact ⟨Sum.inr s', disjointUnion_sTr_inr_iff.mpr ⟨s', rfl, hst⟩,
          Or.inl ⟨s', rfl, rfl⟩⟩
      | inr s' => exact False.elim (disjointUnion_not_tr_inl_inr L'.toLTS L.toLTS s α s' htr)
    · cases a' with
      | inl s' => exact False.elim (disjointUnion_not_tr_inr_inl L'.toLTS L.toLTS s α s' htr)
      | inr s' =>
        have hs' : L.Tr s α s' := (disjointUnion_tr_inr_inr L'.toLTS L.toLTS).mp htr
        have hst : L'.toLTS.STr s α s' :=
          (remove_tau_selfLoop_sTr L p₀ s s' α).mpr (STr.single hs')
        exact ⟨Sum.inl s', disjointUnion_sTr_inl_iff.mpr ⟨s', rfl, hst⟩,
          Or.inr ⟨s', rfl, rfl⟩⟩
  have hsim : IsSim (disjointUnion L'.toLTS L.toLTS) x R := by
    cases x with
    | weakSim => exact (isSim_weakSim_iff _ _).mpr hweak
    | coupledSim =>
      rw [isSim_coupledSim_iff, isCoupledSimulation_iff]
      refine ⟨hweak, fun a b hab => ?_⟩
      rcases hab with ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩
      · exact ⟨Sum.inr s, τSTr.refl, Or.inr ⟨s, rfl, rfl⟩⟩
      · exact ⟨Sum.inl s, τSTr.refl, Or.inl ⟨s, rfl, rfl⟩⟩
  rw [ltsEquiv_iff, crossSimEquiv_iff, simEquiv_iff, PointedLTS.removeTransitions_init]
  exact ⟨(simPreorder_iff _ _ _ _).mpr ⟨R, hsim, Or.inl ⟨L.init, rfl, rfl⟩⟩,
    (simPreorder_iff _ _ _ _).mpr ⟨R, hsim, Or.inr ⟨L.init, rfl, rfl⟩⟩⟩

private theorem isQuotient_of_isMinimal {State Label : Type*} [HasTau Label]
    {L : PointedLTS State Label} (hfin : L.IsFinite) {x : SimKind} (hmin : IsMinimal L x) :
    IsQuotient L.toLTS x := by
  have : Finite State := hfin.finite_state
  rw [isQuotient_iff]
  intro p q hpq
  by_contra hne
  let Q := forallQuotient L x
  have hQfin : Q.IsFinite := forallQuotient_isFinite hfin x
  have hle := ((isMinimal_iff L x).mp hmin) Q hQfin (forallQuotient_ltsEquiv x)
  have hlt : Q.stateCount < L.stateCount := by
    have : Finite (Quotient (simEquivSetoid L.toLTS x)) := hQfin.finite_state
    let _ : Fintype State := Fintype.ofFinite State
    let _ : Fintype (Quotient (simEquivSetoid L.toLTS x)) := Fintype.ofFinite _
    rw [PointedLTS.stateCount_eq_natCard, PointedLTS.stateCount_eq_natCard,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let mkQ : State → Quotient (simEquivSetoid L.toLTS x) := Quotient.mk _
    have hsurj : Function.Surjective mkQ := Quotient.mk_surjective
    have hnotinj : ¬ Function.Injective mkQ := fun hinj => hne (hinj (Quotient.sound hpq))
    have hle_card : Fintype.card (Quotient (simEquivSetoid L.toLTS x)) ≤ Fintype.card State :=
      Fintype.card_le_of_surjective mkQ hsurj
    rcases lt_or_eq_of_le hle_card with hlt' | heq_card
    · exact hlt'
    · exact False.elim (hnotinj ((Fintype.bijective_iff_surjective_and_card mkQ).mpr
        ⟨hsurj, heq_card.symm⟩).1)
  rw [PointedLTS.sizeLe_iff] at hle
  omega

private theorem noInert_of_isMinimal {State Label : Type*} [HasTau Label]
    {L : PointedLTS State Label} (hfin : L.IsFinite) {x : SimKind} (hmin : IsMinimal L x) :
    NoInert L.toLTS x := by
  have hquot := isQuotient_of_isMinimal hfin hmin
  rw [noInert_iff]
  intro p q hin
  rcases (isInert_iff L.toLTS x p q).mp hin with ⟨htr, heq⟩
  have hpq : p = q := (isQuotient_iff _ _).mp hquot p q heq
  subst hpq
  let L' := L.removeTransitions {(p, HasTau.τ, p)}
  have hle := ((isMinimal_iff L x).mp hmin) L' (hfin.removeTransitions _)
    (ltsEquiv_symm (remove_tau_selfLoop_ltsEquiv L p x))
  have htr_lt : L'.trCount < L.trCount := by
    rw [PointedLTS.trCount_eq_ncard, PointedLTS.trCount_eq_ncard, L.removeTransitions_trSet]
    have hmem : (p, HasTau.τ, p) ∈ L.trSet := (PointedLTS.mem_trSet_iff L).mpr htr
    rw [Set.ncard_sdiff_singleton_of_mem hmem]
    have hpos : 0 < L.trSet.ncard := (Set.ncard_pos hfin.finite_tr).mpr ⟨_, hmem⟩
    omega
  rw [PointedLTS.sizeLe_iff] at hle
  have hst : L'.stateCount = L.stateCount := L.removeTransitions_stateCount _
  omega

/-! ### Reduction gadget analysis on `Fin (𝒜.length + 2)` -/

section Gadget

private def gU (m : ℕ) : Fin (m + 2) := ⟨0, by omega⟩
private def gBot (m : ℕ) : Fin (m + 2) := ⟨1, by omega⟩
private def gSt {m : ℕ} (i : Fin m) : Fin (m + 2) := ⟨i.1 + 2, by omega⟩

private theorem gU_ne_gBot (m : ℕ) : gU m ≠ gBot m := by
  intro h; have := congrArg Fin.val h; simp [gU, gBot] at this

private theorem gU_ne_gSt {m : ℕ} (i : Fin m) : gU m ≠ gSt i := by
  intro h; have := congrArg Fin.val h; simp [gU, gSt] at this

private theorem gBot_ne_gSt {m : ℕ} (i : Fin m) : gBot m ≠ gSt i := by
  intro h; have := congrArg Fin.val h; simp [gBot, gSt] at this

private theorem gSt_injective {m : ℕ} : Function.Injective (@gSt m) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [gSt] at this
  exact Fin.ext (by omega)

private theorem fin_cases_gadget {m : ℕ} (p : Fin (m + 2)) :
    p = gU m ∨ p = gBot m ∨ ∃ i : Fin m, p = gSt i := by
  rcases p with ⟨k, hk⟩
  match k with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | n + 2 => exact Or.inr (Or.inr ⟨⟨n, by omega⟩, rfl⟩)

private def hatSet (x : SimKind) (A : List ℕ) : Set NatAction :=
  { α | (∃ a ∈ A, α = .vis (2 * a + 1) ∨ α = .vis (2 * a + 2)) ∨
        (x = .coupledSim ∧ α = HasTau.τ) }

private theorem vis_zero_not_mem_hatSet (x : SimKind) (A : List ℕ) :
    NatAction.vis 0 ∉ hatSet x A := by
  rintro (⟨a, _, h | h⟩ | ⟨_, h⟩)
  · have := NatAction.vis.inj h; omega
  · have := NatAction.vis.inj h; omega
  · cases h

private theorem hatSet_mono {x : SimKind} {A B : List ℕ} (hAB : ∀ a ∈ A, a ∈ B) :
    hatSet x A ⊆ hatSet x B := by
  rintro α (⟨a, ha, h⟩ | hτ)
  · exact Or.inl ⟨a, hAB a ha, h⟩
  · exact Or.inr hτ

private theorem vis_odd_mem_hatSet_iff {x : SimKind} {A : List ℕ} {a : ℕ} :
    NatAction.vis (2 * a + 1) ∈ hatSet x A ↔ a ∈ A := by
  constructor
  · rintro (⟨b, hb, h | h⟩ | ⟨_, h⟩)
    · have : a = b := by have := NatAction.vis.inj h; omega
      exact this ▸ hb
    · have := NatAction.vis.inj h; omega
    · cases h
  · intro ha; exact Or.inl ⟨a, ha, Or.inl rfl⟩

private theorem vis_even_mem_hatSet_iff {x : SimKind} {A : List ℕ} {a : ℕ} :
    NatAction.vis (2 * a + 2) ∈ hatSet x A ↔ a ∈ A := by
  constructor
  · rintro (⟨b, hb, h | h⟩ | ⟨_, h⟩)
    · have := NatAction.vis.inj h; omega
    · have : a = b := by have := NatAction.vis.inj h; omega
      exact this ▸ hb
    · cases h
  · intro ha; exact Or.inl ⟨a, ha, Or.inr rfl⟩

private theorem tau_mem_hatSet_iff {x : SimKind} {A : List ℕ} :
    (HasTau.τ : NatAction) ∈ hatSet x A ↔ x = .coupledSim := by
  constructor
  · rintro (⟨_, _, h | h⟩ | ⟨hx, _⟩)
    · cases h
    · cases h
    · exact hx
  · intro hx; exact Or.inr ⟨hx, rfl⟩

private theorem hatSet_finite (x : SimKind) (A : List ℕ) : (hatSet x A).Finite := by
  have hsub : hatSet x A ⊆
      (fun a => NatAction.vis (2 * a + 1)) '' {a | a ∈ A} ∪
      (fun a => NatAction.vis (2 * a + 2)) '' {a | a ∈ A} ∪ {HasTau.τ} := by
    rintro α (⟨a, ha, rfl | rfl⟩ | ⟨_, rfl⟩)
    · exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
    · exact Or.inr rfl
  exact (((A.finite_toSet.image _).union (A.finite_toSet.image _)).union
    (Set.finite_singleton _)).subset hsub

private theorem ncard_biUnion_finset {ι α : Type*} (s : Finset ι)
    (f : ι → Set α) (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j))
    (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (f a) (⋃ i ∈ t, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    have hfin_t : (⋃ i ∈ t, f i).Finite :=
      t.finite_toSet.biUnion fun i hi => hfin i (Finset.mem_insert_of_mem hi)
    rw [Set.ncard_union_eq hdisj_a (hfin a (Finset.mem_insert_self a t)) hfin_t,
      ih (fun i hi j hj => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
        (fun i hi => hfin i (Finset.mem_insert_of_mem hi))]

private def gadgetLTS (x : SimKind) (U : List ℕ) (𝒜 : List (List ℕ)) :
    PointedLTS (Fin (𝒜.length + 2)) NatAction where
  init := gU 𝒜.length
  Tr p α q :=
    (p = gU 𝒜.length ∧ α = .vis 0 ∧ ∃ i : Fin 𝒜.length, q = gSt i) ∨
    (p = gU 𝒜.length ∧ α ∈ hatSet x U ∧ q = gBot 𝒜.length) ∨
    (∃ i : Fin 𝒜.length, p = gSt i ∧ α ∈ hatSet x 𝒜[i] ∧ q = gBot 𝒜.length)

private theorem gadgetLTS_isFinite (x : SimKind) (U : List ℕ) (𝒜 : List (List ℕ)) :
    (gadgetLTS x U 𝒜).IsFinite := by
  refine ⟨inferInstance, ?_⟩
  let actSet : Set NatAction :=
    {.vis 0} ∪ hatSet x U ∪ ⋃ i : Fin 𝒜.length, hatSet x 𝒜[i]
  have hfin_act : actSet.Finite :=
    ((Set.finite_singleton _).union (hatSet_finite x U)).union
      (Set.finite_iUnion fun i => hatSet_finite x 𝒜[i])
  have hsub : (gadgetLTS x U 𝒜).trSet ⊆
      (Set.univ : Set (Fin (𝒜.length + 2))) ×ˢ (actSet ×ˢ Set.univ) := by
    intro ⟨p, α, q⟩ hmem
    rcases (PointedLTS.mem_trSet_iff (gadgetLTS x U 𝒜)).mp hmem with
      ⟨_, rfl, _⟩ | ⟨_, hα, _⟩ | ⟨i, _, hα, _⟩
    · exact ⟨trivial, Or.inl (Or.inl rfl), trivial⟩
    · exact ⟨trivial, Or.inl (Or.inr hα), trivial⟩
    · exact ⟨trivial, Or.inr (Set.mem_iUnion.mpr ⟨i, hα⟩), trivial⟩
  exact (Set.finite_univ.prod (hfin_act.prod Set.finite_univ)).subset hsub

private def gadgetLTS_iso_redFinLTS (x : SimKind) (U : List ℕ) (𝒜 : List (List ℕ)) :
    PointedLTS.Iso (gadgetLTS x U 𝒜) (redFinLTS x U 𝒜).toPointedLTS := by
  set m := 𝒜.length
  have hmem_st : ∀ k : ℕ, k ∈ (redFinLTS x U 𝒜).init :: (redFinLTS x U 𝒜).states ↔ k < m + 2 := by
    intro k
    rw [redFinLTS_init, redFinLTS_states]
    simp only [List.mem_cons, List.mem_map, List.mem_range]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩) <;> omega
    · intro hk
      rcases k with _ | n
      · exact Or.inl rfl
      · exact Or.inr ⟨n, by omega, rfl⟩
  let e : Fin (m + 2) ≃ FinLTSState (redFinLTS x U 𝒜) :=
    { toFun := fun p => ⟨p.1, (hmem_st p.1).mpr p.2⟩
      invFun := fun s => ⟨s.1, (hmem_st s.1).mp s.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  refine ⟨e, ?_, ?_⟩
  · apply Subtype.ext
    rw [FinLTS.toPointedLTS_init]
    exact (redFinLTS_init x U 𝒜).symm
  · intro p α q
    rw [FinLTS.toPointedLTS_tr_iff, redFinLTS_transitions]
    change (gadgetLTS x U 𝒜).Tr p α q ↔ (p.1, α.toNat, q.1) ∈ _
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨rfl, rfl, i, rfl⟩ | ⟨rfl, hα, rfl⟩ | ⟨i, rfl, hα, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨i.1, i.2, by
          simp [NatAction.toNat_vis, gU, gSt]⟩))
      · rcases hα with ⟨a, ha, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inl (Or.inr ⟨a, ha, Or.inl (by
            simp [NatAction.toNat_vis, gU, gBot])⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨a, ha, Or.inr (by
            simp [NatAction.toNat_vis, gU, gBot])⟩))
        · exact Or.inl (Or.inr (by
            simp [simKindTauEdges_coupledSim, NatAction.toNat_tau, HasTau.τ, gU, gBot]))
      · refine Or.inr ⟨(𝒜[i], i.1), List.mem_iff_getElem.mpr ⟨i.1, by simp, by simp⟩, ?_⟩
        rcases hα with ⟨a, ha, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨a, ha, Or.inl (by simp [NatAction.toNat_vis, gSt, gBot])⟩
        · exact Or.inl ⟨a, ha, Or.inr (by simp [NatAction.toNat_vis, gSt, gBot])⟩
        · exact Or.inr (by
            simp [simKindTauEdges_coupledSim, NatAction.toNat_tau, HasTau.τ, gSt, gBot])
    · intro hmem
      rcases hmem with ((⟨i, hi, heq⟩ | ⟨a, ha, heq | heq⟩) | htau) | ⟨⟨A, idx⟩, hzip, hpart⟩
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hp, hα, hq⟩
        have hα' : α = .vis 0 := NatAction.toNat_injective (by rw [NatAction.toNat_vis]; omega)
        exact Or.inl ⟨Fin.ext hp.symm, hα', ⟨i, hi⟩, Fin.ext hq.symm⟩
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hp, hα, hq⟩
        have hα' : α = .vis (2 * a + 1) :=
          NatAction.toNat_injective (by rw [NatAction.toNat_vis]; omega)
        exact Or.inr (Or.inl ⟨Fin.ext hp, Or.inl ⟨a, ha, Or.inl hα'⟩, Fin.ext hq⟩)
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hp, hα, hq⟩
        have hα' : α = .vis (2 * a + 2) :=
          NatAction.toNat_injective (by rw [NatAction.toNat_vis]; omega)
        exact Or.inr (Or.inl ⟨Fin.ext hp, Or.inl ⟨a, ha, Or.inr hα'⟩, Fin.ext hq⟩)
      · cases x with
        | weakSim => rw [simKindTauEdges_weakSim] at htau; exact False.elim (List.not_mem_nil htau)
        | coupledSim =>
          rw [simKindTauEdges_coupledSim] at htau
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at htau
          rcases htau with ⟨hp, hα, hq⟩
          have hα' : α = HasTau.τ := (NatAction.toNat_eq_zero_iff α).mp hα
          exact Or.inr (Or.inl ⟨Fin.ext hp, Or.inr ⟨rfl, hα'⟩, Fin.ext hq⟩)
      · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hzip
        have hkm : k < m := by simpa [m] using hk
        simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hget
        rcases hget with ⟨rfl, rfl⟩
        rcases hpart with ⟨a, ha, heq | heq⟩ | htau
        · simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨hp, hα, hq⟩
          have hα' : α = .vis (2 * a + 1) :=
            NatAction.toNat_injective (by rw [NatAction.toNat_vis]; omega)
          exact Or.inr (Or.inr ⟨⟨k, hkm⟩, Fin.ext hp, Or.inl ⟨a, ha, Or.inl hα'⟩, Fin.ext hq⟩)
        · simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨hp, hα, hq⟩
          have hα' : α = .vis (2 * a + 2) :=
            NatAction.toNat_injective (by rw [NatAction.toNat_vis]; omega)
          exact Or.inr (Or.inr ⟨⟨k, hkm⟩, Fin.ext hp, Or.inl ⟨a, ha, Or.inr hα'⟩, Fin.ext hq⟩)
        · cases x with
          | weakSim =>
            rw [simKindTauEdges_weakSim] at htau; exact False.elim (List.not_mem_nil htau)
          | coupledSim =>
            rw [simKindTauEdges_coupledSim] at htau
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at htau
            rcases htau with ⟨hp, hα, hq⟩
            have hα' : α = HasTau.τ := (NatAction.toNat_eq_zero_iff α).mp hα
            exact Or.inr (Or.inr ⟨⟨k, hkm⟩, Fin.ext hp, Or.inr ⟨rfl, hα'⟩, Fin.ext hq⟩)

private theorem gadgetLTS_deadlock (x : SimKind) (U : List ℕ) (𝒜 : List (List ℕ))
    (α : NatAction) (q : Fin (𝒜.length + 2)) :
    ¬ (gadgetLTS x U 𝒜).Tr (gBot 𝒜.length) α q := by
  rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨i, h, _, _⟩)
  · exact gU_ne_gBot _ h.symm
  · exact gU_ne_gBot _ h.symm
  · exact gBot_ne_gSt i h

private theorem gadgetLTS_tau_tr_iff (x : SimKind) (U : List ℕ) (𝒜 : List (List ℕ))
    (p q : Fin (𝒜.length + 2)) :
    (gadgetLTS x U 𝒜).Tr p HasTau.τ q ↔
      x = .coupledSim ∧ p ≠ gBot 𝒜.length ∧ q = gBot 𝒜.length := by
  constructor
  · rintro (⟨_, hα, _⟩ | ⟨rfl, hα, rfl⟩ | ⟨i, rfl, hα, rfl⟩)
    · exact False.elim (NatAction.vis_ne_tau 0 hα.symm)
    · exact ⟨tau_mem_hatSet_iff.mp hα, gU_ne_gBot _, rfl⟩
    · exact ⟨tau_mem_hatSet_iff.mp hα, (gBot_ne_gSt i).symm, rfl⟩
  · rintro ⟨rfl, hne, rfl⟩
    rcases fin_cases_gadget p with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩, rfl⟩)
    · exact False.elim (hne rfl)
    · exact Or.inr (Or.inr ⟨i, rfl, Or.inr ⟨rfl, rfl⟩, rfl⟩)

private theorem gadgetLTS_tauSTr_iff (x : SimKind) (U : List ℕ) (𝒜 : List (List ℕ))
    (p q : Fin (𝒜.length + 2)) :
    (gadgetLTS x U 𝒜).toLTS.τSTr p q ↔ p = q ∨ (x = .coupledSim ∧ q = gBot 𝒜.length) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail mid dst _ hstep _ =>
      have ⟨hx, _, hbot⟩ := (gadgetLTS_tau_tr_iff x U 𝒜 mid dst).mp hstep
      exact Or.inr ⟨hx, hbot⟩
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact τSTr.refl
    · by_cases h : p = gBot 𝒜.length
      · subst h; exact τSTr.refl
      · exact Relation.ReflTransGen.single
          ((gadgetLTS_tau_tr_iff .coupledSim U 𝒜 p (gBot 𝒜.length)).mpr ⟨rfl, h, rfl⟩)

private theorem gadgetLTS_vis_sTr_iff (x : SimKind) (U : List ℕ) (𝒜 : List (List ℕ))
    {p q : Fin (𝒜.length + 2)} {α : NatAction} (hα : α ≠ HasTau.τ) :
    (gadgetLTS x U 𝒜).toLTS.STr p α q ↔
      ∃ r, (gadgetLTS x U 𝒜).Tr p α r ∧ (gadgetLTS x U 𝒜).toLTS.τSTr r q := by
  rw [sTr_ne_tau_iff _ hα]
  constructor
  · rintro ⟨r₁, r₂, h1, hstep, h2⟩
    rcases (gadgetLTS_tauSTr_iff x U 𝒜 p r₁).mp h1 with rfl | ⟨_, rfl⟩
    · exact ⟨r₂, hstep, h2⟩
    · exact False.elim (gadgetLTS_deadlock x U 𝒜 α r₂ hstep)
  · rintro ⟨r, hstep, h2⟩
    exact ⟨p, r, τSTr.refl, hstep, h2⟩

private theorem gadgetLTS_simPreorder_iff {x : SimKind} {U : List ℕ} {𝒜 : List (List ℕ)}
    (hnorm : NormalizedSystem U 𝒜) (p q : Fin (𝒜.length + 2)) :
    SimPreorder (gadgetLTS x U 𝒜).toLTS x p q ↔
      p = q ∨ p = gBot 𝒜.length ∨ (q = gU 𝒜.length ∧ p ≠ gU 𝒜.length) := by
  let L := gadgetLTS x U 𝒜
  have hsub_hat : ∀ i : Fin 𝒜.length, hatSet x 𝒜[i] ⊆ hatSet x U :=
    fun i => hatSet_mono (hnorm.mem_sub 𝒜[i] (List.getElem_mem i.isLt)).2.2
  have hbot_le : ∀ r : Fin (𝒜.length + 2), SimPreorder L.toLTS x (gBot 𝒜.length) r := by
    intro r
    let R : Fin (𝒜.length + 2) → Fin (𝒜.length + 2) → Prop := fun a _ => a = gBot 𝒜.length
    have hweak : IsWeakSimulation L.toLTS R := by
      rw [isWeakSimulation_iff]
      intro a b hab α a' htr; subst hab; exact False.elim (gadgetLTS_deadlock x U 𝒜 α a' htr)
    have hsim : IsSim L.toLTS x R := by
      cases x with
      | weakSim => exact (isSim_weakSim_iff _ _).mpr hweak
      | coupledSim =>
        rw [isSim_coupledSim_iff, isCoupledSimulation_iff]
        exact ⟨hweak, fun a b hab => hab ▸ ⟨gBot 𝒜.length,
          (gadgetLTS_tauSTr_iff .coupledSim U 𝒜 b (gBot 𝒜.length)).mpr (Or.inr ⟨rfl, rfl⟩), rfl⟩⟩
    exact (simPreorder_iff L.toLTS x _ _).mpr ⟨R, hsim, rfl⟩
  constructor
  · intro hpq
    rcases fin_cases_gadget p with rfl | rfl | ⟨i, rfl⟩
    · obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil U hnorm.U_nonempty
      obtain ⟨i₀, _⟩ := hnorm.covers a₀ ha₀
      have htr : L.Tr (gU 𝒜.length) (.vis 0) (gSt i₀) := Or.inl ⟨rfl, rfl, i₀, rfl⟩
      obtain ⟨q', hq', _⟩ := (isSim_simPreorder L.toLTS x).isWeakSimulation.step hpq htr
      obtain ⟨r, hqr, _⟩ := (gadgetLTS_vis_sTr_iff x U 𝒜 (NatAction.vis_ne_tau 0)).mp hq'
      rcases hqr with ⟨rfl, _, _⟩ | ⟨_, hα, _⟩ | ⟨_, _, hα, _⟩
      · exact Or.inl rfl
      · exact False.elim (vis_zero_not_mem_hatSet x U hα)
      · exact False.elim (vis_zero_not_mem_hatSet x 𝒜[_] hα)
    · exact Or.inr (Or.inl rfl)
    · rcases fin_cases_gadget q with rfl | rfl | ⟨j, rfl⟩
      · exact Or.inr (Or.inr ⟨rfl, (gU_ne_gSt i).symm⟩)
      · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil 𝒜[i]
          (hnorm.mem_sub 𝒜[i] (List.getElem_mem i.isLt)).2.1
        have htr : L.Tr (gSt i) (.vis (2 * a + 1)) (gBot 𝒜.length) :=
          Or.inr (Or.inr ⟨i, rfl, Or.inl ⟨a, ha, Or.inl rfl⟩, rfl⟩)
        obtain ⟨q', hq', _⟩ := (isSim_simPreorder L.toLTS x).isWeakSimulation.step hpq htr
        obtain ⟨r, hqr, _⟩ := (gadgetLTS_vis_sTr_iff x U 𝒜 (NatAction.vis_ne_tau _)).mp hq'
        exact False.elim (gadgetLTS_deadlock x U 𝒜 _ r hqr)
      · left
        congr 1
        refine hnorm.antichain i j fun a ha => ?_
        have htr : L.Tr (gSt i) (.vis (2 * a + 1)) (gBot 𝒜.length) :=
          Or.inr (Or.inr ⟨i, rfl, Or.inl ⟨a, ha, Or.inl rfl⟩, rfl⟩)
        obtain ⟨q', hq', _⟩ := (isSim_simPreorder L.toLTS x).isWeakSimulation.step hpq htr
        obtain ⟨r, hqr, _⟩ := (gadgetLTS_vis_sTr_iff x U 𝒜 (NatAction.vis_ne_tau _)).mp hq'
        rcases hqr with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨j', hj', hα, _⟩
        · exact False.elim (gU_ne_gSt j h.symm)
        · exact False.elim (gU_ne_gSt j h.symm)
        · have hj_eq : j = j' := gSt_injective hj'
          subst hj_eq
          exact vis_odd_mem_hatSet_iff.mp hα
  · rintro (rfl | rfl | ⟨rfl, _⟩)
    · exact simPreorder_refl L.toLTS x p
    · exact hbot_le q
    · rcases fin_cases_gadget p with rfl | rfl | ⟨i, rfl⟩
      · exact simPreorder_refl L.toLTS x _
      · exact hbot_le _
      · let R : Fin (𝒜.length + 2) → Fin (𝒜.length + 2) → Prop := fun a b =>
          (a = gSt i ∧ b = gU 𝒜.length) ∨ a = gBot 𝒜.length
        have hweak : IsWeakSimulation L.toLTS R := by
          rw [isWeakSimulation_iff]
          intro a b hab α a' htr
          rcases hab with ⟨rfl, rfl⟩ | rfl
          · rcases htr with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨j, hj, hα, rfl⟩
            · exact False.elim (gU_ne_gSt i h.symm)
            · exact False.elim (gU_ne_gSt i h.symm)
            · have hij : i = j := gSt_injective hj
              subst hij
              exact ⟨gBot 𝒜.length,
                STr.single (Or.inr (Or.inl ⟨rfl, hsub_hat i hα, rfl⟩)), Or.inr rfl⟩
          · exact False.elim (gadgetLTS_deadlock x U 𝒜 α a' htr)
        have hsim : IsSim L.toLTS x R := by
          cases x with
          | weakSim => exact (isSim_weakSim_iff _ _).mpr hweak
          | coupledSim =>
            rw [isSim_coupledSim_iff, isCoupledSimulation_iff]
            exact ⟨hweak, fun a b _ => ⟨gBot 𝒜.length,
              (gadgetLTS_tauSTr_iff .coupledSim U 𝒜 b (gBot 𝒜.length)).mpr (Or.inr ⟨rfl, rfl⟩),
              Or.inr rfl⟩⟩
        exact (simPreorder_iff L.toLTS x _ _).mpr ⟨R, hsim, Or.inl ⟨rfl, rfl⟩⟩

private theorem gadgetLTS_isQuotient {x : SimKind} {U : List ℕ} {𝒜 : List (List ℕ)}
    (hnorm : NormalizedSystem U 𝒜) : IsQuotient (gadgetLTS x U 𝒜).toLTS x := by
  rw [isQuotient_iff]
  intro p q hpq
  rw [simEquiv_iff, gadgetLTS_simPreorder_iff hnorm, gadgetLTS_simPreorder_iff hnorm] at hpq
  rcases hpq with ⟨h1, h2⟩
  rcases h1 with rfl | rfl | ⟨rfl, _⟩
  · rfl
  · rcases h2 with h | rfl | ⟨h, _⟩
    · exact h.symm
    · rfl
    · exact False.elim (gU_ne_gBot _ h.symm)
  · rcases h2 with h | h | ⟨_, hne'⟩
    · exact h.symm
    · exact False.elim (gU_ne_gBot _ h)
    · exact False.elim (hne' rfl)

private theorem gadgetLTS_isDesaturated (x : SimKind) (U : List ℕ) (𝒜 : List (List ℕ)) :
    IsDesaturated (gadgetLTS x U 𝒜).toLTS x := by
  rw [isDesaturated_iff_not_canDesaturate]
  intro p q hcan
  rcases (canDesaturate_iff (gadgetLTS x U 𝒜) x p q).mp hcan with ⟨htr, hside⟩
  have ⟨hx, _, hbot⟩ := (gadgetLTS_tau_tr_iff x U 𝒜 p q).mp htr
  subst hbot
  cases x with
  | weakSim => cases hx
  | coupledSim =>
    obtain ⟨r, hr⟩ := hside rfl
    exact gadgetLTS_deadlock .coupledSim U 𝒜 HasTau.τ r hr

private theorem gadgetLTS_noCovered {x : SimKind} {U : List ℕ} {𝒜 : List (List ℕ)}
    (hnorm : NormalizedSystem U 𝒜) : NoCovered (gadgetLTS x U 𝒜).toLTS x := by
  rw [noCovered_iff]
  intro p α q hcov
  obtain ⟨r', q', hcb⟩ := (isCovered_iff (gadgetLTS x U 𝒜).toLTS x p α q).mp hcov
  rcases (coveredBy_iff (gadgetLTS x U 𝒜).toLTS x p q r' q' α).mp hcb with
    ⟨htr, hr'q', hpr', hqq', hne⟩
  rcases (gadgetLTS_tauSTr_iff x U 𝒜 p r').mp hpr' with rfl | ⟨_, rfl⟩
  · have hqne : q ≠ q' := fun h => hne (by rw [h])
    rcases htr with ⟨rfl, rfl, i, rfl⟩ | ⟨rfl, hα, rfl⟩ | ⟨i, rfl, hα, rfl⟩
    · rcases hr'q' with ⟨_, _, j, rfl⟩ | ⟨_, hα', _⟩ | ⟨_, h, _, _⟩
      · have hij : i ≠ j := fun h => hqne (by rw [h])
        have hord := (gadgetLTS_simPreorder_iff hnorm (gSt i) (gSt j)).mp hqq'
        rcases hord with h | h | ⟨h, _⟩
        · exact hij (gSt_injective h)
        · exact gBot_ne_gSt i h.symm
        · exact gU_ne_gSt j h.symm
      · exact vis_zero_not_mem_hatSet x U hα'
      · exact gU_ne_gSt _ h
    · rcases hr'q' with ⟨_, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, h, _, _⟩
      · exact vis_zero_not_mem_hatSet x U hα
      · exact hqne rfl
      · exact gU_ne_gSt _ h
    · rcases hr'q' with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, _, rfl⟩
      · exact gU_ne_gSt i h.symm
      · exact gU_ne_gSt i h.symm
      · exact hqne rfl
  · exact gadgetLTS_deadlock x U 𝒜 α q' hr'q'

private theorem gadgetLTS_no_two_non_b_vis {x : SimKind} {U : List ℕ} {𝒜 : List (List ℕ)}
    {α β : NatAction} (hατ : α ≠ HasTau.τ) (hαb : α ≠ .vis 0) (hβτ : β ≠ HasTau.τ)
    {p₁ p₂ : Fin (𝒜.length + 2)}
    (h1 : (gadgetLTS x U 𝒜).toLTS.STr (gU 𝒜.length) α p₁)
    (h2 : (gadgetLTS x U 𝒜).toLTS.STr p₁ β p₂) : False := by
  obtain ⟨r₁, hstep1, htau1⟩ := (gadgetLTS_vis_sTr_iff x U 𝒜 hατ).mp h1
  obtain ⟨r₂, hstep2, _⟩ := (gadgetLTS_vis_sTr_iff x U 𝒜 hβτ).mp h2
  have hr₁ : r₁ = gBot 𝒜.length := by
    rcases hstep1 with ⟨_, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨i, h, _, _⟩
    · exact False.elim (hαb rfl)
    · rfl
    · exact False.elim (gU_ne_gSt i h)
  subst hr₁
  have hp₁ : p₁ = gBot 𝒜.length := by
    rcases (gadgetLTS_tauSTr_iff x U 𝒜 (gBot 𝒜.length) p₁).mp htau1 with h | ⟨_, h⟩
    · exact h.symm
    · exact h
  subst hp₁
  exact gadgetLTS_deadlock x U 𝒜 β r₂ hstep2

private theorem gadgetLTS_no_three_vis {x : SimKind} {U : List ℕ} {𝒜 : List (List ℕ)}
    {α₁ α₂ α₃ : NatAction} (h1τ : α₁ ≠ HasTau.τ) (h2τ : α₂ ≠ HasTau.τ) (h3τ : α₃ ≠ HasTau.τ)
    {p₁ p₂ p₃ : Fin (𝒜.length + 2)}
    (s1 : (gadgetLTS x U 𝒜).toLTS.STr (gU 𝒜.length) α₁ p₁)
    (s2 : (gadgetLTS x U 𝒜).toLTS.STr p₁ α₂ p₂)
    (s3 : (gadgetLTS x U 𝒜).toLTS.STr p₂ α₃ p₃) : False := by
  obtain ⟨r₁, hstep1, htau1⟩ := (gadgetLTS_vis_sTr_iff x U 𝒜 h1τ).mp s1
  obtain ⟨r₂, hstep2, htau2⟩ := (gadgetLTS_vis_sTr_iff x U 𝒜 h2τ).mp s2
  obtain ⟨r₃, hstep3, _⟩ := (gadgetLTS_vis_sTr_iff x U 𝒜 h3τ).mp s3
  have hp₁_ne_u : p₁ ≠ gU 𝒜.length := by
    rcases (gadgetLTS_tauSTr_iff x U 𝒜 r₁ p₁).mp htau1 with rfl | ⟨_, rfl⟩
    · rcases hstep1 with ⟨_, _, i, rfl⟩ | ⟨_, _, rfl⟩ | ⟨i, h, _, _⟩
      · exact (gU_ne_gSt i).symm
      · exact (gU_ne_gBot _).symm
      · exact False.elim (gU_ne_gSt i h)
    · exact (gU_ne_gBot _).symm
  have hr₂ : r₂ = gBot 𝒜.length := by
    rcases hstep2 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, _, rfl⟩
    · exact False.elim (hp₁_ne_u rfl)
    · exact False.elim (hp₁_ne_u rfl)
    · rfl
  subst hr₂
  have hp₂ : p₂ = gBot 𝒜.length := by
    rcases (gadgetLTS_tauSTr_iff x U 𝒜 (gBot 𝒜.length) p₂).mp htau2 with h | ⟨_, h⟩
    · exact h.symm
    · exact h
  subst hp₂
  exact gadgetLTS_deadlock x U 𝒜 α₃ r₃ hstep3

/-! ### Forward construction from a cover `C'` -/

private def coverLTS (x : SimKind) (𝒜 : List (List ℕ)) (C' : Finset (Fin 𝒜.length)) :
    PointedLTS (Fin (𝒜.length + 2)) NatAction where
  init := gU 𝒜.length
  Tr p α q :=
    (p = gU 𝒜.length ∧ α = .vis 0 ∧ ∃ i : Fin 𝒜.length, q = gSt i) ∨
    (∃ i : Fin 𝒜.length, p = gSt i ∧ α ∈ hatSet x 𝒜[i] ∧ q = gBot 𝒜.length) ∨
    (p = gU 𝒜.length ∧ α = HasTau.τ ∧ ∃ i ∈ C', q = gSt i)

private theorem hatSet_ncard (x : SimKind) {A : List ℕ} (hnd : A.Nodup) :
    (hatSet x A).ncard = 2 * A.length + simKindCoupledBit x := by
  let S₁ : Set NatAction := (fun a => NatAction.vis (2 * a + 1)) '' {a | a ∈ A}
  let S₂ : Set NatAction := (fun a => NatAction.vis (2 * a + 2)) '' {a | a ∈ A}
  have hfinA : Set.Finite {a : ℕ | a ∈ A} := A.finite_toSet
  have hcardA : ({a : ℕ | a ∈ A}).ncard = A.length := by
    rw [← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset]
    congr 1; ext a; simp
  have hinj1 : Function.Injective (fun a : ℕ => NatAction.vis (2 * a + 1)) := by
    intro a b h; have := NatAction.vis.inj h; omega
  have hinj2 : Function.Injective (fun a : ℕ => NatAction.vis (2 * a + 2)) := by
    intro a b h; have := NatAction.vis.inj h; omega
  have hcard1 : S₁.ncard = A.length := by
    rw [Set.ncard_image_of_injective _ hinj1, hcardA]
  have hcard2 : S₂.ncard = A.length := by
    rw [Set.ncard_image_of_injective _ hinj2, hcardA]
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
    have := NatAction.vis.inj h; omega
  have hfin1 : S₁.Finite := hfinA.image _
  have hfin2 : S₂.Finite := hfinA.image _
  cases x with
  | weakSim =>
    have heq : hatSet .weakSim A = S₁ ∪ S₂ := by
      ext α
      constructor
      · rintro (⟨a, ha, rfl | rfl⟩ | ⟨h, _⟩)
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inr ⟨a, ha, rfl⟩
        · cases h
      · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact Or.inl ⟨a, ha, Or.inl rfl⟩
        · exact Or.inl ⟨a, ha, Or.inr rfl⟩
    rw [heq, Set.ncard_union_eq hdisj12 hfin1 hfin2, hcard1, hcard2, simKindCoupledBit_weakSim]
    omega
  | coupledSim =>
    have heq : hatSet .coupledSim A = (S₁ ∪ S₂) ∪ {HasTau.τ} := by
      ext α
      constructor
      · rintro (⟨a, ha, rfl | rfl⟩ | ⟨_, rfl⟩)
        · exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
        · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
        · exact Or.inr rfl
      · rintro ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | rfl)
        · exact Or.inl ⟨a, ha, Or.inl rfl⟩
        · exact Or.inl ⟨a, ha, Or.inr rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    have hdisjτ : Disjoint (S₁ ∪ S₂) {HasTau.τ} := by
      rw [Set.disjoint_singleton_right]
      rintro (⟨a, _, h⟩ | ⟨a, _, h⟩) <;> cases h
    rw [heq, Set.ncard_union_eq hdisjτ (hfin1.union hfin2) (Set.finite_singleton _),
      Set.ncard_union_eq hdisj12 hfin1 hfin2, hcard1, hcard2, Set.ncard_singleton,
      simKindCoupledBit_coupledSim]
    omega

private theorem sum_fin_baseTr (x : SimKind) (𝒜 : List (List ℕ)) :
    ∑ i : Fin 𝒜.length, (2 * 𝒜[i].length + simKindCoupledBit x) =
      (𝒜.map fun A => 2 * A.length + simKindCoupledBit x).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

private theorem coverLTS_isFinite_and_size (x : SimKind) {U : List ℕ} {𝒜 : List (List ℕ)}
    (hnorm : NormalizedSystem U 𝒜) (C' : Finset (Fin 𝒜.length)) :
    (coverLTS x 𝒜 C').IsFinite ∧
    (coverLTS x 𝒜 C').stateCount = 𝒜.length + 2 ∧
    (coverLTS x 𝒜 C').trCount = baseTrCount x 𝒜 + C'.card := by
  let m := 𝒜.length
  let Eb : Set (Fin (m + 2) × NatAction × Fin (m + 2)) :=
    (fun i : Fin m => (gU m, NatAction.vis 0, gSt i)) '' Set.univ
  let ES_i : Fin m → Set (Fin (m + 2) × NatAction × Fin (m + 2)) := fun i =>
    (fun α : NatAction => (gSt i, α, gBot m)) '' hatSet x 𝒜[i]
  let ES : Set (Fin (m + 2) × NatAction × Fin (m + 2)) := ⋃ i : Fin m, ES_i i
  let EC : Set (Fin (m + 2) × NatAction × Fin (m + 2)) :=
    (fun i : Fin m => (gU m, HasTau.τ, gSt i)) '' (C' : Set (Fin m))
  have hfin_Eb : Eb.Finite := Set.finite_univ.image _
  have hfin_ESi : ∀ i : Fin m, (ES_i i).Finite := fun i => (hatSet_finite x 𝒜[i]).image _
  have hfin_ES : ES.Finite := Set.finite_iUnion hfin_ESi
  have hfin_EC : EC.Finite := C'.finite_toSet.image _
  have htr_eq : (coverLTS x 𝒜 C').trSet = Eb ∪ ES ∪ EC := by
    ext ⟨p, α, q⟩
    simp only [PointedLTS.mem_trSet_iff, coverLTS, Set.mem_union, Eb, ES, ES_i, EC, Set.mem_image,
      Set.mem_univ, true_and, Set.mem_iUnion, Finset.mem_coe, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl, i, rfl⟩ | ⟨i, rfl, hα, rfl⟩ | ⟨rfl, rfl, i, hi, rfl⟩)
      · exact Or.inl (Or.inl ⟨i, rfl, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨i, α, hα, rfl, rfl, rfl⟩)
      · exact Or.inr ⟨i, hi, rfl, rfl, rfl⟩
    · rintro ((⟨i, rfl, rfl, rfl⟩ | ⟨i, α, hα, rfl, rfl, rfl⟩) | ⟨i, hi, rfl, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl, i, rfl⟩
      · exact Or.inr (Or.inl ⟨i, rfl, hα, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, i, hi, rfl⟩)
  have hfin : (coverLTS x 𝒜 C').IsFinite :=
    ⟨inferInstance, htr_eq ▸ (hfin_Eb.union hfin_ES).union hfin_EC⟩
  have hst : (coverLTS x 𝒜 C').stateCount = m + 2 := by
    rw [PointedLTS.stateCount_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hdisj_bS : Disjoint Eb ES := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, _, rfl⟩ hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, α, _, heq⟩
    exact gU_ne_gSt j (Prod.mk.inj heq).1.symm
  have hdisj_bSC : Disjoint (Eb ∪ ES) EC := by
    rw [Set.disjoint_left]
    rintro _ (⟨i, _, rfl⟩ | hmem) ⟨j, _, heq⟩
    · exact NatAction.vis_ne_tau 0 (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
    · rcases Set.mem_iUnion.mp hmem with ⟨k, α, _, heq'⟩
      have hsrc := (Prod.mk.inj heq).1.trans (Prod.mk.inj heq').1.symm
      exact gU_ne_gSt k hsrc
  have hcard_Eb : Eb.ncard = m := by
    rw [Set.ncard_image_of_injective _
        (fun i j h => gSt_injective (Prod.mk.inj (Prod.mk.inj h).2).2),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard_EC : EC.ncard = C'.card := by
    rw [Set.ncard_image_of_injective _
        (fun i j h => gSt_injective (Prod.mk.inj (Prod.mk.inj h).2).2),
      Set.ncard_coe_finset]
  have hcard_ES : ES.ncard = ∑ i : Fin m, (ES_i i).ncard := by
    have hdisj_i : Pairwise fun i j : Fin m => Disjoint (ES_i i) (ES_i j) := by
      intro i j hij
      rw [Set.disjoint_left]
      rintro _ ⟨α, _, rfl⟩ ⟨β, _, heq⟩
      exact hij (gSt_injective (Prod.mk.inj heq).1.symm)
    have heq_bi : ES = ⋃ i ∈ (Finset.univ : Finset (Fin m)), ES_i i := by
      ext t; simp [ES]
    rw [heq_bi]
    exact ncard_biUnion_finset Finset.univ ES_i (fun i _ j _ hij => hdisj_i hij)
      (fun i _ => hfin_ESi i)
  have hcard_ESi : ∀ i : Fin m,
      (ES_i i).ncard = 2 * 𝒜[i].length + simKindCoupledBit x := by
    intro i
    rw [Set.ncard_image_of_injective _ (fun α β h => (Prod.mk.inj (Prod.mk.inj h).2).1)]
    exact hatSet_ncard x (hnorm.mem_sub 𝒜[i] (List.getElem_mem i.isLt)).1
  refine ⟨hfin, hst, ?_⟩
  rw [PointedLTS.trCount_eq_ncard, htr_eq,
    Set.ncard_union_eq hdisj_bSC (hfin_Eb.union hfin_ES) hfin_EC,
    Set.ncard_union_eq hdisj_bS hfin_Eb hfin_ES, hcard_Eb, hcard_ES, hcard_EC]
  simp_rw [hcard_ESi]
  rw [sum_fin_baseTr, baseTrCount_eq]

private theorem coverLTS_ltsEquiv_gadgetLTS {x : SimKind} {U : List ℕ} {𝒜 : List (List ℕ)}
    (hnorm : NormalizedSystem U 𝒜) {C' : Finset (Fin 𝒜.length)}
    (hC' : ∀ a ∈ U, ∃ i ∈ C', a ∈ 𝒜[i]) :
    LTSEquiv (gadgetLTS x U 𝒜) (coverLTS x 𝒜 C') x := by
  let m := 𝒜.length
  let L := gadgetLTS x U 𝒜
  let Lc := coverLTS x 𝒜 C'
  have hC'_ne : C'.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil U hnorm.U_nonempty
    obtain ⟨i₀, hi₀, _⟩ := hC' a₀ ha₀
    exact ⟨i₀, hi₀⟩
  have hsub_hat : ∀ i : Fin m, hatSet x 𝒜[i] ⊆ hatSet x U :=
    fun i => hatSet_mono (hnorm.mem_sub 𝒜[i] (List.getElem_mem i.isLt)).2.2
  let R : (Fin (m + 2) ⊕ Fin (m + 2)) → (Fin (m + 2) ⊕ Fin (m + 2)) → Prop := fun a b =>
    (∃ p, a = Sum.inl p ∧ b = Sum.inr p) ∨
    (∃ p, a = Sum.inr p ∧ b = Sum.inl p) ∨
    (∃ i : Fin m, a = Sum.inr (gSt i) ∧ b = Sum.inl (gU m)) ∨
    (∃ q, a = Sum.inl (gBot m) ∧ b = Sum.inr q) ∨
    (∃ q, a = Sum.inr (gBot m) ∧ b = Sum.inl q)
  have hweak : IsWeakSimulation (disjointUnion L.toLTS Lc.toLTS) R := by
    rw [isWeakSimulation_iff]
    intro a b hab α a' htr
    rcases hab with ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
    · cases a' with
      | inr p' => exact False.elim (disjointUnion_not_tr_inl_inr L.toLTS Lc.toLTS p α p' htr)
      | inl p' =>
        have hp' : L.Tr p α p' := (disjointUnion_tr_inl_inl L.toLTS Lc.toLTS).mp htr
        rcases hp' with ⟨rfl, rfl, i, rfl⟩ | ⟨rfl, hα, rfl⟩ | ⟨i, rfl, hα, rfl⟩
        · exact ⟨Sum.inr (gSt i),
            disjointUnion_sTr_inr_iff.mpr ⟨gSt i, rfl, STr.single (Or.inl ⟨rfl, rfl, i, rfl⟩)⟩,
            Or.inl ⟨gSt i, rfl, rfl⟩⟩
        · rcases hα with ⟨a, ha, rfl | rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨i, hiC', hai⟩ := hC' a ha
            have hstep1 : Lc.toLTS.τSTr (gU m) (gSt i) :=
              Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl, i, hiC', rfl⟩))
            have hstep2 : Lc.Tr (gSt i) (.vis (2 * a + 1)) (gBot m) :=
              Or.inr (Or.inl ⟨i, rfl, Or.inl ⟨a, hai, Or.inl rfl⟩, rfl⟩)
            have hst : Lc.toLTS.STr (gU m) (.vis (2 * a + 1)) (gBot m) :=
              (sTr_ne_tau_iff Lc.toLTS (NatAction.vis_ne_tau _)).mpr
                ⟨gSt i, gBot m, hstep1, hstep2, τSTr.refl⟩
            exact ⟨Sum.inr (gBot m), disjointUnion_sTr_inr_iff.mpr ⟨gBot m, rfl, hst⟩,
              Or.inl ⟨gBot m, rfl, rfl⟩⟩
          · obtain ⟨i, hiC', hai⟩ := hC' a ha
            have hstep1 : Lc.toLTS.τSTr (gU m) (gSt i) :=
              Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl, i, hiC', rfl⟩))
            have hstep2 : Lc.Tr (gSt i) (.vis (2 * a + 2)) (gBot m) :=
              Or.inr (Or.inl ⟨i, rfl, Or.inl ⟨a, hai, Or.inr rfl⟩, rfl⟩)
            have hst : Lc.toLTS.STr (gU m) (.vis (2 * a + 2)) (gBot m) :=
              (sTr_ne_tau_iff Lc.toLTS (NatAction.vis_ne_tau _)).mpr
                ⟨gSt i, gBot m, hstep1, hstep2, τSTr.refl⟩
            exact ⟨Sum.inr (gBot m), disjointUnion_sTr_inr_iff.mpr ⟨gBot m, rfl, hst⟩,
              Or.inl ⟨gBot m, rfl, rfl⟩⟩
          · obtain ⟨i₀, hi₀⟩ := hC'_ne
            have htau : Lc.toLTS.τSTr (gU m) (gBot m) :=
              Relation.ReflTransGen.tail
                (Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl, i₀, hi₀, rfl⟩)))
                (Or.inr (Or.inl ⟨i₀, rfl, Or.inr ⟨rfl, rfl⟩, rfl⟩))
            exact ⟨Sum.inr (gBot m),
              disjointUnion_sTr_inr_iff.mpr ⟨gBot m, rfl, (sTr_tau_iff _).mpr htau⟩,
              Or.inl ⟨gBot m, rfl, rfl⟩⟩
        · exact ⟨Sum.inr (gBot m),
            disjointUnion_sTr_inr_iff.mpr
              ⟨gBot m, rfl, STr.single (Or.inr (Or.inl ⟨i, rfl, hα, rfl⟩))⟩,
            Or.inl ⟨gBot m, rfl, rfl⟩⟩
    · cases a' with
      | inl p' => exact False.elim (disjointUnion_not_tr_inr_inl L.toLTS Lc.toLTS p α p' htr)
      | inr p' =>
        have hp' : Lc.Tr p α p' := (disjointUnion_tr_inr_inr L.toLTS Lc.toLTS).mp htr
        rcases hp' with ⟨rfl, rfl, i, rfl⟩ | ⟨i, rfl, hα, rfl⟩ | ⟨rfl, rfl, i, _, rfl⟩
        · exact ⟨Sum.inl (gSt i),
            disjointUnion_sTr_inl_iff.mpr ⟨gSt i, rfl, STr.single (Or.inl ⟨rfl, rfl, i, rfl⟩)⟩,
            Or.inr (Or.inl ⟨gSt i, rfl, rfl⟩)⟩
        · exact ⟨Sum.inl (gBot m),
            disjointUnion_sTr_inl_iff.mpr
              ⟨gBot m, rfl, STr.single (Or.inr (Or.inr ⟨i, rfl, hα, rfl⟩))⟩,
            Or.inr (Or.inl ⟨gBot m, rfl, rfl⟩)⟩
        · exact ⟨Sum.inl (gU m),
            disjointUnion_sTr_inl_iff.mpr ⟨gU m, rfl, (sTr_tau_iff _).mpr τSTr.refl⟩,
            Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩))⟩
    · cases a' with
      | inl p' => exact False.elim (disjointUnion_not_tr_inr_inl L.toLTS Lc.toLTS _ α p' htr)
      | inr p' =>
        have hp' : Lc.Tr (gSt i) α p' := (disjointUnion_tr_inr_inr L.toLTS Lc.toLTS).mp htr
        rcases hp' with ⟨h, _, _⟩ | ⟨j, hj, hα, rfl⟩ | ⟨h, _, _⟩
        · exact False.elim (gU_ne_gSt i h.symm)
        · have hij : i = j := gSt_injective hj
          subst hij
          exact ⟨Sum.inl (gBot m),
            disjointUnion_sTr_inl_iff.mpr
              ⟨gBot m, rfl, STr.single (Or.inr (Or.inl ⟨rfl, hsub_hat i hα, rfl⟩))⟩,
            Or.inr (Or.inl ⟨gBot m, rfl, rfl⟩)⟩
        · exact False.elim (gU_ne_gSt i h.symm)
    · cases a' with
      | inr p' => exact False.elim (disjointUnion_not_tr_inl_inr L.toLTS Lc.toLTS _ α p' htr)
      | inl p' =>
        exact False.elim (gadgetLTS_deadlock x U 𝒜 α p'
          ((disjointUnion_tr_inl_inl L.toLTS Lc.toLTS).mp htr))
    · cases a' with
      | inl p' => exact False.elim (disjointUnion_not_tr_inr_inl L.toLTS Lc.toLTS _ α p' htr)
      | inr p' =>
        have hp' : Lc.Tr (gBot m) α p' := (disjointUnion_tr_inr_inr L.toLTS Lc.toLTS).mp htr
        rcases hp' with ⟨h, _, _⟩ | ⟨i, h, _, _⟩ | ⟨h, _, _⟩
        · exact False.elim (gU_ne_gBot m h.symm)
        · exact False.elim (gBot_ne_gSt i h)
        · exact False.elim (gU_ne_gBot m h.symm)
  have hsim : IsSim (disjointUnion L.toLTS Lc.toLTS) x R := by
    cases x with
    | weakSim => exact (isSim_weakSim_iff _ _).mpr hweak
    | coupledSim =>
      rw [isSim_coupledSim_iff, isCoupledSimulation_iff]
      refine ⟨hweak, fun a b hab => ?_⟩
      rcases hab with ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
      · exact ⟨Sum.inr p, τSTr.refl, Or.inr (Or.inl ⟨p, rfl, rfl⟩)⟩
      · exact ⟨Sum.inl p, τSTr.refl, Or.inl ⟨p, rfl, rfl⟩⟩
      · exact ⟨Sum.inl (gBot m),
          disjointUnion_τSTr_inl_iff.mpr ⟨gBot m, rfl,
            Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩, rfl⟩))⟩,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨gSt i, rfl, rfl⟩)))⟩
      · have htau : Lc.toLTS.τSTr q (gBot m) := by
          rcases fin_cases_gadget q with rfl | rfl | ⟨i, rfl⟩
          · obtain ⟨i₀, hi₀⟩ := hC'_ne
            exact Relation.ReflTransGen.tail
              (Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl, i₀, hi₀, rfl⟩)))
              (Or.inr (Or.inl ⟨i₀, rfl, Or.inr ⟨rfl, rfl⟩, rfl⟩))
          · exact τSTr.refl
          · exact Relation.ReflTransGen.single (Or.inr (Or.inl ⟨i, rfl, Or.inr ⟨rfl, rfl⟩, rfl⟩))
        exact ⟨Sum.inr (gBot m),
          disjointUnion_τSTr_inr_iff.mpr ⟨gBot m, rfl, htau⟩,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨gBot m, rfl, rfl⟩)))⟩
      · have htau : L.toLTS.τSTr q (gBot m) :=
          (gadgetLTS_tauSTr_iff .coupledSim U 𝒜 q (gBot m)).mpr (Or.inr ⟨rfl, rfl⟩)
        exact ⟨Sum.inl (gBot m),
          disjointUnion_τSTr_inl_iff.mpr ⟨gBot m, rfl, htau⟩,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨gBot m, rfl, rfl⟩)))⟩
  rw [ltsEquiv_iff, crossSimEquiv_iff, simEquiv_iff]
  exact ⟨(simPreorder_iff _ _ _ _).mpr ⟨R, hsim, Or.inl ⟨gU m, rfl, rfl⟩⟩,
    (simPreorder_iff _ _ _ _).mpr ⟨R, hsim, Or.inr (Or.inl ⟨gU m, rfl, rfl⟩)⟩⟩

/-! ### Backward analysis: Conditions 1–5 and minimal cover extraction -/

private theorem minLTS_conditions_and_minCover_aux {x : SimKind} {U : List ℕ} {𝒜 : List (List ℕ)}
    (hnorm : NormalizedSystem U 𝒜) {State' : Type} {L' : PointedLTS State' NatAction}
    (hfin' : L'.IsFinite) (heq : LTSEquiv (gadgetLTS x U 𝒜) L' x) (hmin' : IsMinimal L' x) :
    ∃ (φ : Fin (𝒜.length + 2) ≃ State') (C' : Finset (Fin 𝒜.length)),
      φ (gU 𝒜.length) = L'.init ∧
      (∀ p, CrossSimEquiv (gadgetLTS x U 𝒜).toLTS L'.toLTS x p (φ p)) ∧
      (∀ i : Fin 𝒜.length, L'.Tr (φ (gU 𝒜.length)) (.vis 0) (φ (gSt i))) ∧
      (∀ i : Fin 𝒜.length, ∀ α ∈ hatSet x 𝒜[i], L'.Tr (φ (gSt i)) α (φ (gBot 𝒜.length))) ∧
      (∀ i : Fin 𝒜.length, i ∈ C' ↔ L'.Tr (φ (gU 𝒜.length)) HasTau.τ (φ (gSt i))) ∧
      (∀ a ∈ U, ∃ i ∈ C', a ∈ 𝒜[i]) ∧
      L'.stateCount = 𝒜.length + 2 ∧
      L'.trCount = baseTrCount x 𝒜 + C'.card ∧
      (∀ C : Finset (Fin 𝒜.length), (∀ a ∈ U, ∃ i ∈ C, a ∈ 𝒜[i]) → C'.card ≤ C.card) := by
  classical
  let m := 𝒜.length
  let L := gadgetLTS x U 𝒜
  have hfinL : L.IsFinite := gadgetLTS_isFinite x U 𝒜
  have hquotL : IsQuotient L.toLTS x := gadgetLTS_isQuotient hnorm
  have hdesatL : IsDesaturated L.toLTS x := gadgetLTS_isDesaturated x U 𝒜
  have hnoCovL : NoCovered L.toLTS x := gadgetLTS_noCovered hnorm
  have hquot' : IsQuotient L'.toLTS x := isQuotient_of_isMinimal hfin' hmin'
  have hnoInert' : NoInert L'.toLTS x := noInert_of_isMinimal hfin' hmin'
  -- Step 1 (Condition 1): build `φ : Fin (m + 2) ≃ State'` with `p ≡_x φ p`.
  have hinit_eq : CrossSimEquiv L.toLTS L'.toLTS x (gU m) L'.init := (ltsEquiv_iff _ _ _).mp heq
  have hex_state : ∀ p : Fin (m + 2), ∃ q' : State', CrossSimEquiv L.toLTS L'.toLTS x p q' := by
    intro p
    rcases fin_cases_gadget p with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨L'.init, hinit_eq⟩
    · obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil U hnorm.U_nonempty
      have htr : L.Tr (gU m) (.vis (2 * a₀ + 1)) (gBot m) :=
        Or.inr (Or.inl ⟨rfl, Or.inl ⟨a₀, ha₀, Or.inl rfl⟩, rfl⟩)
      obtain ⟨q', _, hq'⟩ :=
        sim_equiv_cross_of_desaturated_noCovered hdesatL hnoCovL htr hinit_eq
      exact ⟨q', hq'⟩
    · have htr : L.Tr (gU m) (.vis 0) (gSt i) := Or.inl ⟨rfl, rfl, i, rfl⟩
      obtain ⟨q', _, hq'⟩ :=
        sim_equiv_cross_of_desaturated_noCovered hdesatL hnoCovL htr hinit_eq
      exact ⟨q', hq'⟩
  let φ_fun : Fin (m + 2) → State' := fun p => (hex_state p).choose
  have hφ_eq : ∀ p, CrossSimEquiv L.toLTS L'.toLTS x p (φ_fun p) := fun p =>
    (hex_state p).choose_spec
  have hφ_inj : Function.Injective φ_fun := by
    intro p₁ p₂ h
    have h12 : SimEquiv L.toLTS x p₁ p₂ :=
      (simEquiv_iff_of_crossSimEquiv (hφ_eq p₁) (hφ_eq p₂)).mpr (h ▸ simEquiv_refl L'.toLTS x _)
    exact (isQuotient_iff L.toLTS x).mp hquotL p₁ p₂ h12
  have hcard_ge : m + 2 ≤ L'.stateCount := by
    have : Finite State' := hfin'.finite_state
    rw [PointedLTS.stateCount_eq_natCard]
    have := Nat.card_le_card_of_injective φ_fun hφ_inj
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using this
  have hL'_le_L := ((isMinimal_iff L' x).mp hmin') L hfinL (ltsEquiv_symm heq)
  have hL_states : L.stateCount = m + 2 := by
    rw [PointedLTS.stateCount_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hL'_states : L'.stateCount = m + 2 := by
    rw [PointedLTS.sizeLe_iff, hL_states] at hL'_le_L
    omega
  have hφ_bij : Function.Bijective φ_fun := by
    have : Finite State' := hfin'.finite_state
    let _ : Fintype State' := Fintype.ofFinite State'
    have hcard_eq : Fintype.card (Fin (m + 2)) = Fintype.card State' := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← PointedLTS.stateCount_eq_natCard,
        hL'_states]
    exact (Fintype.bijective_iff_injective_and_card φ_fun).mpr ⟨hφ_inj, hcard_eq⟩
  let φ : Fin (m + 2) ≃ State' := Equiv.ofBijective φ_fun hφ_bij
  have hφ_cross : ∀ p, CrossSimEquiv L.toLTS L'.toLTS x p (φ p) := hφ_eq
  have hφ_lr : ∀ p, SimPreorder (disjointUnion L.toLTS L'.toLTS) x (.inl p) (.inr (φ p)) :=
    fun p => ((simEquiv_iff _ _ _ _).mp ((crossSimEquiv_iff _ _ _ _ _).mp (hφ_cross p))).1
  have hφ_rl : ∀ p, SimPreorder (disjointUnion L.toLTS L'.toLTS) x (.inr (φ p)) (.inl p) :=
    fun p => ((simEquiv_iff _ _ _ _).mp ((crossSimEquiv_iff _ _ _ _ _).mp (hφ_cross p))).2
  have hφ_u : φ (gU m) = L'.init := by
    have heq_init : SimEquiv L'.toLTS x (φ (gU m)) L'.init :=
      (simEquiv_iff_of_crossSimEquiv (hφ_cross (gU m)) hinit_eq).mp (simEquiv_refl L.toLTS x _)
    exact (isQuotient_iff L'.toLTS x).mp hquot' _ _ heq_init
  have hφ_pre : ∀ p q, SimPreorder L'.toLTS x (φ p) (φ q) ↔ SimPreorder L.toLTS x p q := fun p q =>
    (simPreorder_iff_of_crossSimEquiv (hφ_cross p) (hφ_cross q)).symm
  have hφ_strict : ∀ p q, SimStrict L'.toLTS x (φ p) (φ q) ↔ SimStrict L.toLTS x p q := fun p q =>
    (simStrict_iff_of_crossSimEquiv (hφ_cross p) (hφ_cross q)).symm
  have hstep_L_to_L' : ∀ p q α, L.Tr p α q → L'.toLTS.STr (φ p) α (φ q) := by
    intro p q α htr
    obtain ⟨q', hst, hq'⟩ :=
      sim_equiv_cross_of_desaturated_noCovered hdesatL hnoCovL htr (hφ_cross p)
    have hq'_eq : q' = φ q := by
      have := (simEquiv_iff_of_crossSimEquiv hq' (hφ_cross q)).mp (simEquiv_refl L.toLTS x q)
      exact (isQuotient_iff L'.toLTS x).mp hquot' q' (φ q) this
    rwa [hq'_eq] at hst
  have hstep_L'_to_L : ∀ p q α, L'.toLTS.STr (φ p) α (φ q) →
      ∃ r, L.toLTS.STr p α r ∧ SimPreorder L.toLTS x q r := by
    intro p q α hst
    have hstD : (disjointUnion L.toLTS L'.toLTS).STr (Sum.inr (φ p)) α (Sum.inr (φ q)) :=
      disjointUnion_sTr_inr_iff.mpr ⟨φ q, rfl, hst⟩
    obtain ⟨w, hw, hqw⟩ := simPreorder_sTr (hφ_rl p) hstD
    obtain ⟨r, rfl, hpr⟩ := disjointUnion_sTr_inl_iff.mp hw
    have hqr : SimPreorder L.toLTS x q r :=
      simPreorder_disjointUnion_inl_iff.mp (simPreorder_trans (hφ_lr q) hqw)
    exact ⟨r, hpr, hqr⟩
  have hhas_vis : ∀ p : Fin (m + 2), p ≠ gBot m →
      ∃ β q', β ≠ HasTau.τ ∧ L'.toLTS.STr (φ p) β q' := by
    intro p hp
    rcases fin_cases_gadget p with rfl | rfl | ⟨i, rfl⟩
    · obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil U hnorm.U_nonempty
      obtain ⟨i₀, _⟩ := hnorm.covers a₀ ha₀
      exact ⟨.vis 0, φ (gSt i₀), NatAction.vis_ne_tau 0,
        hstep_L_to_L' _ _ _ (Or.inl ⟨rfl, rfl, i₀, rfl⟩)⟩
    · exact False.elim (hp rfl)
    · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil 𝒜[i]
        (hnorm.mem_sub 𝒜[i] (List.getElem_mem i.isLt)).2.1
      exact ⟨.vis (2 * a + 1), φ (gBot m), NatAction.vis_ne_tau _,
        hstep_L_to_L' _ _ _ (Or.inr (Or.inr ⟨i, rfl, Or.inl ⟨a, ha, Or.inl rfl⟩, rfl⟩))⟩
  have hL'_no_two_non_b : ∀ {α β : NatAction} {q₁ q₂ : State'},
      α ≠ HasTau.τ → α ≠ .vis 0 → β ≠ HasTau.τ →
      L'.toLTS.STr (φ (gU m)) α q₁ → L'.toLTS.STr q₁ β q₂ → False := by
    intro α β q₁ q₂ hατ hαb hβτ s1 s2
    have s1D := disjointUnion_sTr_inr_iff (lts₁ := L.toLTS).mpr ⟨q₁, rfl, s1⟩
    have s2D := disjointUnion_sTr_inr_iff (lts₁ := L.toLTS).mpr ⟨q₂, rfl, s2⟩
    obtain ⟨w1, hw1, hq1⟩ := simPreorder_sTr (hφ_rl (gU m)) s1D
    obtain ⟨r1, rfl, hr1⟩ := disjointUnion_sTr_inl_iff.mp hw1
    obtain ⟨w2, hw2, _⟩ := simPreorder_sTr hq1 s2D
    obtain ⟨r2, rfl, hr2⟩ := disjointUnion_sTr_inl_iff.mp hw2
    exact gadgetLTS_no_two_non_b_vis hατ hαb hβτ hr1 hr2
  have hL'_no_three_vis : ∀ {α₁ α₂ α₃ : NatAction} {q₁ q₂ q₃ : State'},
      α₁ ≠ HasTau.τ → α₂ ≠ HasTau.τ → α₃ ≠ HasTau.τ →
      L'.toLTS.STr (φ (gU m)) α₁ q₁ → L'.toLTS.STr q₁ α₂ q₂ → L'.toLTS.STr q₂ α₃ q₃ → False := by
    intro α₁ α₂ α₃ q₁ q₂ q₃ h1τ h2τ h3τ s1 s2 s3
    have s1D := disjointUnion_sTr_inr_iff (lts₁ := L.toLTS).mpr ⟨q₁, rfl, s1⟩
    have s2D := disjointUnion_sTr_inr_iff (lts₁ := L.toLTS).mpr ⟨q₂, rfl, s2⟩
    have s3D := disjointUnion_sTr_inr_iff (lts₁ := L.toLTS).mpr ⟨q₃, rfl, s3⟩
    obtain ⟨w1, hw1, hq1⟩ := simPreorder_sTr (hφ_rl (gU m)) s1D
    obtain ⟨r1, rfl, hr1⟩ := disjointUnion_sTr_inl_iff.mp hw1
    obtain ⟨w2, hw2, hq2⟩ := simPreorder_sTr hq1 s2D
    obtain ⟨r2, rfl, hr2⟩ := disjointUnion_sTr_inl_iff.mp hw2
    obtain ⟨w3, hw3, _⟩ := simPreorder_sTr hq2 s3D
    obtain ⟨r3, rfl, hr3⟩ := disjointUnion_sTr_inl_iff.mp hw3
    exact gadgetLTS_no_three_vis h1τ h2τ h3τ hr1 hr2 hr3
  -- Step 2 (Condition 2): `φ u →^{vis 0} φ (st i)` for all `i`.
  have hcond2 : ∀ i : Fin m, L'.Tr (φ (gU m)) (.vis 0) (φ (gSt i)) := by
    intro i
    have hst := hstep_L_to_L' (gU m) (gSt i) (.vis 0) (Or.inl ⟨rfl, rfl, i, rfl⟩)
    rcases (sTr_ne_tau_iff L'.toLTS (NatAction.vis_ne_tau 0)).mp hst with
      ⟨r₁', r₂', h1, hstep, h2⟩
    obtain ⟨p₁, rfl⟩ := φ.surjective r₁'
    obtain ⟨p₂, rfl⟩ := φ.surjective r₂'
    have hp₁ : p₁ = gU m := by
      obtain ⟨r, hpr, _⟩ := hstep_L'_to_L p₁ p₂ (.vis 0) (STr.single hstep)
      obtain ⟨r₀, hstep₀, _⟩ := (gadgetLTS_vis_sTr_iff x U 𝒜 (NatAction.vis_ne_tau 0)).mp hpr
      rcases hstep₀ with ⟨rfl, _, _⟩ | ⟨_, hα, _⟩ | ⟨_, _, hα, _⟩
      · rfl
      · exact False.elim (vis_zero_not_mem_hatSet x U hα)
      · exact False.elim (vis_zero_not_mem_hatSet x 𝒜[_] hα)
    have hst_le_p₂ : SimPreorder L.toLTS x (gSt i) p₂ :=
      (hφ_pre (gSt i) p₂).mp (simPreorder_of_tauSTr h2)
    have hp₂ : p₂ = gSt i := by
      rcases (gadgetLTS_simPreorder_iff hnorm (gSt i) p₂).mp hst_le_p₂ with h | h | ⟨rfl, _⟩
      · exact h.symm
      · exact False.elim (gBot_ne_gSt i h.symm)
      · rw [hp₁] at hstep
        obtain ⟨r, hur, hu_le_r⟩ := hstep_L'_to_L (gU m) (gU m) (.vis 0) (STr.single hstep)
        have hr_eq_u : r = gU m := by
          rcases (gadgetLTS_simPreorder_iff hnorm (gU m) r).mp hu_le_r with h | h | ⟨rfl, _⟩
          · exact h.symm
          · exact False.elim (gU_ne_gBot m h)
          · rfl
        subst hr_eq_u
        obtain ⟨r₀, hstep₀, htau₀⟩ := (gadgetLTS_vis_sTr_iff x U 𝒜 (NatAction.vis_ne_tau 0)).mp hur
        rcases hstep₀ with ⟨_, _, j, rfl⟩ | ⟨_, hα, _⟩ | ⟨j, h, _, _⟩
        · rcases (gadgetLTS_tauSTr_iff x U 𝒜 (gSt j) (gU m)).mp htau₀ with h | ⟨_, h⟩
          · exact False.elim (gU_ne_gSt j h.symm)
          · exact False.elim (gU_ne_gBot m h)
        · exact False.elim (vis_zero_not_mem_hatSet x U hα)
        · exact False.elim (gU_ne_gSt j h)
    rw [hp₁, hp₂] at hstep
    exact hstep
  -- Step 3 (Condition 3): `φ (st i) →^α φ bot` for all `i`, `α ∈ hatSet x 𝒜[i]`.
  have hcond3 : ∀ i : Fin m, ∀ α ∈ hatSet x 𝒜[i], L'.Tr (φ (gSt i)) α (φ (gBot m)) := by
    intro i α hα
    have hst := hstep_L_to_L' (gSt i) (gBot m) α (Or.inr (Or.inr ⟨i, rfl, hα, rfl⟩))
    by_cases hατ : α = HasTau.τ
    · subst hατ
      have htau : L'.toLTS.τSTr (φ (gSt i)) (φ (gBot m)) := (sTr_tau_iff _).mp hst
      rcases Relation.ReflTransGen.cases_head htau with heq' | ⟨r', hstep, _⟩
      · exact False.elim (gBot_ne_gSt i (φ.injective heq').symm)
      · obtain ⟨r, rfl⟩ := φ.surjective r'
        have hstrict : SimStrict L.toLTS x r (gSt i) :=
          (hφ_strict r (gSt i)).mp (simStrict_of_tau_tr_of_noInert hnoInert' hstep)
        have hr_bot : r = gBot m := by
          rcases (simStrict_iff L.toLTS x r (gSt i)).mp hstrict with ⟨hle, hnle⟩
          rcases (gadgetLTS_simPreorder_iff hnorm r (gSt i)).mp hle with h | h | ⟨h, _⟩
          · exact False.elim (hnle (h ▸ simPreorder_refl L.toLTS x _))
          · exact h
          · exact False.elim (gU_ne_gSt i h.symm)
        rwa [hr_bot] at hstep
    · rcases (sTr_ne_tau_iff L'.toLTS hατ).mp hst with ⟨r₁', r₂', h1, hstep, h2⟩
      obtain ⟨p₁, rfl⟩ := φ.surjective r₁'
      obtain ⟨p₂, rfl⟩ := φ.surjective r₂'
      have hp₁_le : SimPreorder L.toLTS x p₁ (gSt i) :=
        (hφ_pre p₁ (gSt i)).mp (simPreorder_of_tauSTr h1)
      have hp₁ : p₁ = gSt i := by
        rcases (gadgetLTS_simPreorder_iff hnorm p₁ (gSt i)).mp hp₁_le with rfl | rfl | ⟨h, _⟩
        · rfl
        · obtain ⟨r, hbot, _⟩ := hstep_L'_to_L (gBot m) p₂ α (STr.single hstep)
          obtain ⟨r₀, hstep₀, _⟩ := (gadgetLTS_vis_sTr_iff x U 𝒜 hατ).mp hbot
          exact False.elim (gadgetLTS_deadlock x U 𝒜 α r₀ hstep₀)
        · exact False.elim (gU_ne_gSt i h.symm)
      have hp₂ : p₂ = gBot m := by
        by_contra hne
        obtain ⟨β, q₃, hβτ, hβst⟩ := hhas_vis p₂ hne
        rw [hp₁] at hstep
        exact hL'_no_three_vis (NatAction.vis_ne_tau 0) hατ hβτ
          (STr.single (hcond2 i)) (STr.single hstep) hβst
      rw [hp₁, hp₂] at hstep
      exact hstep
  -- Step 4 (Condition 4): for each `a ∈ U`, `∃ i, a ∈ 𝒜[i] ∧ L'.Tr (φ u) τ (φ (st i))`.
  have hcond4 : ∀ a ∈ U, ∃ i : Fin m, a ∈ 𝒜[i] ∧ L'.Tr (φ (gU m)) HasTau.τ (φ (gSt i)) := by
    intro a haU
    let α₁ : NatAction := .vis (2 * a + 1)
    let α₂ : NatAction := .vis (2 * a + 2)
    have hα₁τ : α₁ ≠ HasTau.τ := NatAction.vis_ne_tau _
    have hα₂τ : α₂ ≠ HasTau.τ := NatAction.vis_ne_tau _
    have hα₁b : α₁ ≠ .vis 0 := by intro h; have := NatAction.vis.inj h; omega
    have hα₂b : α₂ ≠ .vis 0 := by intro h; have := NatAction.vis.inj h; omega
    have hα₁₂ : α₁ ≠ α₂ := by intro h; have := NatAction.vis.inj h; omega
    have hst₁ := hstep_L_to_L' (gU m) (gBot m) α₁
      (Or.inr (Or.inl ⟨rfl, Or.inl ⟨a, haU, Or.inl rfl⟩, rfl⟩))
    have hst₂ := hstep_L_to_L' (gU m) (gBot m) α₂
      (Or.inr (Or.inl ⟨rfl, Or.inl ⟨a, haU, Or.inr rfl⟩, rfl⟩))
    rcases (sTr_ne_tau_iff L'.toLTS hα₁τ).mp hst₁ with ⟨r₁', q₁', h1_tau, h1_step, _⟩
    rcases (sTr_ne_tau_iff L'.toLTS hα₂τ).mp hst₂ with ⟨r₂', q₂', h2_tau, h2_step, _⟩
    obtain ⟨p₁, rfl⟩ := φ.surjective r₁'
    obtain ⟨q₁, rfl⟩ := φ.surjective q₁'
    obtain ⟨p₂, rfl⟩ := φ.surjective r₂'
    obtain ⟨q₂, rfl⟩ := φ.surjective q₂'
    have htarget_bot : ∀ {α : NatAction} {p q : Fin (m + 2)}, α ≠ HasTau.τ → α ≠ .vis 0 →
        L'.toLTS.τSTr (φ (gU m)) (φ p) → L'.Tr (φ p) α (φ q) → q = gBot m := by
      intro α p q hατ hαb htau hstep
      by_contra hne
      obtain ⟨β, q₃, hβτ, hβst⟩ := hhas_vis q hne
      have hαst : L'.toLTS.STr (φ (gU m)) α (φ q) :=
        (sTr_ne_tau_iff L'.toLTS hατ).mpr ⟨φ p, φ q, htau, hstep, τSTr.refl⟩
      exact hL'_no_two_non_b hατ hαb hβτ hαst hβst
    have hq₁_bot : q₁ = gBot m := htarget_bot hα₁τ hα₁b h1_tau h1_step
    have hq₂_bot : q₂ = gBot m := htarget_bot hα₂τ hα₂b h2_tau h2_step
    rw [hq₁_bot] at h1_step
    rw [hq₂_bot] at h2_step
    have htau_single : ∀ i : Fin m, L'.toLTS.τSTr (φ (gU m)) (φ (gSt i)) →
        L'.Tr (φ (gU m)) HasTau.τ (φ (gSt i)) := by
      intro i htau
      rcases Relation.ReflTransGen.cases_head htau with heq' | ⟨mid', hstep, hrest⟩
      · exact False.elim (gU_ne_gSt i (φ.injective heq'))
      · obtain ⟨mid, rfl⟩ := φ.surjective mid'
        have hstrict : SimStrict L.toLTS x mid (gU m) :=
          (hφ_strict mid (gU m)).mp (simStrict_of_tau_tr_of_noInert hnoInert' hstep)
        have hle_mid : SimPreorder L.toLTS x (gSt i) mid :=
          (hφ_pre (gSt i) mid).mp (simPreorder_of_tauSTr hrest)
        rcases (gadgetLTS_simPreorder_iff hnorm (gSt i) mid).mp hle_mid with h | h | ⟨rfl, _⟩
        · rwa [← h] at hstep
        · exact False.elim (gBot_ne_gSt i h.symm)
        · exact False.elim (((simStrict_iff L.toLTS x (gU m) (gU m)).mp hstrict).2
            (simPreorder_refl L.toLTS x _))
    rcases fin_cases_gadget p₁ with rfl | rfl | ⟨i, rfl⟩
    · rcases fin_cases_gadget p₂ with rfl | rfl | ⟨i, rfl⟩
      · obtain ⟨i, hai⟩ := hnorm.covers a haU
        by_cases hτi : L'.Tr (φ (gU m)) HasTau.τ (φ (gSt i))
        · exact ⟨i, hai, hτi⟩
        · exfalso
          have hsti_lt_u : SimStrict L'.toLTS x (φ (gSt i)) (φ (gU m)) := by
            rw [hφ_strict, simStrict_iff, gadgetLTS_simPreorder_iff hnorm,
              gadgetLTS_simPreorder_iff hnorm]
            refine ⟨Or.inr (Or.inr ⟨rfl, (gU_ne_gSt i).symm⟩), ?_⟩
            rintro (h | h | ⟨h, _⟩)
            · exact gU_ne_gSt i h
            · exact gU_ne_gBot m h
            · exact gU_ne_gSt i h.symm
          have hsti_le_u : SimPreorder L'.toLTS x (φ (gSt i)) (φ (gU m)) := hsti_lt_u.le
          let L₁ := saturateStep L' (φ (gU m)) (φ (gSt i))
          have hfin₁ : L₁.IsFinite := saturateStep_isFinite hfin'
          have heq₁ : LTSEquiv L₁ L' x := ltsEquiv_symm (saturateStep_ltsEquiv hsti_le_u)
          have hquot₁ : IsQuotient L₁.toLTS x := saturateStep_isQuotient hquot' hsti_le_u
          have hnoInert₁ : NoInert L₁.toLTS x := saturateStep_noInert hnoInert' hsti_lt_u
          have hcov_in_L₁ : ∀ α, L'.Tr (φ (gU m)) α (φ (gBot m)) →
              L'.Tr (φ (gSt i)) α (φ (gBot m)) →
              IsCovered L₁.toLTS x (φ (gU m)) α (φ (gBot m)) := by
            intro α huα hsα
            refine (isCovered_iff L₁.toLTS x _ _ _).mpr ⟨φ (gSt i), φ (gBot m), ?_⟩
            rw [coveredBy_iff]
            exact ⟨(saturateStep_tr_iff L' _ _ _ _ _).mpr (Or.inl huα),
              (saturateStep_tr_iff L' _ _ _ _ _).mpr (Or.inl hsα),
              Relation.ReflTransGen.single
                ((saturateStep_tr_iff L' _ _ _ _ _).mpr (Or.inr ⟨rfl, rfl, rfl⟩)),
              simPreorder_refl L₁.toLTS x _,
              fun h => gU_ne_gSt i (φ.injective (Prod.mk.inj h).1)⟩
          have hcov₁ := hcov_in_L₁ α₁ h1_step (hcond3 i α₁ (Or.inl ⟨a, hai, Or.inl rfl⟩))
          have hcov₂ := hcov_in_L₁ α₂ h2_step (hcond3 i α₂ (Or.inl ⟨a, hai, Or.inr rfl⟩))
          let L₂ := L₁.removeTransitions {(φ (gU m), α₁, φ (gBot m))}
          have hfin₂ : L₂.IsFinite := hfin₁.removeTransitions _
          have heq₂ : LTSEquiv L₂ L₁ x := ltsEquiv_symm (removeCovered_ltsEquiv hnoInert₁ hcov₁)
          have hnoInert₂ : NoInert L₂.toLTS x := removeCovered_noInert hnoInert₁ hcov₁
          have hcov₂_in_L₂ : IsCovered L₂.toLTS x (φ (gU m)) α₂ (φ (gBot m)) :=
            covered_persist_of_isQuotient hnoInert₁ hquot₁ hcov₁ hcov₂
              (fun h => hα₁₂ (Prod.mk.inj (Prod.mk.inj h).2).1)
          let L₃ := L₂.removeTransitions {(φ (gU m), α₂, φ (gBot m))}
          have heq₃ : LTSEquiv L' L₃ x :=
            ltsEquiv_symm (ltsEquiv_trans
              (ltsEquiv_symm (removeCovered_ltsEquiv hnoInert₂ hcov₂_in_L₂))
              (ltsEquiv_trans heq₂ heq₁))
          have hcard₁ : L₁.trCount = L'.trCount + 1 := by
            rw [PointedLTS.trCount_eq_ncard, PointedLTS.trCount_eq_ncard]
            have hset : L₁.trSet = insert (φ (gU m), HasTau.τ, φ (gSt i)) L'.trSet := by
              ext ⟨s, β, t⟩
              simp only [L₁, PointedLTS.mem_trSet_iff, saturateStep_tr_iff, Set.mem_insert_iff,
                Prod.mk.injEq]
              tauto
            rw [hset, Set.ncard_insert_of_notMem (by
              intro h; exact hτi ((PointedLTS.mem_trSet_iff L').mp h)) hfin'.finite_tr]
          have hcard₂ : L₂.trCount = L₁.trCount - 1 := by
            rw [PointedLTS.trCount_eq_ncard, PointedLTS.trCount_eq_ncard,
              L₁.removeTransitions_trSet]
            have hmem₁ : (φ (gU m), α₁, φ (gBot m)) ∈ L₁.trSet :=
              (PointedLTS.mem_trSet_iff L₁).mpr
                ((saturateStep_tr_iff L' _ _ _ _ _).mpr (Or.inl h1_step))
            exact Set.ncard_sdiff_singleton_of_mem hmem₁
          have hcard₃ : L₃.trCount = L₂.trCount - 1 := by
            rw [PointedLTS.trCount_eq_ncard, PointedLTS.trCount_eq_ncard,
              L₂.removeTransitions_trSet]
            have hmem₂ : (φ (gU m), α₂, φ (gBot m)) ∈ L₂.trSet := by
              rw [PointedLTS.mem_trSet_iff, PointedLTS.removeTransitions_tr_iff]
              exact ⟨(saturateStep_tr_iff L' _ _ _ _ _).mpr (Or.inl h2_step),
                fun h => hα₁₂ (Prod.mk.inj (Prod.mk.inj (Set.mem_singleton_iff.mp h)).2).1.symm⟩
            exact Set.ncard_sdiff_singleton_of_mem hmem₂
          have htr_ge2 : 2 ≤ L'.trCount := by
            rw [PointedLTS.trCount_eq_ncard]
            have hsub : {(φ (gU m), α₁, φ (gBot m)), (φ (gU m), α₂, φ (gBot m))} ⊆ L'.trSet := by
              intro t ht; rcases ht with rfl | rfl
              · exact (PointedLTS.mem_trSet_iff L').mpr h1_step
              · exact (PointedLTS.mem_trSet_iff L').mpr h2_step
            have hpair : ({(φ (gU m), α₁, φ (gBot m)), (φ (gU m), α₂, φ (gBot m))} :
                Set _).ncard = 2 := Set.ncard_pair fun h =>
              hα₁₂ (Prod.mk.inj (Prod.mk.inj h).2).1
            exact hpair ▸ Set.ncard_le_ncard hsub hfin'.finite_tr
          have hle := ((isMinimal_iff L' x).mp hmin') L₃ (hfin₂.removeTransitions _) heq₃
          rw [PointedLTS.sizeLe_iff] at hle
          have hst₃ : L₃.stateCount = L'.stateCount := by
            rw [PointedLTS.stateCount_eq_natCard, PointedLTS.stateCount_eq_natCard]
          omega
      · obtain ⟨r, hbot, _⟩ := hstep_L'_to_L (gBot m) (gBot m) α₂ (STr.single h2_step)
        obtain ⟨r₀, hstep₀, _⟩ := (gadgetLTS_vis_sTr_iff x U 𝒜 hα₂τ).mp hbot
        exact False.elim (gadgetLTS_deadlock x U 𝒜 α₂ r₀ hstep₀)
      · obtain ⟨r, hst_i, _⟩ := hstep_L'_to_L (gSt i) (gBot m) α₂ (STr.single h2_step)
        obtain ⟨r₀, hstep₀, _⟩ := (gadgetLTS_vis_sTr_iff x U 𝒜 hα₂τ).mp hst_i
        have hai : a ∈ 𝒜[i] := by
          rcases hstep₀ with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨j, hj, hα, _⟩
          · exact False.elim (gU_ne_gSt i h.symm)
          · exact False.elim (gU_ne_gSt i h.symm)
          · have hij : i = j := gSt_injective hj; subst hij
            exact vis_even_mem_hatSet_iff.mp hα
        exact ⟨i, hai, htau_single i h2_tau⟩
    · obtain ⟨r, hbot, _⟩ := hstep_L'_to_L (gBot m) (gBot m) α₁ (STr.single h1_step)
      obtain ⟨r₀, hstep₀, _⟩ := (gadgetLTS_vis_sTr_iff x U 𝒜 hα₁τ).mp hbot
      exact False.elim (gadgetLTS_deadlock x U 𝒜 α₁ r₀ hstep₀)
    · obtain ⟨r, hst_i, _⟩ := hstep_L'_to_L (gSt i) (gBot m) α₁ (STr.single h1_step)
      obtain ⟨r₀, hstep₀, _⟩ := (gadgetLTS_vis_sTr_iff x U 𝒜 hα₁τ).mp hst_i
      have hai : a ∈ 𝒜[i] := by
        rcases hstep₀ with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨j, hj, hα, _⟩
        · exact False.elim (gU_ne_gSt i h.symm)
        · exact False.elim (gU_ne_gSt i h.symm)
        · have hij : i = j := gSt_injective hj; subst hij
          exact vis_odd_mem_hatSet_iff.mp hα
      exact ⟨i, hai, htau_single i h1_tau⟩
  -- Step 5: define `C'`, count transitions, and squeeze with `coverLTS`.
  let C' : Finset (Fin m) := Finset.univ.filter fun i => L'.Tr (φ (gU m)) HasTau.τ (φ (gSt i))
  have hC'_iff : ∀ i : Fin m, i ∈ C' ↔ L'.Tr (φ (gU m)) HasTau.τ (φ (gSt i)) := by
    intro i; simp [C']
  have hC'_cov : ∀ a ∈ U, ∃ i ∈ C', a ∈ 𝒜[i] := by
    intro a haU
    obtain ⟨i, hai, hτi⟩ := hcond4 a haU
    exact ⟨i, (hC'_iff i).mpr hτi, hai⟩
  let mapTr : Fin (m + 2) × NatAction × Fin (m + 2) → State' × NatAction × State' :=
    fun t => (φ t.1, t.2.1, φ t.2.2)
  have hmap_inj : Function.Injective mapTr := by
    intro ⟨p₁, α₁, q₁⟩ ⟨p₂, α₂, q₂⟩ h
    simp only [mapTr, Prod.mk.injEq] at h
    exact Prod.ext (φ.injective h.1) (Prod.ext h.2.1 (φ.injective h.2.2))
  have hsub_tr : mapTr '' (coverLTS x 𝒜 C').trSet ⊆ L'.trSet := by
    rintro _ ⟨⟨p, α, q⟩, hmem, rfl⟩
    have htr := (PointedLTS.mem_trSet_iff (coverLTS x 𝒜 C')).mp hmem
    rw [PointedLTS.mem_trSet_iff]
    rcases htr with ⟨rfl, rfl, i, rfl⟩ | ⟨i, rfl, hα, rfl⟩ | ⟨rfl, rfl, i, hiC', rfl⟩
    · exact hcond2 i
    · exact hcond3 i α hα
    · exact (hC'_iff i).mp hiC'
  have ⟨hcov_fin, hcov_st, hcov_tr⟩ := coverLTS_isFinite_and_size x hnorm C'
  have htr_ge : baseTrCount x 𝒜 + C'.card ≤ L'.trCount := by
    rw [← hcov_tr, PointedLTS.trCount_eq_ncard, PointedLTS.trCount_eq_ncard,
      ← Set.ncard_image_of_injective (coverLTS x 𝒜 C').trSet hmap_inj]
    exact Set.ncard_le_ncard hsub_tr hfin'.finite_tr
  have hcov_eq : LTSEquiv L' (coverLTS x 𝒜 C') x :=
    ltsEquiv_trans (ltsEquiv_symm heq) (coverLTS_ltsEquiv_gadgetLTS hnorm hC'_cov)
  have hle_cov := ((isMinimal_iff L' x).mp hmin') (coverLTS x 𝒜 C') hcov_fin hcov_eq
  rw [PointedLTS.sizeLe_iff, hL'_states, hcov_st, hcov_tr] at hle_cov
  have htr_eq : L'.trCount = baseTrCount x 𝒜 + C'.card := by omega
  have hC'_opt : ∀ C : Finset (Fin m), (∀ a ∈ U, ∃ i ∈ C, a ∈ 𝒜[i]) → C'.card ≤ C.card := by
    intro C hC
    have ⟨hC_fin, hC_st, hC_tr⟩ := coverLTS_isFinite_and_size x hnorm C
    have hC_eq : LTSEquiv L' (coverLTS x 𝒜 C) x :=
      ltsEquiv_trans (ltsEquiv_symm heq) (coverLTS_ltsEquiv_gadgetLTS hnorm hC)
    have hleC := ((isMinimal_iff L' x).mp hmin') (coverLTS x 𝒜 C) hC_fin hC_eq
    rw [PointedLTS.sizeLe_iff, hL'_states, hC_st, htr_eq, hC_tr] at hleC
    omega
  exact ⟨φ, C', hφ_u, hφ_cross, hcond2, hcond3, hC'_iff, hC'_cov, hL'_states, htr_eq, hC'_opt⟩

/-- Structural characterization of any minimal LTS equivalent to `(redFinLTS x U 𝒜).toPointedLTS`
for a coverable Set Cover instance with nonempty ground set (`main.tex:1449-1516`). -/
theorem minLTS_conditions_and_minCover (x : SimKind) {S : SetSystem} (hcov : S.Coverable)
    (hne : S.ground ≠ []) {State' : Type} {L' : PointedLTS State' NatAction}
    (hfin' : L'.IsFinite)
    (heq : LTSEquiv (redFinLTS x (dedupNat S.ground) (maximalAntichain S)).toPointedLTS L' x)
    (hmin' : IsMinimal L' x) :
    let 𝒜 := maximalAntichain S
    ∃ (C' : Finset (Fin 𝒜.length)),
      (∀ a ∈ dedupNat S.ground, ∃ i ∈ C', a ∈ 𝒜[i]) ∧
      L'.stateCount = 𝒜.length + 2 ∧
      L'.trCount = baseTrCount x 𝒜 + C'.card ∧
      (∀ C : Finset (Fin 𝒜.length), (∀ a ∈ dedupNat S.ground, ∃ i ∈ C, a ∈ 𝒜[i]) →
        C'.card ≤ C.card) := by
  have hnorm := maximalAntichain_normalized hcov hne
  have hiso := gadgetLTS_iso_redFinLTS x (dedupNat S.ground) (maximalAntichain S)
  have heq_g : LTSEquiv (gadgetLTS x (dedupNat S.ground) (maximalAntichain S)) L' x :=
    ltsEquiv_trans (PointedLTS.IsIso.ltsEquiv ((PointedLTS.isIso_iff _ _).mpr ⟨hiso⟩)) heq
  obtain ⟨_, C', _, _, _, _, _, hC'cov, hst, htr, hopt⟩ :=
    minLTS_conditions_and_minCover_aux hnorm hfin' heq_g hmin'
  exact ⟨C', hC'cov, hst, htr, hopt⟩

end Gadget

/-! ### Correctness of the reduction and Theorem `minhard` -/

/-- Exact membership equivalence for the Set Cover reduction `setCoverToMinLTS x`. -/
theorem mem_setCover_iff_mem_minimisationProblem (x : SimKind) (p : SetSystem × ℕ) :
    p ∈ SetCover ↔ setCoverToMinLTS x p ∈ MinimisationProblem x := by
  rcases p with ⟨S, k⟩
  rw [setCoverToMinLTS_eq]
  by_cases hcovB : S.coverableBool = true
  · simp only [hcovB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hcov : S.Coverable := (SetSystem.coverableBool_eq_true_iff S).mp hcovB
    by_cases hemp : S.ground.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      have hnil : S.ground = [] := List.isEmpty_iff.mp hemp
      constructor
      · intro _
        rw [mem_minimisationProblem_iff]
        dsimp only
        let G₀ : FinLTS := ⟨[], 0, []⟩
        refine ⟨FinLTSState G₀, G₀.toPointedLTS, G₀.toPointedLTS_isFinite,
          ltsEquiv_refl _ x, Or.inr ⟨?_, ?_⟩⟩
        · rw [PointedLTS.stateCount_eq_natCard]
          have huniq : Unique (FinLTSState G₀) :=
            ⟨⟨⟨0, List.mem_cons_self⟩⟩, fun ⟨a, ha⟩ => Subtype.ext (by simpa [G₀] using ha)⟩
          exact Nat.card_unique
        · rw [PointedLTS.trCount_eq_ncard]
          have hempty : G₀.toPointedLTS.trSet = ∅ := by
            ext ⟨p, α, q⟩; simp [PointedLTS.mem_trSet_iff, FinLTS.toPointedLTS_tr_iff, G₀]
          rw [hempty, Set.ncard_empty]
      · intro _
        exact ⟨∅, fun u hu => by rw [hnil] at hu; exact False.elim (List.not_mem_nil hu),
          Nat.zero_le k⟩
    · have hempF : S.ground.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hempF, Bool.false_eq_true, ↓reduceIte]
      have hne : S.ground ≠ [] := fun h => hemp (by simp [h])
      have hnorm := maximalAntichain_normalized hcov hne
      set U := dedupNat S.ground
      set 𝒜 := maximalAntichain S
      have hiso := gadgetLTS_iso_redFinLTS x U 𝒜
      rw [setCover_iff_maximalAntichain hcov hne k, mem_minimisationProblem_iff]
      dsimp only
      constructor
      · rintro ⟨C', hC'cov, hC'card⟩
        have ⟨hfinC, hstC, htrC⟩ := coverLTS_isFinite_and_size x hnorm C'
        have heqC : LTSEquiv (redFinLTS x U 𝒜).toPointedLTS (coverLTS x 𝒜 C') x :=
          ltsEquiv_trans
            (ltsEquiv_symm (PointedLTS.IsIso.ltsEquiv ((PointedLTS.isIso_iff _ _).mpr ⟨hiso⟩)))
            (coverLTS_ltsEquiv_gadgetLTS hnorm hC'cov)
        exact ⟨Fin (𝒜.length + 2), coverLTS x 𝒜 C', hfinC, heqC, Or.inr ⟨hstC, by omega⟩⟩
      · rintro ⟨State₀, L₀, hfin₀, heq₀, hsz₀⟩
        have : Finite State₀ := hfin₀.finite_state
        have hfin' : (minQuotient L₀ x).IsFinite := minQuotient_isFinite hfin₀ x
        have heq_L' : LTSEquiv (redFinLTS x U 𝒜).toPointedLTS (minQuotient L₀ x) x :=
          ltsEquiv_trans heq₀ (ltsEquiv_symm (minQuotient_ltsEquiv hfin₀ x))
        have hmin' : IsMinimal (minQuotient L₀ x) x := minQuotient_isMinimal hfin₀ x
        have hle' := minQuotient_sizeLe hfin₀ x
        rw [PointedLTS.sizeLe_iff] at hle'
        obtain ⟨C', hC'cov, hst', htr', _⟩ :=
          minLTS_conditions_and_minCover x hcov hne hfin' heq_L' hmin'
        refine ⟨C', hC'cov, ?_⟩
        change (minQuotient L₀ x).stateCount = 𝒜.length + 2 at hst'
        change (minQuotient L₀ x).trCount = baseTrCount x 𝒜 + C'.card at htr'
        omega
  · have hcovF : S.coverableBool = false := Bool.eq_false_iff.mpr hcovB
    have hnotCov : ¬ S.Coverable := fun h =>
      hcovB ((SetSystem.coverableBool_eq_true_iff S).mpr h)
    simp only [hcovF, Bool.not_false, ↓reduceIte]
    constructor
    · rintro ⟨C, hC, _⟩
      exact False.elim (hnotCov ⟨C, hC⟩)
    · rw [mem_minimisationProblem_iff]
      dsimp only
      rintro ⟨State', L', hfin', _, hsz⟩
      have : Finite State' := hfin'.finite_state
      have : Nonempty State' := ⟨L'.init⟩
      have hpos : 0 < L'.stateCount := by
        rw [PointedLTS.stateCount_eq_natCard]
        exact Nat.card_pos
      omega

/-- Polynomial-time many-one reduction from unweighted Set Cover to `MinimisationProblem x`. -/
theorem polyTimeReducible_setCover_minimisation (x : SimKind) :
    PolyTimeReducible encSetCover encMinimisationInstance SetCover (MinimisationProblem x) :=
  ⟨setCoverToMinLTS x, computableInPolyTime_setCoverToMinLTS x,
    mem_setCover_iff_mem_minimisationProblem x⟩

/-- **Theorem `minhard`** (`main.tex:1162, 1405-1516`):
Minimisation with respect to weak simulation equivalence (`SimKind.weakSim`) and coupled simulation
equivalence (`SimKind.coupledSim`) is `NP`-hard. -/
theorem minimisation_npHard (x : SimKind) :
    NPHard encMinimisationInstance (MinimisationProblem x) :=
  setCover_npHard.trans (polyTimeReducible_setCover_minimisation x)

end

end Papers.arxiv_2606_21450
