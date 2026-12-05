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

public import Papers.arxiv_2606_21450.QuotientAndCovered
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Desaturation and Canonicity

This module formalizes Section 4 (Desaturation and Canonicity) of Eduardo Costa Martins and
Tim A. C. Willemse, "Minimal and Canonical Quotients for Simulation Equivalences"
(`arXiv:2606.21450`).

## Main definitions

* `CanDesaturate`, `desaturateStep`, `DesaturateRel`, `IsDesaturated`: single-step
  `τ`-desaturation and desaturated LTSs (`main.tex:785-797`).
* `desaturate`: repeated `τ`-desaturation via well-founded recursion.
* `IsReduced`: desaturated, covered-free, all-reachable, inert-free quotient LTS
  (`main.tex:801-808`).
* `canQuotient`: Algorithm 1 (`CanQuotient`, `main.tex:834-846`).

## Main results

* `desaturateStep_state_equiv`, `desaturateStep_ltsEquiv` (Proposition `prop:tau`,
  `main.tex:785-791`).
* `desaturate_wf` (Proposition `prop:termination`, `main.tex:795-797`).
* `sim_equiv_of_desaturated_noCovered`, `sim_equiv_cross_of_desaturated_noCovered`
  (Lemma `lem:sim_equiv`, `main.tex:812-814`).
* `iso_of_weakBisim_stateMinimal_noDuplicate`: self-contained proof of Eloranta (1997) Lemma 21
  under standard Lean axioms.
* `reduced_ltsEquiv_iff_isIso` (Theorem `thm:can`, `main.tex:815-830`).
* `canQuotient_isReduced`, `canQuotient_ltsEquiv`, `canQuotient_isCanonical`
  (correctness and canonicity of Algorithm 1, `main.tex:832-846`).
-/

public section

namespace Papers.arxiv_2606_21450

open Cslib Cslib.LTS

universe u v

section Desaturation

variable {State : Type u} {State' : Type u} {Label : Type v} [HasTau Label]

/-- Applicability predicate for `τ`-desaturation on transition `p →^τ q`: `p →^τ q` holds, and
when `x = CS`, `q` has an outgoing `τ`-transition (`main.tex:786`). -/
def CanDesaturate (L : PointedLTS State Label) (x : SimKind) (p q : State) : Prop :=
  L.Tr p HasTau.τ q ∧ (x = .coupledSim → ∃ r, L.Tr q HasTau.τ r)

theorem canDesaturate_iff (L : PointedLTS State Label) (x : SimKind) (p q : State) :
    CanDesaturate L x p q ↔ L.Tr p HasTau.τ q ∧ (x = .coupledSim → ∃ r, L.Tr q HasTau.τ r) := by
  rfl

/-- One `τ`-desaturation step on `p →^τ q`:
`L̄ = (L ∪ {(p, α, q') | q →^α q'}) \ {(p, τ, q)}` (`main.tex:788`). -/
def desaturateStep (L : PointedLTS State Label) (p q : State) : PointedLTS State Label :=
  (L.addTransitions {t | t.1 = p ∧ L.Tr q t.2.1 t.2.2}).removeTransitions {(p, HasTau.τ, q)}

@[simp]
theorem desaturateStep_init (L : PointedLTS State Label) (p q : State) :
    (desaturateStep L p q).init = L.init := by
  rw [desaturateStep, PointedLTS.removeTransitions_init, PointedLTS.addTransitions_init]

theorem desaturateStep_stateCount (L : PointedLTS State Label) (p q : State) :
    (desaturateStep L p q).stateCount = L.stateCount := by
  rw [PointedLTS.stateCount_eq_natCard, PointedLTS.stateCount_eq_natCard]

theorem desaturateStep_tr_iff (L : PointedLTS State Label) (p q : State)
    {a b : State} {α : Label} :
    (desaturateStep L p q).Tr a α b ↔
      (L.Tr a α b ∨ (a = p ∧ L.Tr q α b)) ∧ (a, α, b) ≠ (p, HasTau.τ, q) := by
  simp only [desaturateStep, PointedLTS.removeTransitions_tr_iff, PointedLTS.addTransitions_tr_iff,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]

/-- An LTS is desaturated w.r.t. `x`: no `τ`-transitions when `x = S`, and no consecutive
`τ`-transitions when `x = CS` (`main.tex:793`). -/
def IsDesaturated (lts : Cslib.LTS State Label) (x : SimKind) : Prop :=
  match x with
  | .weakSim => ∀ p q, ¬ lts.Tr p HasTau.τ q
  | .coupledSim => ∀ p q r, lts.Tr p HasTau.τ q → ¬ lts.Tr q HasTau.τ r

theorem isDesaturated_weakSim_iff (lts : Cslib.LTS State Label) :
    IsDesaturated lts .weakSim ↔ ∀ p q, ¬ lts.Tr p HasTau.τ q := by
  rfl

theorem isDesaturated_coupledSim_iff (lts : Cslib.LTS State Label) :
    IsDesaturated lts .coupledSim ↔ ∀ p q r, lts.Tr p HasTau.τ q → ¬ lts.Tr q HasTau.τ r := by
  rfl

theorem isDesaturated_iff_not_canDesaturate (L : PointedLTS State Label) (x : SimKind) :
    IsDesaturated L.toLTS x ↔ ∀ p q, ¬ CanDesaturate L x p q := by
  cases x with
  | weakSim =>
    simp only [isDesaturated_weakSim_iff, canDesaturate_iff, reduceCtorEq, false_implies, and_true]
  | coupledSim =>
    simp only [isDesaturated_coupledSim_iff, canDesaturate_iff, true_implies]
    constructor
    · rintro h p q ⟨hpq, r, hqr⟩
      exact h p q r hpq hqr
    · intro h p q r hpq hqr
      exact h p q ⟨hpq, r, hqr⟩

/-- Removing transitions preserves `IsDesaturated`. -/
theorem IsDesaturated.removeTransitions {L : PointedLTS State Label} {x : SimKind}
    (hd : IsDesaturated L.toLTS x) (Y : Set (State × Label × State)) :
    IsDesaturated (L.removeTransitions Y).toLTS x := by
  cases x with
  | weakSim =>
    intro p q htr
    exact (isDesaturated_weakSim_iff L.toLTS).mp hd p q ((L.removeTransitions_tr_iff Y).mp htr).1
  | coupledSim =>
    intro p q r hpq hqr
    exact (isDesaturated_coupledSim_iff L.toLTS).mp hd p q r
      ((L.removeTransitions_tr_iff Y).mp hpq).1 ((L.removeTransitions_tr_iff Y).mp hqr).1

/-- Restricting to reachable states preserves `IsDesaturated`. -/
theorem IsDesaturated.reachableSubLTS {L : PointedLTS State Label} {x : SimKind}
    (hd : IsDesaturated L.toLTS x) : IsDesaturated L.reachableSubLTS.toLTS x := by
  cases x with
  | weakSim =>
    intro p q htr
    exact (isDesaturated_weakSim_iff L.toLTS).mp hd p.1 q.1
      ((PointedLTS.reachableSubLTS_tr_iff L).mp htr)
  | coupledSim =>
    intro p q r hpq hqr
    exact (isDesaturated_coupledSim_iff L.toLTS).mp hd p.1 q.1 r.1
      ((PointedLTS.reachableSubLTS_tr_iff L).mp hpq)
      ((PointedLTS.reachableSubLTS_tr_iff L).mp hqr)

theorem desaturateStep_isFinite {L : PointedLTS State Label} (hL : L.IsFinite) (p q : State) :
    (desaturateStep L p q).IsFinite := by
  refine (hL.addTransitions ?_).removeTransitions _
  let φ : State × Label × State → State × Label × State := fun t => (p, t.2.1, t.2.2)
  have hsub : {t : State × Label × State | t.1 = p ∧ L.Tr q t.2.1 t.2.2} ⊆ φ '' L.trSet := by
    rintro ⟨a, α, b⟩ ⟨rfl, htr⟩
    exact ⟨(q, α, b), (PointedLTS.mem_trSet_iff L).mpr htr, rfl⟩
  exact (hL.finite_tr.image φ).subset hsub

/-- Helper for Proposition `prop:tau`: every `τ`-path `t ⇒^τ t''` in `L` either survives in
`desaturateStep L p q` or ends at `q` with `t ⇒^τ p` in `desaturateStep L p q`. -/
private theorem desaturateStep_tauSTr_dichotomy {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) {p q t t'' : State} (h : L.toLTS.τSTr t t'') :
    (desaturateStep L p q).toLTS.τSTr t t'' ∨
      (t'' = q ∧ (desaturateStep L p q).toLTS.τSTr t p) := by
  let Lbar := desaturateStep L p q
  induction h with
  | refl => exact Or.inl τSTr.refl
  | @tail a b _ hstep ih =>
    rcases ih with hta | ⟨rfl, htp⟩
    · classical
      by_cases hab : (a, b) = (p, q)
      · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
        exact Or.inr ⟨rfl, hta⟩
      · have hstep' : Lbar.Tr a HasTau.τ b := by
          rw [desaturateStep_tr_iff]
          refine ⟨Or.inl hstep, fun heq => hab ?_⟩
          rcases Prod.mk.inj heq with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨_, rfl⟩
          rfl
        exact Or.inl (Relation.ReflTransGen.tail hta hstep')
    · have hne : b ≠ a := fun hb => by
        rw [hb] at hstep
        exact (noInert_iff L.toLTS x).mp hni a a
          ((isInert_iff L.toLTS x a a).mpr ⟨hstep, simEquiv_refl L.toLTS x a⟩)
      have hpb : Lbar.Tr p HasTau.τ b := by
        rw [desaturateStep_tr_iff]
        refine ⟨Or.inr ⟨rfl, hstep⟩, fun heq => hne ?_⟩
        exact (Prod.mk.inj (Prod.mk.inj heq).2).2
      exact Or.inl (Relation.ReflTransGen.tail htp hpb)

/-- Proposition `prop:tau` (per-state equivalence, `main.tex:785-791`): a `τ`-desaturation step
preserves `≡_x` on every state. -/
theorem desaturateStep_state_equiv {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) {p q : State} (hcan : CanDesaturate L x p q) (s : State) :
    CrossSimEquiv L.toLTS (desaturateStep L p q).toLTS x s s := by
  rcases (canDesaturate_iff L x p q).mp hcan with ⟨hpq, hcs⟩
  let Lbar := desaturateStep L p q
  let R : (State ⊕ State) → (State ⊕ State) → Prop
    | .inl a, .inr b => SimPreorder L.toLTS x a b
    | .inr a, .inl b => SimPreorder L.toLTS x a b
    | _, _ => False
  have hweak : IsWeakSimulation (disjointUnion L.toLTS Lbar.toLTS) R := by
    rw [isWeakSimulation_iff]
    intro u v huv α u' htr
    cases u with
    | inl a =>
      cases v with
      | inl _ => exact False.elim huv
      | inr b =>
        cases u' with
        | inr _ => exact False.elim (disjointUnion_not_tr_inl_inr _ _ _ _ _ htr)
        | inl a' =>
          have hab : SimPreorder L.toLTS x a b := huv
          have htr' : L.Tr a α a' := (disjointUnion_tr_inl_inl L.toLTS Lbar.toLTS).mp htr
          classical
          by_cases hα : α = HasTau.τ
          · subst hα
            exact ⟨.inr b, disjointUnion_sTr_inr_iff.mpr ⟨b, rfl, STr.refl⟩,
              simPreorder_trans (simPreorder_of_tauSTr (Relation.ReflTransGen.single htr')) hab⟩
          · obtain ⟨b', hb', ha'b'⟩ :=
              (isSim_simPreorder L.toLTS x).isWeakSimulation.step hab htr'
            cases hb' with
            | refl => exact absurd rfl hα
            | tr hbt₁ ht₁t₂ ht₂b' =>
              rename_i t₁ t₂
              have ha't₂ : SimPreorder L.toLTS x a' t₂ :=
                simPreorder_trans ha'b' (simPreorder_of_tauSTr ht₂b')
              rcases desaturateStep_tauSTr_dichotomy (p := p) (q := q) hni hbt₁ with
                hbt₁_bar | ⟨rfl, hbp_bar⟩
              · have ht₁t₂_bar : Lbar.Tr t₁ α t₂ := by
                  rw [desaturateStep_tr_iff]
                  exact ⟨Or.inl ht₁t₂, fun heq => hα (Prod.mk.inj (Prod.mk.inj heq).2).1⟩
                exact ⟨.inr t₂,
                  disjointUnion_sTr_inr_iff.mpr ⟨t₂, rfl, STr.tr hbt₁_bar ht₁t₂_bar τSTr.refl⟩,
                  ha't₂⟩
              · have hpt₂_bar : Lbar.Tr p α t₂ := by
                  rw [desaturateStep_tr_iff]
                  exact ⟨Or.inr ⟨rfl, ht₁t₂⟩, fun heq => hα (Prod.mk.inj (Prod.mk.inj heq).2).1⟩
                exact ⟨.inr t₂,
                  disjointUnion_sTr_inr_iff.mpr ⟨t₂, rfl, STr.tr hbp_bar hpt₂_bar τSTr.refl⟩,
                  ha't₂⟩
    | inr a =>
      cases v with
      | inr _ => exact False.elim huv
      | inl b =>
        cases u' with
        | inl _ => exact False.elim (disjointUnion_not_tr_inr_inl _ _ _ _ _ htr)
        | inr a' =>
          have hab : SimPreorder L.toLTS x a b := huv
          have htr_bar : Lbar.Tr a α a' := (disjointUnion_tr_inr_inr L.toLTS Lbar.toLTS).mp htr
          have ha_sTr : L.toLTS.STr a α a' := by
            rcases ((desaturateStep_tr_iff L p q).mp htr_bar).1 with htrL | ⟨rfl, hqa'⟩
            · exact STr.single htrL
            · exact STr.tr (Relation.ReflTransGen.single hpq) hqa' τSTr.refl
          obtain ⟨b', hbb', ha'b'⟩ := simPreorder_sTr hab ha_sTr
          exact ⟨.inl b', disjointUnion_sTr_inl_iff.mpr ⟨b', rfl, hbb'⟩, ha'b'⟩
  have hsim : IsSim (disjointUnion L.toLTS Lbar.toLTS) x R := by
    cases x with
    | weakSim => exact (isSim_weakSim_iff _ _).mpr hweak
    | coupledSim =>
      rw [isSim_coupledSim_iff, isCoupledSimulation_iff]
      obtain ⟨r, hqr⟩ := hcs rfl
      have hrq_ne : r ≠ q := fun hr => by
        subst hr
        exact (noInert_iff L.toLTS .coupledSim).mp hni r r
          ((isInert_iff L.toLTS .coupledSim r r).mpr ⟨hqr, simEquiv_refl L.toLTS .coupledSim r⟩)
      have hpr_bar : Lbar.Tr p HasTau.τ r := by
        rw [desaturateStep_tr_iff]
        exact ⟨Or.inr ⟨rfl, hqr⟩, fun heq => hrq_ne (Prod.mk.inj (Prod.mk.inj heq).2).2⟩
      refine ⟨hweak, fun u v huv => ?_⟩
      cases u with
      | inl a =>
        cases v with
        | inl _ => exact False.elim huv
        | inr b =>
          have hab : SimPreorder L.toLTS .coupledSim a b := huv
          obtain ⟨b', hbb', hb'a⟩ := (isSim_simPreorder L.toLTS .coupledSim).coupling hab
          rcases desaturateStep_tauSTr_dichotomy (p := p) (q := q) hni hbb' with
            hbb'_bar | ⟨rfl, hbp_bar⟩
          · exact ⟨.inr b', disjointUnion_τSTr_inr_iff.mpr ⟨b', rfl, hbb'_bar⟩, hb'a⟩
          · exact ⟨.inr r,
              disjointUnion_τSTr_inr_iff.mpr ⟨r, rfl, Relation.ReflTransGen.tail hbp_bar hpr_bar⟩,
              simPreorder_trans (simPreorder_of_tauSTr (Relation.ReflTransGen.single hqr)) hb'a⟩
      | inr a =>
        cases v with
        | inr _ => exact False.elim huv
        | inl b =>
          have hab : SimPreorder L.toLTS .coupledSim a b := huv
          obtain ⟨b', hbb', hb'a⟩ := (isSim_simPreorder L.toLTS .coupledSim).coupling hab
          exact ⟨.inl b', disjointUnion_τSTr_inl_iff.mpr ⟨b', rfl, hbb'⟩, hb'a⟩
  rw [crossSimEquiv_iff, simEquiv_iff]
  exact ⟨(simPreorder_iff _ _ _ _).mpr ⟨R, hsim, simPreorder_refl L.toLTS x s⟩,
    (simPreorder_iff _ _ _ _).mpr ⟨R, hsim, simPreorder_refl L.toLTS x s⟩⟩

/-- Proposition `prop:tau` (`main.tex:785-791`): `desaturateStep L p q ≡_x L`. -/
theorem desaturateStep_ltsEquiv {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) {p q : State} (hcan : CanDesaturate L x p q) :
    LTSEquiv (desaturateStep L p q) L x := by
  refine ltsEquiv_symm ?_
  rw [ltsEquiv_iff, desaturateStep_init]
  exact desaturateStep_state_equiv hni hcan L.init

theorem desaturateStep_noInert {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) {p q : State} (hcan : CanDesaturate L x p q) :
    NoInert (desaturateStep L p q).toLTS x := by
  rw [noInert_iff]
  intro a b hin
  rcases (isInert_iff _ _ _ _).mp hin with ⟨htr_bar, hab_bar⟩
  have hab : SimEquiv L.toLTS x a b :=
    (simEquiv_iff_of_crossSimEquiv (desaturateStep_state_equiv hni hcan a)
      (desaturateStep_state_equiv hni hcan b)).mpr hab_bar
  rcases ((desaturateStep_tr_iff L p q).mp htr_bar).1 with htrL | ⟨rfl, hqb⟩
  · exact (noInert_iff L.toLTS x).mp hni a b ((isInert_iff L.toLTS x a b).mpr ⟨htrL, hab⟩)
  · have hpq := ((canDesaturate_iff L x a q).mp hcan).1
    have hqa : SimPreorder L.toLTS x q a := simPreorder_of_tauSTr (Relation.ReflTransGen.single hpq)
    have hbq : SimPreorder L.toLTS x b q := simPreorder_of_tauSTr (Relation.ReflTransGen.single hqb)
    have haq : SimPreorder L.toLTS x a q := simPreorder_trans hab.le hbq
    exact (noInert_iff L.toLTS x).mp hni a q
      ((isInert_iff L.toLTS x a q).mpr ⟨hpq, (simEquiv_iff L.toLTS x a q).mpr ⟨haq, hqa⟩⟩)

theorem desaturateStep_isQuotient {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) (hq : IsQuotient L.toLTS x) {p q : State}
    (hcan : CanDesaturate L x p q) :
    IsQuotient (desaturateStep L p q).toLTS x := by
  rw [isQuotient_iff]
  intro a b hab
  have hab' : SimEquiv L.toLTS x a b :=
    (simEquiv_iff_of_crossSimEquiv (desaturateStep_state_equiv hni hcan a)
      (desaturateStep_state_equiv hni hcan b)).mpr hab
  exact (isQuotient_iff L.toLTS x).mp hq a b hab'

/-! ### Termination of `τ`-Desaturation (Proposition `prop:termination`) -/

/-- One-step `τ`-desaturation relation `DesaturateRel x Lbar L`: `L` has no inert transitions
and `Lbar` is obtained from `L` by one `τ`-desaturation step (`main.tex:795-797`). -/
def DesaturateRel (x : SimKind) (Lbar L : PointedLTS State Label) : Prop :=
  NoInert L.toLTS x ∧ ∃ p q, CanDesaturate L x p q ∧ Lbar = desaturateStep L p q

theorem desaturateRel_iff (x : SimKind) (Lbar L : PointedLTS State Label) :
    DesaturateRel x Lbar L ↔
      NoInert L.toLTS x ∧ ∃ p q, CanDesaturate L x p q ∧ Lbar = desaturateStep L p q := by
  rfl

/-- Helper: every finite set admits an enumeration consistent with `SimStrict`, placing smaller
elements at smaller indices (`main.tex:1361`). -/
private theorem exists_linear_enum_of_simPreorder [Fintype State]
    (lts : Cslib.LTS State Label) (x : SimKind) :
    ∃ e : Fin (Fintype.card State) ≃ State,
      ∀ i j : Fin (Fintype.card State), SimStrict lts x (e j) (e i) → j.val < i.val := by
  classical
  have aux : ∀ n : ℕ, ∀ s : Finset State, s.card = n →
      ∃ f : Fin n ≃ {a : State // a ∈ s},
        ∀ i j : Fin n, SimStrict lts x (f j).1 (f i).1 → j.val < i.val := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have hempty : s = ∅ := Finset.card_eq_zero.mp hs
      subst hempty
      exact ⟨⟨fun i => Fin.elim0 i, fun a => False.elim (Finset.notMem_empty a.1 a.2),
        fun i => Fin.elim0 i, fun a => False.elim (Finset.notMem_empty a.1 a.2)⟩,
        fun i => Fin.elim0 i⟩
    | succ n ih =>
      intro s hs
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a₀, ha₀⟩ := hne
      obtain ⟨m, hm_min, _⟩ :=
        exists_mem_minSet_of_mem (lts := lts) (x := x) s.finite_toSet ha₀
      rcases (mem_minSet_iff lts x _ m).mp hm_min with ⟨hm_mem, hm_prop⟩
      have hm_s : m ∈ s := hm_mem
      let s' : Finset State := s.erase m
      have hs'_card : s'.card = n := by
        rw [Finset.card_erase_of_mem hm_s, hs]
        simp
      obtain ⟨f', hf'⟩ := ih s' hs'_card
      let e0 : Fin (n + 1) ≃ Option (Fin n) :=
        { toFun := fun i => if h : i.val = 0 then none else some ⟨i.val - 1, by omega⟩
          invFun := fun o => match o with | none => ⟨0, Nat.succ_pos n⟩ | some k => k.succ
          left_inv := fun i => by
            by_cases h : i.val = 0
            · simp [h, Fin.ext_iff]
            · simp [h, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
          right_inv := fun o => by
            cases o with
            | none => simp
            | some k => simp }
      let e1 : Option {a : State // a ∈ s'} ≃ {a : State // a ∈ s} :=
        { toFun := fun o => match o with
            | none => ⟨m, hm_s⟩
            | some a => ⟨a.1, Finset.mem_of_mem_erase a.2⟩
          invFun := fun a => if h : a.1 = m then none
            else some ⟨a.1, Finset.mem_erase.mpr ⟨h, a.2⟩⟩
          left_inv := fun o => by
            cases o with
            | none => simp
            | some a =>
              have hne_m : a.1 ≠ m := (Finset.mem_erase.mp a.2).1
              simp [hne_m]
          right_inv := fun a => by
            by_cases h : a.1 = m
            · simp [h, Subtype.ext_iff]
            · simp [h] }
      let f : Fin (n + 1) ≃ {a : State // a ∈ s} := (e0.trans (Equiv.optionCongr f')).trans e1
      refine ⟨f, fun i j hlt => ?_⟩
      by_cases hj : j.val = 0
      · by_cases hi : i.val = 0
        · exfalso
          have hij : i = j := Fin.ext (hi.trans hj.symm)
          subst hij
          exact simStrict_irrefl _ hlt
        · omega
      · by_cases hi : i.val = 0
        · exfalso
          have hfi : (f i).1 = m := by
            have hi0 : i = 0 := Fin.ext hi
            have he0i : e0 i = none := by simp [e0, hi0]
            change (e1 (Option.map f' (e0 i))).1 = m
            rw [he0i]
            rfl
          rw [hfi] at hlt
          exact hlt.not_ge (hm_prop (f j).1 (f j).2 hlt.le)
        · have hfi : (f i).1 = (f' ⟨i.val - 1, by omega⟩).1 := by
            have hi0 : i ≠ 0 := fun h => hi (congrArg Fin.val h)
            have he0i : e0 i = some ⟨i.val - 1, by omega⟩ := by simp [e0, hi0]
            change (e1 (Option.map f' (e0 i))).1 = _
            rw [he0i]
            rfl
          have hfj : (f j).1 = (f' ⟨j.val - 1, by omega⟩).1 := by
            have hj0 : j ≠ 0 := fun h => hj (congrArg Fin.val h)
            have he0j : e0 j = some ⟨j.val - 1, by omega⟩ := by simp [e0, hj0]
            change (e1 (Option.map f' (e0 j))).1 = _
            rw [he0j]
            rfl
          rw [hfi, hfj] at hlt
          have hsub := hf' ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ hlt
          dsimp only at hsub
          omega
  obtain ⟨f, hf⟩ := aux (Fintype.card State) Finset.univ Finset.card_univ
  let eSub : {a : State // a ∈ (Finset.univ : Finset State)} ≃ State :=
    ⟨Subtype.val, fun a => ⟨a, Finset.mem_univ a⟩, fun _ => rfl, fun _ => rfl⟩
  exact ⟨f.trans eSub, fun i j hlt => hf i j hlt⟩

/-- Binary-weighted `τ`-adjacency potential used to prove termination of `τ`-desaturation
(`main.tex:1365`). -/
private noncomputable def desaturateMeasure {n : ℕ} (e : Fin n ≃ State)
    (L : PointedLTS State Label) : ℕ :=
  let _ := Classical.propDecidable
  ∑ i : Fin n, ∑ j : Fin n, if L.Tr (e i) HasTau.τ (e j) then 2 ^ j.val else 0

/-- Helper: sum of `2 ^ k` over `k : Fin n` with `k.val < j.val` is less than `2 ^ j.val`. -/
private theorem sum_pow_two_lt {n : ℕ} (j : Fin n) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < j.val), 2 ^ k.val < 2 ^ j.val := by
  have hEq : (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < j.val), 2 ^ k.val) =
      ∑ m ∈ Finset.range j.val, 2 ^ m := by
    refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    · intro k₁ _ k₂ _ h
      exact Fin.ext h
    · intro m hm
      have hlt : m < j.val := Finset.mem_range.mp hm
      exact ⟨⟨m, lt_trans hlt j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · intro _ _; rfl
  rw [hEq]
  have aux : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ k < 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  exact aux j.val

/-- Single `τ`-desaturation strictly decreases `desaturateMeasure`. -/
private theorem desaturateMeasure_lt_of_step {n : ℕ} {e : Fin n ≃ State}
    {L : PointedLTS State Label} {x : SimKind} (hni : NoInert L.toLTS x)
    (hord : ∀ i j : Fin n, SimStrict L.toLTS x (e j) (e i) → j.val < i.val)
    {p q : State} (hcan : CanDesaturate L x p q) :
    desaturateMeasure e (desaturateStep L p q) < desaturateMeasure e L := by
  classical
  let Lbar := desaturateStep L p q
  let i₀ : Fin n := e.symm p
  let j₀ : Fin n := e.symm q
  have hi₀ : e i₀ = p := e.apply_symm_apply p
  have hj₀ : e j₀ = q := e.apply_symm_apply q
  have hpq : L.Tr p HasTau.τ q := ((canDesaturate_iff L x p q).mp hcan).1
  let row (M : PointedLTS State Label) (i : Fin n) : ℕ :=
    ∑ j : Fin n, if M.Tr (e i) HasTau.τ (e j) then 2 ^ j.val else 0
  have hrow_ne : ∀ i : Fin n, i ≠ i₀ → row Lbar i = row L i := by
    intro i hi
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne_p : e i ≠ p := fun h => hi (e.injective (h.trans hi₀.symm))
    have hiff : Lbar.Tr (e i) HasTau.τ (e j) ↔ L.Tr (e i) HasTau.τ (e j) := by
      rw [desaturateStep_tr_iff]
      simp [hne_p]
    simp only [hiff]
  have hrow_i₀ : row Lbar i₀ < row L i₀ := by
    -- Split `Fin n` into `k < j₀`, `k = j₀`, and `k > j₀`.
    let Slt := Finset.univ.filter (fun k : Fin n => k.val < j₀.val)
    let Sgt := Finset.univ.filter (fun k : Fin n => j₀.val < k.val)
    have hgt_eq : ∀ k ∈ Sgt,
        (if Lbar.Tr (e i₀) HasTau.τ (e k) then 2 ^ k.val else 0) =
        (if L.Tr (e i₀) HasTau.τ (e k) then 2 ^ k.val else 0) := by
      intro k hk
      have hjk : j₀.val < k.val := (Finset.mem_filter.mp hk).2
      have hne_q : e k ≠ q := fun h => by
        have : k = j₀ := e.injective (h.trans hj₀.symm)
        omega
      have hnotq : ¬ L.Tr q HasTau.τ (e k) := fun hqk => by
        have hst : SimStrict L.toLTS x (e k) (e j₀) := by
          rw [hj₀]
          exact simStrict_of_tau_tr_of_noInert hni hqk
        have hkj := hord j₀ k hst
        omega
      have hiff : Lbar.Tr (e i₀) HasTau.τ (e k) ↔ L.Tr (e i₀) HasTau.τ (e k) := by
        rw [desaturateStep_tr_iff]
        simp [hi₀, hne_q, hnotq]
      simp only [hiff]
    have hj₀_L : (if L.Tr (e i₀) HasTau.τ (e j₀) then 2 ^ j₀.val else 0) = 2 ^ j₀.val := by
      simp [hi₀, hj₀, hpq]
    have hj₀_Lbar : (if Lbar.Tr (e i₀) HasTau.τ (e j₀) then 2 ^ j₀.val else 0) = 0 := by
      simp [Lbar, desaturateStep_tr_iff, hi₀, hj₀]
    have hsplit : ∀ M : PointedLTS State Label,
        row M i₀ = (∑ k ∈ Slt, if M.Tr (e i₀) HasTau.τ (e k) then 2 ^ k.val else 0) +
          (if M.Tr (e i₀) HasTau.τ (e j₀) then 2 ^ j₀.val else 0) +
          (∑ k ∈ Sgt, if M.Tr (e i₀) HasTau.τ (e k) then 2 ^ k.val else 0) := by
      intro M
      let f : Fin n → ℕ := fun k => if M.Tr (e i₀) HasTau.τ (e k) then 2 ^ k.val else 0
      have hdisj1 : Disjoint Slt {j₀} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_filter]
        omega
      have hdisj2 : Disjoint (Slt ∪ {j₀}) Sgt := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have hgt := (Finset.mem_filter.mp hk2).2
        rcases Finset.mem_union.mp hk1 with hlt | heq
        · have := (Finset.mem_filter.mp hlt).2; omega
        · have := Finset.mem_singleton.mp heq; subst this; omega
      have hunion : (Slt ∪ {j₀}) ∪ Sgt = Finset.univ := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, iff_true, Slt, Sgt]
        rcases lt_trichotomy k.val j₀.val with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Fin.ext h))
        · exact Or.inr h
      change ∑ k ∈ Finset.univ, f k = _
      rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    have hlt_le :
        (∑ k ∈ Slt, if Lbar.Tr (e i₀) HasTau.τ (e k) then 2 ^ k.val else 0) ≤
          ∑ k ∈ Slt, 2 ^ k.val := by
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    have hlt_strict :
        (∑ k ∈ Slt, if Lbar.Tr (e i₀) HasTau.τ (e k) then 2 ^ k.val else 0) < 2 ^ j₀.val :=
      lt_of_le_of_lt hlt_le (sum_pow_two_lt j₀)
    rw [hsplit Lbar, hsplit L, hj₀_Lbar, hj₀_L, Finset.sum_congr rfl hgt_eq]
    omega
  change ∑ i : Fin n, row Lbar i < ∑ i : Fin n, row L i
  exact Finset.sum_lt_sum (fun i _ => by
    by_cases h : i = i₀
    · subst h; exact le_of_lt hrow_i₀
    · exact le_of_eq (hrow_ne i h)) ⟨i₀, Finset.mem_univ i₀, hrow_i₀⟩

/-- Proposition `prop:termination` (`main.tex:795-797`): repeated application of `τ`-desaturation
on any finite-state LTS without inert transitions terminates (the step relation `DesaturateRel x`
is well-founded). -/
theorem desaturate_wf [Finite State] (x : SimKind) :
    WellFounded (DesaturateRel (State := State) (Label := Label) x) := by
  classical
  have hfin : Fintype State := Fintype.ofFinite State
  refine ⟨fun L₀ => ?_⟩
  by_cases hni₀ : NoInert L₀.toLTS x
  · obtain ⟨e, he⟩ := exists_linear_enum_of_simPreorder L₀.toLTS x
    have aux : ∀ m : ℕ, ∀ L : PointedLTS State Label,
        NoInert L.toLTS x →
        (∀ a b, SimPreorder L.toLTS x a b ↔ SimPreorder L₀.toLTS x a b) →
        desaturateMeasure e L ≤ m →
        Acc (DesaturateRel x) L := by
      intro m
      induction m with
      | zero =>
        intro L hni hpre hm
        refine Acc.intro L fun Lbar hrel => ?_
        rcases (desaturateRel_iff x Lbar L).mp hrel with ⟨_, p, q, hcan, rfl⟩
        have hord : ∀ i j : Fin (Fintype.card State),
            SimStrict L.toLTS x (e j) (e i) → j.val < i.val := by
          intro i j hst
          refine he i j ?_
          rw [simStrict_iff] at hst ⊢
          exact ⟨(hpre _ _).mp hst.1, fun h => hst.2 ((hpre _ _).mpr h)⟩
        have hlt := desaturateMeasure_lt_of_step hni hord hcan
        omega
      | succ m ih =>
        intro L hni hpre hm
        refine Acc.intro L fun Lbar hrel => ?_
        rcases (desaturateRel_iff x Lbar L).mp hrel with ⟨_, p, q, hcan, rfl⟩
        have hord : ∀ i j : Fin (Fintype.card State),
            SimStrict L.toLTS x (e j) (e i) → j.val < i.val := by
          intro i j hst
          refine he i j ?_
          rw [simStrict_iff] at hst ⊢
          exact ⟨(hpre _ _).mp hst.1, fun h => hst.2 ((hpre _ _).mpr h)⟩
        have hlt := desaturateMeasure_lt_of_step hni hord hcan
        have hpre' : ∀ a b,
            SimPreorder (desaturateStep L p q).toLTS x a b ↔ SimPreorder L₀.toLTS x a b := by
          intro a b
          have h1 := simPreorder_iff_of_crossSimEquiv
            (desaturateStep_state_equiv hni hcan a) (desaturateStep_state_equiv hni hcan b)
          exact h1.symm.trans (hpre a b)
        exact ih (desaturateStep L p q) (desaturateStep_noInert hni hcan) hpre' (by omega)
    exact aux (desaturateMeasure e L₀) L₀ hni₀ (fun _ _ => Iff.rfl) le_rfl
  · exact Acc.intro L₀ fun _ hrel => absurd ((desaturateRel_iff x _ _).mp hrel).1 hni₀

/-- Repeated `τ`-desaturation via well-founded recursion, yielding a desaturated LTS when `L` has
no inert transitions. -/
noncomputable def desaturate [Finite State] (L : PointedLTS State Label) (x : SimKind) :
    PointedLTS State Label :=
  (desaturate_wf (State := State) (Label := Label) x).fix
    (fun L rec =>
      let _ := Classical.propDecidable
      if h : NoInert L.toLTS x ∧ ∃ p q, CanDesaturate L x p q then
        let p := h.2.choose
        let q := h.2.choose_spec.choose
        rec (desaturateStep L p q)
          ((desaturateRel_iff x _ L).mpr ⟨h.1, p, q, h.2.choose_spec.choose_spec, rfl⟩)
      else L) L

/-- Multi-step forward `τ`-desaturation reachability from `L` to `L'`. -/
def DesaturateSteps (x : SimKind) (L L' : PointedLTS State Label) : Prop :=
  Relation.ReflTransGen (fun A B => DesaturateRel x B A) L L'

theorem desaturateSteps_iff (x : SimKind) (L L' : PointedLTS State Label) :
    DesaturateSteps x L L' ↔ Relation.ReflTransGen (fun A B => DesaturateRel x B A) L L' := by
  rfl

theorem desaturate_steps [Finite State] (L : PointedLTS State Label) (x : SimKind) :
    DesaturateSteps x L (desaturate L x) := by
  classical
  refine (desaturate_wf (State := State) (Label := Label) x).induction
    (C := fun M => DesaturateSteps x M (desaturate M x)) L ?_
  intro M ih
  rw [desaturate, WellFounded.fix_eq]
  split_ifs with h
  · let p := h.2.choose
    let q := h.2.choose_spec.choose
    have hrel : DesaturateRel x (desaturateStep M p q) M :=
      (desaturateRel_iff x _ M).mpr ⟨h.1, p, q, h.2.choose_spec.choose_spec, rfl⟩
    exact Relation.ReflTransGen.head hrel (ih (desaturateStep M p q) hrel)
  · exact Relation.ReflTransGen.refl

theorem desaturate_isDesaturated [Finite State] {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) : IsDesaturated (desaturate L x).toLTS x := by
  classical
  refine (desaturate_wf (State := State) (Label := Label) x).induction
    (C := fun M => NoInert M.toLTS x → IsDesaturated (desaturate M x).toLTS x) L ?_ hni
  intro M ih hniM
  rw [desaturate, WellFounded.fix_eq]
  split_ifs with h
  · let p := h.2.choose
    let q := h.2.choose_spec.choose
    have hcan : CanDesaturate M x p q := h.2.choose_spec.choose_spec
    have hrel : DesaturateRel x (desaturateStep M p q) M :=
      (desaturateRel_iff x _ M).mpr ⟨h.1, p, q, hcan, rfl⟩
    exact ih (desaturateStep M p q) hrel (desaturateStep_noInert hniM hcan)
  · rw [isDesaturated_iff_not_canDesaturate]
    intro p q hcan
    exact h ⟨hniM, p, q, hcan⟩

/-- Properties preserved along any sequence of `τ`-desaturation steps. -/
theorem DesaturateSteps.props {L L' : PointedLTS State Label} {x : SimKind}
    (hsteps : DesaturateSteps x L L') :
    L'.init = L.init ∧
      (∀ s : State, CrossSimEquiv L.toLTS L'.toLTS x s s) ∧
      (NoInert L.toLTS x → NoInert L'.toLTS x) ∧
      (NoInert L.toLTS x → IsQuotient L.toLTS x → IsQuotient L'.toLTS x) ∧
      (L.IsFinite → L'.IsFinite) := by
  induction hsteps with
  | refl =>
    exact ⟨rfl, fun s => crossSimEquiv_refl L.toLTS x s, id, fun _ hq => hq, id⟩
  | @tail A B _ hrel ih =>
    rcases (desaturateRel_iff x B A).mp hrel with ⟨hniA, p, q, hcan, rfl⟩
    rcases ih with ⟨hinit, heqv, hni_imp, hq_imp, hfin_imp⟩
    refine ⟨(desaturateStep_init A p q).trans hinit,
      fun s => crossSimEquiv_trans (heqv s) (desaturateStep_state_equiv hniA hcan s),
      fun _ => desaturateStep_noInert hniA hcan,
      fun hniL hqL => desaturateStep_isQuotient hniA (hq_imp hniL hqL) hcan,
      fun hL => desaturateStep_isFinite (hfin_imp hL) p q⟩

@[simp]
theorem desaturate_init [Finite State] (L : PointedLTS State Label) (x : SimKind) :
    (desaturate L x).init = L.init :=
  (desaturate_steps L x).props.1

theorem desaturate_stateCount [Finite State] (L : PointedLTS State Label) (x : SimKind) :
    (desaturate L x).stateCount = L.stateCount := by
  rw [PointedLTS.stateCount_eq_natCard, PointedLTS.stateCount_eq_natCard]

theorem desaturate_state_equiv [Finite State] (L : PointedLTS State Label) (x : SimKind)
    (s : State) : CrossSimEquiv L.toLTS (desaturate L x).toLTS x s s :=
  (desaturate_steps L x).props.2.1 s

theorem desaturate_ltsEquiv [Finite State] (L : PointedLTS State Label) (x : SimKind) :
    LTSEquiv L (desaturate L x) x := by
  rw [ltsEquiv_iff, desaturate_init]
  exact desaturate_state_equiv L x L.init

theorem desaturate_noInert [Finite State] {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) : NoInert (desaturate L x).toLTS x :=
  (desaturate_steps L x).props.2.2.1 hni

theorem desaturate_isQuotient [Finite State] {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) (hq : IsQuotient L.toLTS x) :
    IsQuotient (desaturate L x).toLTS x :=
  (desaturate_steps L x).props.2.2.2.1 hni hq

theorem desaturate_isFinite [Finite State] {L : PointedLTS State Label} (hL : L.IsFinite)
    (x : SimKind) : (desaturate L x).IsFinite :=
  (desaturate_steps L x).props.2.2.2.2 hL

/-! ### Reduced LTSs, Lemma `lem:sim_equiv`, Eloranta's Lemma 21, and Theorem `thm:can` -/

/-- A reduced LTS (`main.tex:801-808`): desaturated, no covered transitions, all states reachable,
no inert transitions, and a quotient LTS. -/
structure IsReduced (L : PointedLTS State Label) (x : SimKind) : Prop where
  /-- The LTS is desaturated w.r.t. `x`. -/
  desaturated : IsDesaturated L.toLTS x
  /-- The LTS has no covered transitions. -/
  noCovered : NoCovered L.toLTS x
  /-- Every state is reachable from `L.init`. -/
  allReachable : L.AllReachable
  /-- The LTS has no inert transitions. -/
  noInert : NoInert L.toLTS x
  /-- No two distinct states are `≡_x`-equivalent. -/
  isQuotient : IsQuotient L.toLTS x

/-- Lemma `lem:sim_equiv` (cross-LTS form, `main.tex:812-814`): if `L` is desaturated with no
covered transitions, `p →^α q` in `L`, and `p' ≡_x p` across `L` and `L'`, then there exists `q'`
in `L'` with `p' ⇒^α q'` and `q' ≡_x q`. -/
theorem sim_equiv_cross_of_desaturated_noCovered {L : Cslib.LTS State Label}
    {L' : Cslib.LTS State' Label} {x : SimKind}
    (hd : IsDesaturated L x) (hnc : NoCovered L x)
    {p q : State} {α : Label} (htr : L.Tr p α q)
    {p' : State'} (hp : CrossSimEquiv L L' x p p') :
    ∃ q' : State', L'.STr p' α q' ∧ CrossSimEquiv L L' x q q' := by
  classical
  let U := disjointUnion L L'
  have hp_U : SimEquiv U x (.inr p') (.inl p) :=
    simEquiv_symm ((crossSimEquiv_iff L L' x p p').mp hp)
  by_cases hα : α = HasTau.τ
  · subst hα
    cases x with
    | weakSim =>
      exact False.elim ((isDesaturated_weakSim_iff L).mp hd p q htr)
    | coupledSim =>
      have hq_min : (Sum.inl q : State ⊕ State') ∈
          MinSet U .coupledSim (weakSuccSet U HasTau.τ (.inl p)) := by
        rw [mem_minSet_iff]
        refine ⟨(mem_weakSuccSet_iff U _ _ _).mpr
          (disjointUnion_sTr_inl_iff.mpr ⟨q, rfl, STr.single htr⟩), fun r hr hrq => ?_⟩
        obtain ⟨r₀, rfl, hr₀⟩ := disjointUnion_sTr_inl_iff.mp ((mem_weakSuccSet_iff U _ _ _).mp hr)
        have hr₀q : SimPreorder L .coupledSim r₀ q := simPreorder_disjointUnion_inl_iff.mp hrq
        obtain ⟨q'', hqq'', hq''r₀⟩ := (isSim_simPreorder L .coupledSim).coupling hr₀q
        have hq''_eq : q'' = q := by
          cases hqq'' using Relation.ReflTransGen.head_induction_on with
          | refl => rfl
          | head hab _ =>
            exact False.elim ((isDesaturated_coupledSim_iff L).mp hd p q _ htr hab)
        subst hq''_eq
        exact simPreorder_disjointUnion_inl_iff.mpr hq''r₀
      obtain ⟨y, hyτ, hqy⟩ := exists_tauSTr_equiv_of_mem_minSet hp_U.ge hq_min
      obtain ⟨q', rfl, hq'τ⟩ := disjointUnion_τSTr_inr_iff.mp hyτ
      exact ⟨q', (L'.sTr_τSTr_iff).mpr hq'τ, (crossSimEquiv_iff L L' .coupledSim q q').mpr hqy⟩
  · have hq_max : (Sum.inl q : State ⊕ State') ∈
        MaxSet U x (weakSuccSet U α (.inl p)) := by
      rw [mem_maxSet_iff]
      refine ⟨(mem_weakSuccSet_iff U _ _ _).mpr
        (disjointUnion_sTr_inl_iff.mpr ⟨q, rfl, STr.single htr⟩), fun r hr hqr => ?_⟩
      obtain ⟨r₀, rfl, hr₀⟩ := disjointUnion_sTr_inl_iff.mp ((mem_weakSuccSet_iff U _ _ _).mp hr)
      have hqr₀ : SimPreorder L x q r₀ := simPreorder_disjointUnion_inl_iff.mp hqr
      cases hr₀ with
      | refl => exact absurd rfl hα
      | tr hpp₁ hp₁r₁ hr₁r₀ =>
        rename_i p₁ r₁
        have hqr₁ : SimPreorder L x q r₁ :=
          simPreorder_trans hqr₀ (simPreorder_of_tauSTr hr₁r₀)
        have heq_pair : (p, q) = (p₁, r₁) := by
          by_contra hne
          exact (noCovered_iff L x).mp hnc p α q
            ((isCovered_iff L x p α q).mpr
              ⟨p₁, r₁, (coveredBy_iff L x p q p₁ r₁ α).mpr ⟨htr, hp₁r₁, hpp₁, hqr₁, hne⟩⟩)
        rcases Prod.mk.inj heq_pair with ⟨_, rfl⟩
        exact simPreorder_disjointUnion_inl_iff.mpr (simPreorder_of_tauSTr hr₁r₀)
    obtain ⟨y, hy, hqy⟩ := exists_sTr_equiv_of_mem_maxSet hp_U hq_max
    obtain ⟨q', rfl, hq'⟩ := disjointUnion_sTr_inr_iff.mp hy
    exact ⟨q', hq', (crossSimEquiv_iff L L' x q q').mpr hqy⟩

/-- Lemma `lem:sim_equiv` (homogeneous form, `main.tex:812-814`). -/
theorem sim_equiv_of_desaturated_noCovered {L : Cslib.LTS State Label} {x : SimKind}
    (hd : IsDesaturated L x) (hnc : NoCovered L x)
    {p q p' : State} {α : Label} (htr : L.Tr p α q) (hp : SimEquiv L x p' p) :
    ∃ q' : State, L.STr p' α q' ∧ SimEquiv L x q' q := by
  have hp_cross : CrossSimEquiv L L x p p' := by
    rw [crossSimEquiv_iff]
    exact simEquiv_trans ((crossSimEquiv_iff L L x p p).mp (crossSimEquiv_refl L x p))
      (simEquiv_disjointUnion_inr_iff.mpr (simEquiv_symm hp))
  obtain ⟨q', hq', hqq'⟩ := sim_equiv_cross_of_desaturated_noCovered hd hnc htr hp_cross
  have hqq'_L : SimEquiv L x q' q :=
    simEquiv_symm (simEquiv_disjointUnion_inr_iff.mp
      (simEquiv_trans (simEquiv_symm ((crossSimEquiv_iff L L x q q).mp (crossSimEquiv_refl L x q)))
        ((crossSimEquiv_iff L L x q q').mp hqq')))
  exact ⟨q', hq', hqq'_L⟩

/-- Helper for Eloranta's Lemma 21: any two states on a `τ`-cycle are weakly bisimilar. -/
private theorem weakBisimilarity_of_tau_cycle {lts : Cslib.LTS State Label} {p q : State}
    (hpq : lts.τSTr p q) (hqp : lts.τSTr q p) : HomWeakBisimilarity lts p q := by
  let R : State → State → Prop := fun a b => a = b ∨ (lts.τSTr a b ∧ lts.τSTr b a)
  have hsw : IsSWBisimulation lts lts R := by
    rintro a b (rfl | ⟨hab, hba⟩) μ
    · exact ⟨fun a' h => ⟨a', STr.single h, Or.inl rfl⟩,
        fun b' h => ⟨b', STr.single h, Or.inl rfl⟩⟩
    · exact ⟨fun a' h => ⟨a', STr.tr hba h τSTr.refl, Or.inl rfl⟩,
        fun b' h => ⟨b', STr.tr hab h τSTr.refl, Or.inl rfl⟩⟩
  exact ⟨R, Or.inr ⟨hpq, hqp⟩, hsw.isWeakBisimulation⟩

/-- Self-contained proof of Eloranta (1997) Lemma 21 (`main.tex:819-825`) under standard Lean
axioms: two weakly bisimilar, all-reachable, weak-bisimulation-quotient LTSs with no duplicate
transitions and no `τ`-self-loops are isomorphic. -/
theorem iso_of_weakBisim_stateMinimal_noDuplicate {L L' : PointedLTS State Label}
    (hwb : WeakBisimilarity L.toLTS L'.toLTS L.init L'.init)
    (hreach : L.AllReachable) (hreach' : L'.AllReachable)
    (hmin : ∀ p q : State, HomWeakBisimilarity L.toLTS p q → p = q)
    (hmin' : ∀ p q : State, HomWeakBisimilarity L'.toLTS p q → p = q)
    (hnd : NoDuplicate L.toLTS) (hnd' : NoDuplicate L'.toLTS)
    (hnoloop : ∀ p : State, ¬ L.Tr p HasTau.τ p)
    (hnoloop' : ∀ p : State, ¬ L'.Tr p HasTau.τ p) :
    PointedLTS.IsIso L L' := by
  classical
  -- Step 1: weak bisimilarity relates every state of `L` to a unique state of `L'` and vice versa.
  have huniq_right : ∀ p q₁ q₂,
      WeakBisimilarity L.toLTS L'.toLTS p q₁ → WeakBisimilarity L.toLTS L'.toLTS p q₂ → q₁ = q₂ :=
    fun p q₁ q₂ h₁ h₂ => hmin' q₁ q₂ (WeakBisimilarity.trans (WeakBisimilarity.symm h₁) h₂)
  have huniq_left : ∀ p₁ p₂ q,
      WeakBisimilarity L.toLTS L'.toLTS p₁ q → WeakBisimilarity L.toLTS L'.toLTS p₂ q → p₁ = p₂ :=
    fun p₁ p₂ q h₁ h₂ => hmin p₁ p₂ (WeakBisimilarity.trans h₁ (WeakBisimilarity.symm h₂))
  have hex_right : ∀ p : State, ∃ q : State, WeakBisimilarity L.toLTS L'.toLTS p q := by
    intro p
    obtain ⟨μs, hmtr⟩ := (PointedLTS.allReachable_iff L).mp hreach p
    have aux : ∀ {a b : State} {μs : List Label}, L.toLTS.MTr a μs b →
        (∃ a', WeakBisimilarity L.toLTS L'.toLTS a a') →
        ∃ b', WeakBisimilarity L.toLTS L'.toLTS b b' := by
      intro a b μs hm
      induction hm with
      | refl => exact id
      | @stepL s₁ μ s₂ μs' s₃ htr _ ih =>
        rintro ⟨s₁', R, hs₁, hR⟩
        obtain ⟨s₂', _, hrel⟩ := (hR.isSwBisimulation hs₁ μ).1 s₂ htr
        exact ih ⟨s₂', R, hrel, hR⟩
    exact aux hmtr ⟨L'.init, hwb⟩
  have hex_left : ∀ q : State, ∃ p : State, WeakBisimilarity L.toLTS L'.toLTS p q := by
    intro q
    obtain ⟨μs, hmtr⟩ := (PointedLTS.allReachable_iff L').mp hreach' q
    have aux : ∀ {a b : State} {μs : List Label}, L'.toLTS.MTr a μs b →
        (∃ a', WeakBisimilarity L.toLTS L'.toLTS a' a) →
        ∃ b', WeakBisimilarity L.toLTS L'.toLTS b' b := by
      intro a b μs hm
      induction hm with
      | refl => exact id
      | @stepL s₁ μ s₂ μs' s₃ htr _ ih =>
        rintro ⟨s₁', R, hs₁, hR⟩
        obtain ⟨s₂', _, hrel⟩ := (hR.isSwBisimulation hs₁ μ).2 s₂ htr
        exact ih ⟨s₂', R, hrel, hR⟩
    exact aux hmtr ⟨L.init, hwb⟩
  let f : State → State := fun p => (hex_right p).choose
  let g : State → State := fun q => (hex_left q).choose
  have hf_wb : ∀ p, WeakBisimilarity L.toLTS L'.toLTS p (f p) := fun p => (hex_right p).choose_spec
  have hg_wb : ∀ q, WeakBisimilarity L.toLTS L'.toLTS (g q) q := fun q => (hex_left q).choose_spec
  let e : State ≃ State :=
    { toFun := f
      invFun := g
      left_inv := fun p => huniq_left (g (f p)) p (f p) (hg_wb (f p)) (hf_wb p)
      right_inv := fun q => huniq_right (g q) (f (g q)) q (hf_wb (g q)) (hg_wb q) }
  have he_wb : ∀ p, WeakBisimilarity L.toLTS L'.toLTS p (e p) := hf_wb
  have hinit : e L.init = L'.init := huniq_right L.init (e L.init) L'.init (he_wb L.init) hwb
  -- Step 2: `e` preserves and reflects `τSTr`.
  have he_τ_fwd : ∀ {a b}, L.toLTS.τSTr a b → L'.toLTS.τSTr (e a) (e b) := by
    intro a b h
    induction h with
    | refl => exact τSTr.refl
    | @tail u v _ hstep ih =>
      obtain ⟨R, hu, hR⟩ := he_wb u
      obtain ⟨v', hv', hrel⟩ := (hR.isSwBisimulation hu HasTau.τ).1 v hstep
      have hv'_eq : v' = e v := huniq_right v v' (e v) ⟨R, hrel, hR⟩ (he_wb v)
      subst hv'_eq
      exact Relation.ReflTransGen.trans ih ((L'.toLTS.sTr_τSTr_iff).mp hv')
  have he_τ_bwd : ∀ {a b}, L'.toLTS.τSTr (e a) (e b) → L.toLTS.τSTr a b := by
    intro a b h
    have aux : ∀ {x y : State}, L'.toLTS.τSTr x y → L.toLTS.τSTr (e.symm x) (e.symm y) := by
      intro x y hxy
      induction hxy with
      | refl => exact τSTr.refl
      | @tail u v _ hstep ih =>
        obtain ⟨R, hu, hR⟩ := hg_wb u
        obtain ⟨v', hv', hrel⟩ := (hR.isSwBisimulation hu HasTau.τ).2 v hstep
        have hv'_eq : v' = e.symm v := huniq_left v' (e.symm v) v ⟨R, hrel, hR⟩ (hg_wb v)
        subst hv'_eq
        exact Relation.ReflTransGen.trans ih ((L.toLTS.sTr_τSTr_iff).mp hv')
    simpa [e.symm_apply_apply] using aux h
  -- Helper: unpacking a nontrivial `STr` into a strong step surrounded by `τ`-paths.
  have unpack_sTr : ∀ {M : PointedLTS State Label} {a b : State} {α : Label},
      M.toLTS.STr a α b → (α = HasTau.τ → a ≠ b) →
      ∃ a' b', M.toLTS.τSTr a a' ∧ M.Tr a' α b' ∧ M.toLTS.τSTr b' b := by
    intro M a b α h hne
    cases h with
    | refl => exact absurd rfl (hne rfl)
    | tr h₁ htr h₂ => exact ⟨_, _, h₁, htr, h₂⟩
  -- Step 3: `e` preserves strong transitions (and symmetrically reflects them).
  have htr_fwd : ∀ p α q, L.Tr p α q → L'.Tr (e p) α (e q) := by
    intro p α q htr
    obtain ⟨R, hp, hR⟩ := he_wb p
    obtain ⟨q', hq'_sTr, hrel⟩ := (hR.isSwBisimulation hp α).1 q htr
    have hq'_eq : q' = e q := huniq_right q q' (e q) ⟨R, hrel, hR⟩ (he_wb q)
    subst hq'_eq
    have hne_ep : α = HasTau.τ → e p ≠ e q := fun hα heq => by
      subst hα
      have hpq : p = q := e.injective heq
      subst hpq
      exact hnoloop p htr
    obtain ⟨u', v', hepu', hu'v', hv'eq⟩ := unpack_sTr hq'_sTr hne_ep
    let u := e.symm u'
    let v := e.symm v'
    have hu' : e u = u' := e.apply_symm_apply u'
    have hv' : e v = v' := e.apply_symm_apply v'
    rw [← hu'] at hepu' hu'v'
    rw [← hv'] at hu'v' hv'eq
    have hpu : L.toLTS.τSTr p u := he_τ_bwd hepu'
    have hvq : L.toLTS.τSTr v q := he_τ_bwd hv'eq
    obtain ⟨R₂, hu_wb, hR₂⟩ := he_wb u
    obtain ⟨w, hw_sTr, hrel₂⟩ := (hR₂.isSwBisimulation hu_wb α).2 (e v) hu'v'
    have hw_eq : w = v := huniq_left w v (e v) ⟨R₂, hrel₂, hR₂⟩ (he_wb v)
    subst hw_eq
    have hne_uv : α = HasTau.τ → u ≠ v := fun hα heq => by
      subst hα
      rw [heq] at hu'v'
      exact hnoloop' (e v) hu'v'
    obtain ⟨p'', q'', hup'', hp''q'', hq''v⟩ := unpack_sTr hw_sTr hne_uv
    have heq_pair : (p, q) = (p'', q'') := by
      by_contra hne
      exact (noDuplicate_iff L.toLTS).mp hnd p α q
        ((isDuplicate_iff L.toLTS p α q).mpr
          ⟨p'', q'', (duplicates_iff L.toLTS p q p'' q'' α).mpr
            ⟨htr, hp''q'', Relation.ReflTransGen.trans hpu hup'',
              Relation.ReflTransGen.trans hq''v hvq, hne⟩⟩)
    rcases Prod.mk.inj heq_pair with ⟨rfl, rfl⟩
    have hpu_eq : p = u := hmin p u (weakBisimilarity_of_tau_cycle hpu hup'')
    have hvq_eq : v = q := hmin v q (weakBisimilarity_of_tau_cycle hvq hq''v)
    subst hpu_eq; subst hvq_eq
    exact hu'v'
  have htr_bwd : ∀ p α q, L'.Tr (e p) α (e q) → L.Tr p α q := by
    intro p α q htr
    obtain ⟨R, hp, hR⟩ := he_wb p
    obtain ⟨q₀, hq₀_sTr, hrel⟩ := (hR.isSwBisimulation hp α).2 (e q) htr
    obtain rfl : q₀ = q := huniq_left q₀ q (e q) ⟨R, hrel, hR⟩ (he_wb q)
    have hne_pq : α = HasTau.τ → p ≠ q₀ := fun hα heq => by
      subst hα; subst heq
      exact hnoloop' (e p) htr
    obtain ⟨u, v, hpu, huv, hvq⟩ := unpack_sTr hq₀_sTr hne_pq
    have hepu : L'.toLTS.τSTr (e p) (e u) := he_τ_fwd hpu
    have hevq : L'.toLTS.τSTr (e v) (e q₀) := he_τ_fwd hvq
    obtain ⟨R₂, hu_wb, hR₂⟩ := he_wb u
    obtain ⟨w', hw'_sTr, hrel₂⟩ := (hR₂.isSwBisimulation hu_wb α).1 v huv
    have hw'_eq : w' = e v := huniq_right v w' (e v) ⟨R₂, hrel₂, hR₂⟩ (he_wb v)
    subst hw'_eq
    have hne_euv : α = HasTau.τ → e u ≠ e v := fun hα heq => by
      subst hα
      have : u = v := e.injective heq
      subst this
      exact hnoloop u huv
    obtain ⟨p'', q'', heup'', hp''q'', hq''ev⟩ := unpack_sTr hw'_sTr hne_euv
    have heq_pair : (e p, e q₀) = (p'', q'') := by
      by_contra hne
      exact (noDuplicate_iff L'.toLTS).mp hnd' (e p) α (e q₀)
        ((isDuplicate_iff L'.toLTS (e p) α (e q₀)).mpr
          ⟨p'', q'', (duplicates_iff L'.toLTS (e p) (e q₀) p'' q'' α).mpr
            ⟨htr, hp''q'', Relation.ReflTransGen.trans hepu heup'',
              Relation.ReflTransGen.trans hq''ev hevq, hne⟩⟩)
    rcases Prod.mk.inj heq_pair with ⟨h1, h2⟩
    rw [← h1] at heup''
    rw [← h2] at hq''ev
    have hepu_eq : e p = e u := hmin' (e p) (e u) (weakBisimilarity_of_tau_cycle hepu heup'')
    have hevq_eq : e v = e q₀ := hmin' (e v) (e q₀) (weakBisimilarity_of_tau_cycle hevq hq''ev)
    have hpu_eq : p = u := e.injective hepu_eq
    have hvq_eq : v = q₀ := e.injective hevq_eq
    subst hpu_eq; subst hvq_eq
    exact huv
  exact (PointedLTS.isIso_iff L L').mpr
    ⟨{ toEquiv := e, map_init := hinit, map_tr_iff := fun p α q => ⟨htr_fwd p α q, htr_bwd p α q⟩ }⟩

/-- Theorem `thm:can` (`main.tex:815-830`): two reduced LTSs are `≡_x`-equivalent iff they are
isomorphic. -/
theorem reduced_ltsEquiv_iff_isIso {L L' : PointedLTS State Label} {x : SimKind}
    (hL : IsReduced L x) (hL' : IsReduced L' x) :
    LTSEquiv L L' x ↔ PointedLTS.IsIso L L' := by
  refine ⟨fun heqv => ?_, PointedLTS.IsIso.ltsEquiv⟩
  -- Condition (1): `L ≈_w L'` via `R p q ↔ CrossSimEquiv L L' x p q` using Lemma `lem:sim_equiv`.
  let R : State → State → Prop := fun p q => CrossSimEquiv L.toLTS L'.toLTS x p q
  have hsw : IsSWBisimulation L.toLTS L'.toLTS R := by
    intro p q hpq α
    constructor
    · intro p' htr
      exact sim_equiv_cross_of_desaturated_noCovered hL.desaturated hL.noCovered htr hpq
    · intro q' htr
      obtain ⟨p', hp', hqp'⟩ := sim_equiv_cross_of_desaturated_noCovered
        hL'.desaturated hL'.noCovered htr (crossSimEquiv_symm hpq)
      exact ⟨p', hp', crossSimEquiv_symm hqp'⟩
  have hwb : WeakBisimilarity L.toLTS L'.toLTS L.init L'.init :=
    ⟨R, (ltsEquiv_iff L L' x).mp heqv, hsw.isWeakBisimulation⟩
  -- Condition (2): state minimality w.r.t. weak bisimilarity (`≈_w ⊆ ≡_x`).
  have hmin : ∀ p q, HomWeakBisimilarity L.toLTS p q → p = q := fun p q h =>
    (isQuotient_iff L.toLTS x).mp hL.isQuotient p q (weakBisimilarity_implies_simEquiv h)
  have hmin' : ∀ p q, HomWeakBisimilarity L'.toLTS p q → p = q := fun p q h =>
    (isQuotient_iff L'.toLTS x).mp hL'.isQuotient p q (weakBisimilarity_implies_simEquiv h)
  -- Condition (3): no duplicate transitions (from no covered transitions) and no `τ`-self-loops.
  have hnoloop : ∀ p, ¬ L.Tr p HasTau.τ p := fun p htr =>
    (noInert_iff L.toLTS x).mp hL.noInert p p
      ((isInert_iff L.toLTS x p p).mpr ⟨htr, simEquiv_refl L.toLTS x p⟩)
  have hnoloop' : ∀ p, ¬ L'.Tr p HasTau.τ p := fun p htr =>
    (noInert_iff L'.toLTS x).mp hL'.noInert p p
      ((isInert_iff L'.toLTS x p p).mpr ⟨htr, simEquiv_refl L'.toLTS x p⟩)
  exact iso_of_weakBisim_stateMinimal_noDuplicate hwb hL.allReachable hL'.allReachable
    hmin hmin' hL.noCovered.noDuplicate hL'.noCovered.noDuplicate hnoloop hnoloop'

/-! ### Algorithm 1: `CanQuotient` -/

/-- State type of Algorithm 1 (`CanQuotient L`, `main.tex:834-846`). -/
abbrev CanQuotientState (L : PointedLTS State Label) [Finite State] (x : SimKind) : Type u :=
  {s : Quotient (simEquivSetoid L.toLTS x) //
    (removeAllCovered (desaturate (forallQuotient L x) x) x).toLTS.CanReach
      (removeAllCovered (desaturate (forallQuotient L x) x) x).init s}

/-- Algorithm 1 (`CanQuotient`, `main.tex:834-846`): compute `L₁ = L_{/≡}`, desaturate to `L₂`,
remove covered transitions to `L₃`, and remove unreachable states to `L₄`. -/
noncomputable def canQuotient (L : PointedLTS State Label) [Finite State] (x : SimKind) :
    PointedLTS (CanQuotientState L x) Label :=
  (removeAllCovered (desaturate (forallQuotient L x) x) x).reachableSubLTS

theorem canQuotient_isFinite {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind) :
    let _ := hL.finite_state
    (canQuotient L x).IsFinite := by
  have := hL.finite_state
  exact (removeAllCovered_isFinite
    (desaturate_isFinite (forallQuotient_isFinite hL x) x) x).reachableSubLTS

/-- Removing all covered transitions preserves `IsDesaturated`. -/
theorem IsDesaturated.removeAllCovered {L : PointedLTS State Label} {x : SimKind}
    (hd : IsDesaturated L.toLTS x) : IsDesaturated (removeAllCovered L x).toLTS x := by
  cases x with
  | weakSim =>
    intro p q htr
    exact (isDesaturated_weakSim_iff L.toLTS).mp hd p q ((removeAllCovered_tr_iff L _).mp htr).1
  | coupledSim =>
    intro p q r hpq hqr
    exact (isDesaturated_coupledSim_iff L.toLTS).mp hd p q r
      ((removeAllCovered_tr_iff L _).mp hpq).1 ((removeAllCovered_tr_iff L _).mp hqr).1

/-- Removing unreachable states preserves `NoCovered`. -/
theorem reachableSubLTS_noCovered {L : PointedLTS State Label} {x : SimKind}
    (hnc : NoCovered L.toLTS x) : NoCovered L.reachableSubLTS.toLTS x := by
  rw [noCovered_iff]
  intro p α q hcov
  obtain ⟨p', q', hcov'⟩ := (isCovered_iff L.reachableSubLTS.toLTS x p α q).mp hcov
  rcases (coveredBy_iff L.reachableSubLTS.toLTS x p q p' q' α).mp hcov' with
    ⟨hpq, hp'q', hpp', hqq', hne⟩
  have lift_τ : ∀ {a b : {s : State // L.toLTS.CanReach L.init s}},
      L.reachableSubLTS.toLTS.τSTr a b → L.toLTS.τSTr a.1 b.1 := by
    intro a b h
    induction h with
    | refl => exact τSTr.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih ((PointedLTS.reachableSubLTS_tr_iff L).mp hstep)
  have hqq'_L : SimPreorder L.toLTS x q.1 q'.1 :=
    (simPreorder_iff_of_crossSimEquiv (reachableSubLTS_state_equiv L x q)
      (reachableSubLTS_state_equiv L x q')).mp hqq'
  have hne' : (p.1, q.1) ≠ (p'.1, q'.1) := fun heq => by
    rcases Prod.mk.inj heq with ⟨hp1, hq1⟩
    exact hne (Prod.ext (Subtype.ext hp1) (Subtype.ext hq1))
  exact (noCovered_iff L.toLTS x).mp hnc p.1 α q.1
    ((isCovered_iff L.toLTS x p.1 α q.1).mpr
      ⟨p'.1, q'.1, (coveredBy_iff L.toLTS x p.1 q.1 p'.1 q'.1 α).mpr
        ⟨(PointedLTS.reachableSubLTS_tr_iff L).mp hpq,
          (PointedLTS.reachableSubLTS_tr_iff L).mp hp'q', lift_τ hpp', hqq'_L, hne'⟩⟩)

/-- Algorithm 1 yields an LTS equivalent to `L` (`main.tex:832-846`). -/
theorem canQuotient_ltsEquiv {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind) :
    let _ := hL.finite_state
    LTSEquiv (canQuotient L x) L x := by
  have := hL.finite_state
  let L₁ := forallQuotient L x
  let L₂ := desaturate L₁ x
  let L₃ := removeAllCovered L₂ x
  have hni₁ : NoInert L₁.toLTS x := forallQuotient_noInert x
  have hq₁ : IsQuotient L₁.toLTS x := forallQuotient_isQuotient x
  have hfin₂ : L₂.IsFinite := desaturate_isFinite (forallQuotient_isFinite hL x) x
  have hni₂ : NoInert L₂.toLTS x := desaturate_noInert hni₁
  have hq₂ : IsQuotient L₂.toLTS x := desaturate_isQuotient hni₁ hq₁
  have h43 : LTSEquiv L₃.reachableSubLTS L₃ x := reachableSubLTS_ltsEquiv L₃ x
  have h32 : LTSEquiv L₃ L₂ x := ltsEquiv_symm (removeAllCovered_ltsEquiv hfin₂ hni₂ hq₂)
  have h21 : LTSEquiv L₂ L₁ x := ltsEquiv_symm (desaturate_ltsEquiv L₁ x)
  have h10 : LTSEquiv L₁ L x := ltsEquiv_symm (forallQuotient_ltsEquiv x)
  exact ltsEquiv_trans h43 (ltsEquiv_trans h32 (ltsEquiv_trans h21 h10))

/-- Algorithm 1 outputs a reduced LTS (`main.tex:832-846`). -/
theorem canQuotient_isReduced {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind) :
    let _ := hL.finite_state
    IsReduced (canQuotient L x) x := by
  have := hL.finite_state
  let L₁ := forallQuotient L x
  let L₂ := desaturate L₁ x
  let L₃ := removeAllCovered L₂ x
  have hni₁ : NoInert L₁.toLTS x := forallQuotient_noInert x
  have hq₁ : IsQuotient L₁.toLTS x := forallQuotient_isQuotient x
  have hfin₂ : L₂.IsFinite := desaturate_isFinite (forallQuotient_isFinite hL x) x
  have hni₂ : NoInert L₂.toLTS x := desaturate_noInert hni₁
  have hq₂ : IsQuotient L₂.toLTS x := desaturate_isQuotient hni₁ hq₁
  have hd₂ : IsDesaturated L₂.toLTS x := desaturate_isDesaturated hni₁
  exact
    { desaturated := hd₂.removeAllCovered.reachableSubLTS
      noCovered := reachableSubLTS_noCovered (removeAllCovered_noCovered hfin₂ hni₂ hq₂)
      allReachable := L₃.reachableSubLTS_allReachable
      noInert := reachableSubLTS_noInert (removeAllCovered_noInert hfin₂ hni₂ hq₂)
      isQuotient := reachableSubLTS_isQuotient (removeAllCovered_isQuotient hfin₂ hni₂ hq₂) }

/-- Cross-state-type version of Theorem `thm:can`: two reduced LTSs on possibly distinct state
types (in the same universe) are `≡_x`-equivalent iff they are isomorphic. -/
theorem reduced_ltsEquiv_iff_isIso_hetero {L : PointedLTS State Label}
    {L' : PointedLTS State' Label} {x : SimKind} (hL : IsReduced L x) (hL' : IsReduced L' x) :
    LTSEquiv L L' x ↔ PointedLTS.IsIso L L' := by
  refine ⟨fun heqv => ?_, PointedLTS.IsIso.ltsEquiv⟩
  -- Build the bijection directly via `R p q ↔ CrossSimEquiv L L' x p q`, then reindex `L'` onto
  -- `State` and apply `reduced_ltsEquiv_iff_isIso`.
  let R : State → State' → Prop := fun p q => CrossSimEquiv L.toLTS L'.toLTS x p q
  have hsw : IsSWBisimulation L.toLTS L'.toLTS R := by
    intro p q hpq α
    constructor
    · intro p' htr
      exact sim_equiv_cross_of_desaturated_noCovered hL.desaturated hL.noCovered htr hpq
    · intro q' htr
      obtain ⟨p', hp', hqp'⟩ := sim_equiv_cross_of_desaturated_noCovered
        hL'.desaturated hL'.noCovered htr (crossSimEquiv_symm hpq)
      exact ⟨p', hp', crossSimEquiv_symm hqp'⟩
  have hwb : WeakBisimilarity L.toLTS L'.toLTS L.init L'.init :=
    ⟨R, (ltsEquiv_iff L L' x).mp heqv, hsw.isWeakBisimulation⟩
  have huniq_right : ∀ p q₁ q₂,
      WeakBisimilarity L.toLTS L'.toLTS p q₁ → WeakBisimilarity L.toLTS L'.toLTS p q₂ → q₁ = q₂ :=
    fun p q₁ q₂ h₁ h₂ => (isQuotient_iff L'.toLTS x).mp hL'.isQuotient q₁ q₂
      (weakBisimilarity_implies_simEquiv (WeakBisimilarity.trans (WeakBisimilarity.symm h₁) h₂))
  have huniq_left : ∀ p₁ p₂ q,
      WeakBisimilarity L.toLTS L'.toLTS p₁ q → WeakBisimilarity L.toLTS L'.toLTS p₂ q → p₁ = p₂ :=
    fun p₁ p₂ q h₁ h₂ => (isQuotient_iff L.toLTS x).mp hL.isQuotient p₁ p₂
      (weakBisimilarity_implies_simEquiv (WeakBisimilarity.trans h₁ (WeakBisimilarity.symm h₂)))
  have hex_right : ∀ p : State, ∃ q : State', WeakBisimilarity L.toLTS L'.toLTS p q := by
    intro p
    obtain ⟨μs, hmtr⟩ := (PointedLTS.allReachable_iff L).mp hL.allReachable p
    have aux : ∀ {a b : State} {μs : List Label}, L.toLTS.MTr a μs b →
        (∃ a', WeakBisimilarity L.toLTS L'.toLTS a a') →
        ∃ b', WeakBisimilarity L.toLTS L'.toLTS b b' := by
      intro a b μs hm
      induction hm with
      | refl => exact id
      | @stepL s₁ μ s₂ μs' s₃ htr _ ih =>
        rintro ⟨s₁', R₀, hs₁, hR₀⟩
        obtain ⟨s₂', _, hrel⟩ := (hR₀.isSwBisimulation hs₁ μ).1 s₂ htr
        exact ih ⟨s₂', R₀, hrel, hR₀⟩
    exact aux hmtr ⟨L'.init, hwb⟩
  have hex_left : ∀ q : State', ∃ p : State, WeakBisimilarity L.toLTS L'.toLTS p q := by
    intro q
    obtain ⟨μs, hmtr⟩ := (PointedLTS.allReachable_iff L').mp hL'.allReachable q
    have aux : ∀ {a b : State'} {μs : List Label}, L'.toLTS.MTr a μs b →
        (∃ a', WeakBisimilarity L.toLTS L'.toLTS a' a) →
        ∃ b', WeakBisimilarity L.toLTS L'.toLTS b' b := by
      intro a b μs hm
      induction hm with
      | refl => exact id
      | @stepL s₁ μ s₂ μs' s₃ htr _ ih =>
        rintro ⟨s₁', R₀, hs₁, hR₀⟩
        obtain ⟨s₂', _, hrel⟩ := (hR₀.isSwBisimulation hs₁ μ).2 s₂ htr
        exact ih ⟨s₂', R₀, hrel, hR₀⟩
    exact aux hmtr ⟨L.init, hwb⟩
  classical
  let e : State' ≃ State :=
    { toFun := fun q => (hex_left q).choose
      invFun := fun p => (hex_right p).choose
      left_inv := fun q => huniq_right _ _ q (hex_right _).choose_spec (hex_left q).choose_spec
      right_inv := fun p => huniq_left _ p _ (hex_left _).choose_spec (hex_right p).choose_spec }
  let L'' := L'.reindex e
  let hIso' : PointedLTS.Iso L' L'' :=
    { toEquiv := e
      map_init := (L'.reindex_init e).symm
      map_tr_iff := fun p α q => by simp [L'', PointedLTS.reindex_tr_iff] }
  have hL'' : IsReduced L'' x := by
    have heqv_s : ∀ q : State', CrossSimEquiv L'.toLTS L''.toLTS x q (e q) := hIso'.crossSimEquiv x
    refine
      { desaturated := by
          cases x with
          | weakSim =>
            intro a b htr
            exact (isDesaturated_weakSim_iff L'.toLTS).mp hL'.desaturated (e.symm a) (e.symm b)
              ((L'.reindex_tr_iff e).mp htr)
          | coupledSim =>
            intro a b c hab hbc
            exact (isDesaturated_coupledSim_iff L'.toLTS).mp hL'.desaturated
              (e.symm a) (e.symm b) (e.symm c)
              ((L'.reindex_tr_iff e).mp hab) ((L'.reindex_tr_iff e).mp hbc)
        noCovered := by
          rw [noCovered_iff]
          intro a α b hcov
          obtain ⟨a', b', hcov'⟩ := (isCovered_iff L''.toLTS x a α b).mp hcov
          rcases (coveredBy_iff L''.toLTS x a b a' b' α).mp hcov' with
            ⟨hab, ha'b', haa', hbb', hne⟩
          have hτ : ∀ {u v}, L''.toLTS.τSTr u v → L'.toLTS.τSTr (e.symm u) (e.symm v) := by
            intro u v h
            induction h with
            | refl => exact τSTr.refl
            | tail _ hstep ih =>
              exact Relation.ReflTransGen.tail ih ((L'.reindex_tr_iff e).mp hstep)
          have hbb'_L' : SimPreorder L'.toLTS x (e.symm b) (e.symm b') := by
            have hb1 := heqv_s (e.symm b)
            have hb2 := heqv_s (e.symm b')
            rw [e.apply_symm_apply] at hb1 hb2
            exact (simPreorder_iff_of_crossSimEquiv hb1 hb2).mpr hbb'
          have hne' : (e.symm a, e.symm b) ≠ (e.symm a', e.symm b') := fun heq => by
            rcases Prod.mk.inj heq with ⟨h1, h2⟩
            exact hne (Prod.ext (e.symm.injective h1) (e.symm.injective h2))
          exact (noCovered_iff L'.toLTS x).mp hL'.noCovered (e.symm a) α (e.symm b)
            ((isCovered_iff L'.toLTS x (e.symm a) α (e.symm b)).mpr
              ⟨e.symm a', e.symm b',
                (coveredBy_iff L'.toLTS x (e.symm a) (e.symm b) (e.symm a') (e.symm b') α).mpr
                  ⟨(L'.reindex_tr_iff e).mp hab, (L'.reindex_tr_iff e).mp ha'b',
                    hτ haa', hbb'_L', hne'⟩⟩)
        allReachable := by
          rw [PointedLTS.allReachable_iff]
          intro a
          obtain ⟨μs, hmtr⟩ := (PointedLTS.allReachable_iff L').mp hL'.allReachable (e.symm a)
          refine ⟨μs, ?_⟩
          have aux : ∀ {u v : State'} {μs : List Label}, L'.toLTS.MTr u μs v →
              L''.toLTS.MTr (e u) μs (e v) := by
            intro u v μs hm
            induction hm with
            | refl => exact MTr.refl
            | stepL htr _ ih =>
              exact MTr.stepL ((L'.reindex_tr_iff e).mpr (by simpa using htr)) ih
          simpa [L'', PointedLTS.reindex_init, e.apply_symm_apply] using aux hmtr
        noInert := by
          rw [noInert_iff]
          intro a b hin
          rcases (isInert_iff L''.toLTS x a b).mp hin with ⟨htr, hab⟩
          have ha1 := heqv_s (e.symm a)
          have hb1 := heqv_s (e.symm b)
          rw [e.apply_symm_apply] at ha1 hb1
          exact (noInert_iff L'.toLTS x).mp hL'.noInert (e.symm a) (e.symm b)
            ((isInert_iff L'.toLTS x _ _).mpr
              ⟨(L'.reindex_tr_iff e).mp htr, (simEquiv_iff_of_crossSimEquiv ha1 hb1).mpr hab⟩)
        isQuotient := by
          rw [isQuotient_iff]
          intro a b hab
          have ha1 := heqv_s (e.symm a)
          have hb1 := heqv_s (e.symm b)
          rw [e.apply_symm_apply] at ha1 hb1
          exact e.symm.injective
            ((isQuotient_iff L'.toLTS x).mp hL'.isQuotient (e.symm a) (e.symm b)
              ((simEquiv_iff_of_crossSimEquiv ha1 hb1).mpr hab)) }
  have hIso'_prop : PointedLTS.IsIso L' L'' := (PointedLTS.isIso_iff L' L'').mpr ⟨hIso'⟩
  have heqv'' : LTSEquiv L L'' x := ltsEquiv_trans heqv (PointedLTS.IsIso.ltsEquiv hIso'_prop)
  have hiso'' : PointedLTS.IsIso L L'' := (reduced_ltsEquiv_iff_isIso hL hL'').mp heqv''
  exact hiso''.trans hIso'_prop.symm

/-- Algorithm 1 is a canonical quotienting function (`main.tex:832-846`): equivalent finite LTSs
produce isomorphic canonical quotients. -/
theorem canQuotient_isCanonical {L : PointedLTS State Label} {L' : PointedLTS State' Label}
    (hL : L.IsFinite) (hL' : L'.IsFinite) {x : SimKind} (heqv : LTSEquiv L L' x) :
    let _ := hL.finite_state
    let _ := hL'.finite_state
    PointedLTS.IsIso (canQuotient L x) (canQuotient L' x) := by
  have := hL.finite_state
  have := hL'.finite_state
  have hQeqv : LTSEquiv (canQuotient L x) (canQuotient L' x) x :=
    ltsEquiv_trans (canQuotient_ltsEquiv hL x)
      (ltsEquiv_trans heqv (ltsEquiv_symm (canQuotient_ltsEquiv hL' x)))
  exact (reduced_ltsEquiv_iff_isIso_hetero
    (canQuotient_isReduced hL x) (canQuotient_isReduced hL' x)).mp hQeqv

end Desaturation

end Papers.arxiv_2606_21450
