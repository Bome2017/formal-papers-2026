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

public import Papers.arxiv_2606_21450.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Card

/-!
# Universal Quotient and Redundant Transitions

This module formalizes Section 3 (Universal Quotient and Redundant Transitions) of Eduardo Costa
Martins and Tim A. C. Willemse, "Minimal and Canonical Quotients for Simulation Equivalences"
(`arXiv:2606.21450`).

## Main definitions

* `weakSuccSet`, `MaxSet`, `MinSet`: weak successor sets `G_α(p)` and maximal/minimal elements
  w.r.t. `⊑_x` (`main.tex:524-528`).
* `forallQuotient`: the `∀`-quotient `L_{/≡}` (`main.tex:463-472`).
* `Duplicates`, `IsDuplicate`, `NoDuplicate`: duplicate transitions (`main.tex:552-560`).
* `CoveredBy`, `IsCovered`, `NoCovered`, `coveredSet`, `removeAllCovered`: covered transitions
  and simultaneous removal of covered transitions (`main.tex:603-611`).

## Main results

* `simPreorder_of_tauSTr` (Lemma `lem:tau_succ`, `main.tex:530-532`).
* `simPreorder_sTr` (Lemma `lem:sim_act`, `main.tex:534-536`).
* `exists_sTr_equiv_of_mem_maxSet` (Lemma `lem:max`, `main.tex:538-540`).
* `exists_tauSTr_equiv_of_mem_minSet` (Lemma `lem:min`, `main.tex:542-544`).
* `forallQuotient_state_equiv`, `forallQuotient_isQuotient`, `forallQuotient_ltsEquiv`,
  `forallQuotient_noInert` (Proposition `prop:quotient`, `main.tex:546-548`, Remark `main.tex:473`).
* `covered_remove_path_iff` (Lemma `prop:covered`, `main.tex:650-655`).
* `removeCovered_state_equiv`, `removeCovered_ltsEquiv` (Corollary `cor:covered`,
  `main.tex:657-659`).
* `lem_covered_persist_counterexample` and `covered_persist_of_isQuotient`: counterexample to the
  unqualified statement of Lemma `lem:covered_persist` (`main.tex:663-665`) when `L` is not a
  quotient LTS, together with the sharp repair adding `IsQuotient L.toLTS x`.
* `coveredQuotient_sizeLe` (Proposition `prop:covered_quotient`, `main.tex:669-671`).
-/

public section

namespace Papers.arxiv_2606_21450

open Cslib Cslib.LTS

universe u v

section CoreLemmas

variable {State : Type u} {Label : Type v} [HasTau Label]

/-- Weak `α`-successors `G_α(p) = {p' | p ⇒^α p'}` (`main.tex:525`). -/
def weakSuccSet (lts : Cslib.LTS State Label) (α : Label) (p : State) : Set State :=
  {p' | lts.STr p α p'}

theorem mem_weakSuccSet_iff (lts : Cslib.LTS State Label) (α : Label) (p p' : State) :
    p' ∈ weakSuccSet lts α p ↔ lts.STr p α p' := by
  rfl

/-- Maximal elements of `X` under `⊑_x`: `max(X) = {p ∈ X | ∀ q ∈ X, p ⊑_x q → q ⊑_x p}`
(`main.tex:526`). -/
def MaxSet (lts : Cslib.LTS State Label) (x : SimKind) (X : Set State) : Set State :=
  {p ∈ X | ∀ q ∈ X, SimPreorder lts x p q → SimPreorder lts x q p}

theorem mem_maxSet_iff (lts : Cslib.LTS State Label) (x : SimKind) (X : Set State) (p : State) :
    p ∈ MaxSet lts x X ↔ p ∈ X ∧ ∀ q ∈ X, SimPreorder lts x p q → SimPreorder lts x q p := by
  rfl

/-- Minimal elements of `X` under `⊑_x`: `min(X) = {p ∈ X | ∀ q ∈ X, q ⊑_x p → p ⊑_x q}`
(`main.tex:527`). -/
def MinSet (lts : Cslib.LTS State Label) (x : SimKind) (X : Set State) : Set State :=
  {p ∈ X | ∀ q ∈ X, SimPreorder lts x q p → SimPreorder lts x p q}

theorem mem_minSet_iff (lts : Cslib.LTS State Label) (x : SimKind) (X : Set State) (p : State) :
    p ∈ MinSet lts x X ↔ p ∈ X ∧ ∀ q ∈ X, SimPreorder lts x q p → SimPreorder lts x p q := by
  rfl

/-- Every element of a finite set is bounded above by a maximal element w.r.t. `⊑_x`
(`main.tex:529`). -/
theorem exists_mem_maxSet_of_mem {lts : Cslib.LTS State Label} {x : SimKind} {X : Set State}
    (hfin : X.Finite) {p : State} (hp : p ∈ X) :
    ∃ m ∈ MaxSet lts x X, SimPreorder lts x p m := by
  classical
  let s : Finset State := hfin.toFinset
  have aux : ∀ n : ℕ, ∀ a ∈ s,
      (s.filter (fun q => SimPreorder lts x a q)).card ≤ n →
      ∃ m ∈ MaxSet lts x X, SimPreorder lts x a m := by
    intro n
    induction n with
    | zero =>
      intro a ha hle
      have hmem : a ∈ s.filter (fun q => SimPreorder lts x a q) :=
        Finset.mem_filter.mpr ⟨ha, simPreorder_refl lts x a⟩
      have hpos : 0 < (s.filter (fun q => SimPreorder lts x a q)).card :=
        Finset.card_pos.mpr ⟨a, hmem⟩
      omega
    | succ n ih =>
      intro a ha hle
      by_cases hmax : ∀ q ∈ X, SimPreorder lts x a q → SimPreorder lts x q a
      · exact ⟨a, (mem_maxSet_iff lts x X a).mpr ⟨hfin.mem_toFinset.mp ha, hmax⟩,
          simPreorder_refl lts x a⟩
      · push Not at hmax
        obtain ⟨b, hbX, hab, hnba⟩ := hmax
        have hbs : b ∈ s := hfin.mem_toFinset.mpr hbX
        have hssub : s.filter (fun q => SimPreorder lts x b q) ⊂
            s.filter (fun q => SimPreorder lts x a q) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨a, Finset.mem_filter.mpr ⟨ha, simPreorder_refl lts x a⟩,
              fun h => hnba (Finset.mem_filter.mp h).2⟩
          · intro q hq
            rcases Finset.mem_filter.mp hq with ⟨hqs, hbq⟩
            exact Finset.mem_filter.mpr ⟨hqs, simPreorder_trans hab hbq⟩
        have hlt : (s.filter (fun q => SimPreorder lts x b q)).card <
            (s.filter (fun q => SimPreorder lts x a q)).card :=
          Finset.card_lt_card hssub
        obtain ⟨m, hm, hbm⟩ := ih b hbs (by omega)
        exact ⟨m, hm, simPreorder_trans hab hbm⟩
  exact aux s.card p (hfin.mem_toFinset.mpr hp) (Finset.card_filter_le _ _)

/-- Every element of a finite set is bounded below by a minimal element w.r.t. `⊑_x`
(`main.tex:529`). -/
theorem exists_mem_minSet_of_mem {lts : Cslib.LTS State Label} {x : SimKind} {X : Set State}
    (hfin : X.Finite) {p : State} (hp : p ∈ X) :
    ∃ m ∈ MinSet lts x X, SimPreorder lts x m p := by
  classical
  let s : Finset State := hfin.toFinset
  have aux : ∀ n : ℕ, ∀ a ∈ s,
      (s.filter (fun q => SimPreorder lts x q a)).card ≤ n →
      ∃ m ∈ MinSet lts x X, SimPreorder lts x m a := by
    intro n
    induction n with
    | zero =>
      intro a ha hle
      have hmem : a ∈ s.filter (fun q => SimPreorder lts x q a) :=
        Finset.mem_filter.mpr ⟨ha, simPreorder_refl lts x a⟩
      have hpos : 0 < (s.filter (fun q => SimPreorder lts x q a)).card :=
        Finset.card_pos.mpr ⟨a, hmem⟩
      omega
    | succ n ih =>
      intro a ha hle
      by_cases hmin : ∀ q ∈ X, SimPreorder lts x q a → SimPreorder lts x a q
      · exact ⟨a, (mem_minSet_iff lts x X a).mpr ⟨hfin.mem_toFinset.mp ha, hmin⟩,
          simPreorder_refl lts x a⟩
      · push Not at hmin
        obtain ⟨b, hbX, hba, hnab⟩ := hmin
        have hbs : b ∈ s := hfin.mem_toFinset.mpr hbX
        have hssub : s.filter (fun q => SimPreorder lts x q b) ⊂
            s.filter (fun q => SimPreorder lts x q a) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨a, Finset.mem_filter.mpr ⟨ha, simPreorder_refl lts x a⟩,
              fun h => hnab (Finset.mem_filter.mp h).2⟩
          · intro q hq
            rcases Finset.mem_filter.mp hq with ⟨hqs, hqb⟩
            exact Finset.mem_filter.mpr ⟨hqs, simPreorder_trans hqb hba⟩
        have hlt : (s.filter (fun q => SimPreorder lts x q b)).card <
            (s.filter (fun q => SimPreorder lts x q a)).card :=
          Finset.card_lt_card hssub
        obtain ⟨m, hm, hmb⟩ := ih b hbs (by omega)
        exact ⟨m, hm, simPreorder_trans hmb hba⟩
  exact aux s.card p (hfin.mem_toFinset.mpr hp) (Finset.card_filter_le _ _)

/-- Lemma `lem:tau_succ` (`main.tex:530-532`): if `p ⇒^τ q`, then `q ⊑_x p`. -/
theorem simPreorder_of_tauSTr {lts : Cslib.LTS State Label} {x : SimKind} {p q : State}
    (h : lts.τSTr p q) : SimPreorder lts x q p := by
  let R : State → State → Prop := fun a b => a = b ∨ (a = q ∧ b = p)
  have hweak : IsWeakSimulation lts R := by
    rw [isWeakSimulation_iff]
    rintro a b (rfl | ⟨rfl, rfl⟩) α a' htr
    · exact ⟨a', STr.single htr, Or.inl rfl⟩
    · exact ⟨a', STr.tr h htr τSTr.refl, Or.inl rfl⟩
  rw [simPreorder_iff]
  refine ⟨R, ?_, Or.inr ⟨rfl, rfl⟩⟩
  cases x with
  | weakSim => exact (isSim_weakSim_iff lts R).mpr hweak
  | coupledSim =>
    rw [isSim_coupledSim_iff, isCoupledSimulation_iff]
    refine ⟨hweak, ?_⟩
    rintro a b (rfl | ⟨rfl, rfl⟩)
    · exact ⟨a, τSTr.refl, Or.inl rfl⟩
    · exact ⟨a, h, Or.inl rfl⟩

/-- Corollary of `lem:tau_succ`: in an LTS without inert transitions, every `τ`-transition strictly
decreases states in `⊑_x`. -/
theorem simStrict_of_tau_tr_of_noInert {lts : Cslib.LTS State Label} {x : SimKind}
    (hni : NoInert lts x) {p q : State} (htr : lts.Tr p HasTau.τ q) :
    SimStrict lts x q p := by
  rw [simStrict_iff]
  refine ⟨simPreorder_of_tauSTr (Relation.ReflTransGen.single htr), fun hpq => ?_⟩
  exact (noInert_iff lts x).mp hni p q
    ((isInert_iff lts x p q).mpr
      ⟨htr, (simEquiv_iff lts x p q).mpr
        ⟨hpq, simPreorder_of_tauSTr (Relation.ReflTransGen.single htr)⟩⟩)

/-- In an LTS without inert transitions, `τ`-reachability is antisymmetric (no nontrivial
`τ`-cycles). -/
theorem tauSTr_antisymm_of_noInert {lts : Cslib.LTS State Label} {x : SimKind}
    (hni : NoInert lts x) {p q : State} (h₁ : lts.τSTr p q) (h₂ : lts.τSTr q p) : p = q := by
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head a b htr hrest _ =>
    exfalso
    have hba : SimPreorder lts x b a := simPreorder_of_tauSTr (Relation.ReflTransGen.single htr)
    have hab : SimPreorder lts x a b := simPreorder_of_tauSTr (Relation.ReflTransGen.trans hrest h₂)
    exact (noInert_iff lts x).mp hni a b
      ((isInert_iff lts x a b).mpr ⟨htr, (simEquiv_iff lts x a b).mpr ⟨hab, hba⟩⟩)

/-- Lemma `lem:sim_act` (`main.tex:534-536`): if `p ⊑_x q` and `p ⇒^α p'`, then there exists `q'`
such that `q ⇒^α q'` and `p' ⊑_x q'`. -/
theorem simPreorder_sTr {lts : Cslib.LTS State Label} {x : SimKind} {p q p' : State} {α : Label}
    (hpq : SimPreorder lts x p q) (h : lts.STr p α p') :
    ∃ q', lts.STr q α q' ∧ SimPreorder lts x p' q' :=
  (isSim_simPreorder lts x).isWeakSimulation.saturate_left hpq α p' h

/-- Lemma `lem:max` (`main.tex:538-540`): if `q ≡_x p` and `p' ∈ max(G_α(p))`, then there exists
`q'` with `q ⇒^α q'` and `p' ≡_x q'`. -/
theorem exists_sTr_equiv_of_mem_maxSet {lts : Cslib.LTS State Label} {x : SimKind}
    {p q p' : State} {α : Label} (hqp : SimEquiv lts x q p)
    (hp' : p' ∈ MaxSet lts x (weakSuccSet lts α p)) :
    ∃ q', lts.STr q α q' ∧ SimEquiv lts x p' q' := by
  classical
  rcases (mem_maxSet_iff lts x _ p').mp hp' with ⟨hp'mem, hp'max⟩
  by_cases hα : α = HasTau.τ
  · subst hα
    have hτ : lts.τSTr p p' := (lts.sTr_τSTr_iff).mp ((mem_weakSuccSet_iff lts _ p p').mp hp'mem)
    have hp'p : SimPreorder lts x p' p := simPreorder_of_tauSTr hτ
    have hpp' : SimPreorder lts x p p' :=
      hp'max p ((mem_weakSuccSet_iff lts _ p p).mpr STr.refl) hp'p
    exact ⟨q, STr.refl,
      simEquiv_trans ((simEquiv_iff lts x p' p).mpr ⟨hp'p, hpp'⟩) (simEquiv_symm hqp)⟩
  · obtain ⟨q', hq', hp'q'⟩ := simPreorder_sTr hqp.ge ((mem_weakSuccSet_iff lts α p p').mp hp'mem)
    obtain ⟨p'', hp'', hq'p''⟩ := simPreorder_sTr hqp.le hq'
    have hp''p' : SimPreorder lts x p'' p' :=
      hp'max p'' ((mem_weakSuccSet_iff lts α p p'').mpr hp'') (simPreorder_trans hp'q' hq'p'')
    exact ⟨q', hq', (simEquiv_iff lts x p' q').mpr ⟨hp'q', simPreorder_trans hq'p'' hp''p'⟩⟩

/-- Lemma `lem:min` (`main.tex:542-544`): for `x = CS`, if `p ⊑_{CS} q` and `p' ∈ min(G_τ(p))`,
then there exists `q'` such that `q ⇒^τ q'` and `p' ≡_{CS} q'`. -/
theorem exists_tauSTr_equiv_of_mem_minSet {lts : Cslib.LTS State Label}
    {p q p' : State} (hpq : SimPreorder lts .coupledSim p q)
    (hp' : p' ∈ MinSet lts .coupledSim (weakSuccSet lts HasTau.τ p)) :
    ∃ q', lts.τSTr q q' ∧ SimEquiv lts .coupledSim p' q' := by
  rcases (mem_minSet_iff lts .coupledSim _ p').mp hp' with ⟨hp'mem, hp'min⟩
  have hτ : lts.τSTr p p' := (lts.sTr_τSTr_iff).mp ((mem_weakSuccSet_iff lts _ p p').mp hp'mem)
  have hp'q : SimPreorder lts .coupledSim p' q :=
    simPreorder_trans (simPreorder_of_tauSTr hτ) hpq
  obtain ⟨q', hqq', hq'p'⟩ := (isSim_simPreorder lts .coupledSim).coupling hp'q
  obtain ⟨p'', hp'p'', hp''q'⟩ := (isSim_simPreorder lts .coupledSim).coupling hq'p'
  have hp''_mem : p'' ∈ weakSuccSet lts HasTau.τ p :=
    (mem_weakSuccSet_iff lts _ p p'').mpr
      ((lts.sTr_τSTr_iff).mpr (Relation.ReflTransGen.trans hτ hp'p''))
  have hp'p''_le : SimPreorder lts .coupledSim p' p'' :=
    hp'min p'' hp''_mem (simPreorder_trans hp''q' hq'p')
  exact ⟨q', hqq',
    (simEquiv_iff lts .coupledSim p' q').mpr ⟨simPreorder_trans hp'p''_le hp''q', hq'p'⟩⟩

/-! ### Universal Quotient (`∀`-Quotient) -/

/-- The `∀`-quotient `L_{/≡}` of a pointed LTS `L` (`main.tex:463-472`). -/
def forallQuotient (L : PointedLTS State Label) (x : SimKind) :
    PointedLTS (Quotient (simEquivSetoid L.toLTS x)) Label where
  Tr := Quotient.lift₂
    (fun p q => fun α => ∀ p', SimEquiv L.toLTS x p' p →
      ∃ q', SimEquiv L.toLTS x q' q ∧ L.toLTS.STr p' α q' ∧
        (α = HasTau.τ → ¬ SimEquiv L.toLTS x p' q'))
    (by
      intro p₁ q₁ p₂ q₂ hp hq
      funext α
      apply propext
      constructor
      · intro h p' hp'
        obtain ⟨q', hq', htr, hni⟩ := h p' (simEquiv_trans hp' (simEquiv_symm hp))
        exact ⟨q', simEquiv_trans hq' hq, htr, hni⟩
      · intro h p' hp'
        obtain ⟨q', hq', htr, hni⟩ := h p' (simEquiv_trans hp' hp)
        exact ⟨q', simEquiv_trans hq' (simEquiv_symm hq), htr, hni⟩)
    |> fun f u α v => f u v α
  init := Quotient.mk (simEquivSetoid L.toLTS x) L.init

@[simp]
theorem forallQuotient_init (L : PointedLTS State Label) (x : SimKind) :
    (forallQuotient L x).init = Quotient.mk (simEquivSetoid L.toLTS x) L.init := by
  rfl

theorem forallQuotient_tr_mk_iff (L : PointedLTS State Label) (x : SimKind)
    {p q : State} {α : Label} :
    (forallQuotient L x).Tr (Quotient.mk (simEquivSetoid L.toLTS x) p) α
      (Quotient.mk (simEquivSetoid L.toLTS x) q) ↔
      ∀ p', SimEquiv L.toLTS x p' p →
        ∃ q', SimEquiv L.toLTS x q' q ∧ L.toLTS.STr p' α q' ∧
          (α = HasTau.τ → ¬ SimEquiv L.toLTS x p' q') := by
  rfl

/-- Helper: if `L.STr p α q` and `(α = τ → ¬ p ≡_x q)`, then `α` appears as a strong transition
label in `L`. -/
private theorem exists_tr_label_of_sTr {lts : Cslib.LTS State Label} {x : SimKind}
    {p q : State} {α : Label} (h : lts.STr p α q)
    (hni : α = HasTau.τ → ¬ SimEquiv lts x p q) :
    ∃ u v, lts.Tr u α v := by
  cases h with
  | refl => exact absurd (simEquiv_refl lts x p) (hni rfl)
  | tr _ htr _ => exact ⟨_, _, htr⟩

/-- The `∀`-quotient of a finite LTS is finite. -/
theorem forallQuotient_isFinite {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind) :
    (forallQuotient L x).IsFinite where
  finite_state := have := hL.finite_state; inferInstance
  finite_tr := by
    have := hL.finite_state
    let labels : Set Label := (fun t : State × Label × State => t.2.1) '' L.trSet
    have hlab : labels.Finite := hL.finite_tr.image _
    have hsub : (forallQuotient L x).trSet ⊆
        Set.univ ×ˢ (labels ×ˢ Set.univ) := by
      rintro ⟨u, α, v⟩ htr
      have htr' : (forallQuotient L x).Tr u α v := (PointedLTS.mem_trSet_iff _).mp htr
      refine ⟨trivial, ?_, trivial⟩
      induction u using Quotient.ind with
      | _ p =>
        induction v using Quotient.ind with
        | _ q =>
          obtain ⟨q', _, hsTr, hni⟩ :=
            (forallQuotient_tr_mk_iff L x).mp htr' p (simEquiv_refl L.toLTS x p)
          obtain ⟨a, b, hab⟩ := exists_tr_label_of_sTr hsTr hni
          exact ⟨(a, α, b), (PointedLTS.mem_trSet_iff L).mpr hab, rfl⟩
    exact (Set.finite_univ.prod (hlab.prod Set.finite_univ)).subset hsub

theorem forallQuotient_stateCount_le {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind) :
    (forallQuotient L x).stateCount ≤ L.stateCount := by
  have := hL.finite_state
  rw [PointedLTS.stateCount_eq_natCard, PointedLTS.stateCount_eq_natCard]
  exact Nat.card_le_card_of_surjective (Quotient.mk (simEquivSetoid L.toLTS x))
    Quotient.mk_surjective

/-- Proposition `prop:quotient` (part 1, `main.tex:546-548`): every state `p` of a finite-state
LTS `L` is `≡_x`-equivalent to its equivalence class `[p]_x` in `L_{/≡}`. -/
theorem forallQuotient_state_equiv {L : PointedLTS State Label} [Finite State] (x : SimKind)
    (p : State) :
    CrossSimEquiv L.toLTS (forallQuotient L x).toLTS x p
      (Quotient.mk (simEquivSetoid L.toLTS x) p) := by
  let Q := forallQuotient L x
  let mk : State → Quotient (simEquivSetoid L.toLTS x) := Quotient.mk (simEquivSetoid L.toLTS x)
  let R : (State ⊕ Quotient (simEquivSetoid L.toLTS x)) →
      (State ⊕ Quotient (simEquivSetoid L.toLTS x)) → Prop
    | .inl a, .inr b => Quotient.liftOn b (fun q => SimPreorder L.toLTS x a q)
        (fun q₁ q₂ hq => propext
          ⟨fun h => simPreorder_trans h hq.le, fun h => simPreorder_trans h hq.ge⟩)
    | .inr a, .inl b => Quotient.liftOn a (fun p => SimPreorder L.toLTS x p b)
        (fun p₁ p₂ hp => propext
          ⟨fun h => simPreorder_trans hp.ge h, fun h => simPreorder_trans hp.le h⟩)
    | _, _ => False
  have hweak : IsWeakSimulation (disjointUnion L.toLTS Q.toLTS) R := by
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
          induction b using Quotient.ind with
          | _ q =>
            have haq : SimPreorder L.toLTS x a q := huv
            have htr' : L.Tr a α a' := (disjointUnion_tr_inl_inl L.toLTS Q.toLTS).mp htr
            obtain ⟨q₀, hq₀_sTr, ha'q₀⟩ :=
              (isSim_simPreorder L.toLTS x).isWeakSimulation.step haq htr'
            obtain ⟨q', hq'_max, hq₀q'⟩ := exists_mem_maxSet_of_mem (lts := L.toLTS) (x := x)
              (Set.toFinite (weakSuccSet L.toLTS α q))
              ((mem_weakSuccSet_iff L.toLTS α q q₀).mpr hq₀_sTr)
            have ha'q' : SimPreorder L.toLTS x a' q' := simPreorder_trans ha'q₀ hq₀q'
            refine ⟨.inr (mk q'), ?_, ha'q'⟩
            classical
            by_cases hcase : α = HasTau.τ ∧ SimEquiv L.toLTS x q q'
            · rcases hcase with ⟨rfl, hqq'⟩
              have hmk : mk q = mk q' := Quotient.sound hqq'
              rw [← hmk]
              exact disjointUnion_sTr_inr_iff.mpr ⟨mk q, rfl, STr.refl⟩
            · refine disjointUnion_sTr_inr_iff.mpr ⟨mk q', rfl, STr.single ?_⟩
              refine (forallQuotient_tr_mk_iff L x).mpr fun r hr => ?_
              obtain ⟨r', hr', hq'r'⟩ := exists_sTr_equiv_of_mem_maxSet hr hq'_max
              refine ⟨r', simEquiv_symm hq'r', hr', fun hα hrr' => hcase ⟨hα, ?_⟩⟩
              exact simEquiv_trans (simEquiv_symm hr) (simEquiv_trans hrr' (simEquiv_symm hq'r'))
    | inr a =>
      cases v with
      | inr _ => exact False.elim huv
      | inl b =>
        cases u' with
        | inl _ => exact False.elim (disjointUnion_not_tr_inr_inl _ _ _ _ _ htr)
        | inr a' =>
          induction a using Quotient.ind with
          | _ p₀ =>
            induction a' using Quotient.ind with
            | _ p₀' =>
              have hp₀b : SimPreorder L.toLTS x p₀ b := huv
              have htr' : Q.Tr (mk p₀) α (mk p₀') :=
                (disjointUnion_tr_inr_inr L.toLTS Q.toLTS).mp htr
              obtain ⟨r', hr'p₀', hp₀r', _⟩ :=
                (forallQuotient_tr_mk_iff L x).mp htr' p₀ (simEquiv_refl L.toLTS x p₀)
              obtain ⟨b', hbb', hr'b'⟩ := simPreorder_sTr hp₀b hp₀r'
              refine ⟨.inl b', disjointUnion_sTr_inl_iff.mpr ⟨b', rfl, hbb'⟩, ?_⟩
              exact simPreorder_trans hr'p₀'.ge hr'b'
  have hsim : IsSim (disjointUnion L.toLTS Q.toLTS) x R := by
    cases x with
    | weakSim => exact (isSim_weakSim_iff _ _).mpr hweak
    | coupledSim =>
      rw [isSim_coupledSim_iff, isCoupledSimulation_iff]
      refine ⟨hweak, fun u v huv => ?_⟩
      cases u with
      | inl a =>
        cases v with
        | inl _ => exact False.elim huv
        | inr b =>
          induction b using Quotient.ind with
          | _ q =>
            have haq : SimPreorder L.toLTS .coupledSim a q := huv
            obtain ⟨q₀, hqq₀, hq₀a⟩ := (isSim_simPreorder L.toLTS .coupledSim).coupling haq
            obtain ⟨q', hq'_min, hq'q₀⟩ :=
              exists_mem_minSet_of_mem (lts := L.toLTS) (x := .coupledSim)
                (Set.toFinite (weakSuccSet L.toLTS HasTau.τ q))
                ((mem_weakSuccSet_iff L.toLTS HasTau.τ q q₀).mpr ((L.toLTS.sTr_τSTr_iff).mpr hqq₀))
            have hq'a : SimPreorder L.toLTS .coupledSim q' a := simPreorder_trans hq'q₀ hq₀a
            refine ⟨.inr (mk q'), ?_, hq'a⟩
            classical
            by_cases hqq' : SimEquiv L.toLTS .coupledSim q q'
            · have hmk : mk q = mk q' := Quotient.sound hqq'
              rw [← hmk]
              exact τSTr.refl
            · refine disjointUnion_τSTr_inr_iff.mpr ⟨mk q', rfl, Relation.ReflTransGen.single ?_⟩
              refine (forallQuotient_tr_mk_iff L .coupledSim).mpr fun r hr => ?_
              obtain ⟨r', hrr', hq'r'⟩ := exists_tauSTr_equiv_of_mem_minSet hr.ge hq'_min
              refine ⟨r', simEquiv_symm hq'r', (L.toLTS.sTr_τSTr_iff).mpr hrr', fun _ hrr'_eq => ?_⟩
              exact hqq' (simEquiv_trans (simEquiv_symm hr)
                (simEquiv_trans hrr'_eq (simEquiv_symm hq'r')))
      | inr a =>
        cases v with
        | inr _ => exact False.elim huv
        | inl b =>
          induction a using Quotient.ind with
          | _ p₀ =>
            have hp₀b : SimPreorder L.toLTS .coupledSim p₀ b := huv
            obtain ⟨b', hbb', hb'p₀⟩ := (isSim_simPreorder L.toLTS .coupledSim).coupling hp₀b
            exact ⟨.inl b', disjointUnion_τSTr_inl_iff.mpr ⟨b', rfl, hbb'⟩, hb'p₀⟩
  rw [crossSimEquiv_iff, simEquiv_iff]
  exact ⟨(simPreorder_iff _ _ _ _).mpr ⟨R, hsim, simPreorder_refl L.toLTS x p⟩,
    (simPreorder_iff _ _ _ _).mpr ⟨R, hsim, simPreorder_refl L.toLTS x p⟩⟩

/-- Proposition `prop:quotient` (part 2, `main.tex:546-548`): `L ≡_x L_{/≡}`. -/
theorem forallQuotient_ltsEquiv {L : PointedLTS State Label} [Finite State] (x : SimKind) :
    LTSEquiv L (forallQuotient L x) x :=
  (ltsEquiv_iff L (forallQuotient L x) x).mpr (forallQuotient_state_equiv x L.init)

/-- Proposition `prop:quotient` (part 3, `main.tex:546-548`): `L_{/≡}` is a quotient LTS. -/
theorem forallQuotient_isQuotient {L : PointedLTS State Label} [Finite State] (x : SimKind) :
    IsQuotient (forallQuotient L x).toLTS x := by
  rw [isQuotient_iff]
  intro u v huv
  induction u using Quotient.ind with
  | _ p =>
    induction v using Quotient.ind with
    | _ q =>
      have hpq : SimEquiv L.toLTS x p q :=
        (simEquiv_iff_of_crossSimEquiv (forallQuotient_state_equiv x p)
          (forallQuotient_state_equiv x q)).mpr huv
      exact Quotient.sound hpq

/-- Remark (`main.tex:473-475`): `L_{/≡}` has no inert transitions. -/
theorem forallQuotient_noInert {L : PointedLTS State Label} [Finite State] (x : SimKind) :
    NoInert (forallQuotient L x).toLTS x := by
  rw [noInert_iff]
  intro u v hin
  rcases (isInert_iff _ _ _ _).mp hin with ⟨htr, huv⟩
  have heq : u = v := (isQuotient_iff _ _).mp (forallQuotient_isQuotient x) u v huv
  subst heq
  induction u using Quotient.ind with
  | _ p =>
    obtain ⟨q', hq'p, _, hni⟩ :=
      (forallQuotient_tr_mk_iff L x).mp htr p (simEquiv_refl L.toLTS x p)
    exact hni rfl (simEquiv_symm hq'p)

/-! ### Duplicate and Covered Transitions -/

/-- Transition `p →^α q` duplicates `p' →^α q'` (`main.tex:552-560`, Eloranta 1997). -/
def Duplicates (lts : Cslib.LTS State Label) (p q p' q' : State) (α : Label) : Prop :=
  lts.Tr p α q ∧ lts.Tr p' α q' ∧ lts.τSTr p p' ∧ lts.τSTr q' q ∧ (p, q) ≠ (p', q')

theorem duplicates_iff (lts : Cslib.LTS State Label) (p q p' q' : State) (α : Label) :
    Duplicates lts p q p' q' α ↔
      lts.Tr p α q ∧ lts.Tr p' α q' ∧ lts.τSTr p p' ∧ lts.τSTr q' q ∧ (p, q) ≠ (p', q') := by
  rfl

/-- Transition `p →^α q` is a duplicate transition (`main.tex:559`). -/
def IsDuplicate (lts : Cslib.LTS State Label) (p : State) (α : Label) (q : State) : Prop :=
  ∃ p' q', Duplicates lts p q p' q' α

theorem isDuplicate_iff (lts : Cslib.LTS State Label) (p : State) (α : Label) (q : State) :
    IsDuplicate lts p α q ↔ ∃ p' q', Duplicates lts p q p' q' α := by
  rfl

/-- An LTS has no duplicate transitions. -/
def NoDuplicate (lts : Cslib.LTS State Label) : Prop :=
  ∀ p α q, ¬ IsDuplicate lts p α q

theorem noDuplicate_iff (lts : Cslib.LTS State Label) :
    NoDuplicate lts ↔ ∀ p α q, ¬ IsDuplicate lts p α q := by
  rfl

/-- Definition `def:covered` (`main.tex:603-611`): transition `p →^α q` is covered by `p' →^α q'`
iff `p ⇒^τ p'`, `q ⊑_x q'`, and `(p, q) ≠ (p', q')`. -/
def CoveredBy (lts : Cslib.LTS State Label) (x : SimKind) (p q p' q' : State) (α : Label) : Prop :=
  lts.Tr p α q ∧ lts.Tr p' α q' ∧ lts.τSTr p p' ∧ SimPreorder lts x q q' ∧ (p, q) ≠ (p', q')

theorem coveredBy_iff (lts : Cslib.LTS State Label) (x : SimKind) (p q p' q' : State) (α : Label) :
    CoveredBy lts x p q p' q' α ↔
      lts.Tr p α q ∧ lts.Tr p' α q' ∧ lts.τSTr p p' ∧
        SimPreorder lts x q q' ∧ (p, q) ≠ (p', q') := by
  rfl

/-- Transition `p →^α q` is covered (`main.tex:610`). -/
def IsCovered (lts : Cslib.LTS State Label) (x : SimKind) (p : State) (α : Label) (q : State) :
    Prop :=
  ∃ p' q', CoveredBy lts x p q p' q' α

theorem isCovered_iff (lts : Cslib.LTS State Label) (x : SimKind) (p : State) (α : Label)
    (q : State) :
    IsCovered lts x p α q ↔ ∃ p' q', CoveredBy lts x p q p' q' α := by
  rfl

/-- An LTS has no covered transitions. -/
def NoCovered (lts : Cslib.LTS State Label) (x : SimKind) : Prop :=
  ∀ p α q, ¬ IsCovered lts x p α q

theorem noCovered_iff (lts : Cslib.LTS State Label) (x : SimKind) :
    NoCovered lts x ↔ ∀ p α q, ¬ IsCovered lts x p α q := by
  rfl

/-- The set of all covered transitions of `L`. -/
def coveredSet (L : PointedLTS State Label) (x : SimKind) : Set (State × Label × State) :=
  {t | IsCovered L.toLTS x t.1 t.2.1 t.2.2}

theorem mem_coveredSet_iff (L : PointedLTS State Label) (x : SimKind)
    {t : State × Label × State} :
    t ∈ coveredSet L x ↔ IsCovered L.toLTS x t.1 t.2.1 t.2.2 := by
  rfl

/-- Simultaneous removal of all covered transitions of `L`. -/
def removeAllCovered (L : PointedLTS State Label) (x : SimKind) : PointedLTS State Label :=
  L.removeTransitions (coveredSet L x)

@[simp]
theorem removeAllCovered_init (L : PointedLTS State Label) (x : SimKind) :
    (removeAllCovered L x).init = L.init :=
  L.removeTransitions_init (coveredSet L x)

theorem removeAllCovered_stateCount (L : PointedLTS State Label) (x : SimKind) :
    (removeAllCovered L x).stateCount = L.stateCount :=
  L.removeTransitions_stateCount (coveredSet L x)

theorem removeAllCovered_tr_iff (L : PointedLTS State Label) (x : SimKind)
    {p q : State} {α : Label} :
    (removeAllCovered L x).Tr p α q ↔ L.Tr p α q ∧ ¬ IsCovered L.toLTS x p α q :=
  L.removeTransitions_tr_iff (coveredSet L x)

/-- Every duplicate transition is covered (`main.tex:829`). -/
theorem IsDuplicate.isCovered {lts : Cslib.LTS State Label} {x : SimKind} {p q : State} {α : Label}
    (h : IsDuplicate lts p α q) : IsCovered lts x p α q := by
  obtain ⟨p', q', hpq, hp'q', hpp', hq'q, hne⟩ := h
  exact ⟨p', q', hpq, hp'q', hpp', simPreorder_of_tauSTr hq'q, hne⟩

theorem NoCovered.noDuplicate {lts : Cslib.LTS State Label} {x : SimKind}
    (h : NoCovered lts x) : NoDuplicate lts :=
  fun p α q hdup => h p α q hdup.isCovered

/-- Helper: removing `(p, α, q)` preserves a `τ`-path when every step on the path avoids
`(p, α, q)`. -/
private theorem tauSTr_remove_of_avoid {L : PointedLTS State Label}
    {p q s t : State} {α : Label} (h : L.toLTS.τSTr s t)
    (havoid : ∀ u v, L.toLTS.τSTr s u → L.Tr u HasTau.τ v → L.toLTS.τSTr v t →
      (u, HasTau.τ, v) ≠ (p, α, q)) :
    (L.removeTransitions {(p, α, q)}).toLTS.τSTr s t := by
  induction h with
  | refl => exact τSTr.refl
  | @tail a b h1 hstep ih =>
    have hstep' : (L.removeTransitions {(p, α, q)}).Tr a HasTau.τ b :=
      (L.removeTransitions_tr_iff _).mpr
        ⟨hstep, fun hmem => havoid a b h1 hstep τSTr.refl (Set.mem_singleton_iff.mp hmem)⟩
    have ih' : (L.removeTransitions {(p, α, q)}).toLTS.τSTr s a :=
      ih fun u v hsu huv hvt => havoid u v hsu huv (Relation.ReflTransGen.tail hvt hstep)
    exact Relation.ReflTransGen.tail ih' hstep'

/-- Helper: if `L` has no inert transitions and `(p, α, q)` is covered by `(p', α, q')`, then
neither a `τ`-path ending at `p'` nor a `τ`-path starting at `q'` can traverse `(p, α, q)`. -/
private theorem covered_tauSTr_to_target {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) {p q p' q' s : State} {α : Label}
    (hcov : CoveredBy L.toLTS x p q p' q' α) (hs : L.toLTS.τSTr s p') :
    (L.removeTransitions {(p, α, q)}).toLTS.τSTr s p' := by
  refine tauSTr_remove_of_avoid hs fun u v _ huv hvp' heq => ?_
  rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
  rcases Prod.mk.inj heq2 with ⟨hτα, rfl⟩
  have htr' : L.Tr p' HasTau.τ q' := hτα ▸ hcov.2.1
  have hq'p' : SimPreorder L.toLTS x q' p' :=
    simPreorder_of_tauSTr (Relation.ReflTransGen.single htr')
  have hp'q : SimPreorder L.toLTS x p' v := simPreorder_of_tauSTr hvp'
  have hp'q' : SimPreorder L.toLTS x p' q' := simPreorder_trans hp'q hcov.2.2.2.1
  exact (noInert_iff L.toLTS x).mp hni p' q'
    ((isInert_iff L.toLTS x p' q').mpr ⟨htr', (simEquiv_iff L.toLTS x p' q').mpr ⟨hp'q', hq'p'⟩⟩)

private theorem covered_tauSTr_from_target {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) {p q p' q' t : State} {α : Label}
    (hcov : CoveredBy L.toLTS x p q p' q' α) (ht : L.toLTS.τSTr q' t) :
    (L.removeTransitions {(p, α, q)}).toLTS.τSTr q' t := by
  refine tauSTr_remove_of_avoid ht fun u v hq'u huv _ heq => ?_
  rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
  rcases Prod.mk.inj heq2 with ⟨hτα, rfl⟩
  have htr' : L.Tr p' HasTau.τ q' := hτα ▸ hcov.2.1
  have hq'p' : SimPreorder L.toLTS x q' p' :=
    simPreorder_of_tauSTr (Relation.ReflTransGen.single htr')
  have hp'q' : SimPreorder L.toLTS x p' q' :=
    simPreorder_of_tauSTr (Relation.ReflTransGen.trans hq'u hcov.2.2.1)
  exact (noInert_iff L.toLTS x).mp hni p' q'
    ((isInert_iff L.toLTS x p' q').mpr ⟨htr', (simEquiv_iff L.toLTS x p' q').mpr ⟨hp'q', hq'p'⟩⟩)

/-- Lemma `prop:covered` (`main.tex:650-655`): removing a covered transition `p →^α q` (covered by
`p' →^α q'`) preserves all weak paths of the form `s ⇒^τ p' →^α q' ⇒^τ t`. -/
theorem covered_remove_path_iff {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) {p q p' q' s t : State} {α : Label}
    (hcov : CoveredBy L.toLTS x p q p' q' α) :
    (L.toLTS.τSTr s p' ∧ L.Tr p' α q' ∧ L.toLTS.τSTr q' t) ↔
      ((L.removeTransitions {(p, α, q)}).toLTS.τSTr s p' ∧
        (L.removeTransitions {(p, α, q)}).Tr p' α q' ∧
        (L.removeTransitions {(p, α, q)}).toLTS.τSTr q' t) := by
  constructor
  · rintro ⟨hs, htr, ht⟩
    refine ⟨covered_tauSTr_to_target hni hcov hs, ?_, covered_tauSTr_from_target hni hcov ht⟩
    refine (L.removeTransitions_tr_iff _).mpr ⟨htr, fun hmem => ?_⟩
    have heq := Set.mem_singleton_iff.mp hmem
    rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
    rcases Prod.mk.inj heq2 with ⟨_, rfl⟩
    exact hcov.2.2.2.2 rfl
  · rintro ⟨hs, htr, ht⟩
    have lift : ∀ {a b}, (L.removeTransitions {(p, α, q)}).toLTS.τSTr a b → L.toLTS.τSTr a b := by
      intro a b h
      induction h with
      | refl => exact τSTr.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.tail ih ((L.removeTransitions_tr_iff _).mp hstep).1
    exact ⟨lift hs, ((L.removeTransitions_tr_iff _).mp htr).1, lift ht⟩

/-- Helper: decomposing a `τ`-path into either avoiding `(p, τ, q)` or hitting `(p, τ, q)`. -/
private theorem tauSTr_remove_or_hit {L : PointedLTS State Label} {p q s t : State} {α : Label}
    (h : L.toLTS.τSTr s t) :
    (L.removeTransitions {(p, α, q)}).toLTS.τSTr s t ∨
      (α = HasTau.τ ∧ L.toLTS.τSTr s p ∧ L.toLTS.τSTr q t) := by
  induction h with
  | refl => exact Or.inl τSTr.refl
  | @tail a b hab hstep ih =>
    rcases ih with hrem | ⟨hα, hsp, hqa⟩
    · classical
      by_cases heq : (a, HasTau.τ, b) = (p, α, q)
      · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨hα, rfl⟩
        exact Or.inr ⟨hα.symm, hab, τSTr.refl⟩
      · exact Or.inl (Relation.ReflTransGen.tail hrem
          ((L.removeTransitions_tr_iff _).mpr
            ⟨hstep, fun hm => heq (Set.mem_singleton_iff.mp hm)⟩))
    · exact Or.inr ⟨hα, hsp, Relation.ReflTransGen.tail hqa hstep⟩

/-- Corollary `cor:covered` (per-state equivalence, `main.tex:657-659`): removing a covered
transition preserves `≡_x` on every state. -/
theorem removeCovered_state_equiv {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) {p q : State} {α : Label}
    (hcov_ex : IsCovered L.toLTS x p α q) (s : State) :
    CrossSimEquiv L.toLTS (L.removeTransitions {(p, α, q)}).toLTS x s s := by
  obtain ⟨p', q', hcov⟩ := hcov_ex
  let Lbar := L.removeTransitions {(p, α, q)}
  have hcov_tr_bar : Lbar.Tr p' α q' :=
    ((covered_remove_path_iff hni hcov).mp ⟨τSTr.refl, hcov.2.1, τSTr.refl⟩).2.1
  let R : (State ⊕ State) → (State ⊕ State) → Prop
    | .inl a, .inr b => SimPreorder L.toLTS x a b
    | .inr a, .inl b => SimPreorder L.toLTS x a b
    | _, _ => False
  have hweak : IsWeakSimulation (disjointUnion L.toLTS Lbar.toLTS) R := by
    rw [isWeakSimulation_iff]
    intro u v huv β u' htr
    cases u with
    | inl a =>
      cases v with
      | inl _ => exact False.elim huv
      | inr b =>
        cases u' with
        | inr _ => exact False.elim (disjointUnion_not_tr_inl_inr _ _ _ _ _ htr)
        | inl a' =>
          have hab : SimPreorder L.toLTS x a b := huv
          have htr' : L.Tr a β a' := (disjointUnion_tr_inl_inl L.toLTS Lbar.toLTS).mp htr
          classical
          by_cases hβ : β = HasTau.τ
          · subst hβ
            exact ⟨.inr b, STr.refl,
              simPreorder_trans (simPreorder_of_tauSTr (Relation.ReflTransGen.single htr')) hab⟩
          · obtain ⟨b', hb'_sTr, ha'b'⟩ :=
              (isSim_simPreorder L.toLTS x).isWeakSimulation.step hab htr'
            cases hb'_sTr with
            | refl => exact absurd rfl hβ
            | tr hbr hrr' hr'b' =>
              rename_i r r'
              have ha'r' : SimPreorder L.toLTS x a' r' :=
                simPreorder_trans ha'b' (simPreorder_of_tauSTr hr'b')
              rcases tauSTr_remove_or_hit (p := p) (q := q) (α := α) hbr with
                hbr_bar | ⟨hα, hbp, hqr⟩
              · by_cases heq : (r, β, r') = (p, α, q)
                · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
                  rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
                  have hbp' : Lbar.toLTS.τSTr b p' :=
                    covered_tauSTr_to_target hni hcov (Relation.ReflTransGen.trans hbr hcov.2.2.1)
                  exact ⟨.inr q',
                    disjointUnion_sTr_inr_iff.mpr ⟨q', rfl, STr.tr hbp' hcov_tr_bar τSTr.refl⟩,
                    simPreorder_trans ha'r' hcov.2.2.2.1⟩
                · exact ⟨.inr r',
                    disjointUnion_sTr_inr_iff.mpr
                      ⟨r', rfl, STr.tr hbr_bar
                        ((L.removeTransitions_tr_iff _).mpr
                          ⟨hrr', fun hm => heq (Set.mem_singleton_iff.mp hm)⟩)
                        τSTr.refl⟩,
                    ha'r'⟩
              · subst hα
                have hbp' : Lbar.toLTS.τSTr b p' :=
                  covered_tauSTr_to_target hni hcov (Relation.ReflTransGen.trans hbp hcov.2.2.1)
                have hrq' : SimPreorder L.toLTS x r q' :=
                  simPreorder_trans (simPreorder_of_tauSTr hqr) hcov.2.2.2.1
                obtain ⟨w, hq'w, hr'w⟩ :=
                  (isSim_simPreorder L.toLTS x).isWeakSimulation.step hrq' hrr'
                cases hq'w with
                | refl => exact absurd rfl hβ
                | tr hq'u₁ hu₁v₁ hv₁w =>
                  rename_i u₁ v₁
                  have hq'u₁_bar : Lbar.toLTS.τSTr q' u₁ :=
                    covered_tauSTr_from_target hni hcov hq'u₁
                  have hu₁v₁_bar : Lbar.Tr u₁ β v₁ := by
                    refine (L.removeTransitions_tr_iff _).mpr ⟨hu₁v₁, fun hm => ?_⟩
                    have h := Set.mem_singleton_iff.mp hm
                    rcases Prod.mk.inj h with ⟨_, h2⟩
                    rcases Prod.mk.inj h2 with ⟨hβτ, _⟩
                    exact hβ hβτ
                  have hbu₁_bar : Lbar.toLTS.τSTr b u₁ :=
                    Relation.ReflTransGen.trans hbp'
                      (Relation.ReflTransGen.head hcov_tr_bar hq'u₁_bar)
                  exact ⟨.inr v₁,
                    disjointUnion_sTr_inr_iff.mpr ⟨v₁, rfl, STr.tr hbu₁_bar hu₁v₁_bar τSTr.refl⟩,
                    simPreorder_trans ha'r'
                      (simPreorder_trans hr'w (simPreorder_of_tauSTr hv₁w))⟩
    | inr a =>
      cases v with
      | inr _ => exact False.elim huv
      | inl b =>
        cases u' with
        | inl _ => exact False.elim (disjointUnion_not_tr_inr_inl _ _ _ _ _ htr)
        | inr a' =>
          have hab : SimPreorder L.toLTS x a b := huv
          have htr' : L.Tr a β a' :=
            ((L.removeTransitions_tr_iff _).mp
              ((disjointUnion_tr_inr_inr L.toLTS Lbar.toLTS).mp htr)).1
          obtain ⟨b', hbb', ha'b'⟩ := (isSim_simPreorder L.toLTS x).isWeakSimulation.step hab htr'
          exact ⟨.inl b', disjointUnion_sTr_inl_iff.mpr ⟨b', rfl, hbb'⟩, ha'b'⟩
  have hsim : IsSim (disjointUnion L.toLTS Lbar.toLTS) x R := by
    cases x with
    | weakSim => exact (isSim_weakSim_iff _ _).mpr hweak
    | coupledSim =>
      rw [isSim_coupledSim_iff, isCoupledSimulation_iff]
      refine ⟨hweak, fun u v huv => ?_⟩
      cases u with
      | inl a =>
        cases v with
        | inl _ => exact False.elim huv
        | inr b =>
          have hab : SimPreorder L.toLTS .coupledSim a b := huv
          obtain ⟨b', hbb', hb'a⟩ := (isSim_simPreorder L.toLTS .coupledSim).coupling hab
          rcases tauSTr_remove_or_hit (p := p) (q := q) (α := α) hbb' with
            hbar | ⟨hα, hbp, hqb'⟩
          · exact ⟨.inr b', disjointUnion_τSTr_inr_iff.mpr ⟨b', rfl, hbar⟩, hb'a⟩
          · subst hα
            have hb'q' : SimPreorder L.toLTS .coupledSim b' q' :=
              simPreorder_trans (simPreorder_of_tauSTr hqb') hcov.2.2.2.1
            obtain ⟨q'', hq'q'', hq''b'⟩ := (isSim_simPreorder L.toLTS .coupledSim).coupling hb'q'
            have hbp'_bar : Lbar.toLTS.τSTr b p' :=
              covered_tauSTr_to_target hni hcov (Relation.ReflTransGen.trans hbp hcov.2.2.1)
            have hq'q''_bar : Lbar.toLTS.τSTr q' q'' :=
              covered_tauSTr_from_target hni hcov hq'q''
            have hbq''_bar : Lbar.toLTS.τSTr b q'' :=
              Relation.ReflTransGen.trans hbp'_bar
                (Relation.ReflTransGen.head hcov_tr_bar hq'q''_bar)
            exact ⟨.inr q'', disjointUnion_τSTr_inr_iff.mpr ⟨q'', rfl, hbq''_bar⟩,
              simPreorder_trans hq''b' hb'a⟩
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

/-- Corollary `cor:covered` (`main.tex:657-659`): removing a covered transition yields an
equivalent LTS. -/
theorem removeCovered_ltsEquiv {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) {p q : State} {α : Label}
    (hcov : IsCovered L.toLTS x p α q) :
    LTSEquiv L (L.removeTransitions {(p, α, q)}) x := by
  rw [ltsEquiv_iff, PointedLTS.removeTransitions_init]
  exact removeCovered_state_equiv hni hcov L.init

theorem removeCovered_noInert {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) {p q : State} {α : Label}
    (hcov : IsCovered L.toLTS x p α q) :
    NoInert (L.removeTransitions {(p, α, q)}).toLTS x := by
  rw [noInert_iff]
  intro a b hin
  rcases (isInert_iff _ _ _ _).mp hin with ⟨htr, hab⟩
  have hab' : SimEquiv L.toLTS x a b :=
    (simEquiv_iff_of_crossSimEquiv (removeCovered_state_equiv hni hcov a)
      (removeCovered_state_equiv hni hcov b)).mpr hab
  exact (noInert_iff L.toLTS x).mp hni a b
    ((isInert_iff L.toLTS x a b).mpr ⟨((L.removeTransitions_tr_iff _).mp htr).1, hab'⟩)

theorem removeCovered_isQuotient {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) (hq : IsQuotient L.toLTS x) {p q : State} {α : Label}
    (hcov : IsCovered L.toLTS x p α q) :
    IsQuotient (L.removeTransitions {(p, α, q)}).toLTS x := by
  rw [isQuotient_iff]
  intro a b hab
  have hab' : SimEquiv L.toLTS x a b :=
    (simEquiv_iff_of_crossSimEquiv (removeCovered_state_equiv hni hcov a)
      (removeCovered_state_equiv hni hcov b)).mpr hab
  exact (isQuotient_iff L.toLTS x).mp hq a b hab'

/-- Removing a covered transition cannot introduce new covered transitions. -/
theorem isCovered_of_removeCovered {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) {p q s t : State} {α β : Label}
    (hcov : IsCovered L.toLTS x p α q)
    (h : IsCovered (L.removeTransitions {(p, α, q)}).toLTS x s β t) :
    IsCovered L.toLTS x s β t := by
  obtain ⟨s', t', hst, hs't', hss', htt', hne⟩ := h
  have lift_τ : ∀ {a b}, (L.removeTransitions {(p, α, q)}).toLTS.τSTr a b → L.toLTS.τSTr a b := by
    intro a b hτ
    induction hτ with
    | refl => exact τSTr.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih ((L.removeTransitions_tr_iff _).mp hstep).1
  have htt'_L : SimPreorder L.toLTS x t t' :=
    (simPreorder_iff_of_crossSimEquiv (removeCovered_state_equiv hni hcov t)
      (removeCovered_state_equiv hni hcov t')).mpr htt'
  exact ⟨s', t', ((L.removeTransitions_tr_iff _).mp hst).1,
    ((L.removeTransitions_tr_iff _).mp hs't').1, lift_τ hss', htt'_L, hne⟩

/-- Repair of Lemma `lem:covered_persist` (`main.tex:663-665`) with the necessary quotient
hypothesis `IsQuotient L.toLTS x`: if `L` is a quotient LTS without inert transitions, removing one
covered transition leaves every other covered transition covered. -/
theorem covered_persist_of_isQuotient {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) (hq : IsQuotient L.toLTS x) {p q s t : State} {α β : Label}
    (hpq : IsCovered L.toLTS x p α q) (hst : IsCovered L.toLTS x s β t)
    (hne : (p, α, q) ≠ (s, β, t)) :
    IsCovered (L.removeTransitions {(p, α, q)}).toLTS x s β t := by
  obtain ⟨p', q', hcov_p⟩ := hpq
  obtain ⟨s', t', hcov_s⟩ := hst
  let Lbar := L.removeTransitions {(p, α, q)}
  have hst_bar : Lbar.Tr s β t :=
    (L.removeTransitions_tr_iff _).mpr
      ⟨hcov_s.1, fun hm => hne (Set.mem_singleton_iff.mp hm).symm⟩
  have hcov_p_bar : Lbar.Tr p' α q' :=
    ((covered_remove_path_iff hni hcov_p).mp ⟨τSTr.refl, hcov_p.2.1, τSTr.refl⟩).2.1
  have hpre_iff : ∀ a b, SimPreorder Lbar.toLTS x a b ↔ SimPreorder L.toLTS x a b := fun a b =>
    (simPreorder_iff_of_crossSimEquiv (removeCovered_state_equiv hni ⟨p', q', hcov_p⟩ a)
      (removeCovered_state_equiv hni ⟨p', q', hcov_p⟩ b)).symm
  rcases tauSTr_remove_or_hit (p := p) (q := q) (α := α) hcov_s.2.2.1 with
    hss'_bar | ⟨hα, hsp, hqs'⟩
  · -- Case 1 or Case 3: `s ⇒^τ s'` avoids `(p, α, q)`
    classical
    by_cases heq_s' : (s', β, t') = (p, α, q)
    · -- Case 3: `(s', β, t') = (p, α, q)`
      rcases Prod.mk.inj heq_s' with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      have hsp'_bar : Lbar.toLTS.τSTr s p' :=
        covered_tauSTr_to_target hni hcov_p
          (Relation.ReflTransGen.trans hcov_s.2.2.1 hcov_p.2.2.1)
      have htq' : SimPreorder L.toLTS x t q' := simPreorder_trans hcov_s.2.2.2.1 hcov_p.2.2.2.1
      have hne' : (s, t) ≠ (p', q') := by
        intro heq
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hs_eq_p : s = s' :=
          tauSTr_antisymm_of_noInert hni hcov_s.2.2.1 hcov_p.2.2.1
        subst hs_eq_p
        have hq_eq : t = t' :=
          (isQuotient_iff L.toLTS x).mp hq t t'
            ((simEquiv_iff L.toLTS x t t').mpr ⟨hcov_s.2.2.2.1, hcov_p.2.2.2.1⟩)
        exact hcov_p.2.2.2.2 (Prod.ext rfl hq_eq.symm)
      exact ⟨p', q', hst_bar, hcov_p_bar, hsp'_bar, (hpre_iff t q').mpr htq', hne'⟩
    · -- Case 1: `(s', β, t') ≠ (p, α, q)`
      have hs't'_bar : Lbar.Tr s' β t' :=
        (L.removeTransitions_tr_iff _).mpr
          ⟨hcov_s.2.1, fun hm => heq_s' (Set.mem_singleton_iff.mp hm)⟩
      exact ⟨s', t', hst_bar, hs't'_bar, hss'_bar, (hpre_iff t t').mpr hcov_s.2.2.2.1,
        hcov_s.2.2.2.2⟩
  · -- Case 2: `s ⇒^τ s'` hits `(p, τ, q)`
    subst hα
    have hsp'_bar : Lbar.toLTS.τSTr s p' :=
      covered_tauSTr_to_target hni hcov_p (Relation.ReflTransGen.trans hsp hcov_p.2.2.1)
    have hs'q' : SimPreorder L.toLTS x s' q' :=
      simPreorder_trans (simPreorder_of_tauSTr hqs') hcov_p.2.2.2.1
    classical
    by_cases hβ : β = HasTau.τ
    · subst hβ
      have ht's' : SimStrict L.toLTS x t' s' := simStrict_of_tau_tr_of_noInert hni hcov_s.2.1
      have htq'_strict : SimStrict L.toLTS x t q' :=
        simStrict_of_le_of_lt hcov_s.2.2.2.1 (simStrict_of_lt_of_le ht's' hs'q')
      have hne' : (s, t) ≠ (p', q') := fun heq =>
        simStrict_irrefl q' (Prod.mk.inj heq |>.2 ▸ htq'_strict)
      exact ⟨p', q', hst_bar, hcov_p_bar, hsp'_bar, (hpre_iff t q').mpr htq'_strict.le, hne'⟩
    · obtain ⟨w, hq'w, ht'w⟩ :=
        (isSim_simPreorder L.toLTS x).isWeakSimulation.step hs'q' hcov_s.2.1
      cases hq'w with
      | refl => exact absurd rfl hβ
      | tr hq'r hrr' hr'w =>
        rename_i r r'
        have hq'r_bar : Lbar.toLTS.τSTr q' r := covered_tauSTr_from_target hni hcov_p hq'r
        have hsr_bar : Lbar.toLTS.τSTr s r :=
          Relation.ReflTransGen.trans hsp'_bar (Relation.ReflTransGen.head hcov_p_bar hq'r_bar)
        have hrr'_bar : Lbar.Tr r β r' := by
          refine (L.removeTransitions_tr_iff _).mpr ⟨hrr', fun hm => ?_⟩
          rcases Prod.mk.inj (Set.mem_singleton_iff.mp hm) with ⟨_, h2⟩
          rcases Prod.mk.inj h2 with ⟨hβτ, _⟩
          exact hβ hβτ
        have htr' : SimPreorder L.toLTS x t r' :=
          simPreorder_trans hcov_s.2.2.2.1
            (simPreorder_trans ht'w (simPreorder_of_tauSTr hr'w))
        have hne' : (s, t) ≠ (r, r') := by
          intro heq
          rcases Prod.mk.inj heq with ⟨rfl, _⟩
          have hq'p' : L.toLTS.τSTr q' p' :=
            Relation.ReflTransGen.trans hq'r (Relation.ReflTransGen.trans hsp hcov_p.2.2.1)
          exact (noInert_iff L.toLTS x).mp hni p' q'
            ((isInert_iff L.toLTS x p' q').mpr
              ⟨hcov_p.2.1, (simEquiv_iff L.toLTS x p' q').mpr
                ⟨simPreorder_of_tauSTr hq'p',
                  simPreorder_of_tauSTr (Relation.ReflTransGen.single hcov_p.2.1)⟩⟩)
        exact ⟨r, r', hst_bar, hrr'_bar, hsr_bar, (hpre_iff t r').mpr htr', hne'⟩

/-- Counterexample refuting the literal statement of Lemma `lem:covered_persist`
(`main.tex:663-665`) without the quotient hypothesis: on a 3-state LTS with no `τ`-transitions
(hence no inert transitions), two distinct `a`-transitions to two distinct equivalent sink states
are both covered, yet removing one leaves the other uncovered. Holds for both `x = S` and
`x = CS`. -/
theorem lem_covered_persist_counterexample (x : SimKind) :
    ∃ (L : PointedLTS (Fin 3) Bool) (hτ : HasTau Bool),
      let _ := hτ
      L.IsFinite ∧ NoInert L.toLTS x ∧
        ∃ p q s t : Fin 3, ∃ α β : Bool,
          IsCovered L.toLTS x p α q ∧
          IsCovered L.toLTS x s β t ∧
          (p, α, q) ≠ (s, β, t) ∧
          ¬ IsCovered (L.removeTransitions {(p, α, q)}).toLTS x s β t := by
  let hτ : HasTau Bool := ⟨false⟩
  let _ : HasTau Bool := hτ
  let L : PointedLTS (Fin 3) Bool :=
    { Tr := fun a α b => a = 0 ∧ α = true ∧ (b = 1 ∨ b = 2)
      init := 0 }
  have hR_sim : ∀ {a b : Fin 3},
      ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) → SimPreorder L.toLTS x a b := by
    intro a b hab
    let R : Fin 3 → Fin 3 → Prop := fun u v => (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
    have hweak : IsWeakSimulation L.toLTS R := by
      rw [isWeakSimulation_iff]
      rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) α u' ⟨hu, _, _⟩ <;> simp at hu
    rw [simPreorder_iff]
    refine ⟨R, ?_, hab⟩
    cases x with
    | weakSim => exact (isSim_weakSim_iff L.toLTS R).mpr hweak
    | coupledSim =>
      rw [isSim_coupledSim_iff, isCoupledSimulation_iff]
      refine ⟨hweak, ?_⟩
      rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨2, τSTr.refl, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨1, τSTr.refl, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨L, hτ, ⟨inferInstance, Set.toFinite _⟩, ?_, 0, 1, 0, 2, true, true, ?_, ?_, ?_, ?_⟩
  · rw [noInert_iff]
    intro a b hin
    rcases (isInert_iff L.toLTS x a b).mp hin with ⟨⟨_, hα, _⟩, _⟩
    exact Bool.false_ne_true hα
  · exact ⟨0, 2, ⟨rfl, rfl, Or.inl rfl⟩, ⟨rfl, rfl, Or.inr rfl⟩, τSTr.refl,
      hR_sim (Or.inl ⟨rfl, rfl⟩), by decide⟩
  · exact ⟨0, 1, ⟨rfl, rfl, Or.inr rfl⟩, ⟨rfl, rfl, Or.inl rfl⟩, τSTr.refl,
      hR_sim (Or.inr ⟨rfl, rfl⟩), by decide⟩
  · decide
  · rintro ⟨p', q', _, htr_bar, _, _, hne⟩
    rcases (L.removeTransitions_tr_iff _).mp htr_bar with ⟨⟨rfl, _, hq'⟩, hnot⟩
    rcases hq' with rfl | rfl
    · exact hnot (Set.mem_singleton (0, true, 1))
    · exact hne rfl

/-! ### Simultaneous Removal of Covered Transitions -/

/-- Removing any finite subset `F ⊆ coveredSet L x` from a quotient LTS without inert transitions
preserves per-state `≡_x`, absence of inert transitions, quotient status, and leaves the covered
set equal to `coveredSet L x \ F`. -/
private theorem removeTransitions_covered_subset_props {L : PointedLTS State Label} {x : SimKind}
    (hni : NoInert L.toLTS x) (hq : IsQuotient L.toLTS x)
    {F : Set (State × Label × State)} (hFfin : F.Finite) (hFsub : F ⊆ coveredSet L x) :
    (∀ s : State, CrossSimEquiv L.toLTS (L.removeTransitions F).toLTS x s s) ∧
      NoInert (L.removeTransitions F).toLTS x ∧
      IsQuotient (L.removeTransitions F).toLTS x ∧
      coveredSet (L.removeTransitions F) x = coveredSet L x \ F := by
  classical
  have aux : ∀ n : ℕ, ∀ F : Set (State × Label × State),
      F.Finite → F.ncard = n → F ⊆ coveredSet L x →
      (∀ s : State, CrossSimEquiv L.toLTS (L.removeTransitions F).toLTS x s s) ∧
        NoInert (L.removeTransitions F).toLTS x ∧
        IsQuotient (L.removeTransitions F).toLTS x ∧
        coveredSet (L.removeTransitions F) x = coveredSet L x \ F := by
    intro n
    induction n with
    | zero =>
      intro F hFfin hcard _
      have hFempty : F = ∅ := (Set.ncard_eq_zero hFfin).mp hcard
      subst hFempty
      have hEq : L.removeTransitions ∅ = L := by
        ext p α q
        · simp [PointedLTS.removeTransitions_tr_iff]
        · exact L.removeTransitions_init ∅
      rw [hEq, Set.sdiff_empty]
      exact ⟨fun s => crossSimEquiv_refl L.toLTS x s, hni, hq, rfl⟩
    | succ n ih =>
      intro F hFfin hcard hFsub
      have hne : F.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        subst hempty
        simp at hcard
      obtain ⟨⟨p, α, q⟩, hmem⟩ := hne
      let F' : Set (State × Label × State) := F \ {(p, α, q)}
      have hF'fin : F'.Finite := hFfin.sdiff
      have hF'card : F'.ncard = n := by
        have h : F'.ncard = F.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hmem
        omega
      have hF'sub : F' ⊆ coveredSet L x := Set.Subset.trans Set.sdiff_subset hFsub
      obtain ⟨heqv', hni', hq', hcov'⟩ := ih F' hF'fin hF'card hF'sub
      let L' := L.removeTransitions F'
      have hcov_pq : IsCovered L'.toLTS x p α q := by
        have hmem' : (p, α, q) ∈ coveredSet L x \ F' :=
          ⟨hFsub hmem, fun h => h.2 (Set.mem_singleton _)⟩
        rw [← hcov'] at hmem'
        exact hmem'
      have hEq : L.removeTransitions F = L'.removeTransitions {(p, α, q)} := by
        ext a γ b
        · simp only [PointedLTS.removeTransitions_tr_iff, L', F', Set.mem_sdiff,
            Set.mem_singleton_iff]
          by_cases h : (a, γ, b) = (p, α, q) <;> simp_all
        · rw [L.removeTransitions_init, L'.removeTransitions_init, L.removeTransitions_init]
      rw [hEq]
      refine ⟨fun s => crossSimEquiv_trans (heqv' s) (removeCovered_state_equiv hni' hcov_pq s),
        removeCovered_noInert hni' hcov_pq,
        removeCovered_isQuotient hni' hq' hcov_pq, ?_⟩
      ext ⟨s, β, t⟩
      simp only [mem_coveredSet_iff, Set.mem_sdiff]
      constructor
      · intro hc
        have hc' : IsCovered L'.toLTS x s β t := isCovered_of_removeCovered hni' hcov_pq hc
        have hmem_L' : (s, β, t) ∈ coveredSet L x \ F' := by rwa [← hcov']
        refine ⟨hmem_L'.1, fun hF => ?_⟩
        by_cases heq_t : (s, β, t) = (p, α, q)
        · obtain ⟨_, _, htr_bar, _, _, _, _⟩ := hc
          exact ((L'.removeTransitions_tr_iff _).mp htr_bar).2 (Set.mem_singleton_iff.mpr heq_t)
        · exact hmem_L'.2 ⟨hF, fun hm => heq_t (Set.mem_singleton_iff.mp hm)⟩
      · rintro ⟨hcL, hnotF⟩
        have hnotF' : (s, β, t) ∉ F' := fun h => hnotF h.1
        have hne_t : (p, α, q) ≠ (s, β, t) := fun h => hnotF (h ▸ hmem)
        have hc' : IsCovered L'.toLTS x s β t := by
          have : (s, β, t) ∈ coveredSet L x \ F' := ⟨hcL, hnotF'⟩
          rwa [← hcov'] at this
        exact covered_persist_of_isQuotient hni' hq' hcov_pq hc' hne_t
  exact aux F.ncard F hFfin rfl hFsub

private theorem coveredSet_finite {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind) :
    (coveredSet L x).Finite :=
  hL.finite_tr.subset fun ⟨_, _, _⟩ h => by
    obtain ⟨_, _, htr, _⟩ := (mem_coveredSet_iff L x).mp h
    exact (PointedLTS.mem_trSet_iff L).mpr htr

/-- Removing all covered transitions of a finite quotient LTS without inert transitions preserves
per-state `≡_x`-equivalence. -/
theorem removeAllCovered_state_equiv {L : PointedLTS State Label} {x : SimKind}
    (hL : L.IsFinite) (hni : NoInert L.toLTS x) (hq : IsQuotient L.toLTS x) (s : State) :
    CrossSimEquiv L.toLTS (removeAllCovered L x).toLTS x s s :=
  (removeTransitions_covered_subset_props hni hq (coveredSet_finite hL x) Set.Subset.rfl).1 s

theorem removeAllCovered_ltsEquiv {L : PointedLTS State Label} {x : SimKind}
    (hL : L.IsFinite) (hni : NoInert L.toLTS x) (hq : IsQuotient L.toLTS x) :
    LTSEquiv L (removeAllCovered L x) x := by
  rw [ltsEquiv_iff, removeAllCovered_init]
  exact removeAllCovered_state_equiv hL hni hq L.init

theorem removeAllCovered_noInert {L : PointedLTS State Label} {x : SimKind}
    (hL : L.IsFinite) (hni : NoInert L.toLTS x) (hq : IsQuotient L.toLTS x) :
    NoInert (removeAllCovered L x).toLTS x :=
  (removeTransitions_covered_subset_props hni hq (coveredSet_finite hL x) Set.Subset.rfl).2.1

theorem removeAllCovered_isQuotient {L : PointedLTS State Label} {x : SimKind}
    (hL : L.IsFinite) (hni : NoInert L.toLTS x) (hq : IsQuotient L.toLTS x) :
    IsQuotient (removeAllCovered L x).toLTS x :=
  (removeTransitions_covered_subset_props hni hq (coveredSet_finite hL x) Set.Subset.rfl).2.2.1

theorem removeAllCovered_noCovered {L : PointedLTS State Label} {x : SimKind}
    (hL : L.IsFinite) (hni : NoInert L.toLTS x) (hq : IsQuotient L.toLTS x) :
    NoCovered (removeAllCovered L x).toLTS x := by
  have hEq : coveredSet (removeAllCovered L x) x = coveredSet L x \ coveredSet L x :=
    (removeTransitions_covered_subset_props hni hq (coveredSet_finite hL x) Set.Subset.rfl).2.2.2
  rw [sdiff_self] at hEq
  intro p α q hcov
  have hmem : (p, α, q) ∈ coveredSet (removeAllCovered L x) x := hcov
  rw [hEq] at hmem
  exact hmem

theorem removeAllCovered_isFinite {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind) :
    (removeAllCovered L x).IsFinite :=
  hL.removeTransitions _

/-! ### Proposition `prop:covered_quotient` -/

/-- Helper: every nontrivial `τ`-path `p ⇒^τ q` (`p ≠ q`) either has length 1 (`p →^τ q`) or
passes through an intermediate state `r` distinct from both `p` and `q`. -/
private theorem tauSTr_single_or_intermediate {lts : Cslib.LTS State Label} {p q : State}
    (h : lts.τSTr p q) (hne : p ≠ q) :
    lts.Tr p HasTau.τ q ∨ ∃ r, r ≠ p ∧ r ≠ q ∧ lts.τSTr p r ∧ lts.τSTr r q := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | @head a b hab hbq ih =>
    by_cases hbq_eq : b = q
    · subst hbq_eq
      exact Or.inl hab
    · by_cases hab_eq : b = a
      · subst hab_eq
        exact ih hne
      · exact Or.inr ⟨b, hab_eq, hbq_eq, Relation.ReflTransGen.single hab, hbq⟩

/-- Proposition `prop:covered_quotient` (`main.tex:669-671`): computing `L_{/≡}` and removing all
covered transitions yields an LTS `L̄` with `|L̄| ≤ |L|`. -/
theorem coveredQuotient_sizeLe {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind) :
    (removeAllCovered (forallQuotient L x) x).SizeLe L := by
  classical
  have := hL.finite_state
  let Q := forallQuotient L x
  let Lbar := removeAllCovered Q x
  have hQle : Q.stateCount ≤ L.stateCount := forallQuotient_stateCount_le hL x
  rw [PointedLTS.sizeLe_iff]
  by_cases hlt : Q.stateCount < L.stateCount
  · exact Or.inl (by simpa [Lbar, removeAllCovered_stateCount] using hlt)
  · have heq : Q.stateCount = L.stateCount := le_antisymm hQle (Nat.le_of_not_lt hlt)
    refine Or.inr ⟨by simpa [Lbar, removeAllCovered_stateCount] using heq, ?_⟩
    -- Since `|S_{/≡}| = |S|`, the quotient map `mk` is a bijection, so `L` is a quotient LTS.
    let mk : State → Quotient (simEquivSetoid L.toLTS x) := Quotient.mk (simEquivSetoid L.toLTS x)
    have hfin : Fintype State := Fintype.ofFinite State
    have hfinQ : Fintype (Quotient (simEquivSetoid L.toLTS x)) := Fintype.ofFinite _
    have hcard : Fintype.card State = Fintype.card (Quotient (simEquivSetoid L.toLTS x)) := by
      simpa [PointedLTS.stateCount_eq_natCard, Q, Nat.card_eq_fintype_card] using heq.symm
    have hbij : Function.Bijective mk :=
      (Fintype.bijective_iff_surjective_and_card mk).mpr ⟨Quotient.mk_surjective, hcard⟩
    have hqL : ∀ a b, SimEquiv L.toLTS x a b → a = b := fun a b hab => hbij.1 (Quotient.sound hab)
    -- Every transition `[p]_x →^α [q]_x` in `Lbar` satisfies `p →^α q` in `L`.
    have htr_L : ∀ p q α, Lbar.Tr (mk p) α (mk q) → L.Tr p α q := by
      intro p q α htr
      rcases (removeAllCovered_tr_iff Q x).mp htr with ⟨hQtr, hnotcov⟩
      obtain ⟨q₀, hq₀q, hpsTr, hni⟩ :=
        (forallQuotient_tr_mk_iff L x).mp hQtr p (simEquiv_refl L.toLTS x p)
      obtain rfl : q₀ = q := hqL q₀ q hq₀q
      by_cases hα : α = HasTau.τ
      · subst hα
        have hτ : L.toLTS.τSTr p q₀ := (L.toLTS.sTr_τSTr_iff).mp hpsTr
        have hne : p ≠ q₀ := fun h => hni rfl (h ▸ simEquiv_refl L.toLTS x p)
        rcases tauSTr_single_or_intermediate hτ hne with hdir | ⟨r, hrp, hrq, hpr, hrq_τ⟩
        · exact hdir
        · exfalso
          have hQpr : Q.Tr (mk p) HasTau.τ (mk r) := by
            refine (forallQuotient_tr_mk_iff L x).mpr fun p' hp' => ?_
            obtain rfl : p' = p := hqL p' p hp'
            exact ⟨r, simEquiv_refl L.toLTS x r, (L.toLTS.sTr_τSTr_iff).mpr hpr,
              fun _ h => hrp (hqL p' r h).symm⟩
          have hQrq : Q.Tr (mk r) HasTau.τ (mk q₀) := by
            refine (forallQuotient_tr_mk_iff L x).mpr fun r' hr' => ?_
            obtain rfl : r' = r := hqL r' r hr'
            exact ⟨q₀, simEquiv_refl L.toLTS x q₀, (L.toLTS.sTr_τSTr_iff).mpr hrq_τ,
              fun _ h => hrq (hqL r' q₀ h)⟩
          exact hnotcov ⟨mk r, mk q₀, hQtr, hQrq, Relation.ReflTransGen.single hQpr,
            simPreorder_refl Q.toLTS x (mk q₀),
            fun heq_pair => hrp (hbij.1 (Prod.mk.inj heq_pair).1.symm)⟩
      · cases hpsTr with
        | refl => exact absurd rfl hα
        | tr hpp' hp'q' hq'q =>
          rename_i p' q'
          by_cases hp'p : p' ≠ p
          · exfalso
            have hQpp' : Q.Tr (mk p) HasTau.τ (mk p') := by
              refine (forallQuotient_tr_mk_iff L x).mpr fun u hu => ?_
              obtain rfl : u = p := hqL u p hu
              exact ⟨p', simEquiv_refl L.toLTS x p', (L.toLTS.sTr_τSTr_iff).mpr hpp',
                fun _ h => hp'p (hqL u p' h).symm⟩
            have hQp'q : Q.Tr (mk p') α (mk q₀) := by
              refine (forallQuotient_tr_mk_iff L x).mpr fun u hu => ?_
              obtain rfl : u = p' := hqL u p' hu
              exact ⟨q₀, simEquiv_refl L.toLTS x q₀, STr.tr τSTr.refl hp'q' hq'q,
                fun h => absurd h hα⟩
            exact hnotcov ⟨mk p', mk q₀, hQtr, hQp'q, Relation.ReflTransGen.single hQpp',
              simPreorder_refl Q.toLTS x (mk q₀),
              fun heq_pair => hp'p (hbij.1 (Prod.mk.inj heq_pair).1.symm)⟩
          · push Not at hp'p
            subst hp'p
            by_cases hq'q_ne : q' ≠ q₀
            · exfalso
              have hQpq' : Q.Tr (mk p') α (mk q') := by
                refine (forallQuotient_tr_mk_iff L x).mpr fun u hu => ?_
                obtain rfl : u = p' := hqL u p' hu
                exact ⟨q', simEquiv_refl L.toLTS x q', STr.single hp'q', fun h => absurd h hα⟩
              have hqq'_le : SimPreorder Q.toLTS x (mk q₀) (mk q') :=
                (simPreorder_iff_of_crossSimEquiv (forallQuotient_state_equiv x q₀)
                  (forallQuotient_state_equiv x q')).mp (simPreorder_of_tauSTr hq'q)
              exact hnotcov ⟨mk p', mk q', hQtr, hQpq', τSTr.refl, hqq'_le,
                fun heq_pair => hq'q_ne (hbij.1 (Prod.mk.inj heq_pair).2.symm)⟩
            · push Not at hq'q_ne
              subst hq'q_ne
              exact hp'q'
    -- Map transitions of `Lbar` injectively into transitions of `L`.
    let e : State ≃ Quotient (simEquivSetoid L.toLTS x) := Equiv.ofBijective mk hbij
    let φ : (Quotient (simEquivSetoid L.toLTS x) × Label × Quotient (simEquivSetoid L.toLTS x)) →
        State × Label × State :=
      fun t => (e.symm t.1, t.2.1, e.symm t.2.2)
    have hφ_inj : Function.Injective φ := by
      rintro ⟨u₁, α₁, v₁⟩ ⟨u₂, α₂, v₂⟩ h
      simp only [φ, Prod.mk.injEq] at h
      exact Prod.ext (e.symm.injective h.1) (Prod.ext h.2.1 (e.symm.injective h.2.2))
    have hφ_sub : φ '' Lbar.trSet ⊆ L.trSet := by
      rintro _ ⟨⟨u, α, v⟩, htr, rfl⟩
      have hu : mk (e.symm u) = u := e.apply_symm_apply u
      have hv : mk (e.symm v) = v := e.apply_symm_apply v
      have htr' : Lbar.Tr (mk (e.symm u)) α (mk (e.symm v)) := by
        rw [hu, hv]
        exact (PointedLTS.mem_trSet_iff Lbar).mp htr
      exact (PointedLTS.mem_trSet_iff L).mpr (htr_L (e.symm u) (e.symm v) α htr')
    rw [PointedLTS.trCount_eq_ncard, PointedLTS.trCount_eq_ncard,
      ← Set.ncard_image_of_injective Lbar.trSet hφ_inj]
    exact Set.ncard_le_ncard hφ_sub hL.finite_tr

end CoreLemmas

end Papers.arxiv_2606_21450
