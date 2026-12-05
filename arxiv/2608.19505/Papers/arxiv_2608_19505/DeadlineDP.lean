module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keigo Oka, "Counting Linear Extensions
   Faster than $2^n$", arXiv:2608.19505, https://arxiv.org/abs/2608.19505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19505.ChainPartition
public import Papers.arxiv_2608_19505.ProfileDecoding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Section 4: The Deadline Dynamic Program (Lemma 2)

This module formalizes Section 4 of Keigo Oka, *"Counting Linear Extensions Faster than $2^n$"*
(`arXiv:2608.19505`, `main.tex`, lines 166–203):

* Structural characterization of the augmented poset $P_R$: $X^+$ is an upper set of $P_R$, the
  predecessor set of each $b \in B$ in $P_R$ remains $D_b$, and every upper constraint of $b$ in
  $P_R$ is implied by its deadline $\delta(b) \in X^+ \cup \{\infty\}$.
* The deadline dynamic program with states $(I, q)$, transitions (i) and (ii), path weights, and
  reachable layers.
* **Lemma 2 (`lem:deadline`):** the total weight of all paths from the initial state
  $(\varnothing, A(\varnothing))$ to the terminal state $(X, 0)$ equals $e(P_R)$
  (`deadlineDP_totalWeight_eq`), and summing over all consistent patterns equals $e(P)$
  (`numLinearExtensionsOf_eq_sum_deadlineDP`).
* Exact characterization of reachable states as projections $\Phi(J)$ of order ideals $J$ of $P_R$,
  implying the queue bounds $q_\infty \le M_\infty$, $q_u \le M_u$, and
  $u \in I \Rightarrow q_u = 0$ needed for Equation (6) in `StateCount`.

## Main definitions

* `DeadlineClass`, `deadline`: deadline classes $X^+ \cup \{\infty\}$ and $\delta(b)$.
* `IsCoreIdeal`, `releasedCount`: induced core ideals $I \subseteq Q_R$ and $A_c(I)$.
* `DeadlineState`, `initialState`, `terminalState`, `DeadlineAction`, `deadlineStep`,
  `transWeight`, `pathWeightFrom`, `reachableLayer`, `reachableStates`: the deadline DP.
* `idealProjection`: projection $\Phi(J)$ of an order ideal $J$ of $P_R$ to a DP state.

## Main results

* `patternTC_to_antichain_iff`, `patternTC_from_active_iff`, `not_patternTC_from_inactive`:
  exact structure of $P_R$ around the antichain $B$.
* `deadlineDP_totalWeight_eq`, `pathWeightFrom_eq_sum_actionPaths`: Lemma 2 (`lem:deadline`).
* `numLinearExtensionsOf_eq_sum_deadlineDP`: Equation (5) combined with Lemma 2.
* `exists_ideal_of_mem_reachableLayer`, `mem_reachableLayer_bounds`: reachable-state invariants.
* `pathWeightFrom_succ_right`: forward layered-DP recurrence matching the TM implementation.
-/

public section

namespace Papers.arxiv_2608_19505

section DeadlineDP

variable {V : Type*} [Fintype V] [PartialOrder V] [DecidableEq V]

/-! ## Deadlines and structural properties of $P_R$ -/

/-- The deadline class set $X^+ \cup \{\infty\}$, represented as `Option {u : V // u ∈ corePlus B}`
with `none` standing for $\infty$ and `some ⟨u, hu⟩` standing for $u \in X^+$. -/
abbrev DeadlineClass (B : Finset V) : Type _ :=
  Option { u : V // u ∈ corePlus B }

/-- Helper: every element of $U_b$ for $b \in B$ belongs to $X^+$. -/
theorem mem_corePlus_of_mem_upperCore {B : Finset V} {b u : V}
    (hb : b ∈ B) (hu : u ∈ upperCore B b) : u ∈ corePlus B :=
  mem_corePlus.mpr ⟨(mem_upperCore.mp hu).1, b, hb, (mem_upperCore.mp hu).2⟩

/-- The deadline $\delta(b)$ of an element $b \in V$ under pattern $R$: $u_b$ if $b \in B^+$
($U_b \ne \varnothing$), and $\infty$ (`none`) otherwise (`main.tex`, lines 169–175). -/
noncomputable def deadline (B : Finset V) (R : Pattern B) (b : V) : DeadlineClass B := by
  classical
  exact
    if hb : b ∈ activeAntichain B then
      some ⟨R.choice b hb, mem_corePlus_of_mem_upperCore
        (mem_activeAntichain.mp hb).1 (R.mem_upper b hb)⟩
    else none

theorem deadline_of_mem_active {B : Finset V} {R : Pattern B} {b : V}
    (hb : b ∈ activeAntichain B) :
    deadline B R b = some ⟨R.choice b hb, mem_corePlus_of_mem_upperCore
      (mem_activeAntichain.mp hb).1 (R.mem_upper b hb)⟩ := by
  classical
  unfold deadline
  rw [dite_eq_left hb]

theorem deadline_of_notMem_active {B : Finset V} {R : Pattern B} {b : V}
    (hb : b ∉ activeAntichain B) :
    deadline B R b = none := by
  classical
  unfold deadline
  rw [dite_eq_right hb]

theorem deadline_eq_some_iff {B : Finset V} {R : Pattern B} {b : V}
    {u : { u : V // u ∈ corePlus B }} :
    deadline B R b = some u ↔ ∃ hb : b ∈ activeAntichain B, R.choice b hb = u.1 := by
  by_cases hb : b ∈ activeAntichain B
  · rw [deadline_of_mem_active hb]
    constructor
    · intro h
      have := Option.some.inj h
      exact ⟨hb, congrArg Subtype.val this⟩
    · rintro ⟨_, h⟩
      congr 1
      exact Subtype.ext h
  · rw [deadline_of_notMem_active hb]
    constructor
    · intro h; cases h
    · rintro ⟨hb', _⟩; exact (hb hb').elim

theorem deadline_eq_none_iff {B : Finset V} {R : Pattern B} {b : V} :
    deadline B R b = none ↔ b ∉ activeAntichain B := by
  by_cases hb : b ∈ activeAntichain B
  · rw [deadline_of_mem_active hb]
    constructor
    · intro h; cases h
    · intro h; exact (h hb).elim
  · rw [deadline_of_notMem_active hb]
    exact ⟨fun _ => hb, fun _ => rfl⟩

/-- Count of antichain elements with finite deadline $u \in X^+$ equals the pattern
profile $M_u$. -/
theorem card_filter_deadline_some (B : Finset V) (R : Pattern B)
    (u : { u : V // u ∈ corePlus B }) :
    (B.filter fun b => deadline B R b = some u).card = patternProfile B R u.1 := by
  classical
  rw [patternProfile_eq]
  refine Finset.card_bij
    (fun b hb => ⟨b, (deadline_eq_some_iff.mp (Finset.mem_filter.mp hb).2).1⟩)
    (fun b hb => ?_) (fun b₁ _ b₂ _ h => congrArg Subtype.val h) (fun b hb => ?_)
  · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hb ⊢
    exact (deadline_eq_some_iff.mp hb.2).2
  · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hb
    refine ⟨b.1, Finset.mem_filter.mpr
      ⟨(mem_activeAntichain.mp b.2).1, deadline_eq_some_iff.mpr ⟨b.2, hb⟩⟩, rfl⟩

/-- Count of antichain elements with infinite deadline $\delta(b) = \infty$, i.e.
$M_\infty := |\{b \in B : U_b = \varnothing\}|$ (`main.tex`, line 210). -/
noncomputable def inactiveAntichainCard (B : Finset V) : ℕ := by
  classical
  exact (B.filter fun b => upperCore B b = ∅).card

theorem card_filter_deadline_none (B : Finset V) (R : Pattern B) :
    (B.filter fun b => deadline B R b = none).card = inactiveAntichainCard B := by
  classical
  unfold inactiveAntichainCard
  congr 1
  ext b
  simp only [Finset.mem_filter, deadline_eq_none_iff, mem_activeAntichain,
    Finset.nonempty_iff_ne_empty]
  tauto

/-- $X^+$ is upward-closed under every edge of `patternEdge B R`. -/
theorem corePlus_isUpperSet_patternEdge {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) {R : Pattern B}
    {x y : V} (hx : x ∈ corePlus B) (hxy : patternEdge B R x y) : y ∈ corePlus B := by
  rw [patternEdge_iff] at hxy
  rcases hxy with hlt | ⟨b, hb, _, hyU, _⟩
  · obtain ⟨_, b, hbB, hbx⟩ := mem_corePlus.mp hx
    have hby : b < y := lt_trans hbx hlt
    have hyB : y ∉ B := fun hyB => hB hbB hyB hby.ne hby.le
    exact mem_corePlus.mpr ⟨hyB, b, hbB, hby⟩
  · exact mem_corePlus_of_mem_upperCore (mem_activeAntichain.mp hb).1 hyU

/-- $X^+$ is upward-closed in the transitive closure $P_R$. -/
theorem corePlus_isUpperSet_patternTC {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) {R : Pattern B}
    {x y : V} (hx : x ∈ corePlus B) (hxy : patternTC B R x y) : y ∈ corePlus B := by
  rw [patternTC_iff] at hxy
  induction hxy with
  | single h => exact corePlus_isUpperSet_patternEdge hB hx h
  | tail _ hbc ih => exact corePlus_isUpperSet_patternEdge hB ih hbc

/-- Elements outside $X^+$ (in particular every $b \in B$) acquire no new predecessors in $P_R$:
for $y \notin X^+$, $x <_{P_R} y \iff x <_P y$ (`main.tex`, lines 176). -/
theorem patternTC_to_not_corePlus_iff {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) {R : Pattern B}
    {x y : V} (hy : y ∉ corePlus B) :
    patternTC B R x y ↔ x < y := by
  constructor
  · intro hxy
    rw [patternTC_iff] at hxy
    induction hxy with
    | single h =>
      rw [patternEdge_iff] at h
      rcases h with hlt | ⟨b, hb, _, hyU, _⟩
      · exact hlt
      · exact (hy (mem_corePlus_of_mem_upperCore (mem_activeAntichain.mp hb).1 hyU)).elim
    | @tail a c _ hac ih =>
      have hac' : a < c ∧ a ∉ corePlus B := by
        rw [patternEdge_iff] at hac
        rcases hac with hlt | ⟨b, hb, _, hcU, _⟩
        · exact ⟨hlt, fun ha => hy (corePlus_isUpperSet_patternEdge hB (R := R) ha
            (patternEdge_iff.mpr (Or.inl hlt)))⟩
        · exact (hy (mem_corePlus_of_mem_upperCore (mem_activeAntichain.mp hb).1 hcU)).elim
      exact lt_trans (ih hac'.2) hac'.1
  · intro hlt
    exact patternTC_iff.mpr (Relation.TransGen.single (patternEdge_iff.mpr (Or.inl hlt)))

/-- For every $b \in B$, the predecessor set of $b$ in $P_R$ is identical to its predecessor set
in $P$, namely $D_b$ (`main.tex`, line 176). -/
theorem patternTC_to_antichain_iff {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) {R : Pattern B}
    {x b : V} (hb : b ∈ B) :
    patternTC B R x b ↔ x ∈ lowerCore B b := by
  have hbNotPlus : b ∉ corePlus B := fun h => (mem_corePlus.mp h).1 hb
  rw [patternTC_to_not_corePlus_iff hB hbNotPlus, mem_lowerCore]
  constructor
  · intro hxb
    exact ⟨fun hxB => hB hxB hb hxb.ne hxb.le, hxb⟩
  · exact And.right

/-- For $b \in B^+$, every upper constraint of $b$ in $P_R$ is implied by its deadline $u_b$:
$b <_{P_R} w \iff u_b \le_{P_R} w$ (`main.tex`, line 176). -/
theorem patternTC_from_active_iff {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) {R : Pattern B}
    {b : V} (hb : b ∈ activeAntichain B) (w : V) :
    patternTC B R b w ↔ w = R.choice b hb ∨ patternTC B R (R.choice b hb) w := by
  have hbB : b ∈ B := (mem_activeAntichain.mp hb).1
  have huU : R.choice b hb ∈ upperCore B b := R.mem_upper b hb
  have hbu : b < R.choice b hb := (mem_upperCore.mp huU).2
  constructor
  · intro hbw
    rw [patternTC_iff] at hbw
    have hhead : patternEdge B R b w ∨
        ∃ z, patternEdge B R b z ∧ Relation.TransGen (patternEdge B R) z w := by
      induction hbw with
      | single h => exact Or.inl h
      | tail _ hbc ih =>
        rcases ih with h | ⟨z, hbz, hzc⟩
        · exact Or.inr ⟨_, h, Relation.TransGen.single hbc⟩
        · exact Or.inr ⟨z, hbz, Relation.TransGen.tail hzc hbc⟩
    rcases hhead with h | ⟨z, hbz, hzw⟩
    · rw [patternEdge_iff] at h
      rcases h with hlt | ⟨b', hb', hEq, _, _⟩
      · have hwU : w ∈ upperCore B b :=
          mem_upperCore.mpr ⟨fun hwB => hB hbB hwB hlt.ne hlt.le, hlt⟩
        by_cases hweq : w = R.choice b hb
        · exact Or.inl hweq
        · exact Or.inr (patternTC_iff.mpr (Relation.TransGen.single
            (patternEdge_iff.mpr (Or.inr ⟨b, hb, rfl, hwU, hweq⟩))))
      · have hbNotB : b ∉ B := (mem_upperCore.mp (hEq ▸ R.mem_upper b' hb')).1
        exact (hbNotB hbB).elim
    · rw [patternEdge_iff] at hbz
      rcases hbz with hlt | ⟨b', hb', hEq, _, _⟩
      · have hzU : z ∈ upperCore B b :=
          mem_upperCore.mpr ⟨fun hzB => hB hbB hzB hlt.ne hlt.le, hlt⟩
        by_cases hzeq : z = R.choice b hb
        · rw [hzeq] at hzw
          exact Or.inr (patternTC_iff.mpr hzw)
        · exact Or.inr (patternTC_iff.mpr (Relation.TransGen.head
            (patternEdge_iff.mpr (Or.inr ⟨b, hb, rfl, hzU, hzeq⟩)) hzw))
      · have hbNotB : b ∉ B := (mem_upperCore.mp (hEq ▸ R.mem_upper b' hb')).1
        exact (hbNotB hbB).elim
  · rintro (rfl | huw)
    · exact patternTC_iff.mpr (Relation.TransGen.single (patternEdge_iff.mpr (Or.inl hbu)))
    · exact patternTC_iff.mpr (Relation.TransGen.head (patternEdge_iff.mpr (Or.inl hbu))
        (patternTC_iff.mp huw))

/-- Elements $b \in B \setminus B^+$ (with $U_b = \varnothing$, i.e. $\delta(b) = \infty$) are
maximal in $P_R$: they have no strict successors in $P_R$. -/
theorem not_patternTC_from_inactive {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) {R : Pattern B}
    {b : V} (hbB : b ∈ B) (hbNot : b ∉ activeAntichain B) (w : V) :
    ¬ patternTC B R b w := by
  intro hbw
  rw [patternTC_iff] at hbw
  have hfirst : ∃ z, patternEdge B R b z := by
    cases hbw with
    | single h => exact ⟨_, h⟩
    | tail h _ =>
      have : ∀ x y, Relation.TransGen (patternEdge B R) x y → ∃ z, patternEdge B R x z := by
        intro x y hxy
        induction hxy with
        | single h1 => exact ⟨_, h1⟩
        | tail _ _ ih => exact ih
      exact this _ _ h
  obtain ⟨z, hbz⟩ := hfirst
  rw [patternEdge_iff] at hbz
  rcases hbz with hlt | ⟨b', hb', hEq, _, _⟩
  · have hzU : z ∈ upperCore B b :=
      mem_upperCore.mpr ⟨fun hzB => hB hbB hzB hlt.ne hlt.le, hlt⟩
    exact hbNot (mem_activeAntichain.mpr ⟨hbB, ⟨z, hzU⟩⟩)
  · have hbNotB : b ∉ B := (mem_upperCore.mp (hEq ▸ R.mem_upper b' hb')).1
    exact hbNotB hbB

/-! ## Induced core ideals and Deadline DP definition -/

/-- A subset $I \subseteq X$ is an order ideal of the induced core poset $Q_R = P_R[X]$
(`main.tex`, line 178). -/
def IsCoreIdeal (B : Finset V) (R : Pattern B) (I : Finset V) : Prop :=
  I ⊆ core B ∧ ∀ x ∈ core B, ∀ y ∈ I, patternTC B R x y → x ∈ I

theorem isCoreIdeal_iff {B : Finset V} {R : Pattern B} {I : Finset V} :
    IsCoreIdeal B R I ↔ I ⊆ core B ∧ ∀ x ∈ core B, ∀ y ∈ I, patternTC B R x y → x ∈ I := by rfl

/-- Number $A_c(I) = |\{b \in B : \delta(b) = c,\ D_b \subseteq I\}|$ of class-$c$ elements of $B$
already released by core ideal $I$ (`main.tex`, line 180). -/
noncomputable def releasedCount (B : Finset V) (R : Pattern B)
    (I : Finset V) (c : DeadlineClass B) : ℕ := by
  classical
  exact (B.filter fun b => deadline B R b = c ∧ lowerCore B b ⊆ I).card

theorem releasedCount_eq (B : Finset V) (R : Pattern B)
    (I : Finset V) (c : DeadlineClass B) :
    releasedCount B R I c =
      (B.filter fun b => deadline B R b = c ∧ lowerCore B b ⊆ I).card := by
  classical
  unfold releasedCount
  congr 1

theorem releasedCount_mono {B : Finset V} {R : Pattern B} {I₁ I₂ : Finset V}
    (hsub : I₁ ⊆ I₂) (c : DeadlineClass B) :
    releasedCount B R I₁ c ≤ releasedCount B R I₂ c := by
  classical
  rw [releasedCount_eq, releasedCount_eq]
  refine Finset.card_le_card fun b hb => ?_
  simp only [Finset.mem_filter] at hb ⊢
  exact ⟨hb.1, hb.2.1, hb.2.2.trans hsub⟩

/-- A state $(I, q)$ of the deadline dynamic program (`main.tex`, line 182). -/
@[ext]
structure DeadlineState (B : Finset V) where
  /-- Current core ideal $I \subseteq X$. -/
  ideal : Finset V
  /-- Queue counts $q_c$ of released but unplaced elements of deadline class $c$. -/
  queue : DeadlineClass B → ℕ

/-- Initial state $(\varnothing, A(\varnothing))$ of the deadline dynamic program. -/
noncomputable def initialState (B : Finset V) (R : Pattern B) : DeadlineState B :=
  ⟨∅, releasedCount B R ∅⟩

/-- The core ideal of `initialState B R` is empty. -/
theorem initialState_ideal (B : Finset V) (R : Pattern B) :
    (initialState B R).ideal = ∅ := by rfl

/-- The queue of `initialState B R` is `releasedCount B R ∅`. -/
theorem initialState_queue (B : Finset V) (R : Pattern B) (c : DeadlineClass B) :
    (initialState B R).queue c = releasedCount B R ∅ c := by rfl

/-- Terminal state $(X, 0)$ of the deadline dynamic program. -/
def terminalState (B : Finset V) : DeadlineState B :=
  ⟨core B, fun _ => 0⟩

/-- The core ideal of `terminalState B` is `core B`. -/
theorem terminalState_ideal (B : Finset V) :
    (terminalState B).ideal = core B := by rfl

/-- The queue of `terminalState B` is identically zero. -/
theorem terminalState_queue (B : Finset V) (c : DeadlineClass B) :
    (terminalState B).queue c = 0 := by rfl

/-- Action type of the deadline dynamic program: `Sum.inl c` places a released element of deadline
class $c \in X^+ \cup \{\infty\}$ (transition (i)), and `Sum.inr x` places a core element
$x \in X$ (transition (ii)). -/
abbrev DeadlineAction (B : Finset V) : Type _ :=
  DeadlineClass B ⊕ V

/-- Weighted transition function of the deadline dynamic program (`main.tex`, lines 183–189).
Returns `some (s', w)` when action `a` is enabled at state `s` with next state `s'` and weight
`w`, or `none` when disabled. -/
noncomputable def deadlineStep (B : Finset V) (R : Pattern B)
    (s : DeadlineState B) (a : DeadlineAction B) : Option (DeadlineState B × ℕ) := by
  classical
  exact
    match a with
    | Sum.inl c =>
      if 0 < s.queue c then
        some (⟨s.ideal, Function.update s.queue c (s.queue c - 1)⟩, s.queue c)
      else none
    | Sum.inr x =>
      if x ∈ core B ∧ x ∉ s.ideal ∧ IsCoreIdeal B R (insert x s.ideal) ∧
          ∀ hx : x ∈ corePlus B, s.queue (some ⟨x, hx⟩) = 0 then
        let I' := insert x s.ideal
        some (⟨I', fun c => s.queue c + releasedCount B R I' c - releasedCount B R s.ideal c⟩, 1)
      else none

theorem deadlineStep_inl (B : Finset V) (R : Pattern B)
    (s : DeadlineState B) (c : DeadlineClass B) :
    deadlineStep B R s (Sum.inl c) =
      if 0 < s.queue c then
        some (⟨s.ideal, Function.update s.queue c (s.queue c - 1)⟩, s.queue c)
      else none := by
  classical
  unfold deadlineStep
  dsimp only

theorem deadlineStep_inr_of_valid {B : Finset V} {R : Pattern B}
    {s : DeadlineState B} {x : V}
    (h : x ∈ core B ∧ x ∉ s.ideal ∧ IsCoreIdeal B R (insert x s.ideal) ∧
      ∀ hx : x ∈ corePlus B, s.queue (some ⟨x, hx⟩) = 0) :
    deadlineStep B R s (Sum.inr x) =
      let I' := insert x s.ideal
      some (⟨I', fun c =>
        s.queue c + releasedCount B R I' c - releasedCount B R s.ideal c⟩, 1) := by
  classical
  unfold deadlineStep
  dsimp only
  rw [ite_eq_left h]

theorem deadlineStep_inr_of_invalid {B : Finset V} {R : Pattern B}
    {s : DeadlineState B} {x : V}
    (h : ¬(x ∈ core B ∧ x ∉ s.ideal ∧ IsCoreIdeal B R (insert x s.ideal) ∧
      ∀ hx : x ∈ corePlus B, s.queue (some ⟨x, hx⟩) = 0)) :
    deadlineStep B R s (Sum.inr x) = none := by
  classical
  unfold deadlineStep
  dsimp only
  rw [ite_eq_right h]

theorem deadlineStep_inr_eq_some_iff {B : Finset V} {R : Pattern B}
    {s s' : DeadlineState B} {x : V} {w : ℕ} :
    deadlineStep B R s (Sum.inr x) = some (s', w) ↔
      (x ∈ core B ∧ x ∉ s.ideal ∧ IsCoreIdeal B R (insert x s.ideal) ∧
        ∀ hx : x ∈ corePlus B, s.queue (some ⟨x, hx⟩) = 0) ∧
      s' = ⟨insert x s.ideal, fun c =>
        s.queue c + releasedCount B R (insert x s.ideal) c - releasedCount B R s.ideal c⟩ ∧
      w = 1 := by
  by_cases h : x ∈ core B ∧ x ∉ s.ideal ∧ IsCoreIdeal B R (insert x s.ideal) ∧
      ∀ hx : x ∈ corePlus B, s.queue (some ⟨x, hx⟩) = 0
  · rw [deadlineStep_inr_of_valid h]
    constructor
    · intro heq
      injection heq with hp
      exact ⟨h, (Prod.mk.inj hp).1.symm, (Prod.mk.inj hp).2.symm⟩
    · rintro ⟨_, rfl, rfl⟩
      rfl
  · rw [deadlineStep_inr_of_invalid h]
    constructor
    · intro heq; cases heq
    · intro hc; exact (h hc.1).elim

/-- Distinct enabled actions from the same state lead to distinct successor states (no parallel
edges in the deadline DP transition graph). -/
theorem deadlineStep_inj_state {B : Finset V} {R : Pattern B} {s s' : DeadlineState B}
    {a₁ a₂ : DeadlineAction B} {w₁ w₂ : ℕ}
    (h₁ : deadlineStep B R s a₁ = some (s', w₁))
    (h₂ : deadlineStep B R s a₂ = some (s', w₂)) :
    a₁ = a₂ ∧ w₁ = w₂ := by
  classical
  cases a₁ with
  | inl c₁ =>
    rw [deadlineStep_inl] at h₁
    split_ifs at h₁ with hq₁
    injection h₁ with h₁'
    have hs₁ : s' = ⟨s.ideal, Function.update s.queue c₁ (s.queue c₁ - 1)⟩ :=
      (Prod.mk.inj h₁').1.symm
    have hw₁ : w₁ = s.queue c₁ := (Prod.mk.inj h₁').2.symm
    cases a₂ with
    | inl c₂ =>
      rw [deadlineStep_inl] at h₂
      split_ifs at h₂ with hq₂
      injection h₂ with h₂'
      have hs₂ : s' = ⟨s.ideal, Function.update s.queue c₂ (s.queue c₂ - 1)⟩ :=
        (Prod.mk.inj h₂').1.symm
      have hw₂ : w₂ = s.queue c₂ := (Prod.mk.inj h₂').2.symm
      have hqEq : Function.update s.queue c₁ (s.queue c₁ - 1) =
          Function.update s.queue c₂ (s.queue c₂ - 1) :=
        congrArg DeadlineState.queue (hs₁.symm.trans hs₂)
      have hcEq : c₁ = c₂ := by
        by_contra hne
        have hval := congrFun hqEq c₁
        rw [Function.update_self, Function.update_of_ne hne] at hval
        omega
      subst hcEq
      exact ⟨rfl, hw₁.trans hw₂.symm⟩
    | inr x₂ =>
      obtain ⟨hx₂, hs₂, _⟩ := deadlineStep_inr_eq_some_iff.mp h₂
      have hIdEq : s.ideal = insert x₂ s.ideal :=
        congrArg DeadlineState.ideal (hs₁.symm.trans hs₂)
      have : x₂ ∈ s.ideal := hIdEq ▸ Finset.mem_insert_self x₂ s.ideal
      exact (hx₂.2.1 this).elim
  | inr x₁ =>
    obtain ⟨hx₁, hs₁, hw₁⟩ := deadlineStep_inr_eq_some_iff.mp h₁
    have hId₁ : s'.ideal = insert x₁ s.ideal := congrArg DeadlineState.ideal hs₁
    cases a₂ with
    | inl c₂ =>
      rw [deadlineStep_inl] at h₂
      split_ifs at h₂ with hq₂
      injection h₂ with h₂'
      have hId₂ : s'.ideal = s.ideal := (congrArg DeadlineState.ideal (Prod.mk.inj h₂').1).symm
      have : x₁ ∈ s.ideal := (hId₂.symm.trans hId₁) ▸ Finset.mem_insert_self x₁ s.ideal
      exact (hx₁.2.1 this).elim
    | inr x₂ =>
      obtain ⟨_, hs₂, hw₂⟩ := deadlineStep_inr_eq_some_iff.mp h₂
      have hId₂ : s'.ideal = insert x₂ s.ideal := congrArg DeadlineState.ideal hs₂
      have hEqIns : insert x₁ s.ideal = insert x₂ s.ideal := hId₁.symm.trans hId₂
      have hx₁Mem : x₁ ∈ insert x₂ s.ideal := hEqIns ▸ Finset.mem_insert_self x₁ s.ideal
      rcases Finset.mem_insert.mp hx₁Mem with rfl | hmem
      · exact ⟨rfl, hw₁.trans hw₂.symm⟩
      · exact (hx₁.2.1 hmem).elim

/-- Unique transition weight from state `s` to state `s'` in the deadline DP (`0` if there is
no enabled transition from `s` to `s'`). -/
noncomputable def transWeight (B : Finset V) (R : Pattern B)
    (s s' : DeadlineState B) : ℕ := by
  classical
  exact ∑ a : DeadlineAction B,
    match deadlineStep B R s a with
    | none => 0
    | some (t, w) => if t = s' then w else 0

theorem transWeight_eq_of_step {B : Finset V} {R : Pattern B} {s s' : DeadlineState B}
    {a : DeadlineAction B} {w : ℕ} (h : deadlineStep B R s a = some (s', w)) :
    transWeight B R s s' = w := by
  classical
  unfold transWeight
  rw [Finset.sum_eq_single a]
  · simp [h]
  · intro a' _ hne
    cases ha' : deadlineStep B R s a' with
    | none => rfl
    | some p =>
      rcases p with ⟨t, w'⟩
      dsimp only
      split_ifs with ht
      · subst ht
        exact (hne (deadlineStep_inj_state ha' h).1).elim
      · rfl
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

theorem transWeight_eq_zero_of_forall {B : Finset V} {R : Pattern B} {s s' : DeadlineState B}
    (h : ∀ a w, deadlineStep B R s a ≠ some (s', w)) :
    transWeight B R s s' = 0 := by
  classical
  unfold transWeight
  refine Finset.sum_eq_zero fun a _ => ?_
  cases ha : deadlineStep B R s a with
  | none => rfl
  | some p =>
    rcases p with ⟨t, w'⟩
    dsimp only
    split_ifs with ht
    · subst ht
      exact (h a w' ha).elim
    · rfl

/-- Total weight of all length-$m$ paths from state `s` to state `t` in the deadline DP. -/
noncomputable def pathWeightFrom (B : Finset V) (R : Pattern B) :
    ℕ → DeadlineState B → DeadlineState B → ℕ
  | 0, s, t => by
    classical
    exact if s = t then 1 else 0
  | m + 1, s, t =>
    ∑ a : DeadlineAction B,
      match deadlineStep B R s a with
      | none => 0
      | some (s', w) => w * pathWeightFrom B R m s' t

@[simp]
theorem pathWeightFrom_zero (B : Finset V) (R : Pattern B) (s t : DeadlineState B) :
    pathWeightFrom B R 0 s t = by classical exact if s = t then 1 else 0 := by rfl

theorem pathWeightFrom_succ (B : Finset V) (R : Pattern B) (m : ℕ)
    (s t : DeadlineState B) :
    pathWeightFrom B R (m + 1) s t =
      ∑ a : DeadlineAction B,
        match deadlineStep B R s a with
        | none => 0
        | some (s', w) => w * pathWeightFrom B R m s' t := by rfl

/-- Evaluate an explicit sequence of $m$ actions starting from state `s`, returning
`some (s_end, weight)` if every step is valid, or `none` otherwise. -/
noncomputable def evalActionPath (B : Finset V) (R : Pattern B) :
    ∀ m : ℕ, DeadlineState B → (Fin m → DeadlineAction B) → Option (DeadlineState B × ℕ)
  | 0, s, _ => some (s, 1)
  | m + 1, s, p =>
    match deadlineStep B R s (p 0) with
    | none => none
    | some (s', w) =>
      match evalActionPath B R m s' (fun i => p i.succ) with
      | none => none
      | some (sEnd, wRest) => some (sEnd, w * wRest)

/-- Weight contributed by an explicit action path `p` from `s` to `t` (`0` if `p` is invalid or
does not end at `t`). -/
noncomputable def actionPathWeight (B : Finset V) (R : Pattern B) (m : ℕ)
    (s t : DeadlineState B) (p : Fin m → DeadlineAction B) : ℕ := by
  classical
  exact
    match evalActionPath B R m s p with
    | none => 0
    | some (sEnd, w) => if sEnd = t then w else 0

/-- `pathWeightFrom B R m s t` equals the literal sum of weights over all explicit length-$m$
paths from `s` to `t`. -/
theorem pathWeightFrom_eq_sum_actionPaths (B : Finset V) (R : Pattern B) :
    ∀ (m : ℕ) (s t : DeadlineState B),
      pathWeightFrom B R m s t =
        ∑ p : Fin m → DeadlineAction B, actionPathWeight B R m s t p := by
  classical
  intro m
  induction m with
  | zero =>
    intro s t
    rw [pathWeightFrom_zero]
    rw [Fintype.sum_unique]
    simp only [actionPathWeight, evalActionPath]
  | succ m ih =>
    intro s t
    rw [pathWeightFrom_succ]
    let e : (Fin (m + 1) → DeadlineAction B) ≃
        DeadlineAction B × (Fin m → DeadlineAction B) :=
      { toFun := fun p => (p 0, fun i => p i.succ)
        invFun := fun q => Fin.cons q.1 q.2
        left_inv := fun p => by
          funext i
          refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨a, q⟩ => rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases hstep : deadlineStep B R s a with
    | none =>
      symm
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [actionPathWeight, evalActionPath, e, hstep]
    | some p =>
      rcases p with ⟨s', w⟩
      dsimp only
      rw [ih s' t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [actionPathWeight, evalActionPath, e, Equiv.coe_fn_symm_mk,
        Fin.cons_zero, Fin.cons_succ, hstep]
      cases evalActionPath B R m s' q with
      | none => simp
      | some res =>
        rcases res with ⟨sEnd, wRest⟩
        dsimp only
        split_ifs <;> simp

/-! ## Ideal projection $\Phi(J)$ and proof of Lemma 2 -/

/-- Projection $\Phi(J)$ of an order ideal $J$ of $P_R$ to a deadline-DP state:
$I = J \cap X$ and $q_c = |\{b \in B \setminus J : \delta(b) = c,\ D_b \subseteq J \cap X\}|$. -/
noncomputable def idealProjection {B : Finset V} {R : Pattern B} (hR : R.IsConsistent B)
    (J : Finset (PatternPoset B R hR)) : DeadlineState B := by
  classical
  let I := J.image PatternPoset.val ∩ core B
  exact ⟨I, fun c => (B.filter fun b =>
    deadline B R b = c ∧ lowerCore B b ⊆ I ∧ (⟨b⟩ : PatternPoset B R hR) ∉ J).card⟩

theorem idealProjection_ideal {B : Finset V} {R : Pattern B} (hR : R.IsConsistent B)
    (J : Finset (PatternPoset B R hR)) :
    (idealProjection hR J).ideal = J.image PatternPoset.val ∩ core B := by
  classical
  rfl

theorem idealProjection_queue {B : Finset V} {R : Pattern B} (hR : R.IsConsistent B)
    (J : Finset (PatternPoset B R hR)) (c : DeadlineClass B) :
    (idealProjection hR J).queue c =
      (B.filter fun b => deadline B R b = c ∧ lowerCore B b ⊆ (idealProjection hR J).ideal ∧
        (⟨b⟩ : PatternPoset B R hR) ∉ J).card := by
  classical
  unfold idealProjection
  dsimp only

theorem mem_idealProjection_ideal {B : Finset V} {R : Pattern B} (hR : R.IsConsistent B)
    (J : Finset (PatternPoset B R hR)) {x : V} :
    x ∈ (idealProjection hR J).ideal ↔ (⟨x⟩ : PatternPoset B R hR) ∈ J ∧ x ∈ core B := by
  rw [idealProjection_ideal, Finset.mem_inter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨y⟩, hyJ, rfl⟩, hxC⟩
    exact ⟨hyJ, hxC⟩
  · rintro ⟨hxJ, hxC⟩
    exact ⟨⟨⟨x⟩, hxJ, rfl⟩, hxC⟩

theorem idealProjection_empty {B : Finset V} {R : Pattern B} (hR : R.IsConsistent B) :
    idealProjection hR ∅ = initialState B R := by
  classical
  ext x
  · simp [idealProjection_ideal, initialState]
  · simp [idealProjection_queue, initialState, releasedCount_eq, idealProjection_ideal]

theorem idealProjection_univ {B : Finset V} {R : Pattern B} (hR : R.IsConsistent B) :
    idealProjection hR Finset.univ = terminalState B := by
  classical
  ext x
  · simp only [mem_idealProjection_ideal, Finset.mem_univ, true_and, terminalState]
  · simp [idealProjection_queue, terminalState]

/-- The projection of an order ideal of $P_R$ has a core ideal of $Q_R$. -/
theorem isCoreIdeal_idealProjection {B : Finset V} {R : Pattern B} (hR : R.IsConsistent B)
    {J : Finset (PatternPoset B R hR)} (hJ : IsLowerSet (J : Set (PatternPoset B R hR))) :
    IsCoreIdeal B R (idealProjection hR J).ideal := by
  rw [isCoreIdeal_iff]
  refine ⟨fun x hx => (mem_idealProjection_ideal hR J).mp hx |>.2, fun x hxC y hyI hxy => ?_⟩
  have hyJ : (⟨y⟩ : PatternPoset B R hR) ∈ J := (mem_idealProjection_ideal hR J).mp hyI |>.1
  have hle : (⟨x⟩ : PatternPoset B R hR) ≤ ⟨y⟩ := Or.inr hxy
  exact (mem_idealProjection_ideal hR J).mpr ⟨hJ hle hyJ, hxC⟩

/-- Characterization of minimal elements of $P_R \setminus J$ in the antichain $B$. -/
theorem mem_minimalElems_sdiff_antichain_iff {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) {R : Pattern B} (hR : R.IsConsistent B)
    {J : Finset (PatternPoset B R hR)}
    {b : V} (hbB : b ∈ B) :
    (⟨b⟩ : PatternPoset B R hR) ∈ minimalElems (Finset.univ \ J) ↔
      (⟨b⟩ : PatternPoset B R hR) ∉ J ∧ lowerCore B b ⊆ (idealProjection hR J).ideal := by
  rw [mem_minimalElems, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨_, hbNotJ⟩, hmin⟩
    refine ⟨hbNotJ, fun x hxD => ?_⟩
    have hxC : x ∈ core B := mem_core.mpr (mem_lowerCore.mp hxD).1
    have hlt : (⟨x⟩ : PatternPoset B R hR) < ⟨b⟩ :=
      (patternTC_to_antichain_iff hB hbB).mpr hxD
    have hxJ : (⟨x⟩ : PatternPoset B R hR) ∈ J := by
      by_contra hxNotJ
      have heq := hmin ⟨x⟩ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxNotJ⟩) hlt.le
      exact hlt.ne heq
    exact (mem_idealProjection_ideal hR J).mpr ⟨hxJ, hxC⟩
  · rintro ⟨hbNotJ, hsub⟩
    refine ⟨⟨Finset.mem_univ _, hbNotJ⟩, fun w hw hwb => ?_⟩
    rw [Finset.mem_sdiff] at hw
    rcases eq_or_lt_of_le hwb with rfl | hlt
    · rfl
    · have hwD : w.val ∈ lowerCore B b := (patternTC_to_antichain_iff hB hbB).mp hlt
      have hwJ : (⟨w.val⟩ : PatternPoset B R hR) ∈ J :=
        (mem_idealProjection_ideal hR J).mp (hsub hwD) |>.1
      exact (hw.2 hwJ).elim

/-- Characterization of minimal elements of $P_R \setminus J$ in the core $X$. -/
theorem mem_minimalElems_sdiff_core_iff {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) {R : Pattern B} (hR : R.IsConsistent B)
    {J : Finset (PatternPoset B R hR)} (hJ : IsLowerSet (J : Set (PatternPoset B R hR)))
    {x : V} (hxC : x ∈ core B) :
    (⟨x⟩ : PatternPoset B R hR) ∈ minimalElems (Finset.univ \ J) ↔
      x ∉ (idealProjection hR J).ideal ∧
      IsCoreIdeal B R (insert x (idealProjection hR J).ideal) ∧
      ∀ hx : x ∈ corePlus B, (idealProjection hR J).queue (some ⟨x, hx⟩) = 0 := by
  classical
  rw [mem_minimalElems, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨_, hxNotJ⟩, hmin⟩
    have hxNotI : x ∉ (idealProjection hR J).ideal := fun h =>
      hxNotJ ((mem_idealProjection_ideal hR J).mp h).1
    refine ⟨hxNotI, ?_, ?_⟩
    · rw [isCoreIdeal_iff]
      refine ⟨Finset.insert_subset hxC (isCoreIdeal_idealProjection hR hJ).1,
        fun y hyC z hzIns hyz => ?_⟩
      rcases Finset.mem_insert.mp hzIns with hzEq | hzI
      · rw [hzEq] at hyz
        have hlt : (⟨y⟩ : PatternPoset B R hR) < ⟨x⟩ := hyz
        have hyJ : (⟨y⟩ : PatternPoset B R hR) ∈ J := by
          by_contra hyNotJ
          have heq := hmin ⟨y⟩ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyNotJ⟩) hlt.le
          exact hlt.ne heq
        exact Finset.mem_insert_of_mem ((mem_idealProjection_ideal hR J).mpr ⟨hyJ, hyC⟩)
      · exact Finset.mem_insert_of_mem ((isCoreIdeal_idealProjection hR hJ).2 y hyC z hzI hyz)
    · intro hxPlus
      rw [idealProjection_queue, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hbB hcond
      obtain ⟨hdead, _, hbNotJ⟩ := hcond
      obtain ⟨hbAct, hch⟩ := deadline_eq_some_iff.mp hdead
      have hbx : b < x := by
        have := (mem_upperCore.mp (R.mem_upper b hbAct)).2
        rwa [hch] at this
      have hlt : (⟨b⟩ : PatternPoset B R hR) < ⟨x⟩ :=
        patternTC_iff.mpr (Relation.TransGen.single (patternEdge_iff.mpr (Or.inl hbx)))
      have heq := hmin ⟨b⟩ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbNotJ⟩) hlt.le
      exact hlt.ne heq
  · rintro ⟨hxNotI, hCoreIns, hqZero⟩
    have hxNotJ : (⟨x⟩ : PatternPoset B R hR) ∉ J := fun h =>
      hxNotI ((mem_idealProjection_ideal hR J).mpr ⟨h, hxC⟩)
    refine ⟨⟨Finset.mem_univ _, hxNotJ⟩, fun w hw hwx => ?_⟩
    rw [Finset.mem_sdiff] at hw
    rcases eq_or_lt_of_le hwx with rfl | hlt
    · rfl
    · by_cases hwB : w.val ∈ B
      · by_cases hwAct : w.val ∈ activeAntichain B
        · have hwxTC : patternTC B R w.val x := hlt
          have hfrom := (patternTC_from_active_iff hB hwAct x).mp hwxTC
          have hDwSub : lowerCore B w.val ⊆ (idealProjection hR J).ideal := by
            intro d hd
            have hdC : d ∈ core B := mem_core.mpr (mem_lowerCore.mp hd).1
            have hdw : patternTC B R d w.val := (patternTC_to_antichain_iff hB hwB).mpr hd
            have hdx : patternTC B R d x :=
              patternTC_iff.mpr (Relation.TransGen.trans (patternTC_iff.mp hdw)
                (patternTC_iff.mp hwxTC))
            have hdMem := (isCoreIdeal_iff.mp hCoreIns).2 d hdC x (Finset.mem_insert_self _ _) hdx
            rcases Finset.mem_insert.mp hdMem with rfl | hdI
            · exact (Pattern.isConsistent_iff.mp hR d hdx).elim
            · exact hdI
          rcases hfrom with hxeq | hux
          · have hxPlus : x ∈ corePlus B :=
              hxeq ▸ mem_corePlus_of_mem_upperCore hwB (R.mem_upper w.val hwAct)
            have hdead : deadline B R w.val = some ⟨x, hxPlus⟩ :=
              deadline_eq_some_iff.mpr ⟨hwAct, hxeq.symm⟩
            have hzero := hqZero hxPlus
            rw [idealProjection_queue, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
            exact (hzero hwB ⟨hdead, hDwSub, hw.2⟩).elim
          · set u := R.choice w.val hwAct
            have huC : u ∈ core B := mem_core.mpr (mem_upperCore.mp (R.mem_upper w.val hwAct)).1
            have huMem := (isCoreIdeal_iff.mp hCoreIns).2 u huC x (Finset.mem_insert_self _ _) hux
            rcases Finset.mem_insert.mp huMem with huxEq | huI
            · rw [huxEq] at hux
              exact (Pattern.isConsistent_iff.mp hR x hux).elim
            · have huJ : (⟨u⟩ : PatternPoset B R hR) ∈ J :=
                (mem_idealProjection_ideal hR J).mp huI |>.1
              have hwu : (⟨w.val⟩ : PatternPoset B R hR) ≤ ⟨u⟩ :=
                Or.inr ((patternTC_from_active_iff hB hwAct u).mpr (Or.inl rfl))
              exact (hw.2 (hJ hwu huJ)).elim
        · exact (not_patternTC_from_inactive hB hwB hwAct x hlt).elim
      · have hwC : w.val ∈ core B := mem_core.mpr hwB
        have hwMem := (isCoreIdeal_iff.mp hCoreIns).2 w.val hwC x (Finset.mem_insert_self _ _) hlt
        rcases Finset.mem_insert.mp hwMem with hwEq | hwI
        · have : w = ⟨x⟩ := PatternPoset.ext hwEq
          exact (hlt.ne this).elim
        · exact (hw.2 ((mem_idealProjection_ideal hR J).mp hwI).1).elim

/-- Adding a minimal element of $P_R \setminus J$ produces a larger order ideal of $P_R$. -/
theorem isLowerSet_insert_of_mem_minimalElems {B : Finset V} {R : Pattern B}
    (hR : R.IsConsistent B) {J : Finset (PatternPoset B R hR)}
    (hJ : IsLowerSet (J : Set (PatternPoset B R hR)))
    {v : PatternPoset B R hR} (hv : v ∈ minimalElems (Finset.univ \ J)) :
    IsLowerSet ((insert v J : Finset (PatternPoset B R hR)) : Set (PatternPoset B R hR)) := by
  rw [mem_minimalElems, Finset.mem_sdiff] at hv
  intro a b hba ha
  rw [Finset.mem_coe, Finset.mem_insert] at ha ⊢
  rcases ha with rfl | haJ
  · by_cases hbJ : b ∈ J
    · exact Or.inr hbJ
    · exact Or.inl (hv.2 b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbJ⟩) hba)
  · exact Or.inr (hJ hba haJ)

/-- Transition (i) compatibility: inserting a minimal antichain element $b$ of class $c$ updates
$\Phi(J)$ by decrementing $q_c$ by $1$. -/
theorem idealProjection_insert_antichain {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) {R : Pattern B} (hR : R.IsConsistent B)
    {J : Finset (PatternPoset B R hR)}
    {b : V} (hbB : b ∈ B) (hbMin : (⟨b⟩ : PatternPoset B R hR) ∈ minimalElems (Finset.univ \ J)) :
    idealProjection hR (insert ⟨b⟩ J) =
      ⟨(idealProjection hR J).ideal,
        Function.update (idealProjection hR J).queue (deadline B R b)
          ((idealProjection hR J).queue (deadline B R b) - 1)⟩ := by
  classical
  have ⟨hbNotJ, hDbSub⟩ := (mem_minimalElems_sdiff_antichain_iff hB hR hbB).mp hbMin
  have hIdeal : (idealProjection hR (insert ⟨b⟩ J)).ideal = (idealProjection hR J).ideal := by
    ext x
    simp only [mem_idealProjection_ideal, Finset.mem_insert]
    constructor
    · rintro ⟨hEq | hxJ, hxC⟩
      · have hxb : x = b := congrArg PatternPoset.val hEq
        exact ((mem_core.mp hxC) (hxb ▸ hbB)).elim
      · exact ⟨hxJ, hxC⟩
    · rintro ⟨hxJ, hxC⟩
      exact ⟨Or.inr hxJ, hxC⟩
  refine DeadlineState.ext hIdeal ?_
  dsimp only
  funext c
  rw [idealProjection_queue, hIdeal]
  by_cases hc : c = deadline B R b
  · subst hc
    rw [Function.update_self, idealProjection_queue]
    have herase :
        (B.filter fun b' => deadline B R b' = deadline B R b ∧
            lowerCore B b' ⊆ (idealProjection hR J).ideal ∧
            (⟨b'⟩ : PatternPoset B R hR) ∉ insert ⟨b⟩ J) =
        (B.filter fun b' => deadline B R b' = deadline B R b ∧
            lowerCore B b' ⊆ (idealProjection hR J).ideal ∧
            (⟨b'⟩ : PatternPoset B R hR) ∉ J).erase b := by
      ext b'
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_or,
        PatternPoset.ext_iff]
      tauto
    rw [herase, Finset.card_erase_of_mem]
    exact Finset.mem_filter.mpr ⟨hbB, rfl, hDbSub, hbNotJ⟩
  · rw [Function.update_of_ne hc, idealProjection_queue]
    congr 1
    ext b'
    simp only [Finset.mem_filter, Finset.mem_insert, not_or, PatternPoset.ext_iff]
    constructor
    · rintro ⟨hb'B, hdead, hsub, _, hb'NotJ⟩
      exact ⟨hb'B, hdead, hsub, hb'NotJ⟩
    · rintro ⟨hb'B, hdead, hsub, hb'NotJ⟩
      refine ⟨hb'B, hdead, hsub, fun hEq => hc (hdead.symm.trans (by rw [hEq])), hb'NotJ⟩

/-- Transition (ii) compatibility: inserting a minimal core element $x \in X$ updates $\Phi(J)$
by inserting $x$ into $I$ and adding $A_c(I \cup \{x\}) - A_c(I)$ to each queue $q_c$. -/
theorem idealProjection_insert_core {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) {R : Pattern B} (hR : R.IsConsistent B)
    {J : Finset (PatternPoset B R hR)} (hJ : IsLowerSet (J : Set (PatternPoset B R hR)))
    {x : V} (hxC : x ∈ core B) :
    let I := (idealProjection hR J).ideal
    let I' := insert x I
    idealProjection hR (insert ⟨x⟩ J) =
      ⟨I', fun c => (idealProjection hR J).queue c +
        releasedCount B R I' c - releasedCount B R I c⟩ := by
  classical
  intro I I'
  have hIdeal : (idealProjection hR (insert ⟨x⟩ J)).ideal = I' := by
    ext y
    simp only [I', I, mem_idealProjection_ideal, Finset.mem_insert, PatternPoset.ext_iff]
    constructor
    · rintro ⟨rfl | hyJ, hyC⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hyJ, hyC⟩
    · rintro (rfl | ⟨hyJ, hyC⟩)
      · exact ⟨Or.inl rfl, hxC⟩
      · exact ⟨Or.inr hyJ, hyC⟩
  refine DeadlineState.ext hIdeal ?_
  dsimp only
  funext c
  rw [idealProjection_queue, hIdeal, idealProjection_queue, releasedCount_eq, releasedCount_eq]
  set S₁ := B.filter fun b => deadline B R b = c ∧ lowerCore B b ⊆ I
  set S₂ := B.filter fun b => deadline B R b = c ∧ lowerCore B b ⊆ I'
  set Q₁ := B.filter fun b => deadline B R b = c ∧ lowerCore B b ⊆ I ∧
    (⟨b⟩ : PatternPoset B R hR) ∉ J
  set Q₂ := B.filter fun b => deadline B R b = c ∧ lowerCore B b ⊆ I' ∧
    (⟨b⟩ : PatternPoset B R hR) ∉ insert ⟨x⟩ J
  have hSsub : S₁ ⊆ S₂ := fun b hb => by
    simp only [S₁, S₂, Finset.mem_filter] at hb ⊢
    exact ⟨hb.1, hb.2.1, hb.2.2.trans (Finset.subset_insert x I)⟩
  have hQsplit : Q₂ = Q₁ ∪ (S₂ \ S₁) := by
    ext b
    simp only [Q₂, Q₁, S₂, S₁, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_insert, not_or, PatternPoset.ext_iff]
    constructor
    · rintro ⟨hbB, hdead, hsub', _, hbNotJ⟩
      by_cases hsub : lowerCore B b ⊆ I
      · exact Or.inl ⟨hbB, hdead, hsub, hbNotJ⟩
      · exact Or.inr ⟨⟨hbB, hdead, hsub'⟩, fun h => hsub h.2.2⟩
    · rintro (⟨hbB, hdead, hsub, hbNotJ⟩ | ⟨⟨hbB, hdead, hsub'⟩, hnot⟩)
      · have hbx : b ≠ x := fun h => (mem_core.mp hxC) (h ▸ hbB)
        exact ⟨hbB, hdead, hsub.trans (Finset.subset_insert x I), hbx, hbNotJ⟩
      · have hbx : b ≠ x := fun h => (mem_core.mp hxC) (h ▸ hbB)
        have hbNotJ : (⟨b⟩ : PatternPoset B R hR) ∉ J := by
          intro hbJ
          apply hnot
          refine ⟨hbB, hdead, fun d hd => ?_⟩
          have hdC : d ∈ core B := mem_core.mpr (mem_lowerCore.mp hd).1
          have hdb : (⟨d⟩ : PatternPoset B R hR) ≤ ⟨b⟩ :=
            Or.inr ((patternTC_to_antichain_iff hB hbB).mpr hd)
          exact (mem_idealProjection_ideal hR J).mpr ⟨hJ hdb hbJ, hdC⟩
        exact ⟨hbB, hdead, hsub', hbx, hbNotJ⟩
  have hdisj : Disjoint Q₁ (S₂ \ S₁) := by
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    simp only [Q₁, S₁, Finset.mem_sdiff, Finset.mem_filter] at hb₁ hb₂
    exact hb₂.2 ⟨hb₁.1, hb₁.2.1, hb₁.2.2.1⟩
  have hcardSdiff : (S₂ \ S₁).card = S₂.card - S₁.card := Finset.card_sdiff_of_subset hSsub
  have hle : S₁.card ≤ S₂.card := Finset.card_le_card hSsub
  rw [hQsplit, Finset.card_union_of_disjoint hdisj, hcardSdiff]
  omega

/-- Backward lumping theorem: for every order ideal $J$ of $P_R$, the total weight of all DP paths
from $\Phi(J)$ to $(X, 0)$ of length $|V \setminus J|$ equals $e(P_R[V \setminus J])$. -/
theorem pathWeightFrom_idealProjection {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) {R : Pattern B} (hR : R.IsConsistent B) :
    ∀ (m : ℕ) (J : Finset (PatternPoset B R hR)),
      IsLowerSet (J : Set (PatternPoset B R hR)) →
      (Finset.univ \ J).card = m →
      pathWeightFrom B R m (idealProjection hR J) (terminalState B) =
        numLinearExtensionsSub (Finset.univ \ J) := by
  classical
  intro m
  induction m with
  | zero =>
    intro J _ hcard
    have hempty : Finset.univ \ J = ∅ := Finset.card_eq_zero.mp hcard
    have huniv : J = Finset.univ := by
      ext v
      have := Finset.eq_empty_iff_forall_notMem.mp hempty v
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at this
      simp [this]
    subst huniv
    rw [idealProjection_univ, hempty, numLinearExtensionsSub_empty, pathWeightFrom_zero]
    simp
  | succ m ih =>
    intro J hJ hcard
    have hne : (Finset.univ \ J).Nonempty := Finset.card_pos.mp (by omega)
    rw [numLinearExtensionsSub_eq_sum_minimal hne, pathWeightFrom_succ, Fintype.sum_sum_type]
    -- Partition minimal elements of `univ \ J` into antichain elements `B` and core elements `X`.
    let minAll := minimalElems (Finset.univ \ J)
    let minB := minAll.filter fun v : PatternPoset B R hR => v.val ∈ B
    let minX := minAll.filter fun v : PatternPoset B R hR => v.val ∉ B
    have hsplit : ∑ v ∈ minAll, numLinearExtensionsSub ((Finset.univ \ J).erase v) =
        (∑ v ∈ minB, numLinearExtensionsSub ((Finset.univ \ J).erase v)) +
        (∑ v ∈ minX, numLinearExtensionsSub ((Finset.univ \ J).erase v)) := by
      exact (Finset.sum_filter_add_sum_filter_not minAll (fun v => v.val ∈ B) _).symm
    rw [hsplit]
    congr 1
    · -- Transition (i): group `minB` by deadline class `c`.
      have hgroup :
          ∑ v ∈ minB, numLinearExtensionsSub ((Finset.univ \ J).erase v) =
          ∑ c : DeadlineClass B,
            ∑ v ∈ minB.filter (fun v => deadline B R v.val = c),
              numLinearExtensionsSub ((Finset.univ \ J).erase v) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [hgroup]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [deadlineStep_inl]
      set fib := minB.filter fun v => deadline B R v.val = c
      have hfibCard : fib.card = (idealProjection hR J).queue c := by
        rw [idealProjection_queue]
        refine Finset.card_bij (fun v _ => v.val) (fun v hv => ?_)
          (fun v₁ _ v₂ _ h => PatternPoset.ext h) (fun b hb => ?_)
        · simp only [fib, minB, minAll, Finset.mem_filter] at hv
          have ⟨hbNotJ, hDb⟩ := (mem_minimalElems_sdiff_antichain_iff hB hR hv.1.2).mp hv.1.1
          exact Finset.mem_filter.mpr ⟨hv.1.2, hv.2, hDb, hbNotJ⟩
        · simp only [Finset.mem_filter] at hb
          refine ⟨⟨b⟩, ?_, rfl⟩
          simp only [fib, minB, minAll, Finset.mem_filter]
          exact ⟨⟨(mem_minimalElems_sdiff_antichain_iff hB hR hb.1).mpr ⟨hb.2.2.2, hb.2.2.1⟩,
            hb.1⟩, hb.2.1⟩
      by_cases hpos : 0 < (idealProjection hR J).queue c
      · rw [ite_eq_left hpos]
        dsimp only
        have hconst : ∀ v ∈ fib,
            numLinearExtensionsSub ((Finset.univ \ J).erase v) =
              pathWeightFrom B R m
                ⟨(idealProjection hR J).ideal,
                  Function.update (idealProjection hR J).queue c
                    ((idealProjection hR J).queue c - 1)⟩
                (terminalState B) := by
          intro v hv
          simp only [fib, minB, minAll, Finset.mem_filter] at hv
          have hvNotJ : v ∉ J := (Finset.mem_sdiff.mp (mem_minimalElems.mp hv.1.1).1).2
          have hEqSet : (Finset.univ \ J).erase v = Finset.univ \ insert v J := by
            ext w; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          have hcard' : (Finset.univ \ insert v J).card = m := by
            rw [← hEqSet, Finset.card_erase_of_mem
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvNotJ⟩)]
            omega
          rw [hEqSet, ← ih (insert v J) (isLowerSet_insert_of_mem_minimalElems hR hJ hv.1.1) hcard']
          have hproj := idealProjection_insert_antichain hB hR hv.1.2 hv.1.1
          rw [hv.2] at hproj
          rw [hproj]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hfibCard]
      · rw [ite_eq_right hpos]
        have hzero : fib.card = 0 := by omega
        rw [Finset.card_eq_zero.mp hzero, Finset.sum_empty]
    · -- Transition (ii): match each `x : V` with `⟨x⟩ ∈ minX`.
      have hsumX :
          ∑ v ∈ minX, numLinearExtensionsSub ((Finset.univ \ J).erase v) =
          ∑ x : V, if (⟨x⟩ : PatternPoset B R hR) ∈ minX then
            numLinearExtensionsSub ((Finset.univ \ J).erase ⟨x⟩) else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun v _ => v.val) (fun v hv => by simp [hv])
          (fun v₁ _ v₂ _ h => PatternPoset.ext h) (fun x hx => ?_) (fun _ _ => rfl)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨⟨x⟩, hx, rfl⟩
      rw [hsumX]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hcond_iff :
          (x ∈ core B ∧ x ∉ (idealProjection hR J).ideal ∧
            IsCoreIdeal B R (insert x (idealProjection hR J).ideal) ∧
            ∀ hx : x ∈ corePlus B, (idealProjection hR J).queue (some ⟨x, hx⟩) = 0) ↔
          (⟨x⟩ : PatternPoset B R hR) ∈ minX := by
        simp only [minX, minAll, Finset.mem_filter]
        constructor
        · rintro ⟨hxC, hxNotI, hIns, hq⟩
          exact ⟨(mem_minimalElems_sdiff_core_iff hB hR hJ hxC).mpr ⟨hxNotI, hIns, hq⟩,
            mem_core.mp hxC⟩
        · rintro ⟨hxMin, hxNotB⟩
          have hxC : x ∈ core B := mem_core.mpr hxNotB
          exact ⟨hxC, (mem_minimalElems_sdiff_core_iff hB hR hJ hxC).mp hxMin⟩
      by_cases hcond : x ∈ core B ∧ x ∉ (idealProjection hR J).ideal ∧
          IsCoreIdeal B R (insert x (idealProjection hR J).ideal) ∧
          ∀ hx : x ∈ corePlus B, (idealProjection hR J).queue (some ⟨x, hx⟩) = 0
      · have hxMinX : (⟨x⟩ : PatternPoset B R hR) ∈ minX := hcond_iff.mp hcond
        rw [deadlineStep_inr_of_valid hcond, ite_eq_left hxMinX]
        dsimp only
        rw [one_mul]
        have hxMin : (⟨x⟩ : PatternPoset B R hR) ∈ minimalElems (Finset.univ \ J) :=
          (Finset.mem_filter.mp hxMinX).1
        have hxNotJ : (⟨x⟩ : PatternPoset B R hR) ∉ J :=
          (Finset.mem_sdiff.mp (mem_minimalElems.mp hxMin).1).2
        have hEqSet : (Finset.univ \ J).erase ⟨x⟩ = Finset.univ \ insert ⟨x⟩ J := by
          ext w; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        have hcard' : (Finset.univ \ insert ⟨x⟩ J).card = m := by
          rw [← hEqSet, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxNotJ⟩)]
          omega
        rw [hEqSet, ← ih (insert ⟨x⟩ J) (isLowerSet_insert_of_mem_minimalElems hR hJ hxMin) hcard']
        rw [idealProjection_insert_core hB hR hJ hcond.1]
      · have hxNotMinX : (⟨x⟩ : PatternPoset B R hR) ∉ minX := fun h => hcond (hcond_iff.mpr h)
        rw [deadlineStep_inr_of_invalid hcond, ite_eq_right hxNotMinX]

/-- **Lemma 2 (`lem:deadline`, `main.tex`, lines 192–200):** for every consistent pattern $R$, the
total weight of all paths from the initial state $(\varnothing, A(\varnothing))$ to $(X, 0)$ in the
deadline dynamic program equals $e(P_R)$. -/
theorem deadlineDP_totalWeight_eq {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) {R : Pattern B} (hR : R.IsConsistent B) :
    pathWeightFrom B R (Fintype.card V) (initialState B R) (terminalState B) =
      numLinearExtensionsOf (PatternPoset B R hR) := by
  have hcard : (Finset.univ \ (∅ : Finset (PatternPoset B R hR))).card = Fintype.card V := by
    simp only [Finset.sdiff_empty, Finset.card_univ]
    exact Fintype.card_congr (patternPosetEquiv B R hR)
  have h := pathWeightFrom_idealProjection hB hR (Fintype.card V) ∅
    (by simp [IsLowerSet]) hcard
  rw [idealProjection_empty, Finset.sdiff_empty, numLinearExtensionsSub_univ] at h
  exact h

/-- **Combining Equation (5) and Lemma 2 (`main.tex`, line 202):** summing the deadline dynamic
program over all consistent patterns $R$ computes $e(P)$. -/
theorem numLinearExtensionsOf_eq_sum_deadlineDP {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) :
    let _ : Fintype { R : Pattern B // R.IsConsistent B } := Fintype.ofFinite _
    numLinearExtensionsOf V =
      ∑ R : { R : Pattern B // R.IsConsistent B },
        pathWeightFrom B R.1 (Fintype.card V) (initialState B R.1) (terminalState B) := by
  let _ : Fintype { R : Pattern B // R.IsConsistent B } := Fintype.ofFinite _
  rw [numLinearExtensionsOf_eq_sum_consistent_patterns B]
  refine Finset.sum_congr rfl fun R _ => (deadlineDP_totalWeight_eq hB R.2).symm

/-! ## Reachable layers, state invariants, and forward layered recurrence -/

/-- Set of states reachable from `initialState B R` in exactly $m$ transitions of the deadline
dynamic program. -/
noncomputable def reachableLayer (B : Finset V) (R : Pattern B) : ℕ → Finset (DeadlineState B)
  | 0 => {initialState B R}
  | m + 1 => by
    classical
    exact (reachableLayer B R m).biUnion fun s =>
      (Finset.univ : Finset (DeadlineAction B)).biUnion fun a =>
        match deadlineStep B R s a with
        | none => ∅
        | some (s', _) => {s'}

@[simp]
theorem reachableLayer_zero (B : Finset V) (R : Pattern B) :
    reachableLayer B R 0 = {initialState B R} := by rfl

theorem reachableLayer_succ (B : Finset V) (R : Pattern B) (m : ℕ) :
    reachableLayer B R (m + 1) = by
      classical
      exact (reachableLayer B R m).biUnion fun s =>
        (Finset.univ : Finset (DeadlineAction B)).biUnion fun a =>
          match deadlineStep B R s a with
          | none => ∅
          | some (s', _) => {s'} := by rfl

theorem mem_reachableLayer_succ {B : Finset V} {R : Pattern B} {m : ℕ} {t : DeadlineState B} :
    t ∈ reachableLayer B R (m + 1) ↔
      ∃ s ∈ reachableLayer B R m, ∃ a w, deadlineStep B R s a = some (t, w) := by
  classical
  rw [reachableLayer_succ]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, a, ha⟩
    cases h : deadlineStep B R s a with
    | none => simp [h] at ha
    | some p =>
      rcases p with ⟨s', w⟩
      simp only [h, Finset.mem_singleton] at ha
      subst ha
      exact ⟨s, hs, a, w, h⟩
  · rintro ⟨s, hs, a, w, h⟩
    exact ⟨s, hs, a, by simp [h]⟩

/-- All states reachable in at most $|V|$ steps of the deadline dynamic program for pattern $R$. -/
noncomputable def reachableStates (B : Finset V) (R : Pattern B) : Finset (DeadlineState B) := by
  classical
  exact (Finset.range (Fintype.card V + 1)).biUnion (reachableLayer B R)

theorem mem_reachableStates {B : Finset V} {R : Pattern B} {s : DeadlineState B} :
    s ∈ reachableStates B R ↔ ∃ m < Fintype.card V + 1, s ∈ reachableLayer B R m := by
  classical
  unfold reachableStates
  simp only [Finset.mem_biUnion, Finset.mem_range]

theorem reachableLayer_subset_reachableStates {B : Finset V} {R : Pattern B}
    {m : ℕ} (hm : m ≤ Fintype.card V) :
    reachableLayer B R m ⊆ reachableStates B R := fun _ hs =>
  mem_reachableStates.mpr ⟨m, Nat.lt_succ_of_le hm, hs⟩

/-- Every state in layer $m$ of the deadline DP for a consistent pattern $R$ is the projection
$\Phi(J)$ of an order ideal $J$ of $P_R$ of cardinality $m$. -/
theorem exists_ideal_of_mem_reachableLayer {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) {R : Pattern B} (hR : R.IsConsistent B) :
    ∀ (m : ℕ) (s : DeadlineState B), s ∈ reachableLayer B R m →
      ∃ J : Finset (PatternPoset B R hR),
        IsLowerSet (J : Set (PatternPoset B R hR)) ∧ J.card = m ∧ idealProjection hR J = s := by
  classical
  intro m
  induction m with
  | zero =>
    intro s hs
    rw [reachableLayer_zero, Finset.mem_singleton] at hs
    subst hs
    exact ⟨∅, by simp [IsLowerSet], rfl, idealProjection_empty hR⟩
  | succ m ih =>
    intro t ht
    obtain ⟨s, hs, a, w, hstep⟩ := mem_reachableLayer_succ.mp ht
    obtain ⟨J, hJ, hcardJ, rfl⟩ := ih s hs
    cases a with
    | inl c =>
      rw [deadlineStep_inl] at hstep
      split_ifs at hstep with hpos
      injection hstep with hpair
      have htEq : t = ⟨(idealProjection hR J).ideal,
          Function.update (idealProjection hR J).queue c
            ((idealProjection hR J).queue c - 1)⟩ := (Prod.mk.inj hpair).1.symm
      rw [idealProjection_queue] at hpos
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter] at hb
      obtain ⟨hbB, hdead, hDbSub, hbNotJ⟩ := hb
      have hbMin := (mem_minimalElems_sdiff_antichain_iff hB hR hbB).mpr ⟨hbNotJ, hDbSub⟩
      refine ⟨insert ⟨b⟩ J, isLowerSet_insert_of_mem_minimalElems hR hJ hbMin, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hbNotJ, hcardJ]
      · rw [idealProjection_insert_antichain hB hR hbB hbMin, hdead, ← htEq]
    | inr x =>
      obtain ⟨hcond, htEq, _⟩ := deadlineStep_inr_eq_some_iff.mp hstep
      have hxMin := (mem_minimalElems_sdiff_core_iff hB hR hJ hcond.1).mpr hcond.2
      have hxNotJ : (⟨x⟩ : PatternPoset B R hR) ∉ J :=
        (Finset.mem_sdiff.mp (mem_minimalElems.mp hxMin).1).2
      refine ⟨insert ⟨x⟩ J, isLowerSet_insert_of_mem_minimalElems hR hJ hxMin, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hxNotJ, hcardJ]
      · rw [idealProjection_insert_core hB hR hJ hcond.1, ← htEq]

/-- Key structural bounds on every reachable state $s = (I, q)$ (`main.tex`, lines 215–216):
$I \subseteq X$, $q_\infty \le M_\infty$, $q_u \le M_u$, and $u \in I \implies q_u = 0$. -/
theorem mem_reachableLayer_bounds {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) {R : Pattern B} (hR : R.IsConsistent B)
    {m : ℕ} {s : DeadlineState B} (hs : s ∈ reachableLayer B R m) :
    s.ideal ⊆ core B ∧
    s.queue none ≤ inactiveAntichainCard B ∧
    (∀ u : { u : V // u ∈ corePlus B }, s.queue (some u) ≤ patternProfile B R u.1) ∧
    (∀ u : { u : V // u ∈ corePlus B }, u.1 ∈ s.ideal → s.queue (some u) = 0) := by
  classical
  obtain ⟨J, hJ, _, rfl⟩ := exists_ideal_of_mem_reachableLayer hB hR m s hs
  refine ⟨(isCoreIdeal_idealProjection hR hJ).1, ?_, ?_, ?_⟩
  · rw [idealProjection_queue, ← card_filter_deadline_none B R]
    refine Finset.card_le_card fun b hb => ?_
    simp only [Finset.mem_filter] at hb ⊢
    exact ⟨hb.1, hb.2.1⟩
  · intro u
    rw [idealProjection_queue, ← card_filter_deadline_some B R u]
    refine Finset.card_le_card fun b hb => ?_
    simp only [Finset.mem_filter] at hb ⊢
    exact ⟨hb.1, hb.2.1⟩
  · intro u huI
    rw [idealProjection_queue, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hbB hcond
    obtain ⟨hdead, _, hbNotJ⟩ := hcond
    obtain ⟨hbAct, hch⟩ := deadline_eq_some_iff.mp hdead
    have hbu : b < u.1 := by
      have := (mem_upperCore.mp (R.mem_upper b hbAct)).2
      rwa [hch] at this
    have huJ : (⟨u.1⟩ : PatternPoset B R hR) ∈ J :=
      (mem_idealProjection_ideal hR J).mp huI |>.1
    have hle : (⟨b⟩ : PatternPoset B R hR) ≤ ⟨u.1⟩ :=
      Or.inr (patternTC_iff.mpr (Relation.TransGen.single (patternEdge_iff.mpr (Or.inl hbu))))
    exact hbNotJ (hJ hle huJ)

/-- Every enabled step of `deadlineStep` has strictly positive weight. -/
theorem deadlineStep_weight_pos {B : Finset V} {R : Pattern B} {s s' : DeadlineState B}
    {a : DeadlineAction B} {w : ℕ} (h : deadlineStep B R s a = some (s', w)) : 0 < w := by
  cases a with
  | inl c =>
    rw [deadlineStep_inl] at h
    split_ifs at h with hpos
    injection h with hpair
    have hw : w = s.queue c := (Prod.mk.inj hpair).2.symm
    omega
  | inr x =>
    obtain ⟨_, _, hw⟩ := deadlineStep_inr_eq_some_iff.mp h
    omega

/-- Set of states reachable from an arbitrary starting state `s₀` in exactly $m$ steps. -/
noncomputable def reachableFrom (B : Finset V) (R : Pattern B) :
    ℕ → DeadlineState B → Finset (DeadlineState B)
  | 0, s₀ => {s₀}
  | m + 1, s₀ => by
    classical
    exact (Finset.univ : Finset (DeadlineAction B)).biUnion fun a =>
      match deadlineStep B R s₀ a with
      | none => ∅
      | some (s₁, _) => reachableFrom B R m s₁

@[simp]
theorem reachableFrom_zero (B : Finset V) (R : Pattern B) (s₀ : DeadlineState B) :
    reachableFrom B R 0 s₀ = {s₀} := by rfl

theorem reachableFrom_succ (B : Finset V) (R : Pattern B) (m : ℕ) (s₀ : DeadlineState B) :
    reachableFrom B R (m + 1) s₀ = by
      classical
      exact (Finset.univ : Finset (DeadlineAction B)).biUnion fun a =>
        match deadlineStep B R s₀ a with
        | none => ∅
        | some (s₁, _) => reachableFrom B R m s₁ := by rfl

theorem mem_reachableFrom_succ {B : Finset V} {R : Pattern B} {m : ℕ}
    {s₀ t : DeadlineState B} :
    t ∈ reachableFrom B R (m + 1) s₀ ↔
      ∃ a s₁ w, deadlineStep B R s₀ a = some (s₁, w) ∧ t ∈ reachableFrom B R m s₁ := by
  classical
  rw [reachableFrom_succ]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha⟩
    cases h : deadlineStep B R s₀ a with
    | none => simp [h] at ha
    | some p =>
      rcases p with ⟨s₁, w⟩
      simp only [h] at ha
      exact ⟨a, s₁, w, h, ha⟩
  · rintro ⟨a, s₁, w, h, ht⟩
    exact ⟨a, by simp [h, ht]⟩

/-- A state has positive path weight from `s₀` in $m$ steps iff it lies in `reachableFrom`. -/
theorem pathWeightFrom_pos_iff_mem_reachableFrom {B : Finset V} {R : Pattern B} :
    ∀ (m : ℕ) (s₀ t : DeadlineState B),
      0 < pathWeightFrom B R m s₀ t ↔ t ∈ reachableFrom B R m s₀ := by
  classical
  intro m
  induction m with
  | zero =>
    intro s₀ t
    rw [pathWeightFrom_zero, reachableFrom_zero, Finset.mem_singleton]
    split_ifs with h
    · simp [h]
    · simp [Ne.symm h]
  | succ m ih =>
    intro s₀ t
    rw [pathWeightFrom_succ, mem_reachableFrom_succ,
      Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    constructor
    · rintro ⟨a, _, ha⟩
      cases h : deadlineStep B R s₀ a with
      | none => simp [h] at ha
      | some p =>
        rcases p with ⟨s₁, w⟩
        simp only [h] at ha
        have hpos : 0 < pathWeightFrom B R m s₁ t := Nat.pos_of_mul_pos_left ha
        exact ⟨a, s₁, w, h, (ih s₁ t).mp hpos⟩
    · rintro ⟨a, s₁, w, h, ht⟩
      refine ⟨a, Finset.mem_univ a, ?_⟩
      simp only [h]
      exact Nat.mul_pos (deadlineStep_weight_pos h) ((ih s₁ t).mpr ht)

theorem pathWeightFrom_eq_zero_of_notMem_reachableFrom {B : Finset V} {R : Pattern B}
    {m : ℕ} {s₀ t : DeadlineState B} (ht : t ∉ reachableFrom B R m s₀) :
    pathWeightFrom B R m s₀ t = 0 := by
  by_contra hne
  exact ht ((pathWeightFrom_pos_iff_mem_reachableFrom m s₀ t).mp (Nat.pos_of_ne_zero hne))

/-- Forward Chapman–Kolmogorov recurrence for `pathWeightFrom`. -/
theorem pathWeightFrom_succ_right_from {B : Finset V} {R : Pattern B} :
    ∀ (m : ℕ) (s₀ t : DeadlineState B),
      pathWeightFrom B R (m + 1) s₀ t =
        ∑ s ∈ reachableFrom B R m s₀, pathWeightFrom B R m s₀ s * transWeight B R s t := by
  classical
  intro m
  induction m with
  | zero =>
    intro s₀ t
    rw [reachableFrom_zero, Finset.sum_singleton, pathWeightFrom_zero]
    simp only [↓reduceIte, one_mul, pathWeightFrom_succ]
    unfold transWeight
    refine Finset.sum_congr rfl fun a _ => ?_
    cases deadlineStep B R s₀ a with
    | none => rfl
    | some p =>
      rcases p with ⟨s', w⟩
      dsimp only
      rw [pathWeightFrom_zero]
      split_ifs <;> simp
  | succ m ih =>
    intro s₀ t
    rw [pathWeightFrom_succ]
    have hstep : ∀ a : DeadlineAction B,
        (match deadlineStep B R s₀ a with
          | none => 0
          | some (s₁, w₁) => w₁ * pathWeightFrom B R (m + 1) s₁ t) =
        ∑ s ∈ reachableFrom B R (m + 1) s₀,
          (match deadlineStep B R s₀ a with
            | none => 0
            | some (s₁, w₁) => w₁ * pathWeightFrom B R m s₁ s) * transWeight B R s t := by
      intro a
      cases ha : deadlineStep B R s₀ a with
      | none => simp
      | some p =>
        rcases p with ⟨s₁, w₁⟩
        dsimp only
        rw [ih s₁ t, Finset.mul_sum]
        have hsub : reachableFrom B R m s₁ ⊆ reachableFrom B R (m + 1) s₀ := fun s hs =>
          mem_reachableFrom_succ.mpr ⟨a, s₁, w₁, ha, hs⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm
        · intro s _ hsNot
          rw [pathWeightFrom_eq_zero_of_notMem_reachableFrom hsNot]
          simp
    calc ∑ a : DeadlineAction B,
          (match deadlineStep B R s₀ a with
            | none => 0
            | some (s', w) => w * pathWeightFrom B R (m + 1) s' t)
        = ∑ a : DeadlineAction B, ∑ s ∈ reachableFrom B R (m + 1) s₀,
            (match deadlineStep B R s₀ a with
              | none => 0
              | some (s₁, w₁) => w₁ * pathWeightFrom B R m s₁ s) *
              transWeight B R s t := Finset.sum_congr rfl fun a _ => hstep a
      _ = ∑ s ∈ reachableFrom B R (m + 1) s₀, ∑ a : DeadlineAction B,
            (match deadlineStep B R s₀ a with
              | none => 0
              | some (s₁, w₁) => w₁ * pathWeightFrom B R m s₁ s) *
              transWeight B R s t := Finset.sum_comm
      _ = ∑ s ∈ reachableFrom B R (m + 1) s₀,
            pathWeightFrom B R (m + 1) s₀ s * transWeight B R s t := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_mul, pathWeightFrom_succ]
          rfl

/-- `reachableLayer B R m` agrees identically with `reachableFrom B R m (initialState B R)`. -/
theorem reachableLayer_eq_reachableFrom {B : Finset V} {R : Pattern B} :
    ∀ m : ℕ, reachableLayer B R m = reachableFrom B R m (initialState B R) := by
  classical
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    ext t
    rw [← pathWeightFrom_pos_iff_mem_reachableFrom, pathWeightFrom_succ_right_from,
      Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_reachableLayer_succ]
    rw [ih]
    constructor
    · rintro ⟨s, hs, a, w, ha⟩
      refine ⟨s, hs, Nat.mul_pos ?_ ?_⟩
      · exact (pathWeightFrom_pos_iff_mem_reachableFrom m _ s).mpr hs
      · rw [transWeight_eq_of_step ha]
        exact deadlineStep_weight_pos ha
    · rintro ⟨s, hs, hmul⟩
      have htwPos : 0 < transWeight B R s t := Nat.pos_of_mul_pos_left hmul
      have hex : ∃ a w, deadlineStep B R s a = some (t, w) := by
        by_contra hno
        push Not at hno
        have := transWeight_eq_zero_of_forall hno
        omega
      obtain ⟨a, w, ha⟩ := hex
      exact ⟨s, hs, a, w, ha⟩

/-- A state has positive path weight from `initialState B R` in $m$ steps iff it belongs to
`reachableLayer B R m`. -/
theorem pathWeightFrom_pos_iff_mem_reachableLayer {B : Finset V} {R : Pattern B}
    (m : ℕ) (t : DeadlineState B) :
    0 < pathWeightFrom B R m (initialState B R) t ↔ t ∈ reachableLayer B R m := by
  rw [reachableLayer_eq_reachableFrom, pathWeightFrom_pos_iff_mem_reachableFrom]

/-- **Forward layered recurrence for the deadline DP:** layer $m + 1$ weights are obtained by
summing `weight(s) * transWeight(s, t)` over layer $m$. -/
theorem pathWeightFrom_succ_right {B : Finset V} {R : Pattern B} (m : ℕ) (t : DeadlineState B) :
    pathWeightFrom B R (m + 1) (initialState B R) t =
      ∑ s ∈ reachableLayer B R m,
        pathWeightFrom B R m (initialState B R) s * transWeight B R s t := by
  rw [reachableLayer_eq_reachableFrom, pathWeightFrom_succ_right_from]

end DeadlineDP

end Papers.arxiv_2608_19505
