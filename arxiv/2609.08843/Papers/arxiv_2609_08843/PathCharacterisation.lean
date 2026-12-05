module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Pujol, "Graph-based automata",
   arXiv:2609.08843 (v1), https://arxiv.org/abs/2609.08843. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/
public import Mathlib.Computability.MyhillNerode
public import Papers.arxiv_2609_08843.BasicProperties
/-!
# Characterisation of Graph-Based Languages (Path Languages)

This module formalizes Section 3.1 ("Path languages") of `arXiv:2609.08843v1`:
- Definition 14: word downward closure `wordDownwardClosure` (`[w]↓`), state language
  `stateLanguage` (`L_q^A`), state downward closure `stateDownwardClosure` (`[L_q^A]↓`), and
  Myhill-Nerode finiteness `finite_range_stateDownwardClosure`.
- Lemma 15 (`lem:epsilon`): invariance of the accepted language and state downward closures under
  adding an ε-transition `r →_ε s` between states with equal downward closure.
- Lemma 16 (`lem:infinite_automata`): finite quotient automaton `quotientNFA A (stateEquiv A)` of a
  possibly infinite automaton recognizing a regular language.
- Theorem 17 (`thm:language-characterisation`): a language `L` over `DirArrow C` is accepted by a
  finite graph-based automaton if and only if `L` is regular, factor-closed (`IsFactorClosed`),
  and back-and-forth closed (`IsBackAndForthClosed`).
- Figure 4 (`fig:counter-example-minimality`): two non-isomorphic minimal 4-vertex symmetric
  decorated graphs `fig4LeftGraph` and `fig4RightGraph` satisfying the acceptance and forbidden
  factor constraints, and proof that no decorated graph with at most 3 vertices satisfies them.
-/
@[expose] public section
namespace Papers.arxiv_2609_08843
variable {α Q V C : Type*}

/-! ### Definition 14: Downward Closures and Myhill-Nerode Finiteness -/

/-- The downward closure `[w]↓ = {u | ∀ x, x ++ w ∈ L → x ++ u ∈ L}` of a word `w` with respect to
a language `L` (Definition 14). -/
def wordDownwardClosure (L : Language α) (w : List α) : Language α :=
  {u | ∀ x, x ++ w ∈ L → x ++ u ∈ L}

@[simp] theorem mem_wordDownwardClosure {L : Language α} {w u : List α} :
    u ∈ wordDownwardClosure L w ↔ ∀ x, x ++ w ∈ L → x ++ u ∈ L := Iff.rfl

theorem self_mem_wordDownwardClosure (L : Language α) (w : List α) :
    w ∈ wordDownwardClosure L w := fun _ h ↦ h

theorem wordDownwardClosure_subset_of_mem {L : Language α} {u w : List α}
    (h : u ∈ wordDownwardClosure L w) :
    wordDownwardClosure L u ≤ wordDownwardClosure L w :=
  fun _ hv x hxw ↦ hv x (h x hxw)

/-- The language `L_q^A` of words accepted by an NFA `A` starting from state `q` (Definition 14).
-/
def stateLanguage (A : NFA α Q) (q : Q) : Language α :=
  {w | ∃ q' ∈ A.accept, q' ∈ A.evalFrom {q} w}

@[simp] theorem mem_stateLanguage (A : NFA α Q) (q : Q) (w : List α) :
    w ∈ stateLanguage A q ↔ ∃ q' ∈ A.accept, q' ∈ A.evalFrom {q} w := Iff.rfl

/-- The downward closure `[L_q^A]↓ = ⋃ w ∈ L_q^A, [w]↓` of the state language at `q`
(Definition 14). -/
def stateDownwardClosure (A : NFA α Q) (q : Q) : Language α :=
  {u | ∃ w ∈ stateLanguage A q, u ∈ wordDownwardClosure A.accepts w}

@[simp] theorem mem_stateDownwardClosure (A : NFA α Q) (q : Q) (u : List α) :
    u ∈ stateDownwardClosure A q ↔
      ∃ w ∈ stateLanguage A q, u ∈ wordDownwardClosure A.accepts w := Iff.rfl

theorem stateLanguage_subset_stateDownwardClosure (A : NFA α Q) (q : Q) :
    stateLanguage A q ≤ stateDownwardClosure A q :=
  fun w hw ↦ (mem_stateDownwardClosure A q w).mpr ⟨w, hw, self_mem_wordDownwardClosure A.accepts w⟩

theorem finite_range_wordDownwardClosure {L : Language α} (hReg : L.IsRegular) :
    (Set.range (wordDownwardClosure L)).Finite := by
  classical
  have : Finite (Set.range L.leftQuotient) := hReg.finite_range_leftQuotient.to_subtype
  cases nonempty_fintype (Set.range L.leftQuotient)
  let Φ : Set (Set.range L.leftQuotient) → Language α := fun S ↦ {u | ∀ K ∈ S, u ∈ K.1}
  refine (Set.finite_univ.image Φ).subset ?_
  rintro _ ⟨w, rfl⟩
  refine ⟨{K | w ∈ K.1}, Set.mem_univ _, ?_⟩
  ext u
  change (∀ K : Set.range L.leftQuotient, w ∈ K.1 → u ∈ K.1) ↔ ∀ x, x ++ w ∈ L → x ++ u ∈ L
  simp only [Subtype.forall, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    Language.mem_leftQuotient]

/-- By Myhill-Nerode, if `A.accepts` is regular, there are only finitely many possible values of
`stateDownwardClosure A q` across all states `q : Q`, even when `Q` is infinite. -/
theorem finite_range_stateDownwardClosure {A : NFA α Q} (hReg : A.accepts.IsRegular) :
    (Set.range (stateDownwardClosure A)).Finite := by
  classical
  have : Finite (Set.range (wordDownwardClosure A.accepts)) :=
    (finite_range_wordDownwardClosure hReg).to_subtype
  cases nonempty_fintype (Set.range (wordDownwardClosure A.accepts))
  let Ψ : Set (Set.range (wordDownwardClosure A.accepts)) → Language α :=
    fun S ↦ {u | ∃ K ∈ S, u ∈ K.1}
  refine (Set.finite_univ.image Ψ).subset ?_
  rintro _ ⟨q, rfl⟩
  refine ⟨{K | ∃ w ∈ stateLanguage A q, wordDownwardClosure A.accepts w = K.1}, Set.mem_univ _, ?_⟩
  ext u
  rw [mem_stateDownwardClosure]
  change (∃ K : Set.range (wordDownwardClosure A.accepts),
      (∃ w ∈ stateLanguage A q, wordDownwardClosure A.accepts w = K.1) ∧ u ∈ K.1) ↔
    ∃ w ∈ stateLanguage A q, u ∈ wordDownwardClosure A.accepts w
  exact ⟨fun ⟨_, ⟨w, hw, hK⟩, hu⟩ ↦ ⟨w, hw, hK.symm ▸ hu⟩,
    fun ⟨w, hw, hu⟩ ↦ ⟨⟨_, w, rfl⟩, ⟨w, hw, rfl⟩, hu⟩⟩

/-! ### Lemma 15: Adding Epsilon Transitions -/

theorem cons_mem_stateDownwardClosure (A : NFA α Q) {q₁ q₂ : Q} {a : α} {v : List α}
    (hstep : q₂ ∈ A.step q₁ a) (hv : v ∈ stateDownwardClosure A q₂) :
    a :: v ∈ stateDownwardClosure A q₁ := by
  obtain ⟨w, ⟨q', hq'acc, hq'eval⟩, hvw⟩ := (mem_stateDownwardClosure A q₂ v).mp hv
  refine (mem_stateDownwardClosure A q₁ (a :: v)).mpr ⟨a :: w, ⟨q', hq'acc, ?_⟩, ?_⟩
  · rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
    exact ⟨q₂, hstep, hq'eval⟩
  · intro x hxw
    simpa only [List.append_assoc, List.singleton_append] using
      hvw (x ++ [a]) (by simpa only [List.append_assoc, List.singleton_append] using hxw)

theorem mem_accepts_of_mem_stateDownwardClosure_start (A : NFA α Q) {q₀ : Q} {w : List α}
    (hq₀ : q₀ ∈ A.start) (hw : w ∈ stateDownwardClosure A q₀) :
    w ∈ A.accepts := by
  obtain ⟨v, ⟨q', hq'acc, hq'eval⟩, hwv⟩ := (mem_stateDownwardClosure A q₀ w).mp hw
  have hv : [] ++ v ∈ A.accepts := by
    rw [List.nil_append, NFA.mem_accepts, NFA.evalFrom_eq_biUnion_singleton]
    exact ⟨q', hq'acc, Set.mem_biUnion hq₀ hq'eval⟩
  simpa only [List.nil_append] using hwv [] hv

/-- Single-step ε-closure adding `s` whenever `r ∈ S` (`r →_ε s`). -/
noncomputable def epsClosure (r s : Q) (S : Set Q) : Set Q := by
  classical exact S ∪ if r ∈ S then {s} else ∅

@[simp] theorem mem_epsClosure_iff (r s : Q) (S : Set Q) (q : Q) :
    q ∈ epsClosure r s S ↔ q ∈ S ∨ (r ∈ S ∧ q = s) := by
  classical dsimp [epsClosure]; split_ifs with hr <;> simp [hr, or_comm]

theorem self_subset_epsClosure (r s : Q) (S : Set Q) : S ⊆ epsClosure r s S :=
  Set.subset_union_left

/-- The NFA `A'` obtained from `A` by adding the ε-transition `r →_ε s` (Lemma 15). -/
noncomputable def addEpsilon (A : NFA α Q) (r s : Q) : NFA α Q where
  start := epsClosure r s A.start
  step q a := epsClosure r s (⋃ q' ∈ epsClosure r s {q}, A.step q' a)
  accept := {q | (epsClosure r s {q} ∩ A.accept).Nonempty}

private theorem stateDownwardClosure_eq_of_mem_epsClosure_singleton {A : NFA α Q} {r s q q' : Q}
    (hEq : stateDownwardClosure A r = stateDownwardClosure A s)
    (hq' : q' ∈ epsClosure r s {q}) :
    stateDownwardClosure A q' = stateDownwardClosure A q := by
  rcases (mem_epsClosure_iff r s {q} q').mp hq' with rfl | ⟨rfl, rfl⟩ <;> [rfl; exact hEq.symm]

private theorem evalFrom_sub_of_step_le {A B : NFA α Q} (hstart : A.start ⊆ B.start)
    (hstep : ∀ q a, A.step q a ⊆ B.step q a) (hacc : A.accept ⊆ B.accept) :
    (∀ q w, A.evalFrom {q} w ⊆ B.evalFrom {q} w) ∧
      (∀ q, stateLanguage A q ≤ stateLanguage B q) ∧ A.accepts ≤ B.accepts := by
  have heval (q : Q) (w : List α) : A.evalFrom {q} w ⊆ B.evalFrom {q} w := by
    induction w generalizing q with
    | nil => simp
    | cons a w ih =>
      intro q' hq'
      rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists] at hq' ⊢
      obtain ⟨q₁, hq₁, hq'⟩ := hq'
      exact ⟨q₁, hstep q a hq₁, ih q₁ hq'⟩
  refine ⟨heval, fun q w ⟨q', hq'acc, hq'⟩ ↦ ⟨q', hacc hq'acc, heval q w hq'⟩, fun w hw ↦ ?_⟩
  change w ∈ A.accepts at hw; change w ∈ B.accepts
  rw [NFA.mem_accepts, NFA.evalFrom_eq_biUnion_singleton] at hw ⊢
  obtain ⟨q', hq'acc, hq'⟩ := hw
  obtain ⟨q₀, hq₀, hq₀'⟩ := Set.mem_iUnion₂.mp hq'
  exact ⟨q', hacc hq'acc, Set.mem_biUnion (hstart hq₀) (heval q₀ w hq₀')⟩

private theorem addEpsilon_evalFrom_mem_stateDownwardClosure {A : NFA α Q} {r s : Q}
    (hEq : stateDownwardClosure A r = stateDownwardClosure A s) :
    ∀ (w : List α) {q₁ q₂ : Q} {v : List α},
      q₂ ∈ (addEpsilon A r s).evalFrom {q₁} w →
      v ∈ stateDownwardClosure A q₂ → w ++ v ∈ stateDownwardClosure A q₁
  | [], _, _, _, hq, hv => by
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at hq; subst hq; simpa using hv
  | a :: w, q₁, q₂, v, hq, hv => by
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists] at hq
    obtain ⟨q₃, hstep, hwalk⟩ := hq
    have hwv := addEpsilon_evalFrom_mem_stateDownwardClosure hEq w hwalk hv
    have hstep' : ∃ q₁' ∈ epsClosure r s {q₁}, ∃ q₃' ∈ A.step q₁' a,
        stateDownwardClosure A q₃ = stateDownwardClosure A q₃' := by
      rcases (mem_epsClosure_iff r s _ q₃).mp hstep with h | ⟨hr, rfl⟩
      · obtain ⟨q₁', hq₁', hq₃⟩ := Set.mem_iUnion₂.mp h; exact ⟨q₁', hq₁', q₃, hq₃, rfl⟩
      · obtain ⟨q₁', hq₁', hhr⟩ := Set.mem_iUnion₂.mp hr; exact ⟨q₁', hq₁', r, hhr, hEq.symm⟩
    obtain ⟨q₁', hq₁', q₃', hq₃', hEq₃⟩ := hstep'
    rw [hEq₃] at hwv
    have hcons := cons_mem_stateDownwardClosure A hq₃' hwv
    rwa [stateDownwardClosure_eq_of_mem_epsClosure_singleton hEq hq₁'] at hcons

private theorem stateLanguage_addEpsilon_subset_stateDownwardClosure {A : NFA α Q} {r s : Q}
    (hEq : stateDownwardClosure A r = stateDownwardClosure A s) (q : Q) :
    stateLanguage (addEpsilon A r s) q ≤ stateDownwardClosure A q := by
  intro w ⟨q', ⟨q_a, hq_a_eps, hq_a_acc⟩, hwalk⟩
  have hnil : [] ∈ stateDownwardClosure A q' := by
    rw [← stateDownwardClosure_eq_of_mem_epsClosure_singleton hEq hq_a_eps]
    exact stateLanguage_subset_stateDownwardClosure A q_a ⟨q_a, hq_a_acc, by simp⟩
  change w ∈ stateDownwardClosure A q
  simpa only [List.append_nil] using
    addEpsilon_evalFrom_mem_stateDownwardClosure hEq w hwalk hnil

/-- **Lemma 15 (`lem:epsilon`, part 1)**: Adding an ε-transition `r →_ε s` between two states with
`[L_r]↓ = [L_s]↓` preserves the accepted language `L(A') = L(A)`. -/
theorem addEpsilon_accepts_eq {A : NFA α Q} {r s : Q}
    (hEq : stateDownwardClosure A r = stateDownwardClosure A s) :
    (addEpsilon A r s).accepts = A.accepts := by
  have hsub := evalFrom_sub_of_step_le (B := addEpsilon A r s)
    (self_subset_epsClosure r s A.start)
    (fun q a q' hq' ↦ self_subset_epsClosure r s _ (Set.mem_biUnion
      (self_subset_epsClosure r s {q} (Set.mem_singleton q)) hq'))
    (fun q hq ↦ ⟨q, self_subset_epsClosure r s {q} (Set.mem_singleton q), hq⟩)
  refine le_antisymm (fun w hw ↦ ?_) hsub.2.2
  change w ∈ (addEpsilon A r s).accepts at hw
  rw [NFA.mem_accepts, NFA.evalFrom_eq_biUnion_singleton] at hw
  obtain ⟨q', hq'acc, hq'⟩ := hw
  obtain ⟨q₀, hq₀, hwalk⟩ := Set.mem_iUnion₂.mp hq'
  have hw₀ := stateLanguage_addEpsilon_subset_stateDownwardClosure hEq q₀ ⟨q', hq'acc, hwalk⟩
  rcases (mem_epsClosure_iff r s A.start q₀).mp hq₀ with hq₀A | ⟨hrA, rfl⟩
  · exact mem_accepts_of_mem_stateDownwardClosure_start A hq₀A hw₀
  · rw [← hEq] at hw₀; exact mem_accepts_of_mem_stateDownwardClosure_start A hrA hw₀

/-- **Lemma 15 (`lem:epsilon`, part 2)**: Adding an ε-transition `r →_ε s` between two states with
`[L_r]↓ = [L_s]↓` leaves every state downward closure `[L_q]↓` unchanged. -/
theorem stateDownwardClosure_addEpsilon_eq {A : NFA α Q} {r s : Q}
    (hEq : stateDownwardClosure A r = stateDownwardClosure A s) (q : Q) :
    stateDownwardClosure (addEpsilon A r s) q = stateDownwardClosure A q := by
  have hsub := evalFrom_sub_of_step_le (B := addEpsilon A r s)
    (self_subset_epsClosure r s A.start)
    (fun q a q' hq' ↦ self_subset_epsClosure r s _ (Set.mem_biUnion
      (self_subset_epsClosure r s {q} (Set.mem_singleton q)) hq'))
    (fun q hq ↦ ⟨q, self_subset_epsClosure r s {q} (Set.mem_singleton q), hq⟩)
  have hacc : (addEpsilon A r s).accepts = A.accepts := addEpsilon_accepts_eq hEq
  refine le_antisymm (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · obtain ⟨w, hw, huw⟩ := (mem_stateDownwardClosure (addEpsilon A r s) q u).mp hu
    rw [hacc] at huw
    obtain ⟨w₀, hw₀, hww₀⟩ := (mem_stateDownwardClosure A q w).mp
      (stateLanguage_addEpsilon_subset_stateDownwardClosure hEq q hw)
    exact (mem_stateDownwardClosure A q u).mpr
      ⟨w₀, hw₀, wordDownwardClosure_subset_of_mem hww₀ huw⟩
  · obtain ⟨w, hw, huw⟩ := (mem_stateDownwardClosure A q u).mp hu
    exact (mem_stateDownwardClosure (addEpsilon A r s) q u).mpr
      ⟨w, hsub.2.1 q hw, hacc.symm ▸ huw⟩

/-! ### Lemma 16: Quotient of Infinite Automata -/

/-- Quotient NFA obtained by identifying states of `A` along a relation `r : Q → Q → Prop`. -/
def quotientNFA (A : NFA α Q) (r : Q → Q → Prop) : NFA α (Quot r) where
  start := Quot.mk r '' A.start
  step x a := {y | ∃ q₁ q₂, Quot.mk r q₁ = x ∧ Quot.mk r q₂ = y ∧ q₂ ∈ A.step q₁ a}
  accept := Quot.mk r '' A.accept

private theorem stateDownwardClosure_eq_of_quot_mk_eq {A : NFA α Q} {r : Q → Q → Prop}
    (hr : ∀ q₁ q₂, r q₁ q₂ → stateDownwardClosure A q₁ = stateDownwardClosure A q₂)
    {q₁ q₂ : Q} (h : Quot.mk r q₁ = Quot.mk r q₂) :
    stateDownwardClosure A q₁ = stateDownwardClosure A q₂ :=
  congrArg (Quot.lift (stateDownwardClosure A) hr) h

private theorem quotientNFA_evalFrom_mem_stateDownwardClosure {A : NFA α Q} {r : Q → Q → Prop}
    (hr : ∀ q₁ q₂, r q₁ q₂ → stateDownwardClosure A q₁ = stateDownwardClosure A q₂) :
    ∀ (w : List α) {q₁ q₂ : Q} {v : List α},
      Quot.mk r q₂ ∈ (quotientNFA A r).evalFrom {Quot.mk r q₁} w →
      v ∈ stateDownwardClosure A q₂ → w ++ v ∈ stateDownwardClosure A q₁
  | [], _, _, _, hq, hv => by
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at hq
    rw [stateDownwardClosure_eq_of_quot_mk_eq hr hq.symm]; simpa using hv
  | a :: w, q₁, q₂, v, hq, hv => by
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists] at hq
    obtain ⟨x, ⟨q₁', q₃', hq₁', hx, hstep⟩, hwalk⟩ := hq; subst hx
    have hwv := quotientNFA_evalFrom_mem_stateDownwardClosure hr w hwalk hv
    rw [← stateDownwardClosure_eq_of_quot_mk_eq hr hq₁']
    exact cons_mem_stateDownwardClosure A hstep hwv

private theorem mk_mem_quotientNFA_evalFrom {A : NFA α Q} (r : Q → Q → Prop) :
    ∀ (w : List α) {q₁ q₂ : Q},
      q₂ ∈ A.evalFrom {q₁} w → Quot.mk r q₂ ∈ (quotientNFA A r).evalFrom {Quot.mk r q₁} w
  | [], _, _, h => by simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at h ⊢; rw [h]
  | a :: w, q₁, q₂, h => by
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists] at h ⊢
    obtain ⟨q₃, hstep, hwalk⟩ := h
    exact ⟨Quot.mk r q₃, ⟨q₁, q₃, rfl, rfl, hstep⟩, mk_mem_quotientNFA_evalFrom r w hwalk⟩

/-- Identifying states of `A` along any relation `r` that respects `stateDownwardClosure A`
preserves the accepted language. -/
theorem quotientNFA_accepts_eq {A : NFA α Q} {r : Q → Q → Prop}
    (hr : ∀ q₁ q₂, r q₁ q₂ → stateDownwardClosure A q₁ = stateDownwardClosure A q₂) :
    (quotientNFA A r).accepts = A.accepts := by
  refine le_antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · change w ∈ (quotientNFA A r).accepts at hw
    rw [NFA.mem_accepts, NFA.evalFrom_eq_biUnion_singleton] at hw
    obtain ⟨_, ⟨q_a, hq_a, rfl⟩, hwalk⟩ := hw
    obtain ⟨_, ⟨⟨q₀, hq₀, rfl⟩, hwalk₀⟩⟩ := Set.mem_iUnion₂.mp hwalk
    have hnil : [] ∈ stateDownwardClosure A q_a :=
      stateLanguage_subset_stateDownwardClosure A q_a ⟨q_a, hq_a, by simp⟩
    have hw₀ : w ∈ stateDownwardClosure A q₀ := by
      simpa only [List.append_nil] using
        quotientNFA_evalFrom_mem_stateDownwardClosure hr w hwalk₀ hnil
    exact mem_accepts_of_mem_stateDownwardClosure_start A hq₀ hw₀
  · change w ∈ A.accepts at hw; change w ∈ (quotientNFA A r).accepts
    rw [NFA.mem_accepts, NFA.evalFrom_eq_biUnion_singleton] at hw ⊢
    obtain ⟨q_a, hq_a, hwalk⟩ := hw
    obtain ⟨q₀, hq₀, hwalk₀⟩ := Set.mem_iUnion₂.mp hwalk
    exact ⟨Quot.mk r q_a, ⟨q_a, hq_a, rfl⟩,
      Set.mem_biUnion ⟨q₀, hq₀, rfl⟩ (mk_mem_quotientNFA_evalFrom r w hwalk₀)⟩

/-- State equivalence relation identifying states with equal downward closure
`[L_{q₁}]↓ = [L_{q₂}]↓` (Lemma 16). -/
def stateEquiv (A : NFA α Q) (q₁ q₂ : Q) : Prop :=
  stateDownwardClosure A q₁ = stateDownwardClosure A q₂

/-- **Lemma 16 (`lem:infinite_automata`, finiteness)**: If `A` accepts a regular language, the
quotient state type `Quot (stateEquiv A)` is finite. -/
theorem finite_quotient_stateEquiv {A : NFA α Q} (hReg : A.accepts.IsRegular) :
    Finite (Quot (stateEquiv A)) := by
  have : Finite (Set.range (stateDownwardClosure A)) :=
    (finite_range_stateDownwardClosure hReg).to_subtype
  let f : Quot (stateEquiv A) → Set.range (stateDownwardClosure A) :=
    Quot.lift (fun q ↦ ⟨stateDownwardClosure A q, q, rfl⟩) (fun _ _ h ↦ Subtype.ext h)
  refine Finite.of_injective f ?_
  rintro ⟨q₁⟩ ⟨q₂⟩ h
  exact Quot.sound (congrArg Subtype.val h)

/-- **Lemma 16 (`lem:infinite_automata`, language equality)**: Merging states of `A` by
`stateEquiv A` preserves `A.accepts`. -/
theorem quotientNFA_stateEquiv_accepts (A : NFA α Q) :
    (quotientNFA A (stateEquiv A)).accepts = A.accepts :=
  quotientNFA_accepts_eq (fun _ _ h ↦ h)

namespace DecoratedGraph

theorem quotient_toNFA_eq (G : DecoratedGraph V C) (r : V → V → Prop) :
    (G.quotient r).toNFA = quotientNFA G.toNFA r := by
  have hstep : (G.quotient r).toNFA.step = (quotientNFA G.toNFA r).step := by
    ext x a y
    cases a with
    | fwd c => rfl
    | bwd c =>
      exact ⟨fun ⟨u, v, hu, hv, hadj⟩ ↦ ⟨v, u, hv, hu, hadj⟩,
        fun ⟨u, v, hu, hv, hadj⟩ ↦ ⟨v, u, hv, hu, hadj⟩⟩
  have huniv : (Set.univ : Set (Quot r)) = Quot.mk r '' Set.univ := by
    ext x; simp only [Set.mem_univ, Set.image_univ, Set.mem_range, true_iff]
    exact Quot.exists_rep x
  change NFA.mk (G.quotient r).toNFA.step Set.univ Set.univ =
    NFA.mk (quotientNFA G.toNFA r).step (Quot.mk r '' Set.univ) (Quot.mk r '' Set.univ)
  rw [hstep, huniv]

/-- Specializing Lemma 16 to a decorated graph `G`: the vertex quotient
`G.quotient (stateEquiv G.toNFA)` is a decorated graph recognizing `G.language`. -/
theorem quotient_stateEquiv_language_eq (G : DecoratedGraph V C) :
    (G.quotient (stateEquiv G.toNFA)).language = G.language := by
  rw [language_def, quotient_toNFA_eq, quotientNFA_stateEquiv_accepts, ← language_def]

end DecoratedGraph

/-! ### Theorem 17: Characterisation of Graph-Based Languages -/

/-- A language `L` is stable by factor if `x ++ u ++ y ∈ L → u ∈ L` (Theorem 17). -/
def IsFactorClosed (L : Language (DirArrow C)) : Prop :=
  ∀ x u y, x ++ u ++ y ∈ L → u ∈ L

/-- A language `L` over `DirArrow C` satisfies the back-and-forth property if
`x ++ u ++ y ∈ L → x ++ u ++ wordInv u ++ u ++ y ∈ L` (Theorem 17). -/
def IsBackAndForthClosed (L : Language (DirArrow C)) : Prop :=
  ∀ x u y, x ++ u ++ y ∈ L → x ++ u ++ wordInv u ++ u ++ y ∈ L

/-- A language `L` over `DirArrow C` is a graph-based language if it is recognized by a finite
decorated graph (Theorem 17). -/
def IsGraphBasedLanguage (L : Language (DirArrow C)) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : DecoratedGraph V C), G.language = L

namespace DecoratedGraph

theorem language_isFactorClosed (G : DecoratedGraph V C) : IsFactorClosed G.language :=
  fun _ _ _ ↦ G.language_factor

theorem language_backAndForth (G : DecoratedGraph V C) : IsBackAndForthClosed G.language := by
  intro x u y h
  obtain ⟨p, q, hpq⟩ := G.mem_language_iff.mp h
  obtain ⟨s, hps, hsq⟩ := (G.mem_evalFrom_singleton_append p q (x ++ u) y).mp hpq
  obtain ⟨r, hpr, hrs⟩ := (G.mem_evalFrom_singleton_append p s x u).mp hps
  have hsr := (G.mem_evalFrom_singleton_wordInv_iff r s u).mpr hrs
  have h1 := (G.mem_evalFrom_singleton_append p r (x ++ u) (wordInv u)).mpr ⟨s, hps, hsr⟩
  have h2 := (G.mem_evalFrom_singleton_append p s (x ++ u ++ wordInv u) u).mpr ⟨r, h1, hrs⟩
  have h3 := (G.mem_evalFrom_singleton_append p q (x ++ u ++ wordInv u ++ u) y).mpr ⟨s, h2, hsq⟩
  exact G.mem_language_iff.mpr ⟨p, q, h3⟩

theorem language_isRegular [Finite V] (G : DecoratedGraph V C) : G.language.IsRegular := by
  classical
  cases nonempty_fintype V
  exact Language.isRegular_iff.mpr ⟨Set V, inferInstance, G.toNFA.toDFA, G.toNFA.toDFA_correct⟩

end DecoratedGraph

/-- Inductive closure of a word `w` under the back-and-forth operation
`x ++ u ++ y ↦ x ++ u ++ wordInv u ++ u ++ y`. -/
inductive BackAndForthGenerated (w : List (DirArrow C)) : List (DirArrow C) → Prop
  | base : BackAndForthGenerated w w
  | step {x u y : List (DirArrow C)} :
      BackAndForthGenerated w (x ++ u ++ y) →
      BackAndForthGenerated w (x ++ u ++ wordInv u ++ u ++ y)

theorem BackAndForthGenerated.mem_of_closed {L : Language (DirArrow C)}
    {w v : List (DirArrow C)} (hw : w ∈ L) (hBF : IsBackAndForthClosed L)
    (hv : BackAndForthGenerated w v) : v ∈ L := by
  induction hv with
  | base => exact hw
  | step _ ih => exact hBF _ _ _ ih

/-- Subword `w[a..b]` of `w` from index `a` to `b`. -/
def subword (w : List α) (a b : ℕ) : List α := (w.take b).drop a

private theorem take_drop_append_drop (l : List α) {a b : ℕ} (hab : a ≤ b) :
    (l.take b).drop a ++ l.drop b = l.drop a := by
  induction l generalizing a b with
  | nil => simp
  | cons _ xs ih =>
    rcases a with _ | a
    · simp
    · rcases b with _ | b <;> [omega; exact ih (Nat.le_of_succ_le_succ hab)]

theorem subword_append_subword (w : List α) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    subword w a b ++ subword w b c = subword w a c := by
  dsimp [subword]
  have htb : w.take b = (w.take c).take b := by rw [List.take_take, Nat.min_eq_left hbc]
  rw [htb, take_drop_append_drop (w.take c) hab]

@[simp] theorem subword_self (w : List α) (a : ℕ) : subword w a a = [] :=
  List.drop_eq_nil_of_le (List.length_take_le a w)

theorem subword_step (w : List α) (k : Fin w.length) :
    subword w k.1 (k.1 + 1) = [w[k]] := by
  have h1 := subword_append_subword w (Nat.zero_le k.1) (Nat.le_succ k.1)
  change w.take k.1 ++ subword w k.1 (k.1 + 1) = w.take (k.1 + 1) at h1
  rw [List.take_add_one, List.getElem?_eq_getElem k.2, Option.toList_some] at h1
  exact List.append_cancel_left h1

/-- Monotonic segment word from waypoint `a` to waypoint `b` along `w`: `w[a..b]` when `a ≤ b`
and `wordInv w[b..a]` when `b < a`. -/
def segWord (w : List (DirArrow C)) (a b : ℕ) : List (DirArrow C) :=
  if a ≤ b then subword w a b else wordInv (subword w b a)

@[simp] theorem segWord_self (w : List (DirArrow C)) (a : ℕ) : segWord w a a = [] := by
  simp [segWord]

theorem wordInv_segWord (w : List (DirArrow C)) (a b : ℕ) :
    wordInv (segWord w a b) = segWord w b a := by
  dsimp [segWord]
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp [le_of_lt hlt, not_le_of_gt hlt]
  · simp
  · simp [not_le_of_gt hgt, le_of_lt hgt]

theorem segWord_append_of_le (w : List (DirArrow C)) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    segWord w a b ++ segWord w b c = segWord w a c := by
  simp [segWord, hab, hbc, le_trans hab hbc, subword_append_subword w hab hbc]

theorem segWord_append_of_ge (w : List (DirArrow C)) {a b c : ℕ} (hcb : c ≤ b) (hba : b ≤ a) :
    segWord w a b ++ segWord w b c = segWord w a c := by
  rw [← wordInv_segWord w b a, ← wordInv_segWord w c b, ← wordInv_append,
    segWord_append_of_le w hcb hba, wordInv_segWord]

theorem segWord_append_of_collinear (w : List (DirArrow C)) {a b c : ℕ}
    (h : (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)) :
    segWord w a b ++ segWord w b c = segWord w a c :=
  h.elim (fun ⟨hab, hbc⟩ ↦ segWord_append_of_le w hab hbc)
    (fun ⟨hcb, hba⟩ ↦ segWord_append_of_ge w hcb hba)

theorem segWord_fold_four (w : List (DirArrow C)) {a b c d : ℕ}
    (h : (a ≤ c ∧ c ≤ b ∧ b ≤ d) ∨ (d ≤ b ∧ b ≤ c ∧ c ≤ a)) :
    segWord w a b ++ segWord w b c ++ segWord w c d =
      segWord w a c ++ segWord w c b ++ wordInv (segWord w c b) ++
        segWord w c b ++ segWord w b d ∧
    segWord w a d = segWord w a c ++ segWord w c b ++ segWord w b d := by
  rcases h with ⟨hac, hcb, hbd⟩ | ⟨hdb, hbc, hca⟩
  · have hab := (segWord_append_of_le w hac hcb).symm
    have hcd := (segWord_append_of_le w hcb hbd).symm
    have had : segWord w a d = segWord w a c ++ segWord w c b ++ segWord w b d := by
      rw [List.append_assoc, ← hcd, segWord_append_of_le w hac (le_trans hcb hbd)]
    rw [hab, hcd, ← wordInv_segWord w c b]; simp [List.append_assoc, had]
  · have hab := (segWord_append_of_ge w hbc hca).symm
    have hcd := (segWord_append_of_ge w hdb hbc).symm
    have had : segWord w a d = segWord w a c ++ segWord w c b ++ segWord w b d := by
      rw [List.append_assoc, ← hcd, segWord_append_of_ge w (le_trans hdb hbc) hca]
    rw [hab, hcd, ← wordInv_segWord w c b]; simp [List.append_assoc, had]

private def chainWord (w : List (DirArrow C)) : ℕ → List ℕ → List (DirArrow C)
  | _, [] => []
  | a, b :: pts => segWord w a b ++ chainWord w b pts

private abbrev segDist (a b : ℕ) : ℕ := (a - b) + (b - a)

private abbrev WaypointInv (n a b c : ℕ) : Prop :=
  ((a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)) ∨ (segDist b c ≤ segDist a b ∧ c < n)

private theorem exists_reduced_mid (w : List (DirArrow C)) :
    ∀ (mid : List ℕ) (a b : ℕ),
      b ≤ w.length → (∀ x ∈ mid, x ≤ w.length) →
      WaypointInv w.length a b (mid.headD w.length) →
      ∃ mid' : List ℕ, mid'.length ≤ mid.length ∧ (∀ x ∈ mid', x ≤ w.length) ∧
        ∀ P : List (DirArrow C),
          BackAndForthGenerated w (P ++ chainWord w a (mid' ++ [w.length])) →
          BackAndForthGenerated w (P ++ chainWord w a (b :: mid ++ [w.length]))
  | [], a, b, _, _, hInv => by
    have hcol : (a ≤ b ∧ b ≤ w.length) ∨ (w.length ≤ b ∧ b ≤ a) :=
      hInv.elim id (fun ⟨_, hlt⟩ ↦ False.elim (lt_irrefl _ hlt))
    refine ⟨[], le_rfl, fun _ h ↦ False.elim (List.not_mem_nil h), fun P hP ↦ ?_⟩
    simpa [chainWord, ← List.append_assoc, segWord_append_of_collinear w hcol] using hP
  | c :: rest, a, b, hb, hmid, hInv => by
    have hc : c ≤ w.length := hmid c List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ≤ w.length := fun x hx ↦ hmid x (List.mem_cons_of_mem c hx)
    by_cases hcol1 : (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)
    · refine ⟨c :: rest, le_rfl, hmid, fun P hP ↦ ?_⟩
      simpa [chainWord, ← List.append_assoc, segWord_append_of_collinear w hcol1] using hP
    · have hInv' : segDist b c ≤ segDist a b ∧ c < w.length :=
        hInv.elim (fun h ↦ False.elim (hcol1 h)) id
      rcases rest with _ | ⟨d, rest₀⟩
      · by_cases hcol2 : (b ≤ c ∧ c ≤ w.length) ∨ (w.length ≤ c ∧ c ≤ b)
        · refine ⟨[b], le_rfl, by simp [hb], fun P hP ↦ ?_⟩
          simpa [chainWord, List.append_assoc, segWord_append_of_collinear w hcol2] using hP
        · have hfold : (a ≤ c ∧ c ≤ b ∧ b ≤ w.length) ∨ (w.length ≤ b ∧ b ≤ c ∧ c ≤ a) := by
            dsimp [segDist] at hInv'; omega
          obtain ⟨h1, h2⟩ := segWord_fold_four w hfold
          refine ⟨[], Nat.zero_le _, fun _ h ↦ False.elim (List.not_mem_nil h), fun P hP ↦ ?_⟩
          dsimp [chainWord] at hP ⊢
          rw [List.append_nil] at hP ⊢
          rw [← List.append_assoc (segWord w a b), h1]
          rw [h2] at hP
          have hstep := BackAndForthGenerated.step
            (x := P ++ segWord w a c) (u := segWord w c b) (y := segWord w b w.length)
            (by simpa [List.append_assoc] using hP)
          simpa [List.append_assoc] using hstep
      · by_cases hcol2 : (b ≤ c ∧ c ≤ d) ∨ (d ≤ c ∧ c ≤ b)
        · refine ⟨b :: d :: rest₀, le_rfl, fun x hx ↦ ?_, fun P hP ↦ ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx' <;> [exact hb; exact hrest x hx']
          · dsimp [chainWord] at hP ⊢
            rw [← List.append_assoc (segWord w b c), segWord_append_of_collinear w hcol2]
            exact hP
        · by_cases hle : segDist b c ≤ segDist c d
          · have hfold : (a ≤ c ∧ c ≤ b ∧ b ≤ d) ∨ (d ≤ b ∧ b ≤ c ∧ c ≤ a) := by
              dsimp [segDist] at hInv' hle; omega
            obtain ⟨h1, h2⟩ := segWord_fold_four w hfold
            refine ⟨d :: rest₀, by simp, hrest, fun P hP ↦ ?_⟩
            dsimp [chainWord] at hP ⊢
            rw [← List.append_assoc (segWord w a b), ← List.append_assoc (segWord w a b ++ _), h1]
            rw [h2] at hP
            have hstep := BackAndForthGenerated.step
              (x := P ++ segWord w a c) (u := segWord w c b)
              (y := segWord w b d ++ chainWord w d (rest₀ ++ [w.length]))
              (by simpa [List.append_assoc] using hP)
            simpa [List.append_assoc] using hstep
          · have hd : d ≤ w.length := hrest d List.mem_cons_self
            have hInvNext : WaypointInv w.length b c ((d :: rest₀).headD w.length) := by
              change WaypointInv w.length b c d; dsimp [WaypointInv, segDist] at hle ⊢; omega
            obtain ⟨mid', hlen', hmid', hBF'⟩ :=
              exists_reduced_mid w (d :: rest₀) b c hc hrest hInvNext
            refine ⟨b :: mid', Nat.succ_le_succ hlen', fun x hx ↦ ?_, fun P hP ↦ ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx' <;> [exact hb; exact hmid' x hx']
            · dsimp [chainWord] at hP ⊢
              rw [← List.append_assoc] at hP ⊢
              exact hBF' (P ++ segWord w a b) hP

private theorem chainWord_mem_backAndForthGenerated (w : List (DirArrow C)) :
    ∀ (pts : List ℕ), (∀ x ∈ pts, x ≤ w.length) →
      BackAndForthGenerated w (chainWord w 0 (pts ++ [w.length])) := by
  intro pts
  suffices ∀ n (pts : List ℕ), pts.length = n → (∀ x ∈ pts, x ≤ w.length) →
      BackAndForthGenerated w (chainWord w 0 (pts ++ [w.length])) from
    this pts.length pts rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pts hlen hpts
    rcases pts with _ | ⟨b, mid⟩
    · have hw : chainWord w 0 [w.length] = w := by simp [chainWord, segWord, subword]
      rw [List.nil_append, hw]; exact BackAndForthGenerated.base
    · have hb : b ≤ w.length := hpts b List.mem_cons_self
      have hmid : ∀ x ∈ mid, x ≤ w.length := fun x hx ↦ hpts x (List.mem_cons_of_mem b hx)
      have hhd : mid.headD w.length ≤ w.length := by
        cases mid with | nil => exact le_rfl | cons c _ => exact hmid c List.mem_cons_self
      have hInv : WaypointInv w.length 0 b (mid.headD w.length) := by
        dsimp [WaypointInv, segDist]; omega
      obtain ⟨mid', hlen', hmid', hBF'⟩ := exists_reduced_mid w mid 0 b hb hmid hInv
      have hlt : mid'.length < n := by
        rw [← hlen, List.length_cons]; exact Nat.lt_succ_of_le hlen'
      simpa using hBF' [] (by simpa using ih mid'.length hlt mid' rfl hmid')

private theorem segWord_eq_singleton_of_mem_pathGraph_step (w : List (DirArrow C))
    {i j : Fin (w.length + 1)} {a : DirArrow C}
    (h : j ∈ (pathGraph w).toNFA.step i a) : segWord w i.1 j.1 = [a] := by
  rcases (mem_pathGraph_toNFA_step_iff w i j a).mp h with
    ⟨k, hi, hj, rfl⟩ | ⟨k, hj, hi, rfl⟩
  · rw [hi, hj]; simp [segWord, Nat.le_succ k.1, subword_step]
  · rw [hi, hj]; simp [segWord, Nat.not_succ_le_self k.1, subword_step]

private theorem exists_chainWord_of_mem_pathGraph_evalFrom (w : List (DirArrow C)) :
    ∀ (u : List (DirArrow C)) {i j : Fin (w.length + 1)},
      j ∈ (pathGraph w).toNFA.evalFrom {i} u →
      ∃ pts : List ℕ, (∀ x ∈ pts, x ≤ w.length) ∧
        u ++ w.drop j.1 = chainWord w i.1 (pts ++ [w.length])
  | [], i, j, h => by
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at h; rcases h with rfl
    refine ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), ?_⟩
    have hle : j.1 ≤ w.length := Nat.le_of_lt_succ j.2
    simp [chainWord, segWord, hle, subword]
  | a :: u, i, j, h => by
    obtain ⟨m, hstep, hwalk⟩ := ((pathGraph w).mem_evalFrom_singleton_cons i j a u).mp h
    obtain ⟨pts, hpts, heq⟩ := exists_chainWord_of_mem_pathGraph_evalFrom w u hwalk
    refine ⟨m.1 :: pts, fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx' <;>
        [exact Nat.le_of_lt_succ m.2; exact hpts x hx']
    · dsimp [chainWord]
      rw [heq, ← List.singleton_append, ← segWord_eq_singleton_of_mem_pathGraph_step w hstep]

/-- Every walk `u` from `i` to `j` in `pathGraph w` extends to a word
`w.take i.1 ++ u ++ w.drop j.1` generated from `w` by the back-and-forth operation. -/
theorem walk_ext_mem_backAndForthGenerated (w : List (DirArrow C))
    {i j : Fin (w.length + 1)} {u : List (DirArrow C)}
    (h : j ∈ (pathGraph w).toNFA.evalFrom {i} u) :
    BackAndForthGenerated w (w.take i.1 ++ u ++ w.drop j.1) := by
  obtain ⟨pts, hpts, heq⟩ := exists_chainWord_of_mem_pathGraph_evalFrom w u h
  have hi : i.1 ≤ w.length := Nat.le_of_lt_succ i.2
  have hseg0 : segWord w 0 i.1 = w.take i.1 := by simp [segWord, subword]
  have hchain : w.take i.1 ++ u ++ w.drop j.1 =
      chainWord w 0 ((i.1 :: pts) ++ [w.length]) := by
    rw [List.append_assoc, heq, ← hseg0]; rfl
  rw [hchain]
  refine chainWord_mem_backAndForthGenerated w (i.1 :: pts) (fun x hx ↦ ?_)
  rcases List.mem_cons.mp hx with rfl | hx' <;> [exact hi; exact hpts x hx']

/-- If `w ∈ L` and `L` is factor-closed and back-and-forth closed, then
`(pathGraph w).language ≤ L`. -/
theorem pathGraph_language_le_of_closed {L : Language (DirArrow C)} {w : List (DirArrow C)}
    (hw : w ∈ L) (hF : IsFactorClosed L) (hBF : IsBackAndForthClosed L) :
    (pathGraph w).language ≤ L := by
  intro u hu
  obtain ⟨i, j, hij⟩ := (pathGraph w).mem_language_iff.mp hu
  exact hF (w.take i.1) u (w.drop j.1)
    ((walk_ext_mem_backAndForthGenerated w hij).mem_of_closed hw hBF)

/-- Indexed disjoint union `⨆ i, G i` of a family of decorated graphs. -/
def sigmaGraph {ι : Type*} {W : ι → Type*} (G : ∀ i, DecoratedGraph (W i) C) :
    DecoratedGraph (Σ i, W i) C where
  adj x y c := ∃ h : x.1 = y.1, (G x.1).adj x.2 (h ▸ y.2) c

/-- Canonical inclusion of the `i`-th component into `sigmaGraph G`. -/
def sigmaInHom {ι : Type*} {W : ι → Type*} (G : ∀ i, DecoratedGraph (W i) C) (i : ι) :
    G i →dg sigmaGraph G where
  toFun v := ⟨i, v⟩
  map_adj' h := ⟨rfl, h⟩

private theorem mem_evalFrom_sigmaGraph {ι : Type*} {W : ι → Type*}
    (G : ∀ i, DecoratedGraph (W i) C) {i j : ι} {u : W i} {v : W j}
    {w : List (DirArrow C)}
    (h : (⟨j, v⟩ : Σ k, W k) ∈ (sigmaGraph G).toNFA.evalFrom {⟨i, u⟩} w) :
    ∃ hij : i = j, hij ▸ v ∈ (G i).toNFA.evalFrom {u} w := by
  induction w generalizing i u with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, hv⟩; exact ⟨rfl, by simpa using eq_of_heq hv⟩
  | cons a w ih =>
    obtain ⟨⟨k, x⟩, hstep, hwalk⟩ :=
      ((sigmaGraph G).mem_evalFrom_singleton_cons ⟨i, u⟩ ⟨j, v⟩ a w).mp h
    have hstep' : ∃ hik : i = k, hik ▸ x ∈ (G i).toNFA.step u a := by
      cases a with
      | fwd c => exact hstep
      | bwd c =>
        change ∃ hki : k = i, (G k).adj x (hki ▸ u) c at hstep
        rcases hstep with ⟨rfl, hkx⟩; exact ⟨rfl, hkx⟩
    obtain ⟨rfl, hux⟩ := hstep'
    obtain ⟨rfl, hxv⟩ := ih hwalk
    exact ⟨rfl, ((G i).mem_evalFrom_singleton_cons u v a w).mpr ⟨x, hux, hxv⟩⟩

@[simp] theorem mem_language_sigmaGraph {ι : Type*} {W : ι → Type*}
    (G : ∀ i, DecoratedGraph (W i) C) (w : List (DirArrow C)) :
    w ∈ (sigmaGraph G).language ↔ ∃ i : ι, w ∈ (G i).language := by
  refine ⟨fun hw ↦ ?_, fun ⟨i, hw⟩ ↦ (sigmaInHom G i).language_subset hw⟩
  obtain ⟨⟨i, u⟩, ⟨j, v⟩, huv⟩ := (sigmaGraph G).mem_language_iff.mp hw
  obtain ⟨rfl, huv'⟩ := mem_evalFrom_sigmaGraph G huv
  exact ⟨i, (G i).mem_language_iff.mpr ⟨u, v, huv'⟩⟩

/-- **Theorem 17 (`thm:language-characterisation`)**: A language `L` over `DirArrow C` is the
language of a finite graph-based automaton if and only if `L` is regular, stable by factor, and
satisfies the back-and-forth property. -/
theorem isGraphBasedLanguage_iff {L : Language (DirArrow C)} :
    IsGraphBasedLanguage L ↔
      L.IsRegular ∧ IsFactorClosed L ∧ IsBackAndForthClosed L := by
  refine ⟨?_, ?_⟩
  · rintro ⟨V, _, G, rfl⟩
    exact ⟨G.language_isRegular, G.language_isFactorClosed, G.language_backAndForth⟩
  · rintro ⟨hReg, hF, hBF⟩
    let Ginf := sigmaGraph (fun w : {u // u ∈ L} ↦ pathGraph w.1)
    have hL : Ginf.language = L := by
      ext u; rw [mem_language_sigmaGraph]
      exact ⟨fun ⟨⟨w, hw⟩, hu⟩ ↦ pathGraph_language_le_of_closed hw hF hBF hu,
        fun hu ↦ ⟨⟨u, hu⟩, mem_pathGraph_language_self u⟩⟩
    let H := Ginf.quotient (stateEquiv Ginf.toNFA)
    have hHL : H.language = L := Ginf.quotient_stateEquiv_language_eq.trans hL
    have : Finite (Quot (stateEquiv Ginf.toNFA)) :=
      finite_quotient_stateEquiv (by rwa [← Ginf.language_def, hL])
    classical
    cases nonempty_fintype (Quot (stateEquiv Ginf.toNFA))
    let e := Fintype.equivFin (Quot (stateEquiv Ginf.toNFA))
    let H₀ : DecoratedGraph (Fin (Fintype.card (Quot (stateEquiv Ginf.toNFA)))) C :=
      { adj := fun u v c ↦ H.adj (e.symm u) (e.symm v) c }
    let iso : H ≃dg H₀ := { toEquiv := e, map_adj_iff' := by simp [H₀] }
    exact ⟨Fin (Fintype.card (Quot (stateEquiv Ginf.toNFA))), inferInstance, H₀,
      iso.symm.language_eq.trans hHL⟩

/-! ### Figure 4: Non-Unique Minimal Graph-Based Automata -/

/-- The 6-color alphabet `{$, #, a, b, c, d}` of Figure 4 (`fig:counter-example-minimality`). -/
inductive Fig4Color : Type
  | dollar | hash | a | b | c | d
  deriving DecidableEq, Repr

instance instFintypeFig4Color : Fintype Fig4Color where
  elems := {.dollar, .hash, .a, .b, .c, .d}
  complete col := by cases col <;> decide

/-- Boolean adjacency table of the left 4-vertex graph in Figure 4
(`counter-example-minimality.tikz`). -/
def fig4LeftAdjBool (u v : Fin 4) (col : Fig4Color) : Bool :=
  match u, v, col with
  | 0, 0, .dollar | 0, 0, .a | 0, 0, .b => true
  | 1, 1, .a | 1, 1, .b | 1, 1, .c | 1, 1, .d => true
  | 2, 2, .a | 2, 2, .b | 2, 2, .c | 2, 2, .d => true
  | 3, 3, .hash | 3, 3, .c | 3, 3, .d => true
  | 1, 2, .a | 1, 2, .b | 1, 2, .c | 1, 2, .d => true
  | 2, 1, .a | 2, 1, .b | 2, 1, .c | 2, 1, .d => true
  | 0, 1, .a | 0, 1, .b | 1, 0, .a | 1, 0, .b => true
  | 0, 2, .b | 2, 0, .b => true
  | 1, 3, .c | 3, 1, .c => true
  | 2, 3, .d | 3, 2, .d => true
  | _, _, _ => false

/-- Boolean adjacency table of the right 4-vertex graph in Figure 4
(`counter-example-minimality.tikz`). -/
def fig4RightAdjBool (u v : Fin 4) (col : Fig4Color) : Bool :=
  match u, v, col with
  | 0, 0, .dollar | 0, 0, .a | 0, 0, .b => true
  | 1, 1, .a | 1, 1, .b | 1, 1, .c | 1, 1, .d => true
  | 2, 2, .a | 2, 2, .b | 2, 2, .c | 2, 2, .d => true
  | 3, 3, .hash | 3, 3, .c | 3, 3, .d => true
  | 1, 2, .a | 1, 2, .b | 1, 2, .c | 1, 2, .d => true
  | 2, 1, .a | 2, 1, .b | 2, 1, .c | 2, 1, .d => true
  | 0, 1, .a | 1, 0, .a => true
  | 0, 2, .b | 2, 0, .b => true
  | 1, 3, .c | 3, 1, .c => true
  | 2, 3, .c | 2, 3, .d | 3, 2, .c | 3, 2, .d => true
  | _, _, _ => false

/-- The left 4-vertex symmetric decorated graph of Figure 4 (`fig:counter-example-minimality`). -/
def fig4LeftGraph : DecoratedGraph (Fin 4) Fig4Color where
  adj u v col := fig4LeftAdjBool u v col = true

/-- The right 4-vertex symmetric decorated graph of Figure 4 (`fig:counter-example-minimality`). -/
def fig4RightGraph : DecoratedGraph (Fin 4) Fig4Color where
  adj u v col := fig4RightAdjBool u v col = true

instance instDecidableRelFig4LeftAdj (col : Fig4Color) :
    DecidableRel (fig4LeftGraph.adj · · col) :=
  fun u v ↦ inferInstanceAs (Decidable (fig4LeftAdjBool u v col = true))

instance instDecidableRelFig4RightAdj (col : Fig4Color) :
    DecidableRel (fig4RightGraph.adj · · col) :=
  fun u v ↦ inferInstanceAs (Decidable (fig4RightAdjBool u v col = true))

theorem fig4LeftGraph_isSymmetric : fig4LeftGraph.IsSymmetric := by
  rw [DecoratedGraph.isSymmetric_iff]; decide

theorem fig4RightGraph_isSymmetric : fig4RightGraph.IsSymmetric := by
  rw [DecoratedGraph.isSymmetric_iff]; decide

/-- The two 4-vertex graphs in Figure 4 are not isomorphic. -/
theorem isEmpty_fig4LeftGraph_iso_fig4RightGraph :
    IsEmpty (fig4LeftGraph ≃dg fig4RightGraph) := by
  refine ⟨fun e ↦ ?_⟩
  have hne : e 0 ≠ e 1 := e.toEquiv.injective.ne (by decide)
  have hd : fig4RightGraph.adj (e 0) (e 0) .dollar :=
    e.map_adj_iff.mpr (by decide : fig4LeftGraph.adj 0 0 .dollar)
  have ha : fig4RightGraph.adj (e 0) (e 1) .a :=
    e.map_adj_iff.mpr (by decide : fig4LeftGraph.adj 0 1 .a)
  have hb : fig4RightGraph.adj (e 0) (e 1) .b :=
    e.map_adj_iff.mpr (by decide : fig4LeftGraph.adj 0 1 .b)
  revert hne hd ha hb
  generalize e 0 = u₀; generalize e 1 = u₁
  revert u₀ u₁; decide

private def stepFin4 (adjB : Fin 4 → Fin 4 → Fig4Color → Bool)
    (S : Fin 4 → Bool) (a : DirArrow Fig4Color) (v : Fin 4) : Bool :=
  (List.finRange 4).any fun u ↦ S u && match a with
    | .fwd col => adjB u v col
    | .bwd col => adjB v u col

private def evalFin4 (adjB : Fin 4 → Fin 4 → Fig4Color → Bool) :
    (Fin 4 → Bool) → List (DirArrow Fig4Color) → (Fin 4 → Bool)
  | S, [] => S
  | S, a :: w => evalFin4 adjB (stepFin4 adjB S a) w

private theorem setOf_stepFin4 {G : DecoratedGraph (Fin 4) Fig4Color}
    {adjB : Fin 4 → Fin 4 → Fig4Color → Bool}
    (hG : ∀ u v col, G.adj u v col ↔ adjB u v col = true)
    (S : Fin 4 → Bool) (a : DirArrow Fig4Color) :
    {v | stepFin4 adjB S a v = true} = G.toNFA.stepSet {u | S u = true} a := by
  ext v; cases a <;> simp [stepFin4, NFA.mem_stepSet, hG]

private theorem setOf_evalFin4 {G : DecoratedGraph (Fin 4) Fig4Color}
    {adjB : Fin 4 → Fin 4 → Fig4Color → Bool}
    (hG : ∀ u v col, G.adj u v col ↔ adjB u v col = true)
    (S : Fin 4 → Bool) (w : List (DirArrow Fig4Color)) :
    {v | evalFin4 adjB S w v = true} = G.toNFA.evalFrom {u | S u = true} w := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih => rw [evalFin4, ih, setOf_stepFin4 hG, NFA.evalFrom_cons]

private theorem mem_language_iff_any_evalFin4 {G : DecoratedGraph (Fin 4) Fig4Color}
    {adjB : Fin 4 → Fin 4 → Fig4Color → Bool}
    (hG : ∀ u v col, G.adj u v col ↔ adjB u v col = true)
    (w : List (DirArrow Fig4Color)) :
    w ∈ G.language ↔ ((List.finRange 4).any (evalFin4 adjB (fun _ ↦ true) w)) = true := by
  rw [DecoratedGraph.language_def, NFA.mem_accepts, DecoratedGraph.toNFA_start,
    DecoratedGraph.toNFA_accept]
  have huniv : (Set.univ : Set (Fin 4)) = {u | (fun _ : Fin 4 ↦ true) u = true} := by ext; simp
  rw [huniv, ← setOf_evalFin4 hG]; simp [List.any_eq_true]

/-- Accepted test word `$ac#` from Figure 4. -/
def fig4WordDollarACHash : List (DirArrow Fig4Color) :=
  [.fwd .dollar, .fwd .a, .fwd .c, .fwd .hash]

/-- Accepted test word `$bd#` from Figure 4. -/
def fig4WordDollarBDHash : List (DirArrow Fig4Color) :=
  [.fwd .dollar, .fwd .b, .fwd .d, .fwd .hash]

/-- Forbidden 2-letter factor `$#` from Figure 4. -/
def fig4WordDollarHash : List (DirArrow Fig4Color) := [.fwd .dollar, .fwd .hash]
/-- Forbidden 2-letter factor `$c` from Figure 4. -/
def fig4WordDollarC : List (DirArrow Fig4Color) := [.fwd .dollar, .fwd .c]
/-- Forbidden 2-letter factor `$d` from Figure 4. -/
def fig4WordDollarD : List (DirArrow Fig4Color) := [.fwd .dollar, .fwd .d]
/-- Forbidden 2-letter factor `a#` from Figure 4. -/
def fig4WordAHash : List (DirArrow Fig4Color) := [.fwd .a, .fwd .hash]
/-- Forbidden 2-letter factor `b#` from Figure 4. -/
def fig4WordBHash : List (DirArrow Fig4Color) := [.fwd .b, .fwd .hash]

/-- Forbidden 4-letter factor `$ad#` from Figure 4. -/
def fig4WordDollarADHash : List (DirArrow Fig4Color) :=
  [.fwd .dollar, .fwd .a, .fwd .d, .fwd .hash]

private def fig4ReachPairs :
    List ((Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool)) :=
  [ ((true, true, true, true), (true, true, true, true)),
    ((true, false, false, false), (true, false, false, false)),
    ((true, true, false, false), (true, true, false, false)),
    ((true, true, true, false), (true, false, true, false)),
    ((true, true, true, false), (true, true, true, false)),
    ((false, true, true, false), (false, true, true, false)),
    ((false, true, true, true), (false, true, true, true)),
    ((false, true, false, true), (false, true, true, true)),
    ((false, false, false, true), (false, false, false, true)),
    ((false, false, true, true), (false, false, true, true)),
    ((false, false, false, false), (false, false, false, false)) ]

private def fig4StateBisim (S₁ S₂ : Fin 4 → Bool) : Bool :=
  fig4ReachPairs.contains ((S₁ 0, S₁ 1, S₁ 2, S₁ 3), (S₂ 0, S₂ 1, S₂ 2, S₂ 3))

private theorem fig4StateBisim_init :
    fig4StateBisim (fun _ ↦ true) (fun _ ↦ true) = true := by decide

private theorem fig4StateBisim_any_eq :
    ∀ S₁ S₂ : Fin 4 → Bool, fig4StateBisim S₁ S₂ = true →
      (List.finRange 4).any S₁ = (List.finRange 4).any S₂ := by decide

private theorem fig4StateBisim_step_fwd :
    ∀ (S₁ S₂ : Fin 4 → Bool) (col : Fig4Color), fig4StateBisim S₁ S₂ = true →
      fig4StateBisim (stepFin4 fig4LeftAdjBool S₁ (.fwd col))
        (stepFin4 fig4RightAdjBool S₂ (.fwd col)) = true := by decide

private theorem fig4StateBisim_step_bwd :
    ∀ (S₁ S₂ : Fin 4 → Bool) (col : Fig4Color), fig4StateBisim S₁ S₂ = true →
      fig4StateBisim (stepFin4 fig4LeftAdjBool S₁ (.bwd col))
        (stepFin4 fig4RightAdjBool S₂ (.bwd col)) = true := by decide

private theorem fig4StateBisim_evalFin4 (w : List (DirArrow Fig4Color)) :
    ∀ {S₁ S₂ : Fin 4 → Bool}, fig4StateBisim S₁ S₂ = true →
      fig4StateBisim (evalFin4 fig4LeftAdjBool S₁ w)
        (evalFin4 fig4RightAdjBool S₂ w) = true := by
  induction w with
  | nil => intro _ _ h; exact h
  | cons a w ih =>
    intro S₁ S₂ h
    cases a with
    | fwd col => exact ih (fig4StateBisim_step_fwd S₁ S₂ col h)
    | bwd col => exact ih (fig4StateBisim_step_bwd S₁ S₂ col h)

/-- The two non-isomorphic 4-vertex graphs in Figure 4 recognize the exact same language. -/
theorem fig4LeftGraph_language_eq_fig4RightGraph_language :
    fig4LeftGraph.language = fig4RightGraph.language := by
  ext w
  rw [mem_language_iff_any_evalFin4 (fun _ _ _ ↦ Iff.rfl),
    mem_language_iff_any_evalFin4 (fun _ _ _ ↦ Iff.rfl),
    fig4StateBisim_any_eq _ _ (fig4StateBisim_evalFin4 w fig4StateBisim_init)]

/-- Predicate stating that a decorated graph `G` over `Fig4Color` accepts `$ac#` and `$bd#` while
avoiding the 6 forbidden factors `$#`, `$c`, `$d`, `a#`, `b#`, `$ad#` of Figure 4. -/
def AvoidsFig4ForbiddenFactors (G : DecoratedGraph V Fig4Color) : Prop :=
  fig4WordDollarACHash ∈ G.language ∧
  fig4WordDollarBDHash ∈ G.language ∧
  fig4WordDollarHash ∉ G.language ∧
  fig4WordDollarC ∉ G.language ∧
  fig4WordDollarD ∉ G.language ∧
  fig4WordAHash ∉ G.language ∧
  fig4WordBHash ∉ G.language ∧
  fig4WordDollarADHash ∉ G.language

theorem fig4LeftGraph_avoidsFig4ForbiddenFactors :
    AvoidsFig4ForbiddenFactors fig4LeftGraph := by
  unfold AvoidsFig4ForbiddenFactors
  repeat' rw [mem_language_iff_any_evalFin4 (fun _ _ _ ↦ Iff.rfl)]
  decide

theorem fig4RightGraph_avoidsFig4ForbiddenFactors :
    AvoidsFig4ForbiddenFactors fig4RightGraph := by
  unfold AvoidsFig4ForbiddenFactors
  repeat' rw [mem_language_iff_any_evalFin4 (fun _ _ _ ↦ Iff.rfl)]
  decide

private theorem adj₂_mem_language (G : DecoratedGraph V Fig4Color) {u₀ u₁ u₂ : V}
    {c₁ c₂ : Fig4Color} (h₁ : G.adj u₀ u₁ c₁) (h₂ : G.adj u₁ u₂ c₂) :
    [.fwd c₁, .fwd c₂] ∈ G.language :=
  G.mem_language_iff.mpr ⟨u₀, u₂, (G.mem_evalFrom_singleton_cons _ _ _ _).mpr
    ⟨u₁, h₁, (G.mem_evalFrom_singleton_cons _ _ _ _).mpr ⟨u₂, h₂, by simp⟩⟩⟩

private theorem adj₄_mem_language (G : DecoratedGraph V Fig4Color) {u₀ u₁ u₂ u₃ u₄ : V}
    {c₁ c₂ c₃ c₄ : Fig4Color} (h₁ : G.adj u₀ u₁ c₁) (h₂ : G.adj u₁ u₂ c₂)
    (h₃ : G.adj u₂ u₃ c₃) (h₄ : G.adj u₃ u₄ c₄) :
    [.fwd c₁, .fwd c₂, .fwd c₃, .fwd c₄] ∈ G.language :=
  G.mem_language_iff.mpr ⟨u₀, u₄, (G.mem_evalFrom_singleton_cons _ _ _ _).mpr
    ⟨u₁, h₁, (G.mem_evalFrom_singleton_cons _ _ _ _).mpr
      ⟨u₂, h₂, (G.mem_evalFrom_singleton_cons _ _ _ _).mpr
        ⟨u₃, h₃, (G.mem_evalFrom_singleton_cons _ _ _ _).mpr ⟨u₄, h₄, by simp⟩⟩⟩⟩⟩

private theorem exists_adj₄_of_mem_language (G : DecoratedGraph V Fig4Color)
    {c₁ c₂ c₃ c₄ : Fig4Color} (h : [.fwd c₁, .fwd c₂, .fwd c₃, .fwd c₄] ∈ G.language) :
    ∃ u₀ u₁ u₂ u₃ u₄ : V,
      G.adj u₀ u₁ c₁ ∧ G.adj u₁ u₂ c₂ ∧ G.adj u₂ u₃ c₃ ∧ G.adj u₃ u₄ c₄ := by
  obtain ⟨u₀, u₄, hw⟩ := G.mem_language_iff.mp h
  obtain ⟨u₁, h₁, hw⟩ := (G.mem_evalFrom_singleton_cons _ _ _ _).mp hw
  obtain ⟨u₂, h₂, hw⟩ := (G.mem_evalFrom_singleton_cons _ _ _ _).mp hw
  obtain ⟨u₃, h₃, hw⟩ := (G.mem_evalFrom_singleton_cons _ _ _ _).mp hw
  obtain ⟨u₄', h₄, hw⟩ := (G.mem_evalFrom_singleton_cons _ _ _ _).mp hw
  simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at hw; subst hw
  exact ⟨u₀, u₁, u₂, u₃, u₄, h₁, h₂, h₃, h₄⟩

/-- Any finite decorated graph accepting `$ac#` and `$bd#` while rejecting `$#`, `$c`, `$d`, `a#`,
`b#`, and `$ad#` has at least 4 vertices. -/
theorem four_le_card_of_avoidsFig4ForbiddenFactors [Fintype V] (G : DecoratedGraph V Fig4Color)
    (h : AvoidsFig4ForbiddenFactors G) : 4 ≤ Fintype.card V := by
  rcases h with ⟨hAC, hBD, hDH, hDC, hDD, hAH, hBH, hADH⟩
  obtain ⟨u₀, u₁, u₂, u₃, u₄, hu₁, hu₂, hu₃, hu₄⟩ := exists_adj₄_of_mem_language G hAC
  obtain ⟨v₀, v₁, v₂, v₃, v₄, _, hv₂, hv₃, hv₄⟩ := exists_adj₄_of_mem_language G hBD
  have h12 : u₁ ≠ u₂ := fun heq ↦ hDC (adj₂_mem_language G hu₁ (heq ▸ hu₃))
  have h13 : u₁ ≠ u₃ := fun heq ↦ hDH (adj₂_mem_language G hu₁ (heq ▸ hu₄))
  have h23 : u₂ ≠ u₃ := fun heq ↦ hAH (adj₂_mem_language G hu₂ (heq ▸ hu₄))
  have h14 : u₁ ≠ v₂ := fun heq ↦ hDD (adj₂_mem_language G hu₁ (heq ▸ hv₃))
  have h24 : u₂ ≠ v₂ := fun heq ↦ hADH (adj₄_mem_language G hu₁ hu₂ (heq ▸ hv₃) hv₄)
  have h34 : u₃ ≠ v₂ := fun heq ↦ hBH (adj₂_mem_language G (heq ▸ hv₂) hu₄)
  let f : Fin 4 → V := fun i ↦
    if i.1 = 0 then u₁ else if i.1 = 1 then u₂ else if i.1 = 2 then u₃ else v₂
  have hf : Function.Injective f := by
    rintro ⟨_ | _ | _ | _ | i, hi⟩ ⟨_ | _ | _ | _ | j, hj⟩ hij <;>
      dsimp [f] at hij <;> first | rfl | omega | contradiction |
        exact False.elim (‹_ ≠ _› hij.symm)
  exact Fintype.card_le_of_injective f hf

/-- Any finite decorated graph recognizing the common language of `fig4LeftGraph` and
`fig4RightGraph` has at least 4 vertices, proving both 4-vertex graphs are size-minimal. -/
theorem four_le_card_of_language_eq_fig4LeftGraph [Fintype V] (G : DecoratedGraph V Fig4Color)
    (h : G.language = fig4LeftGraph.language) : 4 ≤ Fintype.card V := by
  refine four_le_card_of_avoidsFig4ForbiddenFactors G ?_
  unfold AvoidsFig4ForbiddenFactors
  rw [h]
  exact fig4LeftGraph_avoidsFig4ForbiddenFactors

/-- No decorated graph on `Fin n` with `n ≤ 3` can accept `$ac#` and `$bd#` while rejecting the 6
forbidden factors `$#`, `$c`, `$d`, `a#`, `b#`, `$ad#` of Figure 4. -/
theorem not_exists_fin_le_three_avoidsFig4ForbiddenFactors {n : ℕ} (hn : n ≤ 3)
    (G : DecoratedGraph (Fin n) Fig4Color) : ¬ AvoidsFig4ForbiddenFactors G := by
  intro h
  have h4 := four_le_card_of_avoidsFig4ForbiddenFactors G h
  rw [Fintype.card_fin] at h4
  omega

end Papers.arxiv_2609_08843
