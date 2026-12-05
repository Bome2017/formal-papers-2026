module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kusper, "Subsumption-Free
   Private-Pivot Learning in Resolvable Network-Based SAT Solving", arXiv:2609.34880,
   https://arxiv.org/abs/2609.34880, DOI: https://doi.org/10.4204/EPTCS.452.3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34880.PrivatePivot

/-!
# Revised Snapshot / Full-DNF Solver: Unit Propagation, Soundness, and Termination

This module formalizes the revised snapshot/full-DNF subsumption-free RN-Solver algorithm from
Sections 5–6 of `arXiv:2609.34880`:

- Exhaustive unit propagation (`assignUnit`, `unitPropagateStep`, `unitPropagate`), proved
  sound, satisfiability-preserving (`unitPropagate_isSatisfiable_iff`), and terminating on the
  number of reaches.
- One frozen-snapshot iteration (`processDistributions`, `snapshotStep`), computing
  `T_t = DNF(W_t)`, collecting private-pivot white tails `Δ_t` without old-white subsumption
  checks, returning SAT if a terminal distribution is found, UNSAT if `Δ_t = ∅` (all
  distributions black-blocked), and installing `Δ_t` at the end of the iteration otherwise.
- Complete solver loop (`snapshotLoop`, `snapshotSolver`) proved sound, complete
  (`snapshotSolver_eq_true_iff`), and terminating via strict white-tail growth inside the
  finite universe `N.varUniverse`.
- Concrete demonstration of batch-local redundancy (`exists_batch_local_subsumption`), showing
  why exact duplicate or batch-local filtering inside `Δ_t` is orthogonal to old-white
  non-subsumption.

## Main declarations

- `Papers.arxiv_2609_34880.ResolvableNetwork.assignUnit`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.unitPropagate`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.unitPropagate_isSatisfiable_iff`
- `Papers.arxiv_2609_34880.ResolvableNetwork.processDistributions`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.snapshotStep`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.snapshotLoop`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.snapshotSolver`
- `Papers.arxiv_2609_34880.ResolvableNetwork.snapshotSolver_eq_true_iff`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.snapshotSolver_sound_sat`,
  `Papers.arxiv_2609_34880.ResolvableNetwork.snapshotSolver_sound_unsat`
- `Papers.arxiv_2609_34880.exists_batch_local_subsumption`

## Source correspondence

- `rn_subsumption_free_draft_v4.0.tex`, Section 5: snapshot batch-local redundancy remark.
- Section 6: Steps 1–4 of the revised snapshot/full-DNF solver,
  soundness, and termination over the finite universe $U$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_34880

namespace ResolvableNetwork

section UnitPropagation

variable {V : Type*} [DecidableEq V]

private theorem disjoint_sdiff_erase {A B : Finset V} (h : Disjoint A B) (u : V) :
    Disjoint (A.erase u) B :=
  h.mono_left (Finset.erase_subset u A)

private theorem disjoint_erase_right {A B : Finset V} (h : Disjoint A B) (u : V) :
    Disjoint A (B.erase u) :=
  h.mono_right (Finset.erase_subset u B)

/-- Collects all ordinary subnetwork sets referenced as heads or tails by a reach set `R`. -/
def subnetworksOfReaches (R : Finset (Reach V)) : Finset (Finset V) :=
  R.biUnion fun r ↦ match r with
    | .mixed A B => {A, B}
    | .white B => {B}
    | .black A => {A}
    | .empty => ∅

private theorem mem_subnetworksOfReaches_mixed {R : Finset (Reach V)} {A B : Finset V}
    (hr : Reach.mixed A B ∈ R) :
    A ∈ subnetworksOfReaches R ∧ B ∈ subnetworksOfReaches R :=
  ⟨Finset.mem_biUnion.mpr ⟨.mixed A B, hr, by simp⟩,
   Finset.mem_biUnion.mpr ⟨.mixed A B, hr, by simp⟩⟩

private theorem mem_subnetworksOfReaches_white {R : Finset (Reach V)} {B : Finset V}
    (hr : Reach.white B ∈ R) : B ∈ subnetworksOfReaches R :=
  Finset.mem_biUnion.mpr ⟨.white B, hr, by simp⟩

private theorem mem_subnetworksOfReaches_black {R : Finset (Reach V)} {A : Finset V}
    (hr : Reach.black A ∈ R) : A ∈ subnetworksOfReaches R :=
  Finset.mem_biUnion.mpr ⟨.black A, hr, by simp⟩

private theorem ofClause_supportedIn_of_mem {R : Finset (Reach V)} {neg pos : Finset V}
    (hmem : Reach.ofClause neg pos ∈ R) (hdisj : Disjoint neg pos) :
    (Reach.ofClause neg pos).SupportedIn (subnetworksOfReaches R) := by
  rw [Reach.ofClause_def] at hmem ⊢
  by_cases hneg : neg.Nonempty
  · by_cases hpos : pos.Nonempty
    · simp only [hneg, hpos, ↓reduceIte] at hmem ⊢
      have h := mem_subnetworksOfReaches_mixed hmem
      exact ⟨h.1, h.2, hdisj⟩
    · simp only [hneg, hpos, ↓reduceIte] at hmem ⊢
      exact mem_subnetworksOfReaches_black hmem
  · by_cases hpos : pos.Nonempty
    · simp only [hneg, hpos, ↓reduceIte] at hmem ⊢
      exact mem_subnetworksOfReaches_white hmem
    · simp only [hneg, hpos, ↓reduceIte]
      trivial

omit [DecidableEq V] in
private theorem ofClause_reaches_nonempty (neg pos : Finset V) :
    (∀ A B, Reach.ofClause neg pos = .mixed A B → A.Nonempty ∧ B.Nonempty) ∧
    (∀ B, Reach.ofClause neg pos = .white B → B.Nonempty) ∧
    (∀ A, Reach.ofClause neg pos = .black A → A.Nonempty) := by
  rw [Reach.ofClause_def]
  by_cases hneg : neg.Nonempty
  · by_cases hpos : pos.Nonempty
    · simp [hneg, hpos]
    · simp [hneg, hpos]
  · by_cases hpos : pos.Nonempty
    · simp [hneg, hpos]
    · simp [hneg, hpos]

private theorem nonempty_of_mem_subnetworksOfReaches {R : Finset (Reach V)}
    (hR : ∀ r ∈ R, (∀ A B, r = .mixed A B → A.Nonempty ∧ B.Nonempty) ∧
      (∀ B, r = .white B → B.Nonempty) ∧
      (∀ A, r = .black A → A.Nonempty))
    {S : Finset V} (hS : S ∈ subnetworksOfReaches R) : S.Nonempty := by
  obtain ⟨r, hr, hSr⟩ := Finset.mem_biUnion.mp hS
  have hrp := hR r hr
  cases r with
  | mixed A B =>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hSr
    rcases hSr with rfl | rfl
    · exact (hrp.1 _ _ rfl).1
    · exact (hrp.1 _ _ rfl).2
  | white B =>
    simp only [Finset.mem_singleton] at hSr
    exact hSr ▸ hrp.2.1 _ rfl
  | black A =>
    simp only [Finset.mem_singleton] at hSr
    exact hSr ▸ hrp.2.2 _ rfl
  | empty => simp at hSr

/-- Assigns `u := val` in `N` (dropping reaches satisfied by `u = val` and deleting the
falsified literal `u` from all remaining reaches). -/
def assignUnit (N : ResolvableNetwork V) (u : V) (val : Bool) : ResolvableNetwork V :=
  let filtered := N.reaches.filter fun r ↦
    if val then u ∉ r.posLits else u ∉ r.negLits
  let reaches' := filtered.image fun r ↦
    if val then Reach.ofClause (r.negLits.erase u) r.posLits
    else Reach.ofClause r.negLits (r.posLits.erase u)
  { subnetworks := subnetworksOfReaches reaches'
    reaches := reaches'
    nonempty_of_mem_subnetworks := fun S hS ↦ by
      apply nonempty_of_mem_subnetworksOfReaches _ hS
      intro r' hr'
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hr'
      split_ifs
      · exact ofClause_reaches_nonempty _ _
      · exact ofClause_reaches_nonempty _ _
    valid_of_mem_reaches := fun r' hr' ↦ by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
      have hvalid := N.valid_of_mem_reaches r (Finset.mem_filter.mp hr).1
      have hdisj_orig : Disjoint r.negLits r.posLits := by
        cases r with
        | mixed A B => exact hvalid.2.2
        | white _ => simp
        | black _ => simp
        | empty => simp
      cases val
      · simp only [Bool.false_eq_true, ↓reduceIte] at hr' ⊢
        exact ofClause_supportedIn_of_mem hr' (disjoint_erase_right hdisj_orig u)
      · simp only [↓reduceIte] at hr' ⊢
        exact ofClause_supportedIn_of_mem hr' (disjoint_sdiff_erase hdisj_orig u) }

/-- Assigning a unit white reach strictly decreases the number of reaches in the network. -/
theorem assignUnit_reaches_card_lt_of_white {N : ResolvableNetwork V} {u : V}
    (hw : Reach.white {u} ∈ N.reaches) :
    (N.assignUnit u true).reaches.card < N.reaches.card := by
  have hfilt : (N.reaches.filter fun r ↦ u ∉ r.posLits) ⊂ N.reaches := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
    have hmem : Reach.white {u} ∈ N.reaches.filter fun r ↦ u ∉ r.posLits := by
      rw [heq]
      exact hw
    have hu := (Finset.mem_filter.mp hmem).2
    simp at hu
  calc
    (N.assignUnit u true).reaches.card ≤ (N.reaches.filter fun r ↦ u ∉ r.posLits).card :=
      Finset.card_image_le
    _ < N.reaches.card := Finset.card_lt_card hfilt

/-- Assigning a unit black reach strictly decreases the number of reaches in the network. -/
theorem assignUnit_reaches_card_lt_of_black {N : ResolvableNetwork V} {u : V}
    (hb : Reach.black {u} ∈ N.reaches) :
    (N.assignUnit u false).reaches.card < N.reaches.card := by
  have hfilt : (N.reaches.filter fun r ↦ u ∉ r.negLits) ⊂ N.reaches := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
    have hmem : Reach.black {u} ∈ N.reaches.filter fun r ↦ u ∉ r.negLits := by
      rw [heq]
      exact hb
    have hu := (Finset.mem_filter.mp hmem).2
    simp at hu
  calc
    (N.assignUnit u false).reaches.card ≤ (N.reaches.filter fun r ↦ u ∉ r.negLits).card :=
      Finset.card_image_le
    _ < N.reaches.card := Finset.card_lt_card hfilt

private theorem eval_assignUnit_update (N : ResolvableNetwork V) (u : V) (val : Bool)
    (α : V → Bool) :
    (N.assignUnit u val).eval α = true ↔
      ∀ r ∈ N.reaches, r.eval (Function.update α u val) = true := by
  rw [eval_eq_true_iff]
  simp only [assignUnit, Finset.mem_image, Finset.mem_filter, forall_exists_index, and_imp]
  constructor
  · intro h r hr
    by_cases hsat : (if val then u ∈ r.posLits else u ∈ r.negLits)
    · cases val
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsat
        rw [Reach.eval_eq_true_iff]
        exact Or.inl ⟨u, hsat, Function.update_self u false α⟩
      · simp only [↓reduceIte] at hsat
        rw [Reach.eval_eq_true_iff]
        exact Or.inr ⟨u, hsat, Function.update_self u true α⟩
    · have hfilt : (if val then u ∉ r.posLits else u ∉ r.negLits) := by
        cases val <;> simpa using hsat
      have hr' := h _ r hr hfilt rfl
      cases val
      · simp only [Bool.false_eq_true, ↓reduceIte] at hr' hfilt
        rw [Reach.eval_ofClause, decide_eq_true_iff] at hr'
        rw [Reach.eval_eq_true_iff]
        rcases hr' with ⟨a, ha, hαa⟩ | ⟨b, hb, hαb⟩
        · have hau : a ≠ u := fun h ↦ hfilt (h ▸ ha)
          exact Or.inl ⟨a, ha, by simpa [Function.update, hau] using hαa⟩
        · have hbu : b ≠ u := (Finset.mem_erase.mp hb).1
          exact Or.inr ⟨b, (Finset.mem_erase.mp hb).2, by simpa [Function.update, hbu] using hαb⟩
      · simp only [↓reduceIte] at hr' hfilt
        rw [Reach.eval_ofClause, decide_eq_true_iff] at hr'
        rw [Reach.eval_eq_true_iff]
        rcases hr' with ⟨a, ha, hαa⟩ | ⟨b, hb, hαb⟩
        · have hau : a ≠ u := (Finset.mem_erase.mp ha).1
          exact Or.inl ⟨a, (Finset.mem_erase.mp ha).2, by simpa [Function.update, hau] using hαa⟩
        · have hbu : b ≠ u := fun h ↦ hfilt (h ▸ hb)
          exact Or.inr ⟨b, hb, by simpa [Function.update, hbu] using hαb⟩
  · intro h _ r hr hfilt heq
    subst heq
    have hrval := h r hr
    rw [Reach.eval_eq_true_iff] at hrval
    cases val
    · simp only [Bool.false_eq_true, ↓reduceIte] at hfilt ⊢
      rw [Reach.eval_ofClause, decide_eq_true_iff]
      rcases hrval with ⟨a, ha, hαa⟩ | ⟨b, hb, hαb⟩
      · have hau : a ≠ u := fun heq ↦ hfilt (heq ▸ ha)
        exact Or.inl ⟨a, ha, by simpa [Function.update, hau] using hαa⟩
      · have hbu : b ≠ u := fun heq ↦ by simp [heq] at hαb
        exact Or.inr ⟨b, Finset.mem_erase.mpr ⟨hbu, hb⟩, by simpa [Function.update, hbu] using hαb⟩
    · simp only [↓reduceIte] at hfilt ⊢
      rw [Reach.eval_ofClause, decide_eq_true_iff]
      rcases hrval with ⟨a, ha, hαa⟩ | ⟨b, hb, hαb⟩
      · have hau : a ≠ u := fun heq ↦ by simp [heq] at hαa
        exact Or.inl ⟨a, Finset.mem_erase.mpr ⟨hau, ha⟩, by simpa [Function.update, hau] using hαa⟩
      · have hbu : b ≠ u := fun heq ↦ hfilt (heq ▸ hb)
        exact Or.inr ⟨b, hb, by simpa [Function.update, hbu] using hαb⟩

/-- Assigning a forced white unit `{u} ∈ N.whiteTails` to `true` preserves satisfiability. -/
theorem assignUnit_true_isSatisfiable_iff {N : ResolvableNetwork V} {u : V}
    (hw : Reach.white {u} ∈ N.reaches) :
    (N.assignUnit u true).IsSatisfiable ↔ N.IsSatisfiable := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨Function.update α u true, eval_eq_true_iff.mpr ?_⟩
    exact (eval_assignUnit_update N u true α).mp hα
  · rintro ⟨α, hα⟩
    have hu : α u = true := by
      have hwu := (eval_eq_true_iff.mp hα) (.white {u}) hw
      simpa using hwu
    refine ⟨α, (eval_assignUnit_update N u true α).mpr fun r hr ↦ ?_⟩
    have hupd : Function.update α u true = α := by
      ext x
      by_cases hx : x = u
      · subst hx; simp [hu]
      · simp [Function.update, hx]
    rw [hupd]
    exact (eval_eq_true_iff.mp hα) r hr

/-- Assigning a forced black unit `{u} ∈ N.blackHeads` to `false` preserves satisfiability. -/
theorem assignUnit_false_isSatisfiable_iff {N : ResolvableNetwork V} {u : V}
    (hb : Reach.black {u} ∈ N.reaches) :
    (N.assignUnit u false).IsSatisfiable ↔ N.IsSatisfiable := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨Function.update α u false, eval_eq_true_iff.mpr ?_⟩
    exact (eval_assignUnit_update N u false α).mp hα
  · rintro ⟨α, hα⟩
    have hu : α u = false := by
      have hbu := (eval_eq_true_iff.mp hα) (.black {u}) hb
      simpa using hbu
    refine ⟨α, (eval_assignUnit_update N u false α).mpr fun r hr ↦ ?_⟩
    have hupd : Function.update α u false = α := by
      ext x
      by_cases hx : x = u
      · subst hx; simp [hu]
      · simp [Function.update, hx]
    rw [hupd]
    exact (eval_eq_true_iff.mp hα) r hr

/-- Exhaustive unit propagation on `N` (noncomputable using classical choice on unit white or
black reaches), terminating by strict decrease of `N.reaches.card`. -/
noncomputable def unitPropagate (N : ResolvableNetwork V) : ResolvableNetwork V := by
  classical
  exact
    if hw : ∃ u : V, Reach.white {u} ∈ N.reaches then
      have _ := assignUnit_reaches_card_lt_of_white hw.choose_spec
      unitPropagate (N.assignUnit hw.choose true)
    else if hb : ∃ u : V, Reach.black {u} ∈ N.reaches then
      have _ := assignUnit_reaches_card_lt_of_black hb.choose_spec
      unitPropagate (N.assignUnit hb.choose false)
    else N
termination_by N.reaches.card

/-- Exhaustive unit propagation preserves satisfiability. -/
theorem unitPropagate_isSatisfiable_iff (N : ResolvableNetwork V) :
    N.unitPropagate.IsSatisfiable ↔ N.IsSatisfiable := by
  classical
  rw [unitPropagate]
  split_ifs with hw hb
  · have _ := assignUnit_reaches_card_lt_of_white hw.choose_spec
    exact (unitPropagate_isSatisfiable_iff (N.assignUnit hw.choose true)).trans
      (assignUnit_true_isSatisfiable_iff hw.choose_spec)
  · have _ := assignUnit_reaches_card_lt_of_black hb.choose_spec
    exact (unitPropagate_isSatisfiable_iff (N.assignUnit hb.choose false)).trans
      (assignUnit_false_isSatisfiable_iff hb.choose_spec)
  · rfl
termination_by N.reaches.card

end UnitPropagation

/-! ### 2. Snapshot Iteration and Complete Revised Solver -/

section SnapshotSolver

variable {V : Type*} [DecidableEq V]

/-- Processes a list `L` of token distributions in frozen snapshot `N` (containing no empty
reach), returning either `Sum.inl true` when a terminal SAT witness is found, or `Sum.inr Δ`
where `Δ` collects one private-pivot white tail per active distribution without performing any
old-white subsumption check. -/
noncomputable def processDistributions (N : ResolvableNetwork V)
    (hnoempty : Reach.empty ∉ N.reaches) :
    List (Finset V) → Finset (Finset V) → Sum Bool (Finset (Finset V))
  | [], Δ => Sum.inr Δ
  | C :: rest, Δ => by
    classical
    exact
      if hC : C ∈ N.dnf then
        if hterm : N.IsTerminal C then Sum.inl true
        else if hbb : N.IsBlackBlocked C then processDistributions N hnoempty rest Δ
        else
          let hact : N.IsActive C := ⟨hterm, hbb⟩
          let hex := exists_nonSubsumed_privatePivot_of_isActive hnoempty hC hact
          let G := hex.choose
          let H := hex.choose_spec.choose
          let witness := hex.choose_spec.choose_spec.choose
          processDistributions N hnoempty rest (insert (privatePivotTail G H witness) Δ)
      else processDistributions N hnoempty rest Δ

/-- Specification of `processDistributions`: either returns `Sum.inl true` with `N` satisfiable,
or returns `Sum.inr Δ` containing non-empty, `N.varUniverse`-bounded, resolution-derivable white
tails extending `Δ₀` that cover every non-black-blocked `C ∈ L ∩ N.dnf` and are not subsumed by
any old white tail of `N`. -/
theorem processDistributions_spec (N : ResolvableNetwork V)
    (hnoempty : Reach.empty ∉ N.reaches) (L : List (Finset V)) (Δ₀ : Finset (Finset V))
    (hΔ₀ : ∀ B ∈ Δ₀, B.Nonempty ∧ B ⊆ N.varUniverse ∧ ResolutionDeriv N (Reach.white B) ∧
      ∀ B_old ∈ N.whiteTails, ¬ (Reach.white B_old).Subsumes (Reach.white B)) :
    match processDistributions N hnoempty L Δ₀ with
    | Sum.inl b => b = true ∧ N.IsSatisfiable
    | Sum.inr Δ =>
        (∀ B ∈ Δ, B.Nonempty ∧ B ⊆ N.varUniverse ∧ ResolutionDeriv N (Reach.white B) ∧
          ∀ B_old ∈ N.whiteTails, ¬ (Reach.white B_old).Subsumes (Reach.white B)) ∧
        Δ₀ ⊆ Δ ∧
        (∀ C ∈ L, C ∈ N.dnf → ¬ N.IsBlackBlocked C →
          ∃ B ∈ Δ, ∀ B_old ∈ N.whiteTails, ¬ (Reach.white B_old).Subsumes (Reach.white B)) := by
  classical
  induction L generalizing Δ₀ with
  | nil =>
    simp only [processDistributions, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hΔ₀, Finset.Subset.rfl⟩
  | cons C rest ih =>
    simp only [processDistributions]
    split_ifs with hC hterm hbb
    · exact ⟨rfl, N.isSatisfiable_of_isTerminal hterm⟩
    · have hrec := ih Δ₀ hΔ₀
      cases hres : processDistributions N hnoempty rest Δ₀ with
      | inl b =>
        rw [hres] at hrec
        exact hrec
      | inr Δ =>
        rw [hres] at hrec
        refine ⟨hrec.1, hrec.2.1, fun C' hC' hC'dnf hC'nbb ↦ ?_⟩
        rcases List.mem_cons.mp hC' with rfl | hC'rest
        · exact absurd hbb hC'nbb
        · exact hrec.2.2 C' hC'rest hC'dnf hC'nbb
    · let hact : N.IsActive C := ⟨hterm, hbb⟩
      let hex := exists_nonSubsumed_privatePivot_of_isActive hnoempty hC hact
      let G := hex.choose
      let H := hex.choose_spec.choose
      let witness := hex.choose_spec.choose_spec.choose
      let Bnew := privatePivotTail G H witness
      have hprop := hex.choose_spec.choose_spec.choose_spec
      have hBnew_ok : Bnew.Nonempty ∧ Bnew ⊆ N.varUniverse ∧ ResolutionDeriv N (Reach.white Bnew) ∧
          ∀ B_old ∈ N.whiteTails, ¬ (Reach.white B_old).Subsumes (Reach.white Bnew) :=
        ⟨hprop.2.2.2.1, hprop.2.2.2.2.1.trans Finset.sdiff_subset, hprop.2.2.2.2.2.1,
          hprop.2.2.2.2.2.2⟩
      have hΔ₁ : ∀ B ∈ insert Bnew Δ₀, B.Nonempty ∧ B ⊆ N.varUniverse ∧
          ResolutionDeriv N (Reach.white B) ∧
          ∀ B_old ∈ N.whiteTails, ¬ (Reach.white B_old).Subsumes (Reach.white B) := by
        intro B hB
        rcases Finset.mem_insert.mp hB with rfl | hB₀
        · exact hBnew_ok
        · exact hΔ₀ B hB₀
      have hrec := ih (insert Bnew Δ₀) hΔ₁
      cases hres : processDistributions N hnoempty rest (insert Bnew Δ₀) with
      | inl b =>
        rw [hres] at hrec
        exact hrec
      | inr Δ =>
        rw [hres] at hrec
        refine ⟨hrec.1, (Finset.subset_insert Bnew Δ₀).trans hrec.2.1,
          fun C' hC' hC'dnf hC'nbb ↦ ?_⟩
        rcases List.mem_cons.mp hC' with rfl | hC'rest
        · exact ⟨Bnew, hrec.2.1 (Finset.mem_insert_self Bnew Δ₀), hBnew_ok.2.2.2⟩
        · exact hrec.2.2 C' hC'rest hC'dnf hC'nbb
    · have hrec := ih Δ₀ hΔ₀
      cases hres : processDistributions N hnoempty rest Δ₀ with
      | inl b =>
        rw [hres] at hrec
        exact hrec
      | inr Δ =>
        rw [hres] at hrec
        refine ⟨hrec.1, hrec.2.1, fun C' hC' hC'dnf hC'nbb ↦ ?_⟩
        rcases List.mem_cons.mp hC' with rfl | hC'rest
        · exact absurd hC'dnf hC
        · exact hrec.2.2 C' hC'rest hC'dnf hC'nbb

/-- One complete snapshot iteration (Steps 2–4 of the revised algorithm) on a network `N` with
`Reach.empty ∉ N.reaches`: returns `Sum.inl true` (SAT), `Sum.inl false` (UNSAT), or `Sum.inr N'`
with strictly more white tails inside the same universe `N.varUniverse`. -/
noncomputable def snapshotStep (N : ResolvableNetwork V) (hnoempty : Reach.empty ∉ N.reaches) :
    Sum Bool (ResolvableNetwork V) := by
  classical
  have hspec := processDistributions_spec N hnoempty N.dnf.toList ∅
    (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
  exact
    match processDistributions N hnoempty N.dnf.toList ∅ with
    | Sum.inl b => Sum.inl b
    | Sum.inr Δ =>
      if hΔ : Δ = ∅ then Sum.inl false
      else
        if hne : ∀ B ∈ Δ, B.Nonempty then Sum.inr (N.addWhiteTails Δ hne)
        else Sum.inl false

/-- Soundness and progress invariant of `snapshotStep`. -/
theorem snapshotStep_spec (N : ResolvableNetwork V) (hnoempty : Reach.empty ∉ N.reaches) :
    match snapshotStep N hnoempty with
    | Sum.inl true => N.IsSatisfiable
    | Sum.inl false => ¬ N.IsSatisfiable
    | Sum.inr N' =>
        (N'.IsSatisfiable ↔ N.IsSatisfiable) ∧
        Reach.empty ∉ N'.reaches ∧
        N'.varUniverse = N.varUniverse ∧
        N.whiteTails ⊂ N'.whiteTails := by
  classical
  have hspec := processDistributions_spec N hnoempty N.dnf.toList ∅
    (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
  rw [snapshotStep]
  cases hres : processDistributions N hnoempty N.dnf.toList ∅ with
  | inl b =>
    rw [hres] at hspec
    cases b
    · exact False.elim (Bool.false_ne_true hspec.1)
    · exact hspec.2
  | inr Δ =>
    rw [hres] at hspec
    dsimp only
    split_ifs with hΔ hne
    · subst hΔ
      apply not_isSatisfiable_of_forall_isBlackBlocked
      intro C hC
      by_contra hnotbb
      obtain ⟨B, hB, _⟩ := hspec.2.2 C (Finset.mem_toList.mpr hC) hC hnotbb
      exact Finset.notMem_empty B hB
    · have hΔ_ne : Δ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hΔ
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine N.addWhiteTails_isSatisfiable_iff _ fun B hB α hα ↦ ?_
        exact (hspec.1 B hB).2.2.1.eval_eq_true hα
      · intro hem
        rw [addWhiteTails_reaches, Finset.mem_union, Finset.mem_image] at hem
        rcases hem with hemN | ⟨_, _, hwe⟩
        · exact hnoempty hemN
        · cases hwe
      · exact N.addWhiteTails_varUniverse_eq Δ _ fun B hB ↦ (hspec.1 B hB).2.1
      · rw [addWhiteTails_whiteTails]
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦ ?_⟩
        obtain ⟨B, hB⟩ := hΔ_ne
        have hBW : B ∈ N.whiteTails := heq ▸ Finset.mem_union_right _ hB
        exact (hspec.1 B hB).2.2.2 B hBW (Reach.white_subsumes_white_iff.mpr Finset.Subset.rfl)
    · exact absurd (fun B hB ↦ (hspec.1 B hB).1) hne

private theorem whiteTails_card_le_pow (N : ResolvableNetwork V) :
    N.whiteTails.card ≤ 2 ^ N.varUniverse.card := by
  have hle : N.whiteTails.card ≤ N.varUniverse.powerset.card :=
    Finset.card_le_card fun _ hB ↦
      Finset.mem_powerset.mpr (N.subset_varUniverse_of_mem_whiteTails hB)
  simpa [Finset.card_powerset] using hle

/-- Adding strictly more white tails inside the same variable universe strictly decreases the
remaining powerset budget `2 ^ N.varUniverse.card - N.whiteTails.card`. -/
theorem measure_lt_of_step {N N' : ResolvableNetwork V}
    (huniv : N'.varUniverse = N.varUniverse) (hssub : N.whiteTails ⊂ N'.whiteTails) :
    2 ^ N'.varUniverse.card - N'.whiteTails.card <
      2 ^ N.varUniverse.card - N.whiteTails.card := by
  have h1 := N.whiteTails_card_le_pow
  have h2 := N'.whiteTails_card_le_pow
  have hlt := Finset.card_lt_card hssub
  rw [huniv] at h2 ⊢
  omega

/-- The main snapshot iteration loop (Steps 2–4), terminating strictly on the remaining subset
budget `2 ^ N.varUniverse.card - N.whiteTails.card`. -/
noncomputable def snapshotLoop (N : ResolvableNetwork V) (hnoempty : Reach.empty ∉ N.reaches) :
    Bool :=
  match snapshotStep N hnoempty with
  | Sum.inl b => b
  | Sum.inr N' =>
    if hcond : Reach.empty ∉ N'.reaches ∧
        2 ^ N'.varUniverse.card - N'.whiteTails.card <
          2 ^ N.varUniverse.card - N.whiteTails.card then
      snapshotLoop N' hcond.1
    else false
termination_by 2 ^ N.varUniverse.card - N.whiteTails.card

private theorem snapshotLoop_eq_of_step (N : ResolvableNetwork V)
    (hnoempty : Reach.empty ∉ N.reaches) :
    snapshotLoop N hnoempty =
      match snapshotStep N hnoempty with
      | Sum.inl b => b
      | Sum.inr N' =>
        if hcond : Reach.empty ∉ N'.reaches ∧
            2 ^ N'.varUniverse.card - N'.whiteTails.card <
              2 ^ N.varUniverse.card - N.whiteTails.card then
          snapshotLoop N' hcond.1
        else false := by
  conv_lhs => rw [snapshotLoop]

/-- `snapshotLoop N hnoempty = true` if and only if `N` is satisfiable. -/
theorem snapshotLoop_eq_true_iff (N : ResolvableNetwork V)
    (hnoempty : Reach.empty ∉ N.reaches) :
    snapshotLoop N hnoempty = true ↔ N.IsSatisfiable := by
  have hspec := snapshotStep_spec N hnoempty
  cases hstep : snapshotStep N hnoempty with
  | inl b =>
    rw [snapshotLoop_eq_of_step, hstep]
    rw [hstep] at hspec
    cases b
    · exact iff_of_false Bool.false_ne_true hspec
    · exact iff_of_true rfl hspec
  | inr N' =>
    rw [hstep] at hspec
    have hlt := measure_lt_of_step hspec.2.2.1 hspec.2.2.2
    have hcond : Reach.empty ∉ N'.reaches ∧
        2 ^ N'.varUniverse.card - N'.whiteTails.card <
          2 ^ N.varUniverse.card - N.whiteTails.card := ⟨hspec.2.1, hlt⟩
    have hlhs : snapshotLoop N hnoempty = snapshotLoop N' hspec.2.1 := by
      rw [snapshotLoop_eq_of_step, hstep]
      dsimp only
      split_ifs
      rfl
    rw [hlhs]
    exact (snapshotLoop_eq_true_iff N' hspec.2.1).trans hspec.1
termination_by 2 ^ N.varUniverse.card - N.whiteTails.card

/-- The complete revised snapshot/full-DNF RN-Solver (Steps 1–4). -/
noncomputable def snapshotSolver (N : ResolvableNetwork V) : Bool := by
  classical
  exact
    let N₁ := N.unitPropagate
    if N₁.reaches = ∅ then true
    else if hnoempty : Reach.empty ∉ N₁.reaches then
      if N₁.whiteTails = ∅ then true
      else snapshotLoop N₁ hnoempty
    else false

/-- **Soundness and completeness of the revised algorithm.** `snapshotSolver N = true` if and only
if `N` is satisfiable. -/
theorem snapshotSolver_eq_true_iff (N : ResolvableNetwork V) :
    N.snapshotSolver = true ↔ N.IsSatisfiable := by
  classical
  rw [snapshotSolver, ← N.unitPropagate_isSatisfiable_iff]
  split_ifs with hemp hnoempty hw
  · refine iff_of_true rfl ⟨fun _ ↦ false, eval_eq_true_iff.mpr fun r hr ↦ ?_⟩
    rw [hemp] at hr
    exact False.elim (Finset.notMem_empty _ hr)
  · exact iff_of_false id (not_isSatisfiable_of_empty_mem hnoempty)
  · exact iff_of_true rfl (isSatisfiable_of_whiteTails_eq_empty hw ‹_›)
  · exact snapshotLoop_eq_true_iff N.unitPropagate ‹_›

/-- **Soundness (SAT branch).** Whenever `snapshotSolver N = true`, `N` is satisfiable. -/
theorem snapshotSolver_sound_sat {N : ResolvableNetwork V} (h : N.snapshotSolver = true) :
    N.IsSatisfiable :=
  (snapshotSolver_eq_true_iff N).mp h

/-- **Soundness (UNSAT branch).** Whenever `snapshotSolver N = false`, `N` is unsatisfiable. -/
theorem snapshotSolver_sound_unsat {N : ResolvableNetwork V} (h : N.snapshotSolver = false) :
    ¬ N.IsSatisfiable := by
  intro hsat
  have ht := (snapshotSolver_eq_true_iff N).mpr hsat
  simp [h] at ht

end SnapshotSolver

end ResolvableNetwork

/-! ### 3. Batch-Local Redundancy Remark -/

/-- **Batch-local redundancy witness (Section 5).** Even though no old white reach of `N` can
subsume any private-pivot candidate generated from a `C`-falsified mixed reach, two distinct
active token distributions in the same snapshot can yield batch candidates `B_new₁` and `B_new₂`
with `B_new₁ ⊆ B_new₂` (so `(Source, B_new₁)` subsumes `(Source, B_new₂)` within the batch). -/
theorem exists_batch_local_subsumption :
    ∃ (N : ResolvableNetwork (Fin 6)) (C₁ C₂ : Finset (Fin 6))
      (G₁ H₁ G₂ H₂ : Finset (Fin 6)) (w₁ w₂ : Fin 6 → Finset (Fin 6)),
      C₁ ∈ N.dnf ∧ C₂ ∈ N.dnf ∧ C₁ ≠ C₂ ∧
      Reach.mixed G₁ H₁ ∈ N.reaches ∧ (Reach.mixed G₁ H₁).IsCFalsified C₁ ∧
      (∀ g ∈ G₁, w₁ g ∈ N.whiteTails ∧ w₁ g ∩ C₁ = {g}) ∧
      Reach.mixed G₂ H₂ ∈ N.reaches ∧ (Reach.mixed G₂ H₂).IsCFalsified C₂ ∧
      (∀ g ∈ G₂, w₂ g ∈ N.whiteTails ∧ w₂ g ∩ C₂ = {g}) ∧
      (Reach.white (privatePivotTail G₁ H₁ w₁)).Subsumes
        (Reach.white (privatePivotTail G₂ H₂ w₂)) ∧
      (∀ B ∈ N.whiteTails,
        ¬ (Reach.white B).Subsumes (Reach.white (privatePivotTail G₁ H₁ w₁))) ∧
      (∀ B ∈ N.whiteTails,
        ¬ (Reach.white B).Subsumes (Reach.white (privatePivotTail G₂ H₂ w₂))) := by
  let N : ResolvableNetwork (Fin 6) :=
    { subnetworks := {{0, 3}, {1, 2}, {0}, {4}, {4, 5}}
      reaches := {Reach.white {0, 3}, Reach.white {1, 2},
        Reach.mixed {0} {4}, Reach.mixed {0} {4, 5}}
      nonempty_of_mem_subnetworks := fun S hS ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl <;> simp
      valid_of_mem_reaches := fun r hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact ⟨by simp, by simp, by decide⟩
        · exact ⟨by simp, by simp, by decide⟩ }
  have hW : N.whiteTails = {{0, 3}, {1, 2}} := by
    ext B
    simp [N, ResolvableNetwork.mem_whiteTails_iff]
  have hC₁ : ({0, 1} : Finset (Fin 6)) ∈ N.dnf := by
    rw [ResolvableNetwork.mem_dnf_iff, hW, Finset.isMinimalTransversal_iff]
    refine ⟨fun E hE ↦ ?_, fun C' hssub htr ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · have h03 : (C' ∩ {0, 3}).Nonempty := htr {0, 3} (by simp)
      have h12 : (C' ∩ {1, 2}).Nonempty := htr {1, 2} (by simp)
      have h3n : (3 : Fin 6) ∉ C' := fun h ↦ by
        have hsub := hssub.subset h
        simp at hsub
      have h2n : (2 : Fin 6) ∉ C' := fun h ↦ by
        have hsub := hssub.subset h
        simp at hsub
      obtain ⟨x, hx⟩ := h03
      obtain ⟨y, hy⟩ := h12
      rw [Finset.mem_inter] at hx hy
      have hx0 : x = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx.2 with rfl | rfl
        · rfl
        · exact absurd hx.1 h3n
      have hy1 : y = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy.2 with rfl | rfl
        · rfl
        · exact absurd hy.1 h2n
      have hsub : ({0, 1} : Finset (Fin 6)) ⊆ C' := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx0 ▸ hx.1
        · exact hy1 ▸ hy.1
      exact hssub.not_subset hsub
  have hC₂ : ({0, 2} : Finset (Fin 6)) ∈ N.dnf := by
    rw [ResolvableNetwork.mem_dnf_iff, hW, Finset.isMinimalTransversal_iff]
    refine ⟨fun E hE ↦ ?_, fun C' hssub htr ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨2, by simp⟩
    · have h03 : (C' ∩ {0, 3}).Nonempty := htr {0, 3} (by simp)
      have h12 : (C' ∩ {1, 2}).Nonempty := htr {1, 2} (by simp)
      have h3n : (3 : Fin 6) ∉ C' := fun h ↦ by
        have hsub := hssub.subset h
        simp at hsub
      have h1n : (1 : Fin 6) ∉ C' := fun h ↦ by
        have hsub := hssub.subset h
        simp at hsub
      obtain ⟨x, hx⟩ := h03
      obtain ⟨y, hy⟩ := h12
      rw [Finset.mem_inter] at hx hy
      have hx0 : x = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx.2 with rfl | rfl
        · rfl
        · exact absurd hx.1 h3n
      have hy2 : y = 2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy.2 with rfl | rfl
        · exact absurd hy.1 h1n
        · rfl
      have hsub : ({0, 2} : Finset (Fin 6)) ⊆ C' := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx0 ▸ hx.1
        · exact hy2 ▸ hy.1
      exact hssub.not_subset hsub
  have hw₁ : ∀ g ∈ ({0} : Finset (Fin 6)),
      ({0, 3} : Finset (Fin 6)) ∈ N.whiteTails ∧
        ({0, 3} : Finset (Fin 6)) ∩ {0, 1} = {g} := by
    intro g hg
    rw [Finset.mem_singleton.mp hg, hW]
    exact ⟨by simp, by decide⟩
  have hw₂ : ∀ g ∈ ({0} : Finset (Fin 6)),
      ({0, 3} : Finset (Fin 6)) ∈ N.whiteTails ∧
        ({0, 3} : Finset (Fin 6)) ∩ {0, 2} = {g} := by
    intro g hg
    rw [Finset.mem_singleton.mp hg, hW]
    exact ⟨by simp, by decide⟩
  have hGH₁ : Reach.mixed {0} {4} ∈ N.reaches := by simp [N]
  have hfals₁ : (Reach.mixed {0} {4}).IsCFalsified {0, 1} := by
    rw [Reach.isCFalsified_mixed_iff]
    exact ⟨by decide, by decide⟩
  have hGH₂ : Reach.mixed {0} {4, 5} ∈ N.reaches := by simp [N]
  have hfals₂ : (Reach.mixed {0} {4, 5}).IsCFalsified {0, 2} := by
    rw [Reach.isCFalsified_mixed_iff]
    exact ⟨by decide, by decide⟩
  refine ⟨N, {0, 1}, {0, 2}, {0}, {4}, {0}, {4, 5}, fun _ ↦ {0, 3}, fun _ ↦ {0, 3},
    hC₁, hC₂, by decide, hGH₁, hfals₁, hw₁, hGH₂, hfals₂, hw₂, ?_, ?_, ?_⟩
  · rw [Reach.white_subsumes_white_iff]
    decide
  · intro B hB
    exact not_white_subsumes_privatePivotTail hC₁ hGH₁ hfals₁ hw₁ hB
  · intro B hB
    exact not_white_subsumes_privatePivotTail hC₂ hGH₂ hfals₂ hw₂ hB

end Papers.arxiv_2609_34880
