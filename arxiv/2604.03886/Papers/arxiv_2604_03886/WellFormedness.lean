module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Amorim, Paul Gazzillo, Max Taylor,
   Lance Joneckis, "From High-Level Types to Low-Level Monitors: Synthesizing Verified Runtime
   Checkers for MAVLink", arXiv:2604.03886, https://arxiv.org/abs/2604.03886. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Papers.arxiv_2604_03886.Syntax
import Cslib.Foundations.Data.List.IsChainFromTo
import Mathlib.Data.List.Dedup

/-!
# Platum Algorithmic Well-Formedness Decision Procedures

Formalizes all four reflective boolean decision procedures from Section 3.3 of Platum
(`arXiv:2604.03886`, `main.tex:406-478`) and proves that each procedure is sound and complete
(`check = true ↔ specification`):

1. **Check 1 — Label Uniqueness** (`main.tex:421-448`, Listing 3): `hasDuplicates`,
   `checkUniqueLabels`, `checkUniqueGlobal`, and `checkGraphUniqueLabels`, including the reserved
   `"RECUR"` exemption (`main.tex:434, 441`) and branch label-set disjointness (`main.tex:425`).
2. **Check 2 — Guarded Recursion** (`main.tex:451-458`): `checkGuardedGlobal` on global session
   types and `checkGuarded` / `checkEpsAcyclic` on IR graphs, proved equivalent to the absence of
   non-empty internal (`ε`) cycles via `Relation.TransGen` and `Cslib`'s `Relation.Acyclic` and
   `List.IsChainFromTo.exists_nodup`.
3. **Check 3 — Global Progress** (`main.tex:461-466`): `checkProgress`, proved equivalent to
   `∀ s ∈ P.states, s.isEnd = true ∨ 0 < s.transitions.length`.
4. **Check 4 — Session Fidelity** (`main.tex:469-474`): `checkValid`, proved equivalent to
   `∀ s ∈ P.states, ∀ t ∈ s.transitions, t.target ∈ P.stateIds`.

## Main definitions

- `hasDuplicates`, `checkUniqueLabels`, `checkUniqueGlobal`, `checkGraphUniqueLabels`
- `checkGuardedGlobal`, `GlobalType.Guarded`, `checkGuarded`, `checkEpsAcyclic`
- `checkProgress`, `checkValid`, `IRGraph.WellFormed`, `checkWellFormed`

## Main results

- `checkUniqueLabels_eq_true_iff`, `checkUniqueGlobal_branch_disjoint`,
  `checkGraphUniqueLabels_branch_unique`
- `checkGuardedGlobal_eq_true_iff`, `checkGuarded_eq_true_iff`, `checkEpsAcyclic_eq_true_iff`
- `checkProgress_eq_true_iff`, `checkValid_eq_true_iff`, `checkWellFormed_eq_true_iff`
- Four independence/sharpness witnesses demonstrating that each check catches its failure mode.
-/

public section

namespace Papers.arxiv_2604_03886

private theorem filter_flatMap_eq {α β : Type*} (p : β → Bool) (f : α → List β) (l : List α) :
    (l.flatMap f).filter p = l.flatMap fun x ↦ (f x).filter p := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.filter_append, ih]

/-! ### Check 1: Label Uniqueness (`main.tex:421-448`, Listing 3) -/

/-- Listing 3 (`main.tex:430-435`): traverses `l` accumulating `seen` (`Σ`) and returns `true`
as soon as a duplicate non-`"RECUR"` label is found. -/
def hasDuplicates (l seen : List Label) : Bool :=
  match l with
  | [] => false
  | hd :: tl =>
    if seen.contains hd && hd != recurLabel then true
    else hasDuplicates tl (hd :: seen)

@[simp] theorem hasDuplicates_nil (seen : List Label) :
    hasDuplicates [] seen = false := by rfl

@[simp] theorem hasDuplicates_cons (hd : Label) (tl seen : List Label) :
    hasDuplicates (hd :: tl) seen =
      if seen.contains hd && hd != recurLabel then true
      else hasDuplicates tl (hd :: seen) := by rfl

/-- Listing 3 (`main.tex:437-438`): returns `true` iff `labels` contains no duplicate
non-`"RECUR"` labels. -/
def checkUniqueLabels (labels : List Label) : Bool :=
  !hasDuplicates labels []

/-- Exact characterization of `hasDuplicates l seen = false` in terms of non-`"RECUR"` list
nodup and disjointness from `seen`. -/
theorem hasDuplicates_eq_false_iff (l seen : List Label) :
    hasDuplicates l seen = false ↔
      (l.filter (fun x ↦ decide (x ≠ recurLabel))).Nodup ∧
        ∀ x ∈ l, x ≠ recurLabel → x ∉ seen := by
  induction l generalizing seen with
  | nil => simp
  | cons hd tl ih =>
    by_cases hrec : hd = recurLabel
    · subst hrec
      simp only [hasDuplicates_cons, bne_self_eq_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, ih, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        List.mem_cons]
      constructor
      · rintro ⟨hnodup, hdisj⟩
        refine ⟨hnodup, fun x hx hne ↦ ?_⟩
        rcases hx with rfl | htl
        · exact absurd rfl hne
        · exact fun hmem ↦ hdisj x htl hne (Or.inr hmem)
      · rintro ⟨hnodup, hdisj⟩
        refine ⟨hnodup, fun x hx hne hmem ↦ ?_⟩
        rcases hmem with rfl | hseen
        · exact hne rfl
        · exact hdisj x (Or.inr hx) hne hseen
    · have hbne : (hd != recurLabel) = true := bne_iff_ne.mpr hrec
      by_cases hmem : hd ∈ seen
      · have hcont : seen.contains hd = true := List.contains_iff_mem.mpr hmem
        simp only [hasDuplicates_cons, hcont, hbne, Bool.and_true, ↓reduceIte,
          Bool.true_eq_false, false_iff, not_and]
        intro _ hdisj
        exact hdisj hd List.mem_cons_self hrec hmem
      · have hcont : seen.contains hd = false := by
          cases hc : seen.contains hd
          · rfl
          · exact absurd (List.contains_iff_mem.mp hc) hmem
        simp only [hasDuplicates_cons, hcont, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          ih, List.filter_cons, ne_eq, hrec, not_false_eq_true, decide_true, List.nodup_cons,
          List.mem_filter, List.mem_cons]
        constructor
        · rintro ⟨hnodup, hdisj⟩
          refine ⟨⟨?_, hnodup⟩, ?_⟩
          · rintro ⟨htl, _⟩
            exact hdisj hd htl hrec (Or.inl rfl)
          · intro x hx hne
            rcases hx with rfl | htl
            · exact hmem
            · exact fun hxs ↦ hdisj x htl hne (Or.inr hxs)
        · rintro ⟨⟨hnotmem, hnodup⟩, hdisj⟩
          refine ⟨hnodup, fun x htl hne hxs ↦ ?_⟩
          rcases hxs with rfl | hseen
          · exact hnotmem ⟨htl, trivial⟩
          · exact hdisj x (Or.inr htl) hne hseen

/-- Bridge lemma (`main.tex:442`): `checkUniqueLabels` returns `true` iff all non-`"RECUR"` labels
in `labels` are pairwise distinct (`Nodup`). -/
theorem checkUniqueLabels_eq_true_iff (labels : List Label) :
    checkUniqueLabels labels = true ↔
      (labels.filter (fun x ↦ decide (x ≠ recurLabel))).Nodup := by
  unfold checkUniqueLabels
  rw [Bool.not_eq_true', hasDuplicates_eq_false_iff]
  simp

private theorem nodup_filter_iff_pairwise {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).Nodup ↔
      ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
        i ≠ j → l[i] = l[j] → p l[i] = false := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro h i j hi hj hne heq
        cases i with
        | zero => simpa using hp
        | succ i' =>
          have hi' : i' < tl.length := Nat.lt_of_succ_lt_succ hi
          cases j with
          | zero =>
            have h1 : tl[i'] = a := by simpa using heq
            rw [List.getElem_cons_succ, h1]
            exact hp
          | succ j' =>
            have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
            have hne' : i' ≠ j' := fun h ↦ hne (congrArg Nat.succ h)
            exact h i' j' hi' hj' hne' heq
      · intro h i j hi hj hne heq
        exact h (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
          (fun he ↦ hne (Nat.succ.inj he)) heq
    · simp only [List.filter_cons, hp, ↓reduceIte, List.nodup_cons, List.mem_filter, ih]
      constructor
      · rintro ⟨hnotmem, htl⟩ i j hi hj hne heq
        cases i with
        | zero =>
          cases j with
          | zero => exact absurd rfl hne
          | succ j' =>
            have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
            have h1 : a = tl[j'] := by simpa using heq
            have hmem : a ∈ tl := h1 ▸ List.getElem_mem hj'
            exact absurd ⟨hmem, trivial⟩ hnotmem
        | succ i' =>
          have hi' : i' < tl.length := Nat.lt_of_succ_lt_succ hi
          cases j with
          | zero =>
            have h1 : tl[i'] = a := by simpa using heq
            have hmem : a ∈ tl := h1 ▸ List.getElem_mem hi'
            exact absurd ⟨hmem, trivial⟩ hnotmem
          | succ j' =>
            have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
            have hne' : i' ≠ j' := fun h ↦ hne (congrArg Nat.succ h)
            exact htl i' j' hi' hj' hne' heq
      · intro h
        refine ⟨?_, ?_⟩
        · rintro ⟨hmem, _⟩
          rcases List.getElem_of_mem hmem with ⟨j', hj', rfl⟩
          have hfalse := h 0 (j' + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj')
            (Nat.zero_ne_add_one j') (by simp)
          simp [hp] at hfalse
        · intro i j hi hj hne heq
          exact h (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
            (fun he ↦ hne (Nat.succ.inj he)) heq

/-- Index-level characterization of `checkUniqueLabels`: distinct positions can only share a label
if that label is the reserved `"RECUR"` marker. -/
theorem checkUniqueLabels_eq_true_iff_index (labels : List Label) :
    checkUniqueLabels labels = true ↔
      ∀ (i j : ℕ) (hi : i < labels.length) (hj : j < labels.length),
        i ≠ j → labels[i] = labels[j] → labels[i] = recurLabel := by
  rw [checkUniqueLabels_eq_true_iff, nodup_filter_iff_pairwise]
  constructor
  · intro h i j hi hj hne heq
    have hf := h i j hi hj hne heq
    simpa using hf
  · intro h i j hi hj hne heq
    have hr := h i j hi hj hne heq
    simp [hr]

/-- Check 1 (`\mathcal{A}_{unique}`, `main.tex:425`) lifted to global session types. -/
def checkUniqueGlobal (G : GlobalType) : Bool :=
  checkUniqueLabels G.allLabels

/-- Exact characterization of `checkUniqueGlobal`. -/
theorem checkUniqueGlobal_eq_true_iff (G : GlobalType) :
    checkUniqueGlobal G = true ↔
      (G.allLabels.filter (fun x ↦ decide (x ≠ recurLabel))).Nodup :=
  checkUniqueLabels_eq_true_iff G.allLabels

/-- Check 1 (`\mathcal{A}_{unique}`, `main.tex:425`) on a `GlobalType.choice`: distinct branches
`i ≠ j` have disjoint non-`"RECUR"` label sets (`L_i ∩ L_j = ∅`). -/
theorem checkUniqueGlobal_branch_disjoint {p q : Participant} {bs : List ChoiceBranch}
    (huniq : checkUniqueGlobal (.choice p q bs) = true)
    {i j : ℕ} (hi : i < bs.length) (hj : j < bs.length) (hne : i ≠ j)
    {lbl : Label} (hrec : lbl ≠ recurLabel)
    (hmi : lbl ∈ bs[i].allLabels) (hmj : lbl ∈ bs[j].allLabels) : False := by
  unfold checkUniqueGlobal at huniq
  rw [GlobalType.allLabels_choice, GlobalType.allLabelsBranches_eq_flatMap,
    checkUniqueLabels_eq_true_iff, filter_flatMap_eq, List.nodup_flatMap] at huniq
  have hdisj := huniq.2
  have hmi' : lbl ∈ bs[i].allLabels.filter (fun x ↦ decide (x ≠ recurLabel)) :=
    List.mem_filter.mpr ⟨hmi, decide_eq_true hrec⟩
  have hmj' : lbl ∈ bs[j].allLabels.filter (fun x ↦ decide (x ≠ recurLabel)) :=
    List.mem_filter.mpr ⟨hmj, decide_eq_true hrec⟩
  have hpair := List.pairwise_iff_getElem.mp hdisj
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hpair i j hi hj hlt hmi' hmj'
  · exact hpair j i hj hi hgt hmj' hmi'

/-- Check 1 (`\mathcal{A}_{unique}`) lifted to IR graphs `P` (`main.tex:423`). -/
def checkGraphUniqueLabels (P : IRGraph) : Bool :=
  checkUniqueLabels P.allLabels

/-- Exact characterization of `checkGraphUniqueLabels`. -/
theorem checkGraphUniqueLabels_eq_true_iff (P : IRGraph) :
    checkGraphUniqueLabels P = true ↔
      (P.allLabels.filter (fun x ↦ decide (x ≠ recurLabel))).Nodup :=
  checkUniqueLabels_eq_true_iff P.allLabels

/-- Local branch determinism (`main.tex:418`): if `checkGraphUniqueLabels P = true`, then at every
state `s ∈ P.states` all non-`"RECUR"` outgoing transition labels are pairwise distinct. -/
theorem checkGraphUniqueLabels_branch_unique {P : IRGraph}
    (huniq : checkGraphUniqueLabels P = true) {s : IRState} (hs : s ∈ P.states)
    {i j : ℕ} (hi : i < s.transitions.length) (hj : j < s.transitions.length)
    (hne : i ≠ j) (heq : s.transitions[i].label = s.transitions[j].label) :
    s.transitions[i].label = recurLabel := by
  rcases P with ⟨entry, states⟩
  rw [checkGraphUniqueLabels_eq_true_iff, IRGraph.allLabels_mk, filter_flatMap_eq,
    List.nodup_flatMap] at huniq
  have hnodup_s := huniq.1 s hs
  have hidx := (nodup_filter_iff_pairwise (fun x ↦ decide (x ≠ recurLabel))
    (s.transitions.map (·.label))).mp hnodup_s
  have hfalse := hidx i j (by simpa using hi) (by simpa using hj) hne (by simpa using heq)
  simpa using hfalse

/-- Corollary for transition determinism: when `checkGraphUniqueLabels P = true`, two transitions
of the same state `s ∈ P.states` sharing a non-`"RECUR"` label must be equal. -/
theorem checkGraphUniqueLabels_transition_eq {P : IRGraph}
    (huniq : checkGraphUniqueLabels P = true) {s : IRState} (hs : s ∈ P.states)
    {t₁ t₂ : IRTransition} (ht₁ : t₁ ∈ s.transitions) (ht₂ : t₂ ∈ s.transitions)
    (hlbl : t₁.label = t₂.label) (hrec : t₁.label ≠ recurLabel) : t₁ = t₂ := by
  rcases List.getElem_of_mem ht₁ with ⟨i, hi, rfl⟩
  rcases List.getElem_of_mem ht₂ with ⟨j, hj, rfl⟩
  by_cases hij : i = j
  · subst hij
    rfl
  · exact absurd (checkGraphUniqueLabels_branch_unique huniq hs hi hj hij hlbl) hrec

/-- Explicit `"RECUR"` exemption witness (`main.tex:441`): repeated `"RECUR"` markers pass
`checkUniqueLabels`, whereas repeated ordinary labels are rejected. -/
theorem checkUniqueLabels_allows_repeated_recur :
    checkUniqueLabels [recurLabel, recurLabel] = true ∧
      checkUniqueLabels ["MISSION_COUNT", "MISSION_COUNT"] = false := by
  constructor <;> decide

/-! ### Check 2: Guarded Recursion (`main.tex:451-458`) -/

mutual

/-- Algorithmic Check 2 on global session types: tracks recursion variables `unguarded` entered
since the last `choice` communication step and rejects any `recur X` with `X ∈ unguarded`. -/
def checkGuardedGlobalAux (unguarded : List RecVar) : GlobalType → Bool
  | .end_ => true
  | .choice _ _ branches => checkGuardedGlobalBranches branches
  | .mu X _ _ _ _ body => checkGuardedGlobalAux (X :: unguarded) body
  | .recur X _ => !unguarded.contains X

/-- Lift `checkGuardedGlobalAux` across choice branches (communication resets `unguarded`). -/
def checkGuardedGlobalBranches : List ChoiceBranch → Bool
  | [] => true
  | .mk _ _ _ _ cont :: rest =>
    checkGuardedGlobalAux [] cont && checkGuardedGlobalBranches rest

end

/-- Check 2 (`\mathcal{A}_{guarded}`, `main.tex:451-458`) on global session types. -/
def checkGuardedGlobal (G : GlobalType) : Bool :=
  checkGuardedGlobalAux [] G

mutual

/-- Relational specification of guarded recursion on global session types: no `recur X` occurs
inside a `μ X` without an intervening `choice` communication step. -/
def GlobalType.Guarded (unguarded : List RecVar) : GlobalType → Prop
  | .end_ => True
  | .choice _ _ branches => GlobalType.GuardedBranches branches
  | .mu X _ _ _ _ body => body.Guarded (X :: unguarded)
  | .recur X _ => X ∉ unguarded

/-- Guardedness lifted across choice branches. -/
def GlobalType.GuardedBranches : List ChoiceBranch → Prop
  | [] => True
  | .mk _ _ _ _ cont :: rest => cont.Guarded [] ∧ GlobalType.GuardedBranches rest

end

@[simp] theorem GlobalType.guarded_end (u : List RecVar) :
    GlobalType.end_.Guarded u ↔ True := by rfl

@[simp] theorem GlobalType.guarded_choice (u : List RecVar) (s r : Participant)
    (bs : List ChoiceBranch) :
    (GlobalType.choice s r bs).Guarded u ↔ GlobalType.GuardedBranches bs := by rfl

@[simp] theorem GlobalType.guarded_mu (u : List RecVar) (X : RecVar) (v : String)
    (τ : BaseType) (φ : RefProp) (e₀ : ArithExpr) (body : GlobalType) :
    (GlobalType.mu X v τ φ e₀ body).Guarded u ↔ body.Guarded (X :: u) := by rfl

@[simp] theorem GlobalType.guarded_recur (u : List RecVar) (X : RecVar) (e : ArithExpr) :
    (GlobalType.recur X e).Guarded u ↔ X ∉ u := by rfl

@[simp] theorem GlobalType.guardedBranches_nil :
    GlobalType.GuardedBranches [] ↔ True := by rfl

/-- Characterization of `GuardedBranches` on a cons list. -/
theorem GlobalType.guardedBranches_cons_iff (b : ChoiceBranch) (rest : List ChoiceBranch) :
    GlobalType.GuardedBranches (b :: rest) ↔
      b.cont.Guarded [] ∧ GlobalType.GuardedBranches rest := by
  cases b
  simp [GlobalType.GuardedBranches]

mutual

private theorem checkGuardedGlobalAux_iff (unguarded : List RecVar) :
    ∀ G : GlobalType, checkGuardedGlobalAux unguarded G = true ↔ G.Guarded unguarded
  | .end_ => by simp [checkGuardedGlobalAux, GlobalType.Guarded]
  | .choice _ _ branches => by
    simpa [checkGuardedGlobalAux, GlobalType.Guarded] using checkGuardedGlobalBranches_iff branches
  | .mu X _ _ _ _ body => by
    simpa [checkGuardedGlobalAux, GlobalType.Guarded] using
      checkGuardedGlobalAux_iff (X :: unguarded) body
  | .recur X _ => by
    simp [checkGuardedGlobalAux, GlobalType.Guarded]

private theorem checkGuardedGlobalBranches_iff :
    ∀ bs : List ChoiceBranch, checkGuardedGlobalBranches bs = true ↔ GlobalType.GuardedBranches bs
  | [] => by simp [checkGuardedGlobalBranches, GlobalType.GuardedBranches]
  | .mk _ _ _ _ cont :: rest => by
    simp only [checkGuardedGlobalBranches, GlobalType.GuardedBranches, Bool.and_eq_true]
    exact and_congr (checkGuardedGlobalAux_iff [] cont) (checkGuardedGlobalBranches_iff rest)

end

/-- Soundness and completeness of `checkGuardedGlobal` on global session types. -/
theorem checkGuardedGlobal_eq_true_iff (G : GlobalType) :
    checkGuardedGlobal G = true ↔ G.Guarded [] :=
  checkGuardedGlobalAux_iff [] G

/-- Direct internal (`ε`) successor state IDs of `u` in `P`. -/
def IRGraph.epsSuccessors (P : IRGraph) (u : StateId) : List StateId :=
  (P.states.filter fun s ↦ s.id == u).flatMap fun s ↦
    (s.transitions.filter fun t ↦ t.kind == .internal).map (·.target)

/-- Exact characterization of `epsSuccessors` via `IRGraph.EpsStep`. -/
theorem IRGraph.mem_epsSuccessors_iff (P : IRGraph) (u v : StateId) :
    v ∈ P.epsSuccessors u ↔ P.EpsStep u v := by
  rw [P.epsStep_iff u v]
  simp only [IRGraph.epsSuccessors, List.mem_flatMap, List.mem_filter, List.mem_map, beq_iff_eq]
  constructor
  · rintro ⟨s, ⟨hs, hid⟩, t, ⟨ht, hkind⟩, rfl⟩
    exact ⟨s, hs, hid, t, ht, hkind, rfl⟩
  · rintro ⟨s, hs, hid, t, ht, hkind, rfl⟩
    exact ⟨s, ⟨hs, hid⟩, t, ⟨ht, hkind⟩, rfl⟩

/-- Compute all state IDs reachable from `frontier` in at most `steps` internal (`ε`) steps,
deduplicating frontiers at each step to prevent exponential blowup. -/
def IRGraph.epsReachWithin (P : IRGraph) : ℕ → List StateId → List StateId
  | 0, frontier => frontier
  | k + 1, frontier =>
    let next := (frontier.flatMap P.epsSuccessors).dedup
    frontier ++ P.epsReachWithin k next

private inductive BoundedStep (r : StateId → StateId → Prop) : ℕ → StateId → StateId → Prop where
  | zero {u : StateId} : BoundedStep r 0 u u
  | succ {k : ℕ} {u v w : StateId} :
      r u v → BoundedStep r k v w → BoundedStep r (k + 1) u w

private theorem boundedStep_to_reflTransGen {r : StateId → StateId → Prop} {k : ℕ} {u v : StateId}
    (h : BoundedStep r k u v) : Relation.ReflTransGen r u v := by
  induction h with
  | zero => exact Relation.ReflTransGen.refl
  | succ hstep _ ih => exact Relation.ReflTransGen.head hstep ih

private theorem mem_epsReachWithin_iff (P : IRGraph) (k : ℕ) (frontier : List StateId)
    (v : StateId) :
    v ∈ P.epsReachWithin k frontier ↔
      ∃ w ∈ frontier, ∃ n ≤ k, BoundedStep P.EpsStep n w v := by
  induction k generalizing frontier with
  | zero =>
    simp only [IRGraph.epsReachWithin, Nat.le_zero]
    constructor
    · intro hv
      exact ⟨v, hv, 0, rfl, .zero⟩
    · rintro ⟨w, hw, n, rfl, hstep⟩
      cases hstep
      exact hw
  | succ k ih =>
    simp only [IRGraph.epsReachWithin, List.mem_append, ih, List.mem_dedup, List.mem_flatMap,
      IRGraph.mem_epsSuccessors_iff]
    constructor
    · rintro (hv | ⟨x, ⟨w, hw, hstep⟩, n, hle, hpath⟩)
      · exact ⟨v, hv, 0, Nat.zero_le _, .zero⟩
      · exact ⟨w, hw, n + 1, Nat.succ_le_succ hle, .succ hstep hpath⟩
    · rintro ⟨w, hw, n, hle, hpath⟩
      cases hpath with
      | zero => exact Or.inl hw
      | succ hstep hrest =>
        right
        exact ⟨_, ⟨w, hw, hstep⟩, _, Nat.le_of_succ_le_succ hle, hrest⟩

private theorem nodup_length_le_of_subset {α : Type*} {l₁ l₂ : List α}
    (hnodup : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a tl ih =>
    simp only [List.nodup_cons] at hnodup
    have ha : a ∈ l₂ := hsub a List.mem_cons_self
    have htl : ∀ x ∈ tl, x ∈ l₂.erase a := fun x hx ↦
      (List.mem_erase_of_ne (fun (h : x = a) ↦ hnodup.1 (h ▸ hx))).mpr
        (hsub x (List.mem_cons_of_mem _ hx))
    have hle := ih hnodup.2 htl
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem chain_to_boundedStep {r : StateId → StateId → Prop} {c : List StateId}
    {a b : StateId} (hc : c.IsChainFromTo r a b) :
    BoundedStep r (c.length - 1) a b := by
  induction hc using List.IsChainFromTo.head_induction_on with
  | h_refl => exact .zero
  | @h_head x y z c' hxy hc' ih =>
    have hpos : 0 < c'.length := hc'.length_pos
    have hlen : (x :: c').length - 1 = (c'.length - 1) + 1 := by
      simp only [List.length_cons]
      omega
    rw [hlen]
    exact .succ hxy ih

private theorem reflTransGen_to_chain {r : StateId → StateId → Prop} {a b : StateId}
    (h : Relation.ReflTransGen r a b) : ∃ c : List StateId, c.IsChainFromTo r a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[b], List.isChainFromTo_singleton⟩
  | @head x y hxy _ ih =>
    rcases ih with ⟨c, hc⟩
    exact ⟨x :: c, hc.cons hxy⟩

private theorem epsStep_mem_stateIds_left {P : IRGraph} {u v : StateId}
    (h : P.EpsStep u v) : u ∈ P.stateIds := by
  rcases (P.epsStep_iff u v).mp h with ⟨s, hs, hid, _⟩
  exact (P.mem_stateIds_iff u).mpr ⟨s, hs, hid⟩

private theorem chain_epsStep_subset_stateIds {P : IRGraph} {c : List StateId} {a b : StateId}
    (hc : c.IsChainFromTo P.EpsStep a b) (hb : b ∈ P.stateIds) :
    ∀ x ∈ c, x ∈ P.stateIds := by
  induction hc using List.IsChainFromTo.head_induction_on with
  | h_refl =>
    intro x hx
    rcases List.mem_singleton.mp hx with rfl
    exact hb
  | @h_head x y z c' hxy _ ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact epsStep_mem_stateIds_left hxy
    · exact ih hb w hmem

/-- Exact equivalence between bounded reachability from `epsSuccessors u` and non-empty
internal (`ε`) reachability `Relation.TransGen P.EpsStep u v` when `v ∈ P.stateIds`. -/
theorem IRGraph.mem_epsReachWithin_iff_transGen (P : IRGraph) {u v : StateId}
    (hv : v ∈ P.stateIds) :
    v ∈ P.epsReachWithin P.states.length (P.epsSuccessors u) ↔
      Relation.TransGen P.EpsStep u v := by
  rw [mem_epsReachWithin_iff]
  constructor
  · rintro ⟨w, hw, _, _, hpath⟩
    have huw : P.EpsStep u w := (P.mem_epsSuccessors_iff u w).mp hw
    have hwv : Relation.ReflTransGen P.EpsStep w v := boundedStep_to_reflTransGen hpath
    exact Relation.TransGen.head' huw hwv
  · intro htrans
    rcases Relation.TransGen.head'_iff.mp htrans with ⟨w, huw, hwv⟩
    rcases reflTransGen_to_chain hwv with ⟨c, hc⟩
    rcases hc.exists_nodup with ⟨c', hc', hnodup⟩
    have hsub : ∀ x ∈ c', x ∈ P.stateIds := chain_epsStep_subset_stateIds hc' hv
    have hlen : c'.length ≤ P.states.length := by
      simpa [IRGraph.stateIds_length] using nodup_length_le_of_subset hnodup hsub
    refine ⟨w, (P.mem_epsSuccessors_iff u w).mpr huw, c'.length - 1, ?_, chain_to_boundedStep hc'⟩
    omega

/-- Check 2 (`\mathcal{A}_{guarded}`, `main.tex:451-458`): returns `true` iff no `μ`-binder state
has a non-empty internal (`ε`) cycle back to itself. -/
def checkGuarded (P : IRGraph) : Bool :=
  P.states.all fun s ↦
    !s.isMu || !(P.epsReachWithin P.states.length (P.epsSuccessors s.id)).contains s.id

/-- Soundness and completeness of Check 2 (`\mathcal{A}_{guarded}`, `main.tex:455`):
`checkGuarded P = true` iff no `μ`-state admits a non-empty `ε`-path back to itself. -/
theorem checkGuarded_eq_true_iff (P : IRGraph) :
    checkGuarded P = true ↔
      ∀ s ∈ P.states, s.isMu = true → ¬ Relation.TransGen P.EpsStep s.id s.id := by
  unfold checkGuarded
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.contains_iff_mem]
  constructor
  · intro h s hs hmu hcycle
    have hsid : s.id ∈ P.stateIds := (P.mem_stateIds_iff s.id).mpr ⟨s, hs, rfl⟩
    rcases h s hs with hfalse | hnotmem
    · exact hfalse hmu
    · exact hnotmem ((P.mem_epsReachWithin_iff_transGen hsid).mpr hcycle)
  · intro h s hs
    by_cases hmu : s.isMu = true
    · right
      have hsid : s.id ∈ P.stateIds := (P.mem_stateIds_iff s.id).mpr ⟨s, hs, rfl⟩
      intro hmem
      exact h s hs hmu ((P.mem_epsReachWithin_iff_transGen hsid).mp hmem)
    · exact Or.inl hmu

/-- Stronger full `ε`-acyclicity decision procedure: returns `true` iff no state in `P` lies on a
non-empty internal (`ε`) cycle. -/
def checkEpsAcyclic (P : IRGraph) : Bool :=
  P.states.all fun s ↦
    !(P.epsReachWithin P.states.length (P.epsSuccessors s.id)).contains s.id

/-- Soundness and completeness of `checkEpsAcyclic` against `Cslib`'s `Relation.Acyclic`. -/
theorem checkEpsAcyclic_eq_true_iff (P : IRGraph) :
    checkEpsAcyclic P = true ↔ Relation.Acyclic P.EpsStep := by
  unfold checkEpsAcyclic
  simp only [List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
  constructor
  · intro h
    refine ⟨fun u hcycle ↦ ?_⟩
    rcases Relation.TransGen.head'_iff.mp hcycle with ⟨w, huw, _⟩
    have hu : u ∈ P.stateIds := epsStep_mem_stateIds_left huw
    rcases (P.mem_stateIds_iff u).mp hu with ⟨s, hs, rfl⟩
    exact h s hs ((P.mem_epsReachWithin_iff_transGen hu).mpr hcycle)
  · intro hacyc s hs hmem
    have hsid : s.id ∈ P.stateIds := (P.mem_stateIds_iff s.id).mpr ⟨s, hs, rfl⟩
    exact hacyc.irrefl s.id ((P.mem_epsReachWithin_iff_transGen hsid).mp hmem)

/-- Full `ε`-acyclicity implies Check 2 (`checkGuarded`). -/
theorem checkGuarded_of_checkEpsAcyclic {P : IRGraph} (h : checkEpsAcyclic P = true) :
    checkGuarded P = true := by
  have hacyc := (checkEpsAcyclic_eq_true_iff P).mp h
  exact (checkGuarded_eq_true_iff P).mpr fun s _ _ ↦ hacyc.irrefl s.id

/-! ### Check 3: Global Progress (`main.tex:461-466`) -/

/-- Check 3 (`\mathcal{A}_{progress}`, `main.tex:461-466`): returns `true` iff every non-terminal
state in `P` has at least one outgoing transition. -/
def checkProgress (P : IRGraph) : Bool :=
  P.states.all fun s ↦ s.isEnd || !s.transitions.isEmpty

/-- Soundness and completeness of Check 3 (`main.tex:465`):
`∀ s ∈ P_{states}, s_{isEnd} ∨ |s_{transitions}| > 0`. -/
theorem checkProgress_eq_true_iff (P : IRGraph) :
    checkProgress P = true ↔
      ∀ s ∈ P.states, s.isEnd = true ∨ 0 < s.transitions.length := by
  unfold checkProgress
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.length_pos_iff]

/-! ### Check 4: Session Fidelity (`main.tex:469-474`) -/

/-- Check 4 (`\mathcal{A}_{valid}`, `main.tex:469-474`): returns `true` iff every transition target
in `P` refers to a defined state identifier in `P.states`. -/
def checkValid (P : IRGraph) : Bool :=
  let ids := P.stateIds
  P.states.all fun s ↦ s.transitions.all fun t ↦ ids.contains t.target

/-- Soundness and completeness of Check 4 (`main.tex:472`):
`∀ s ∈ P_{states}, ∀ t ∈ s_{transitions}, t_{target} ∈ { s'.id | s' ∈ P_{states} }`. -/
theorem checkValid_eq_true_iff (P : IRGraph) :
    checkValid P = true ↔
      ∀ s ∈ P.states, ∀ t ∈ s.transitions, t.target ∈ P.stateIds := by
  unfold checkValid
  simp only [List.all_eq_true, List.contains_iff_mem]

/-! ### Combined Well-Formedness Suite (`main.tex:416-418, 477-478`) -/

/-- Combined structural well-formedness specification for a Platum IR graph `P`:
all four invariants of Section 3.3 (`main.tex:418, 477-478`). -/
structure IRGraph.WellFormed (P : IRGraph) : Prop where
  /-- Check 1: all non-`"RECUR"` transition labels in `P` are pairwise distinct. -/
  uniqueLabels : (P.allLabels.filter (fun x ↦ decide (x ≠ recurLabel))).Nodup
  /-- Check 2: no `μ`-binder state has a non-empty internal (`ε`) cycle back to itself. -/
  guarded : ∀ s ∈ P.states, s.isMu = true → ¬ Relation.TransGen P.EpsStep s.id s.id
  /-- Check 3: every non-terminal state has at least one outgoing transition. -/
  progress : ∀ s ∈ P.states, s.isEnd = true ∨ 0 < s.transitions.length
  /-- Check 4: every transition target exists among the defined states of `P`. -/
  valid : ∀ s ∈ P.states, ∀ t ∈ s.transitions, t.target ∈ P.stateIds

/-- Combined boolean well-formedness gate required before Platum emits C code
(`main.tex:416`). -/
def checkWellFormed (P : IRGraph) : Bool :=
  checkGraphUniqueLabels P && checkGuarded P && checkProgress P && checkValid P

/-- Soundness and completeness of the combined four-check well-formedness suite. -/
theorem checkWellFormed_eq_true_iff (P : IRGraph) :
    checkWellFormed P = true ↔ P.WellFormed := by
  unfold checkWellFormed
  simp only [Bool.and_eq_true, checkGraphUniqueLabels_eq_true_iff, checkGuarded_eq_true_iff,
    checkProgress_eq_true_iff, checkValid_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-! ### Independence / Sharpness Witnesses for the Four Checks -/

private def mkSimpleComm (lbl : Label) (target : StateId) : IRTransition :=
  { kind := .comm 0 1, label := lbl, payloadVars := [], guard := .boolConst true,
    ctxUpdates := [], target := target }

private def mkSimpleInternal (target : StateId) : IRTransition :=
  { kind := .internal, label := recurLabel, payloadVars := [], guard := .boolConst true,
    ctxUpdates := [], target := target }

/-- Graph violating only Check 1 (duplicate `"PING"` branch labels). -/
def duplicateLabelGraph : IRGraph :=
  { entry := 0,
    states :=
      [ { id := 0, isEnd := false, isMu := false,
          transitions := [mkSimpleComm "PING" 1, mkSimpleComm "PING" 1] },
        { id := 1, isEnd := true, isMu := false, transitions := [] } ] }

/-- Graph violating only Check 2 (unguarded `μ`-state with an internal self-loop). -/
def unguardedLoopGraph : IRGraph :=
  { entry := 0,
    states :=
      [ { id := 0, isEnd := false, isMu := true,
          transitions := [mkSimpleInternal 0] } ] }

/-- Graph violating only Check 3 (non-terminal state with zero outgoing transitions). -/
def stuckStateGraph : IRGraph :=
  { entry := 0,
    states :=
      [ { id := 0, isEnd := false, isMu := false, transitions := [] } ] }

/-- Graph violating only Check 4 (transition targeting undefined state `99`). -/
def danglingTargetGraph : IRGraph :=
  { entry := 0,
    states :=
      [ { id := 0, isEnd := false, isMu := false,
          transitions := [mkSimpleComm "PING" 99] } ] }

/-- Check 1 sharpness: `duplicateLabelGraph` fails `checkGraphUniqueLabels` while passing Checks
2, 3, and 4. -/
theorem duplicateLabelGraph_sharpness :
    checkGraphUniqueLabels duplicateLabelGraph = false ∧
      checkGuarded duplicateLabelGraph = true ∧
      checkProgress duplicateLabelGraph = true ∧
      checkValid duplicateLabelGraph = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hping : ("PING" : Label) ≠ recurLabel := by decide
    simp [checkGraphUniqueLabels, checkUniqueLabels, duplicateLabelGraph, mkSimpleComm, hping]
  · simp [checkGuarded, duplicateLabelGraph]
  · simp [checkProgress, duplicateLabelGraph, mkSimpleComm]
  · simp [checkValid, duplicateLabelGraph, mkSimpleComm]

/-- Check 2 sharpness: `unguardedLoopGraph` fails `checkGuarded` while passing Checks 1, 3, and
4. -/
theorem unguardedLoopGraph_sharpness :
    checkGraphUniqueLabels unguardedLoopGraph = true ∧
      checkGuarded unguardedLoopGraph = false ∧
      checkProgress unguardedLoopGraph = true ∧
      checkValid unguardedLoopGraph = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [checkGraphUniqueLabels, checkUniqueLabels, unguardedLoopGraph, mkSimpleInternal]
  · simp [checkGuarded, IRGraph.epsReachWithin, IRGraph.epsSuccessors, unguardedLoopGraph,
      mkSimpleInternal]
  · simp [checkProgress, unguardedLoopGraph, mkSimpleInternal]
  · simp [checkValid, unguardedLoopGraph, mkSimpleInternal]

/-- Check 3 sharpness: `stuckStateGraph` fails `checkProgress` while passing Checks 1, 2, and
4. -/
theorem stuckStateGraph_sharpness :
    checkGraphUniqueLabels stuckStateGraph = true ∧
      checkGuarded stuckStateGraph = true ∧
      checkProgress stuckStateGraph = false ∧
      checkValid stuckStateGraph = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [checkGraphUniqueLabels, checkUniqueLabels, stuckStateGraph]
  · simp [checkGuarded, stuckStateGraph]
  · simp [checkProgress, stuckStateGraph]
  · simp [checkValid, stuckStateGraph]

/-- Check 4 sharpness: `danglingTargetGraph` fails `checkValid` while passing Checks 1, 2, and
3. -/
theorem danglingTargetGraph_sharpness :
    checkGraphUniqueLabels danglingTargetGraph = true ∧
      checkGuarded danglingTargetGraph = true ∧
      checkProgress danglingTargetGraph = true ∧
      checkValid danglingTargetGraph = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [checkGraphUniqueLabels, checkUniqueLabels, danglingTargetGraph, mkSimpleComm]
  · simp [checkGuarded, danglingTargetGraph]
  · simp [checkProgress, danglingTargetGraph, mkSimpleComm]
  · simp [checkValid, danglingTargetGraph, mkSimpleComm]

end Papers.arxiv_2604_03886
