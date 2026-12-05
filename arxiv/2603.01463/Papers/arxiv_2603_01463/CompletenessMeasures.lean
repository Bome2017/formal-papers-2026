module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Norman, Jeremy Avigad, "Implementing
   Dependent Type Theory Inhabitation and Unification", arXiv:2603.01463,
   https://arxiv.org/abs/2603.01463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01463.Soundness

/-!
# Completeness Measures, Subtree Updates, and Constructive Materialization

Provides the tree-disjointness invariants, remaining node/slot/entropy measures
(`unassignedCount`, `unallocatedCount`, `remainingEntropy`), single-step update laws, and
constructive extension materialization (`exists_realizing_extension`) supporting the completeness
proofs for Canonical-min (`main.tex:71, 86, 398-536, 566, 610`).

## Main definitions

- `Papers.arxiv_2603_01463.unassignedCount`: remaining unassigned syntax-tree nodes.
- `Papers.arxiv_2603_01463.unallocatedCount`: remaining child metavariable slots to allocate.
- `Papers.arxiv_2603_01463.remainingEntropy`: multiplicative branching factor over unassigned
  nodes.
- `Papers.arxiv_2603_01463.SubtreeAt`: witness locating an unassigned metavariable's target
  subtree inside a partial match.

## Main results

- `Papers.arxiv_2603_01463.not_reachable_sibling`: sibling metavariables in a `TreeUnique`
  state have disjoint reachable sets.
- `Papers.arxiv_2603_01463.partialMatches_assign_step`: exact preservation of
  `Env.PartialMatches` and exact decrements of `unassignedCount`, `unallocatedCount`, and
  `remainingEntropy` upon assigning one metavariable.
- `Papers.arxiv_2603_01463.exists_realizing_extension_aux` and
  `Papers.arxiv_2603_01463.exists_realizing_extension`: every partial match extends
  constructively to a complete realizing environment.
-/

public section

namespace Papers.arxiv_2603_01463

/-! ### Disjoint Reachability in Metavariable Trees -/

theorem reachable_trans {ρ : Env} {a b c : MVar}
    (h1 : MVar.Reachable ρ a b) (h2 : MVar.Reachable ρ b c) : MVar.Reachable ρ a c := by
  induction h2 with
  | refl => exact h1
  | child _ ha hm ih => exact .child ih ha hm

theorem reachable_id_le {ρ : Env} {bound : Nat} {root m x : MVar}
    (hmono : Env.StrictlyMonotoneIds ρ bound root)
    (hm : MVar.Reachable ρ root m) (hx : MVar.Reachable ρ m x) :
    m.id ≤ x.id := by
  induction hx with
  | refl => exact Nat.le_refl _
  | @child y z a hy ha hz ih =>
    have hyRoot : MVar.Reachable ρ root y := reachable_trans hm hy
    have hlt : y.id < z.id := hmono.2 y a z hyRoot ha hz
    omega

/-- Sibling children of an assigned metavariable in a `TreeUnique` state have disjoint reachable
sets. -/
theorem not_reachable_sibling {ρ : Env} {bound : Nat} {root m c₁ c₂ : MVar}
    {assn : Assignment} {i j : Nat}
    (hmono : Env.StrictlyMonotoneIds ρ bound root)
    (htree : TreeUnique ρ root)
    (hm : MVar.Reachable ρ root m)
    (hassn : Env.lookup ρ m = some assn)
    (hc₁ : assn.args[i]? = some c₁) (hc₂ : assn.args[j]? = some c₂) (hne : i ≠ j) :
    ∀ x, MVar.Reachable ρ c₁ x → MVar.Reachable ρ c₂ x → False := by
  have hc₁Mem : c₁ ∈ assn.args := Array.mem_of_getElem? hc₁
  have hc₂Mem : c₂ ∈ assn.args := Array.mem_of_getElem? hc₂
  have hc₁Root : MVar.Reachable ρ root c₁ := .child hm hassn hc₁Mem
  have hc₂Root : MVar.Reachable ρ root c₂ := .child hm hassn hc₂Mem
  intro x
  suffices ∀ n (x : MVar), x.id = n → MVar.Reachable ρ c₁ x → MVar.Reachable ρ c₂ x → False from
    this x.id x rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hxn hx₁ hx₂
    cases hx₁ with
    | refl =>
      cases hx₂ with
      | refl =>
        exact hne (htree.args_nodup m assn hm hassn i j c₁ c₁ hc₁ hc₂ rfl)
      | @child p₂ _ a₂ hp₂ ha₂ hc₂' =>
        have hp₂Root : MVar.Reachable ρ root p₂ := reachable_trans hc₂Root hp₂
        have hpEq : p₂ = m := htree.parent_unique p₂ m a₂ assn c₁ hp₂Root hm ha₂ hassn hc₂' hc₁Mem
        subst hpEq
        have hle : c₂.id ≤ p₂.id := reachable_id_le hmono hc₂Root hp₂
        have hlt : p₂.id < c₂.id := hmono.2 p₂ assn c₂ hm hassn hc₂Mem
        omega
    | @child p₁ _ a₁ hp₁ ha₁ hc₁' =>
      cases hx₂ with
      | refl =>
        have hp₁Root : MVar.Reachable ρ root p₁ := reachable_trans hc₁Root hp₁
        have hpEq : p₁ = m := htree.parent_unique p₁ m a₁ assn c₂ hp₁Root hm ha₁ hassn hc₁' hc₂Mem
        subst hpEq
        have hle : c₁.id ≤ p₁.id := reachable_id_le hmono hc₁Root hp₁
        have hlt : p₁.id < c₁.id := hmono.2 p₁ assn c₁ hm hassn hc₁Mem
        omega
      | @child p₂ _ a₂ hp₂ ha₂ hc₂' =>
        have hp₁Root : MVar.Reachable ρ root p₁ := reachable_trans hc₁Root hp₁
        have hp₂Root : MVar.Reachable ρ root p₂ := reachable_trans hc₂Root hp₂
        have hpEq : p₁ = p₂ :=
          htree.parent_unique p₁ p₂ a₁ a₂ x hp₁Root hp₂Root ha₁ ha₂ hc₁' hc₂'
        subst hpEq
        have hlt : p₁.id < x.id := hmono.2 p₁ a₁ x hp₁Root ha₁ hc₁'
        exact ih p₁.id (hxn ▸ hlt) p₁ rfl hp₁ hp₂

/-! ### Remaining Measures for a Partial Match (`unassignedCount`, `unallocatedCount`,
`remainingEntropy`) -/

mutual
  /-- Remaining unassigned syntax-tree node count of `τ` under partial assignment `ρ` at `m`. -/
  @[expose] def unassignedCount (ρ : Env) (m : MVar) : SyntaxTree → Nat
    | .node d idx args =>
      match Env.lookup ρ m with
      | none => (SyntaxTree.node d idx args).size
      | some assn => unassignedCountList ρ assn.args.toList args.toList

  /-- Sum of `unassignedCount` across corresponding lists of child metavariables and subtrees. -/
  @[expose] def unassignedCountList (ρ : Env) : List MVar → List SyntaxTree → Nat
    | [], _ => 0
    | _, [] => 0
    | c :: cs, t :: ts => unassignedCount ρ c t + unassignedCountList ρ cs ts
end

mutual
  /-- Remaining child metavariable slots to allocate to complete `τ` from partial assignment `ρ`
  at already-allocated metavariable `m`. -/
  @[expose] def unallocatedCount (ρ : Env) (m : MVar) : SyntaxTree → Nat
    | .node _ _ args =>
      match Env.lookup ρ m with
      | none => SyntaxTree.listSize args.toList
      | some assn => unallocatedCountList ρ assn.args.toList args.toList

  /-- Sum of `unallocatedCount` across corresponding lists of child metavariables and subtrees. -/
  @[expose] def unallocatedCountList (ρ : Env) : List MVar → List SyntaxTree → Nat
    | [], _ => 0
    | _, [] => 0
    | c :: cs, t :: ts => unallocatedCount ρ c t + unallocatedCountList ρ cs ts
end

mutual
  /-- Remaining multiplicative branching factor across all unassigned nodes of `τ` under `ρ`. -/
  @[expose] def remainingEntropy (ρ : Env) (m : MVar) : SyntaxTree → Nat
    | .node d idx args =>
      match Env.lookup ρ m with
      | none => (SyntaxTree.node d idx args).entropyBound m.lctx
      | some assn => remainingEntropyList ρ assn.args.toList args.toList

  /-- Product of `remainingEntropy` across corresponding lists of child metavariables and
  subtrees. -/
  @[expose] def remainingEntropyList (ρ : Env) : List MVar → List SyntaxTree → Nat
    | [], _ => 1
    | _, [] => 1
    | c :: cs, t :: ts => remainingEntropy ρ c t * remainingEntropyList ρ cs ts
end

private theorem sizeOf_lt_node_of_mem {d idx : Nat} {args : Array SyntaxTree} {t : SyntaxTree}
    (ht : t ∈ args.toList) : sizeOf t < sizeOf (SyntaxTree.node d idx args) := by
  have h1 : sizeOf t < sizeOf args := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp ht)
  simp only [SyntaxTree.node.sizeOf_spec]
  omega

/-- `remainingEntropy` is always strictly positive. -/
theorem remainingEntropy_pos (ρ : Env) (m : MVar) :
    ∀ (τ : SyntaxTree), 0 < remainingEntropy ρ m τ
  | .node d idx args => by
    simp only [remainingEntropy]
    cases Env.lookup ρ m with
    | none => exact SyntaxTree.entropyBound_pos m.lctx (.node d idx args)
    | some assn =>
      suffices ∀ (cs : List MVar) (ts : List SyntaxTree),
          (∀ t ∈ ts, ∀ c, 0 < remainingEntropy ρ c t) →
          0 < remainingEntropyList ρ cs ts from
        this assn.args.toList args.toList fun t ht c ↦
          remainingEntropy_pos ρ c t
      intro cs
      induction cs with
      | nil => intro ts _; cases ts <;> simp [remainingEntropyList]
      | cons c cs' ihc =>
        intro ts hts
        cases ts with
        | nil => simp [remainingEntropyList]
        | cons t ts' =>
          simp only [remainingEntropyList]
          exact Nat.mul_pos (hts t List.mem_cons_self c)
            (ihc ts' fun t' ht' ↦ hts t' (List.mem_cons_of_mem t ht'))
termination_by τ => sizeOf τ
decreasing_by exact sizeOf_lt_node_of_mem (d := d) (idx := idx) ht

theorem unassignedCount_of_none {ρ : Env} {m : MVar} {τ : SyntaxTree}
    (hnone : Env.lookup ρ m = none) : unassignedCount ρ m τ = τ.size := by
  cases τ; simp [unassignedCount, hnone]

theorem unallocatedCount_of_none {ρ : Env} {m : MVar} {τ : SyntaxTree}
    (hnone : Env.lookup ρ m = none) : unallocatedCount ρ m τ = τ.size - 1 := by
  cases τ with
  | node d idx args =>
    simp [unallocatedCount, hnone, SyntaxTree.size]

theorem remainingEntropy_of_none {ρ : Env} {m : MVar} {τ : SyntaxTree}
    (hnone : Env.lookup ρ m = none) : remainingEntropy ρ m τ = τ.entropyBound m.lctx := by
  cases τ; simp [remainingEntropy, hnone]

theorem Env.PartialMatches.realizes_of_allAssigned {ρ : Env} {m : MVar} {τ : SyntaxTree}
    (hpm : Env.PartialMatches ρ m τ) (hall : MVar.AllAssigned ρ m) : Env.Realizes ρ m τ := by
  induction hpm with
  | unassigned hnone _ =>
    have hsome := hall.isSome
    rw [hnone] at hsome; cases hsome
  | @assigned m assn args hassn _ hsize _ ih =>
    cases hall with
    | node hassn' hargs =>
      rw [hassn] at hassn'; cases hassn'
      exact .node hassn hsize fun i c t hc ht ↦ ih i c t hc ht (hargs c (Array.mem_of_getElem? hc))

theorem Env.PartialMatches.of_agree_reachable {ρ₁ ρ₂ : Env} {m : MVar} {τ : SyntaxTree}
    (hpm : Env.PartialMatches ρ₁ m τ)
    (hagree : ∀ x, MVar.Reachable ρ₁ m x → Env.lookup ρ₂ x = Env.lookup ρ₁ x) :
    Env.PartialMatches ρ₂ m τ ∧
    unassignedCount ρ₂ m τ = unassignedCount ρ₁ m τ ∧
    unallocatedCount ρ₂ m τ = unallocatedCount ρ₁ m τ ∧
    remainingEntropy ρ₂ m τ = remainingEntropy ρ₁ m τ := by
  induction hpm with
  | unassigned hnone hws =>
    have hnone2 : Env.lookup ρ₂ _ = none := (hagree _ .refl).trans hnone
    exact ⟨.unassigned hnone2 hws,
      by rw [unassignedCount_of_none hnone2, unassignedCount_of_none hnone],
      by rw [unallocatedCount_of_none hnone2, unallocatedCount_of_none hnone],
      by rw [remainingEntropy_of_none hnone2, remainingEntropy_of_none hnone]⟩
  | @assigned m assn args hassn hws hsize hargs ih =>
    have hassn2 : Env.lookup ρ₂ m = some assn := (hagree m .refl).trans hassn
    have hChild : ∀ (i : Nat) (c : MVar) (t : SyntaxTree),
        assn.args[i]? = some c → args[i]? = some t →
        Env.PartialMatches ρ₂ c t ∧
        unassignedCount ρ₂ c t = unassignedCount ρ₁ c t ∧
        unallocatedCount ρ₂ c t = unallocatedCount ρ₁ c t ∧
        remainingEntropy ρ₂ c t = remainingEntropy ρ₁ c t := by
      intro i c t hc ht
      exact ih i c t hc ht fun x hx ↦
        hagree x (reachable_trans (.child .refl hassn (Array.mem_of_getElem? hc)) hx)
    have hList : ∀ (cs : List MVar) (ts : List SyntaxTree),
        cs.length = ts.length →
        (∀ (i : Nat) (c : MVar) (t : SyntaxTree), cs[i]? = some c → ts[i]? = some t →
          unassignedCount ρ₂ c t = unassignedCount ρ₁ c t ∧
          unallocatedCount ρ₂ c t = unallocatedCount ρ₁ c t ∧
          remainingEntropy ρ₂ c t = remainingEntropy ρ₁ c t) →
        unassignedCountList ρ₂ cs ts = unassignedCountList ρ₁ cs ts ∧
        unallocatedCountList ρ₂ cs ts = unallocatedCountList ρ₁ cs ts ∧
        remainingEntropyList ρ₂ cs ts = remainingEntropyList ρ₁ cs ts := by
      intro cs
      induction cs with
      | nil =>
        intro ts hlen _
        cases ts with
        | nil => simp [unassignedCountList, unallocatedCountList, remainingEntropyList]
        | cons _ _ => simp at hlen
      | cons c cs' ihL =>
        intro ts hlen hE
        cases ts with
        | nil => simp at hlen
        | cons t ts' =>
          have h0 := hE 0 c t rfl rfl
          have hRest := ihL ts' (Nat.succ.inj hlen) fun i c' t' hc' ht' ↦ hE (i + 1) c' t' hc' ht'
          simp only [unassignedCountList, unallocatedCountList, remainingEntropyList,
            h0.1, h0.2.1, h0.2.2, hRest.1, hRest.2.1, hRest.2.2, and_self]
    have hRes := hList assn.args.toList args.toList (by simpa using hsize)
      (fun i c t hc ht ↦
        have h := hChild i c t (by simpa using hc) (by simpa using ht)
        ⟨h.2.1, h.2.2.1, h.2.2.2⟩)
    refine ⟨.assigned hassn2 hws hsize fun i c t hc ht ↦ (hChild i c t hc ht).1, ?_, ?_, ?_⟩
    · simp only [unassignedCount, hassn, hassn2]; exact hRes.1
    · simp only [unallocatedCount, hassn, hassn2]; exact hRes.2.1
    · simp only [remainingEntropy, hassn, hassn2]; exact hRes.2.2

theorem partialMatches_extend {ρ : Env} {k pos : Nat} {root : MVar} {τ : SyntaxTree}
    (hmono : Env.StrictlyMonotoneIds ρ pos root) (hpos : pos ≤ ρ.size)
    (hpm : Env.PartialMatches ρ root τ) :
    Env.PartialMatches (ρ ++ Array.replicate k none) root τ ∧
    unassignedCount (ρ ++ Array.replicate k none) root τ = unassignedCount ρ root τ ∧
    unallocatedCount (ρ ++ Array.replicate k none) root τ = unallocatedCount ρ root τ ∧
    remainingEntropy (ρ ++ Array.replicate k none) root τ = remainingEntropy ρ root τ :=
  hpm.of_agree_reachable fun x hx ↦ by
    have hxLt : x.id < ρ.size := Nat.lt_of_lt_of_le (hmono.1 x hx) hpos
    rw [Env.lookup_eq_lookupId, Env.lookup_eq_lookupId, Env.lookupId_append_left hxLt]

/-! ### Subtree Navigation and Single-Step Update of Completeness Measures -/

/-- Target metavariable `target` corresponds to subtree `sub` inside the partial match of `τ`
rooted at `m` under `ρ`. -/
inductive SubtreeAt (ρ : Env) (target : MVar) (sub : SyntaxTree) : MVar → SyntaxTree → Prop
  | here : SubtreeAt ρ target sub target sub
  | child {m c : MVar} {assn : Assignment} {args : Array SyntaxTree}
      {i : Nat} {t : SyntaxTree}
      (hassn : Env.lookup ρ m = some assn)
      (hc : assn.args[i]? = some c)
      (ht : args[i]? = some t)
      (hsub : SubtreeAt ρ target sub c t) :
      SubtreeAt ρ target sub m (.node assn.debruijn assn.index args)

theorem SubtreeAt.reachable {ρ : Env} {m target : MVar} {τ sub : SyntaxTree}
    (h : SubtreeAt ρ target sub m τ) : MVar.Reachable ρ m target := by
  induction h with
  | here => exact .refl
  | child hassn hc _ _ ih =>
    exact reachable_trans (.child .refl hassn (Array.mem_of_getElem? hc)) ih

/-- Any unassigned reachable metavariable in a partial match locates a unique well-scoped subtree
of `τ`. -/
theorem partialMatches_exists_subtree {ρ : Env} {m target : MVar} {τ : SyntaxTree}
    (hpm : Env.PartialMatches ρ m τ)
    (hreach : MVar.Reachable ρ m target)
    (hnone : Env.lookup ρ target = none) :
    ∃ sub, SubtreeAt ρ target sub m τ ∧ sub.WellScoped target.lctx := by
  induction hpm with
  | @unassigned m τ hnoneM hws =>
    have hEq : ∀ z, MVar.Reachable ρ m z → z = m := by
      intro z hz
      induction hz with
      | refl => rfl
      | child _ ha0 _ ihz => rw [ihz, hnoneM] at ha0; cases ha0
    have htEq : target = m := hEq target hreach
    subst htEq
    exact ⟨τ, .here, hws⟩
  | @assigned m assn args hassn _ hsize hargs ih =>
    have hDecomp : ∀ z, MVar.Reachable ρ m z → z = m ∨
        ∃ (i : Nat) (c : MVar), assn.args[i]? = some c ∧ MVar.Reachable ρ c z := by
      intro z hz
      induction hz with
      | refl => exact Or.inl rfl
      | @child y w a hy ha hw ihy =>
        rcases ihy with rfl | ⟨i, c, hci, hcy⟩
        · rw [hassn] at ha; injection ha with haEq; subst haEq
          rcases Array.getElem_of_mem hw with ⟨i, hi, rfl⟩
          exact Or.inr ⟨i, assn.args[i], Array.getElem?_eq_getElem hi, .refl⟩
        · exact Or.inr ⟨i, c, hci, .child hcy ha hw⟩
    rcases hDecomp target hreach with rfl | ⟨i, c, hc, hrc⟩
    · rw [hassn] at hnone; cases hnone
    · have hi : i < assn.args.size := (Array.getElem?_eq_some_iff.mp hc).1
      have hi' : i < args.size := hsize ▸ hi
      have ht : args[i]? = some args[i] := Array.getElem?_eq_getElem hi'
      rcases ih i c args[i] hc ht hrc with ⟨sub, hsub, hws⟩
      exact ⟨sub, .child hassn hc ht hsub, hws⟩

private theorem step_lists_update {ρ ρ' : Env} {i delta count factor : Nat} :
    ∀ (cs : List MVar) (ts : List SyntaxTree),
      cs.length = ts.length →
      (∀ (j : Nat) (c : MVar) (t : SyntaxTree), j ≠ i →
        cs[j]? = some c → ts[j]? = some t →
        unassignedCount ρ' c t = unassignedCount ρ c t ∧
        unallocatedCount ρ' c t = unallocatedCount ρ c t ∧
        remainingEntropy ρ' c t = remainingEntropy ρ c t) →
      (∀ (c : MVar) (t : SyntaxTree), cs[i]? = some c → ts[i]? = some t →
        unassignedCount ρ' c t + delta = unassignedCount ρ c t ∧
        unallocatedCount ρ' c t + count = unallocatedCount ρ c t ∧
        factor * remainingEntropy ρ' c t = remainingEntropy ρ c t) →
      i < cs.length →
      unassignedCountList ρ' cs ts + delta = unassignedCountList ρ cs ts ∧
      unallocatedCountList ρ' cs ts + count = unallocatedCountList ρ cs ts ∧
      factor * remainingEntropyList ρ' cs ts = remainingEntropyList ρ cs ts := by
  intro cs
  induction cs generalizing i with
  | nil => intro ts _ _ _ hlt; simp at hlt
  | cons c cs' ih =>
    intro ts hlen hNe hEq hlt
    cases ts with
    | nil => simp at hlen
    | cons t ts' =>
      cases i with
      | zero =>
        have h0 := hEq c t rfl rfl
        have hRest :
            unassignedCountList ρ' cs' ts' = unassignedCountList ρ cs' ts' ∧
            unallocatedCountList ρ' cs' ts' = unallocatedCountList ρ cs' ts' ∧
            remainingEntropyList ρ' cs' ts' = remainingEntropyList ρ cs' ts' := by
          clear ih hEq hlt h0
          suffices ∀ (as : List MVar) (bs : List SyntaxTree),
              as.length = bs.length →
              (∀ (j : Nat) (x : MVar) (y : SyntaxTree), as[j]? = some x → bs[j]? = some y →
                unassignedCount ρ' x y = unassignedCount ρ x y ∧
                unallocatedCount ρ' x y = unallocatedCount ρ x y ∧
                remainingEntropy ρ' x y = remainingEntropy ρ x y) →
              unassignedCountList ρ' as bs = unassignedCountList ρ as bs ∧
              unallocatedCountList ρ' as bs = unallocatedCountList ρ as bs ∧
              remainingEntropyList ρ' as bs = remainingEntropyList ρ as bs from
            this cs' ts' (Nat.succ.inj hlen) fun j x y hx hy ↦
              hNe (j + 1) x y (by omega) hx hy
          intro as
          induction as with
          | nil =>
            intro bs hbl _
            cases bs with
            | nil => simp [unassignedCountList, unallocatedCountList, remainingEntropyList]
            | cons _ _ => simp at hbl
          | cons a as1 ih1 =>
            intro bs hbl hE1
            cases bs with
            | nil => simp at hbl
            | cons b bs1 =>
              have h1 := hE1 0 a b rfl rfl
              have h2 := ih1 bs1 (Nat.succ.inj hbl) fun j x y hx hy ↦ hE1 (j + 1) x y hx hy
              simp only [unassignedCountList, unallocatedCountList, remainingEntropyList,
                h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, and_self]
        simp only [unassignedCountList, unallocatedCountList, remainingEntropyList,
          hRest.1, hRest.2.1, hRest.2.2]
        refine ⟨by omega, by omega, ?_⟩
        rw [← Nat.mul_assoc, h0.2.2]
      | succ i' =>
        have h0 := hNe 0 c t (by omega) rfl rfl
        have hTail := ih (i := i') ts' (Nat.succ.inj hlen)
          (fun j c' t' hj hc' ht' ↦ hNe (j + 1) c' t' (by omega) hc' ht')
          (fun c' t' hc' ht' ↦ hEq c' t' hc' ht')
          (by simp at hlt; omega)
        simp only [unassignedCountList, unallocatedCountList, remainingEntropyList,
          h0.1, h0.2.1, h0.2.2]
        refine ⟨by omega, by omega, ?_⟩
        calc factor * (remainingEntropy ρ c t * remainingEntropyList ρ' cs' ts')
            = remainingEntropy ρ c t * (factor * remainingEntropyList ρ' cs' ts') :=
              Nat.mul_left_comm ..
          _ = remainingEntropy ρ c t * remainingEntropyList ρ cs' ts' := by rw [hTail.2.2]

private theorem children_base_measures {ρ' : Env} {mvar : MVar} {pos : Nat} {ht : TypeMVar}
    (hnoneChild : ∀ k < ht.inputs.size, ∀ inp, ht.inputs[k]? = some inp →
      Env.lookup ρ' (MVar.mk (pos + k) (inp :: mvar.lctx) inp.preferredNames) = none) :
    ∀ (k : Nat) (inps : List TypeMVar) (ts : List SyntaxTree),
      inps.length = ts.length →
      (∀ (j : Nat) (inp : TypeMVar), inps[j]? = some inp → ht.inputs[k + j]? = some inp) →
      let cs : List MVar :=
        inps.zipIdx.map fun (inp, j) ↦ MVar.mk (pos + (k + j)) (inp :: mvar.lctx) inp.preferredNames
      unassignedCountList ρ' cs ts = SyntaxTree.listSize ts ∧
      unallocatedCountList ρ' cs ts + ts.length = SyntaxTree.listSize ts ∧
      remainingEntropyList ρ' cs ts = SyntaxTree.listEntropyBound mvar.lctx inps ts := by
  intro k inps
  induction inps generalizing k with
  | nil =>
    intro ts hlen _
    cases ts with
    | nil =>
      simp [unassignedCountList, unallocatedCountList, remainingEntropyList,
        SyntaxTree.listSize, SyntaxTree.listEntropyBound]
    | cons _ _ => simp at hlen
  | cons inp inps' ih =>
    intro ts hlen hget
    cases ts with
    | nil => simp at hlen
    | cons t ts' =>
      have hinp0 : ht.inputs[k]? = some inp := hget 0 inp rfl
      have hkLt : k < ht.inputs.size := (Array.getElem?_eq_some_iff.mp hinp0).1
      have hnone0 :
          Env.lookup ρ' (MVar.mk (pos + k) (inp :: mvar.lctx) inp.preferredNames) = none :=
        hnoneChild k hkLt inp hinp0
      have hTail := ih (k + 1) ts' (Nat.succ.inj hlen) fun j inp' hj ↦ by
        have := hget (j + 1) inp' hj
        rwa [show k + (j + 1) = k + 1 + j by omega] at this
      have hZip :
          ((inp :: inps').zipIdx.map fun (x, j) ↦
            MVar.mk (pos + (k + j)) (x :: mvar.lctx) x.preferredNames) =
          MVar.mk (pos + k) (inp :: mvar.lctx) inp.preferredNames ::
            (inps'.zipIdx.map fun (x, j) ↦
              MVar.mk (pos + (k + 1 + j)) (x :: mvar.lctx) x.preferredNames) := by
        simp only [List.zipIdx_cons, List.map_cons, Nat.add_zero]
        congr 1
        rw [List.zipIdx_eq_map_add, List.map_map]
        apply List.map_congr_left
        intro p _
        dsimp only [Function.comp_apply]
        congr 1
        omega
      dsimp only at hTail ⊢
      rw [hZip]
      simp only [unassignedCountList, unallocatedCountList, remainingEntropyList,
        SyntaxTree.listSize, SyntaxTree.listEntropyBound, List.length_cons,
        unassignedCount_of_none hnone0, unallocatedCount_of_none hnone0,
        remainingEntropy_of_none hnone0, hTail.1, hTail.2.2, true_and]
      have htPos := t.size_pos
      exact ⟨by omega, rfl⟩

/-- Updating a single unassigned metavariable `mvar` to its matching candidate assignment in `τ`
preserves `Env.PartialMatches` and updates `unassignedCount`, `unallocatedCount`, and
`remainingEntropy` by exact step equations. -/
theorem partialMatches_assign_step {ρ : Env} {pos : Nat} {root mvar : MVar}
    {d idx : Nat} {tArgs : Array SyntaxTree} {bt ht : TypeMVar}
    (hmono : Env.StrictlyMonotoneIds ρ pos root)
    (hpos : pos ≤ ρ.size)
    (hid : ∀ m₁ m₂, MVar.Reachable ρ root m₁ → MVar.Reachable ρ root m₂ → m₁.id = m₂.id → m₁ = m₂)
    (htree : TreeUnique ρ root)
    (hfresh : ∀ j ≥ pos, Env.lookupId ρ j = none)
    (hreachMvar : MVar.Reachable ρ root mvar)
    (hnoneMvar : Env.lookup ρ mvar = none)
    (hbt : mvar.lctx[d]? = some bt)
    (hht : bt.inputs[idx]? = some ht)
    (hszT : tArgs.size = ht.inputs.size)
    (hwsSub : (SyntaxTree.node d idx tArgs).WellScoped mvar.lctx) :
    let assn : Assignment := { debruijn := d, index := idx, args := mkChildMVars mvar pos ht }
    let ρ' : Env := ρ.setIfInBounds mvar.id (some assn)
    ∀ {m : MVar} {τ : SyntaxTree},
      MVar.Reachable ρ root m →
      Env.PartialMatches ρ m τ →
      SubtreeAt ρ mvar (.node d idx tArgs) m τ →
      Env.PartialMatches ρ' m τ ∧
      unassignedCount ρ' m τ + 1 = unassignedCount ρ m τ ∧
      unallocatedCount ρ' m τ + assn.args.size = unallocatedCount ρ m τ ∧
      max 1 (lctxSlots mvar.lctx) * remainingEntropy ρ' m τ = remainingEntropy ρ m τ := by
  intro assn ρ' m τ hmRoot hpm hsub
  have hmvarLt : mvar.id < pos := hmono.1 mvar hreachMvar
  have hmvarLtSz : mvar.id < ρ.size := Nat.lt_of_lt_of_le hmvarLt hpos
  have hLookMvar : Env.lookup ρ' mvar = some assn := by
    rw [Env.lookup_eq_lookupId]
    exact Env.lookupId_setIfInBounds_self hmvarLtSz (some assn)
  induction hsub with
  | here =>
    have hChildNone : ∀ k < ht.inputs.size, ∀ inp, ht.inputs[k]? = some inp →
        Env.lookup ρ' (MVar.mk (pos + k) (inp :: mvar.lctx) inp.preferredNames) = none := by
      intro k _ inp _
      have hne : pos + k ≠ mvar.id := by omega
      change Env.lookupId (ρ.setIfInBounds mvar.id (some assn)) (pos + k) = none
      rw [Env.lookupId_setIfInBounds_ne hne (some assn)]
      exact hfresh (pos + k) (by omega)
    have hPM' : Env.PartialMatches ρ' mvar (.node d idx tArgs) := by
      refine .assigned hLookMvar hwsSub (by simp [assn, mkChildMVars_size, hszT]) ?_
      intro i c t hc htArg
      simp only [assn, mkChildMVars_getElem?] at hc
      cases hi : ht.inputs[i]? with
      | none => rw [hi] at hc; cases hc
      | some inp =>
        rw [hi] at hc
        simp only [Option.map_some, Option.some.injEq] at hc
        subst hc
        have hiLt : i < ht.inputs.size := (Array.getElem?_eq_some_iff.mp hi).1
        refine .unassigned (hChildNone i hiLt inp hi) ?_
        cases hwsSub with
        | node hbt' hht' _ hargsWs =>
          rw [hbt] at hbt'; injection hbt' with hbtEq; subst hbtEq
          rw [hht] at hht'; injection hht' with hhtEq; subst hhtEq
          exact hargsWs i t inp htArg hi
    have hBase := children_base_measures hChildNone 0 ht.inputs.toList tArgs.toList
      (by simpa using hszT.symm) (fun j inp hj ↦ by simpa using hj)
    have hMkToList : (mkChildMVars mvar pos ht).toList =
        (ht.inputs.toList.zipIdx.map fun (inp, j) ↦
          MVar.mk (pos + (0 + j)) (inp :: mvar.lctx) inp.preferredNames) := by
      simp only [mkChildMVars_toList, Nat.zero_add]
    dsimp only at hBase
    rw [← hMkToList] at hBase
    refine ⟨hPM', ?_, ?_, ?_⟩
    · simp only [unassignedCount, hnoneMvar, hLookMvar, SyntaxTree.size, assn]
      rw [hBase.1]
      omega
    · simp only [unallocatedCount, hnoneMvar, hLookMvar, assn, mkChildMVars_size]
      have hlen : tArgs.toList.length = ht.inputs.size := by simpa using hszT
      omega
    · simp only [remainingEntropy, hnoneMvar, hLookMvar, SyntaxTree.entropyBound, hbt, hht, assn]
      rw [hBase.2.2]
  | @child m c a args i t hassn hc htArg hsub' ih =>
    generalize hNode : SyntaxTree.node a.debruijn a.index args = τ0 at hpm
    cases hpm with
    | unassigned hnoneM _ => rw [hassn] at hnoneM; cases hnoneM
    | @assigned _ a' args' hassn' hwsM hsizeM hargsM =>
      rw [hassn] at hassn'; injection hassn' with haEq; subst haEq
      injection hNode with _ _ hArgsEq; subst hArgsEq
      have hmNeMvar : m.id ≠ mvar.id := by
        intro hEq
        have := hid m mvar hmRoot hreachMvar hEq
        subst this
        rw [hassn] at hnoneMvar; cases hnoneMvar
      have hLookM : Env.lookup ρ' m = some a := by
        rw [Env.lookup_eq_lookupId, Env.lookupId_setIfInBounds_ne hmNeMvar (some assn),
          ← Env.lookup_eq_lookupId]
        exact hassn
      have hcRoot : MVar.Reachable ρ root c := .child hmRoot hassn (Array.mem_of_getElem? hc)
      have hih := ih hcRoot (hargsM i c t hc htArg)
      have hSibAgree : ∀ (j : Nat) (c' : MVar) (t' : SyntaxTree), j ≠ i →
          a.args[j]? = some c' → args[j]? = some t' →
          Env.PartialMatches ρ' c' t' ∧
          unassignedCount ρ' c' t' = unassignedCount ρ c' t' ∧
          unallocatedCount ρ' c' t' = unallocatedCount ρ c' t' ∧
          remainingEntropy ρ' c' t' = remainingEntropy ρ c' t' := by
        intro j c' t' hj hc' ht'
        have hNotReach : ∀ x, MVar.Reachable ρ c' x → x.id ≠ mvar.id := by
          intro x hx hEqId
          have hxRoot : MVar.Reachable ρ root x :=
            reachable_trans (.child hmRoot hassn (Array.mem_of_getElem? hc')) hx
          have hxEq : x = mvar := hid x mvar hxRoot hreachMvar hEqId
          subst hxEq
          exact not_reachable_sibling hmono htree hmRoot hassn hc' hc hj x hx hsub'.reachable
        exact (hargsM j c' t' hc' ht').of_agree_reachable fun x hx ↦ by
          rw [Env.lookup_eq_lookupId, Env.lookup_eq_lookupId]
          exact Env.lookupId_setIfInBounds_ne (hNotReach x hx) (some assn)
      have hiLt : i < a.args.toList.length := by
        simpa using (Array.getElem?_eq_some_iff.mp hc).1
      have hStep := step_lists_update (ρ := ρ) (ρ' := ρ') (i := i)
        (delta := 1) (count := assn.args.size) (factor := max 1 (lctxSlots mvar.lctx))
        a.args.toList args.toList (by simpa using hsizeM)
        (fun j c' t' hj hc' ht' ↦
          have h := hSibAgree j c' t' hj (by simpa using hc') (by simpa using ht')
          ⟨h.2.1, h.2.2.1, h.2.2.2⟩)
        (fun c' t' hc' ht' ↦ by
          have hcEq : c' = c := by
            have hcL : a.args.toList[i]? = some c := by simpa using hc
            rw [hcL] at hc'; injection hc' with e; exact e.symm
          have htEq : t' = t := by
            have htL : args.toList[i]? = some t := by simpa using htArg
            rw [htL] at ht'; injection ht' with e; exact e.symm
          subst hcEq; subst htEq
          exact ⟨hih.2.1, hih.2.2.1, hih.2.2.2⟩)
        hiLt
      refine ⟨.assigned hLookM hwsM hsizeM ?_, ?_, ?_, ?_⟩
      · intro j c' t' hc' ht'
        by_cases hji : j = i
        · subst hji
          rw [hc] at hc'; injection hc' with e1; subst e1
          rw [htArg] at ht'; injection ht' with e2; subst e2
          exact hih.1
        · exact (hSibAgree j c' t' hji hc' ht').1
      · simp only [unassignedCount, hassn, hLookM]; exact hStep.1
      · simp only [unallocatedCount, hassn, hLookM]; exact hStep.2.1
      · simp only [remainingEntropy, hassn, hLookM]; exact hStep.2.2

/-! ### Constructive Materialization of Partial Matches (`materializeFresh`) -/

mutual
  /-- Complete an unassigned metavariable `m` to realize `τ` by appending fresh child slots. -/
  private def materializeFresh (m : MVar) : SyntaxTree → Env → Env
    | .node d idx args, ρ =>
      let start := ρ.size
      let childMVars : Array MVar :=
        args.zipIdx.map fun (_, k) ↦ MVar.mk (start + k) [] #[]
      let assn : Assignment := { debruijn := d, index := idx, args := childMVars }
      let ρ1 := (ρ ++ Array.replicate args.size none).setIfInBounds m.id (some assn)
      materializeFreshList childMVars.toList args.toList ρ1

  private def materializeFreshList : List MVar → List SyntaxTree → Env → Env
    | [], _, ρ => ρ
    | _, [], ρ => ρ
    | c :: cs, t :: ts, ρ => materializeFreshList cs ts (materializeFresh c t ρ)
end

private theorem materializeFresh_spec :
    ∀ (τ : SyntaxTree) (m : MVar) (ρ : Env),
      m.id < ρ.size →
      Env.lookup ρ m = none →
      ρ.size ≤ (materializeFresh m τ ρ).size ∧
      Env.Extends ρ (materializeFresh m τ ρ) ∧
      Env.Realizes (materializeFresh m τ ρ) m τ ∧
      ∀ j < ρ.size, j ≠ m.id → Env.lookupId (materializeFresh m τ ρ) j = Env.lookupId ρ j
  | .node d idx args, m, ρ, hmLt, hmNone => by
    let start := ρ.size
    let childMVars : Array MVar :=
      args.zipIdx.map fun (_, k) ↦ MVar.mk (start + k) [] #[]
    let assn : Assignment := { debruijn := d, index := idx, args := childMVars }
    let ρ0 : Env := ρ ++ Array.replicate args.size none
    let ρ1 : Env := ρ0.setIfInBounds m.id (some assn)
    have hSz0 : ρ.size ≤ ρ0.size := by simp [ρ0]
    have hSz1 : ρ0.size = ρ1.size := (Array.size_setIfInBounds ..).symm
    have hExt0 : Env.Extends ρ ρ0 := Env.extends_append_replicate_none ρ args.size
    have hmNone0 : Env.lookup ρ0 m = none := by
      rw [Env.lookup_eq_lookupId, Env.lookupId_append_left hmLt, ← Env.lookup_eq_lookupId]
      exact hmNone
    have hExt1 : Env.Extends ρ0 ρ1 := Env.extends_setIfInBounds_of_none hmNone0
    have hmLt0 : m.id < ρ0.size := by
      simp only [ρ0, Array.size_append, Array.size_replicate]; omega
    have hLookM1 : Env.lookup ρ1 m = some assn := by
      rw [Env.lookup_eq_lookupId]
      exact Env.lookupId_setIfInBounds_self hmLt0 (some assn)
    have hChildInit : ∀ k < args.size,
        (start + k < ρ1.size) ∧ Env.lookupId ρ1 (start + k) = none := by
      intro k hk
      refine ⟨by simp only [ρ1, ρ0, Array.size_setIfInBounds, Array.size_append,
        Array.size_replicate]; omega, ?_⟩
      have hne : start + k ≠ m.id := by omega
      rw [Env.lookupId_setIfInBounds_ne hne (some assn)]
      have hge : ρ.size ≤ start + k := by omega
      rw [Env.lookupId_append_right hge, Env.lookupId_replicate_none]
    have hList : ∀ (k : Nat) (ts : List SyntaxTree) (ρCur : Env),
        (∀ t ∈ ts, sizeOf t < sizeOf (SyntaxTree.node d idx args)) →
        k + ts.length ≤ args.size →
        ρ1.size ≤ ρCur.size →
        (∀ j, k ≤ j → j < args.size → Env.lookupId ρCur (start + j) = none) →
        let cs : List MVar := ts.zipIdx.map fun (_, off) ↦ MVar.mk (start + (k + off)) [] #[]
        ρCur.size ≤ (materializeFreshList cs ts ρCur).size ∧
        Env.Extends ρCur (materializeFreshList cs ts ρCur) ∧
        (∀ (off : Nat) (c : MVar) (t : SyntaxTree),
          cs[off]? = some c → ts[off]? = some t →
          Env.Realizes (materializeFreshList cs ts ρCur) c t) ∧
        (∀ j < ρCur.size, (∀ off < ts.length, j ≠ start + (k + off)) →
          Env.lookupId (materializeFreshList cs ts ρCur) j = Env.lookupId ρCur j) := by
      intro k ts
      induction ts generalizing k with
      | nil =>
        intro ρCur _ _ _ _
        exact ⟨Nat.le_refl _, Env.Extends.refl ρCur, fun _ _ _ h _ ↦ by simp at h, fun _ _ _ ↦ rfl⟩
      | cons t ts' ih =>
        intro ρCur hszT hkLen hSzLe hUnass
        have hZip :
            ((t :: ts').zipIdx.map fun (_, off) ↦ MVar.mk (start + (k + off)) [] #[]) =
            MVar.mk (start + k) [] #[] ::
              (ts'.zipIdx.map fun (_, off) ↦ MVar.mk (start + (k + 1 + off)) [] #[]) := by
          simp only [List.zipIdx_cons, List.map_cons, Nat.add_zero]
          congr 1
          rw [List.zipIdx_eq_map_add, List.map_map]
          apply List.map_congr_left
          intro p _
          dsimp only [Function.comp_apply]
          congr 1
          omega
        have hkLt : k < args.size := by simp at hkLen; omega
        have hIdLt : (MVar.mk (start + k) [] #[]).id < ρCur.size := by
          have := (hChildInit k hkLt).1; change start + k < ρCur.size; omega
        have hNoneK : Env.lookup ρCur (MVar.mk (start + k) [] #[]) = none :=
          hUnass k (Nat.le_refl k) hkLt
        have hHead :=
          have : sizeOf t < 1 + d + idx + sizeOf args := by
            have h := hszT t List.mem_cons_self
            simp only [SyntaxTree.node.sizeOf_spec] at h
            exact h
          materializeFresh_spec t (MVar.mk (start + k) [] #[]) ρCur hIdLt hNoneK
        let ρNext := materializeFresh (MVar.mk (start + k) [] #[]) t ρCur
        have hSzNext : ρCur.size ≤ ρNext.size := hHead.1
        have hUnassNext : ∀ j, k + 1 ≤ j → j < args.size →
            Env.lookupId ρNext (start + j) = none := by
          intro j hj1 hj2
          have hjLtCur : start + j < ρCur.size := by
            have := (hChildInit j hj2).1; omega
          have hne : start + j ≠ (MVar.mk (start + k) [] #[]).id := by
            change start + j ≠ start + k; omega
          exact (hHead.2.2.2 (start + j) hjLtCur hne).trans (hUnass j (by omega) hj2)
        have hTail := ih (k + 1) ρNext
          (fun t' ht' ↦ hszT t' (List.mem_cons_of_mem t ht'))
          (by simp at hkLen ⊢; omega) (Nat.le_trans hSzLe hSzNext) hUnassNext
        dsimp only at hHead hTail ⊢
        rw [hZip]
        simp only [materializeFreshList]
        refine ⟨Nat.le_trans hSzNext hTail.1, hHead.2.1.trans hTail.2.1, ?_, ?_⟩
        · intro off c t' hc ht'
          cases off with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hc ht'
            subst hc; subst ht'
            exact hHead.2.2.1.mono hTail.2.1
          | succ off' =>
            exact hTail.2.2.1 off' c t' hc ht'
        · intro j hjCur hjNe
          have hne0 : j ≠ (MVar.mk (start + k) [] #[]).id := by
            have := hjNe 0 (by simp); change j ≠ start + k; omega
          have hneTail : ∀ off < ts'.length, j ≠ start + (k + 1 + off) := by
            intro off hoff
            have := hjNe (off + 1) (by simp; omega)
            omega
          exact (hTail.2.2.2 j (Nat.lt_of_lt_of_le hjCur hSzNext) hneTail).trans
            (hHead.2.2.2 j hjCur hne0)
    have hChildToList : childMVars.toList =
        args.toList.zipIdx.map fun (_, off) ↦ MVar.mk (start + (0 + off)) [] #[] := by
      simp only [childMVars, Array.toList_map, Array.toList_zipIdx, Nat.zero_add]
    have hRes := hList 0 args.toList ρ1 (fun t ht ↦ sizeOf_lt_node_of_mem ht)
      (by simp) (Nat.le_refl _) (fun j _ hj ↦ (hChildInit j hj).2)
    dsimp only at hRes
    change ρ.size ≤ (materializeFreshList childMVars.toList args.toList ρ1).size ∧
      Env.Extends ρ (materializeFreshList childMVars.toList args.toList ρ1) ∧
      Env.Realizes (materializeFreshList childMVars.toList args.toList ρ1) m (.node d idx args) ∧
      ∀ j < ρ.size, j ≠ m.id →
        Env.lookupId (materializeFreshList childMVars.toList args.toList ρ1) j = Env.lookupId ρ j
    rw [hChildToList]
    refine ⟨Nat.le_trans (hSz1 ▸ hSz0) hRes.1, (hExt0.trans hExt1).trans hRes.2.1, ?_, ?_⟩
    · refine .node (hRes.2.1.lookup hLookM1) (by simp [assn, childMVars]) ?_
      intro i c t hc ht
      have hcL : (args.toList.zipIdx.map fun (_, off) ↦ MVar.mk (start + (0 + off)) [] #[])[i]? =
          some c := by rw [← hChildToList]; simpa [assn] using hc
      exact hRes.2.2.1 i c t hcL (by simpa using ht)
    · intro j hj hjm
      have hjLt1 : j < ρ1.size := by
        simp only [ρ1, ρ0, Array.size_setIfInBounds, Array.size_append, Array.size_replicate]; omega
      have hneChild : ∀ off < args.toList.length, j ≠ start + (0 + off) := fun off _ ↦ by omega
      have h1 := hRes.2.2.2 j hjLt1 hneChild
      have h2 : Env.lookupId ρ1 j = Env.lookupId ρ j := by
        rw [Env.lookupId_setIfInBounds_ne hjm (some assn), Env.lookupId_append_left hj]
      exact h1.trans h2
termination_by τ => sizeOf τ

/-- Constructively extend any environment `ρ_cur` agreeing with `ρ` on `Reachable ρ m` to realize
target syntax tree `τ` at `m`, touching only unassigned descendants of `m` below `ρ_cur.size`. -/
theorem exists_realizing_extension_aux {ρ : Env} {pos : Nat} {root : MVar}
    (hmono : Env.StrictlyMonotoneIds ρ pos root)
    (hpos : pos ≤ ρ.size)
    (hid : ∀ m₁ m₂, MVar.Reachable ρ root m₁ → MVar.Reachable ρ root m₂ → m₁.id = m₂.id → m₁ = m₂)
    (htree : TreeUnique ρ root) :
    ∀ {m : MVar} {τ : SyntaxTree},
      Env.PartialMatches ρ m τ →
      MVar.Reachable ρ root m →
      ∀ (ρ_cur : Env),
        ρ.size ≤ ρ_cur.size →
        (∀ x, MVar.Reachable ρ m x → Env.lookup ρ_cur x = Env.lookup ρ x) →
        ∃ ρ_ext, ρ_cur.size ≤ ρ_ext.size ∧ Env.Extends ρ_cur ρ_ext ∧ Env.Realizes ρ_ext m τ ∧
          ∀ j < ρ_cur.size, (∀ x, MVar.Reachable ρ m x → Env.lookup ρ x = none → x.id ≠ j) →
            Env.lookupId ρ_ext j = Env.lookupId ρ_cur j := by
  intro m τ hpm
  induction hpm with
  | @unassigned m τ hnone hws =>
    intro hmRoot ρ_cur hsz hagree
    have hmLt : m.id < ρ_cur.size :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hmono.1 m hmRoot) hpos) hsz
    have hmNoneCur : Env.lookup ρ_cur m = none := (hagree m .refl).trans hnone
    have hSpec := materializeFresh_spec τ m ρ_cur hmLt hmNoneCur
    exact ⟨materializeFresh m τ ρ_cur, hSpec.1, hSpec.2.1, hSpec.2.2.1,
      fun j hj hne ↦ hSpec.2.2.2 j hj (hne m .refl hnone).symm⟩
  | @assigned m assn args hassn hws hsize hargs ih =>
    intro hmRoot ρ_cur hsz hagree
    have hSibFold : ∀ (k : Nat), k ≤ assn.args.size →
        ∃ ρ_end, ρ_cur.size ≤ ρ_end.size ∧ Env.Extends ρ_cur ρ_end ∧
          (∀ i < k, ∀ c t, assn.args[i]? = some c → args[i]? = some t →
            Env.Realizes ρ_end c t) ∧
          (∀ j < ρ_cur.size, (∀ i < k, ∀ c, assn.args[i]? = some c →
              ∀ x, MVar.Reachable ρ c x → Env.lookup ρ x = none → x.id ≠ j) →
            Env.lookupId ρ_end j = Env.lookupId ρ_cur j) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨ρ_cur, Nat.le_refl _, Env.Extends.refl ρ_cur, fun i hi ↦ by omega,
          fun _ _ _ ↦ rfl⟩
      | succ k ihk =>
        intro hkLe
        rcases ihk (by omega) with ⟨ρ_prev, hSzPrev, hExtPrev, hRealPrev, hAgreePrev⟩
        have hkLt : k < assn.args.size := by omega
        have hkLtArgs : k < args.size := hsize ▸ hkLt
        let ck := assn.args[k]
        let tk := args[k]
        have hck : assn.args[k]? = some ck := Array.getElem?_eq_getElem hkLt
        have htk : args[k]? = some tk := Array.getElem?_eq_getElem hkLtArgs
        have hckRoot : MVar.Reachable ρ root ck := .child hmRoot hassn (Array.mem_of_getElem? hck)
        have hAgreeCk : ∀ x, MVar.Reachable ρ ck x → Env.lookup ρ_prev x = Env.lookup ρ x := by
          intro x hx
          have hxRoot : MVar.Reachable ρ root x := reachable_trans hckRoot hx
          have hxLt : x.id < ρ_cur.size :=
            Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hmono.1 x hxRoot) hpos) hsz
          have hxM : MVar.Reachable ρ m x :=
            reachable_trans (.child .refl hassn (Array.mem_of_getElem? hck)) hx
          refine (hAgreePrev x.id hxLt ?_).trans (hagree x hxM)
          intro i hi c hci y hy _ hyEq
          have hyRoot : MVar.Reachable ρ root y :=
            reachable_trans (.child hmRoot hassn (Array.mem_of_getElem? hci)) hy
          have hyEqX : y = x := hid y x hyRoot hxRoot hyEq
          subst hyEqX
          exact not_reachable_sibling hmono htree hmRoot hassn hci hck (by omega) y hy hx
        rcases ih k ck tk hck htk hckRoot ρ_prev (Nat.le_trans hsz hSzPrev) hAgreeCk with
          ⟨ρ_next, hSzNext, hExtNext, hRealNext, hAgreeNext⟩
        refine ⟨ρ_next, Nat.le_trans hSzPrev hSzNext, hExtPrev.trans hExtNext, ?_, ?_⟩
        · intro i hi c t hc ht
          by_cases hik : i = k
          · subst hik
            rw [hck] at hc; injection hc with e1; subst e1
            rw [htk] at ht; injection ht with e2; subst e2
            exact hRealNext
          · exact (hRealPrev i (by omega) c t hc ht).mono hExtNext
        · intro j hj hne
          have h1 : Env.lookupId ρ_next j = Env.lookupId ρ_prev j :=
            hAgreeNext j (Nat.lt_of_lt_of_le hj hSzPrev) fun x hx hnx ↦
              hne k (Nat.lt_succ_self k) ck hck x hx hnx
          have h2 : Env.lookupId ρ_prev j = Env.lookupId ρ_cur j :=
            hAgreePrev j hj fun i hi c hc x hx hnx ↦ hne i (by omega) c hc x hx hnx
          exact h1.trans h2
    rcases hSibFold assn.args.size (Nat.le_refl _) with
      ⟨ρ_end, hSzEnd, hExtEnd, hRealEnd, hAgreeEnd⟩
    have hLookM : Env.lookup ρ_end m = some assn :=
      hExtEnd.lookup ((hagree m .refl).trans hassn)
    refine ⟨ρ_end, hSzEnd, hExtEnd, .node hLookM hsize ?_, ?_⟩
    · intro i c t hc ht
      have hi : i < assn.args.size := (Array.getElem?_eq_some_iff.mp hc).1
      exact hRealEnd i hi c t hc ht
    · intro j hj hne
      apply hAgreeEnd j hj
      intro i _ c hc x hx hnx
      exact hne x (reachable_trans (.child .refl hassn (Array.mem_of_getElem? hc)) hx) hnx

/-- Every partial match `Env.PartialMatches s.assignments root τ` under valid tree invariants
extends to a complete environment `ρ_ext` realizing `τ` at `root`. -/
theorem exists_realizing_extension {root : MVar} {pos : Nat} {s : CanonicalState} {τ : SyntaxTree}
    (hInv : SearchStateInv root pos s)
    (hpm : Env.PartialMatches s.assignments root τ) :
    ∃ ρ_ext, Env.Extends s.assignments ρ_ext ∧ Env.Realizes ρ_ext root τ := by
  rcases exists_realizing_extension_aux hInv.mono hInv.pos_le hInv.id_inj hInv.tree hpm .refl
    s.assignments (Nat.le_refl _) (fun _ _ ↦ rfl) with ⟨ρ_ext, _, hExt, hReal, _⟩
  exact ⟨ρ_ext, hExt, hReal⟩

end Papers.arxiv_2603_01463

end
