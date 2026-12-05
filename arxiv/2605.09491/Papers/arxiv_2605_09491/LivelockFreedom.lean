module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kiyoshi Hashimoto, Alexanna Little
   Berg, Priyaa Varshinee Srinivasan, "Categorical Message Passing Language (CaMPL) for
   programmers", arXiv:2605.09491, https://arxiv.org/abs/2605.09491. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09491.Semantics
public import Cslib.Foundations.Semantics.LTS.OmegaExecution

/-!
# Livelock Freedom for Formal Recursion-Free CaMPL (`Cslib.LTS.OmegaExecution`)

This module formalizes the livelock-freedom / strong-normalization property stated in
`arXiv:2605.09491` (Abstract, lines 170–171; §1, lines 195–196): disallowing general recursion
(`Proc.IsRecursionFree`) guarantees that no infinite execution (`Cslib.LTS.OmegaExecution`) exists,
and every run terminates within `networkSize net₀` steps.

All declarations live inside `namespace Papers.arxiv_2605_09491` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_09491

mutual
  /-- Structural AST size of a CaMPL process, used as the termination energy for the formal
  recursion-free fragment. -/
  @[expose]
  def procSize : Proc → ℕ
    | .halt _ | .ident _ _ => 1
    | .close _ k | .neg _ _ k | .put _ _ k | .get _ _ k | .split _ _ _ k | .hput _ _ k =>
      1 + procSize k
    | .fork _ _ _ _ p₁ _ _ _ p₂ | .plug _ _ _ _ p₁ _ _ p₂ =>
      1 + procSize p₁ + procSize p₂
    | .hcase _ bs | .race bs => 1 + branchListMaxSize bs
    | .call _ _ _ _ | .use _ _ _ _ => 1

  /-- Maximum `procSize` across all branches of an `hcase` or `race`. -/
  @[expose]
  def branchListMaxSize : List (String × Proc) → ℕ
    | [] => 0
    | (_, p) :: bs => max (procSize p) (branchListMaxSize bs)
end

mutual
  /-- Predicate identifying the formal recursion-free fragment of CaMPL (disallowing `call` and
  higher-order `use`, matching `arXiv:2605.09491` Abstract L170–171 & §1 L195–196). -/
  @[expose]
  def Proc.IsRecursionFree : Proc → Prop
    | .halt _ | .ident _ _ => True
    | .close _ k | .neg _ _ k | .put _ _ k | .get _ _ k | .split _ _ _ k | .hput _ _ k =>
      k.IsRecursionFree
    | .fork _ _ _ _ p₁ _ _ _ p₂ | .plug _ _ _ _ p₁ _ _ p₂ =>
      p₁.IsRecursionFree ∧ p₂.IsRecursionFree
    | .hcase _ bs | .race bs => branchListIsRecursionFree bs
    | .call _ _ _ _ | .use _ _ _ _ => False

  /-- Every branch body in a branch list is recursion-free. -/
  @[expose]
  def branchListIsRecursionFree : List (String × Proc) → Prop
    | [] => True
    | (_, p) :: bs => p.IsRecursionFree ∧ branchListIsRecursionFree bs
end

/-- Total AST size across all active processes in a runtime network. -/
@[expose]
def networkSize (net : Network) : ℕ :=
  (net.procs.map (fun u ↦ procSize u.body)).sum

/-- A runtime network lies in the formal recursion-free fragment when every active process body
satisfies `Proc.IsRecursionFree`. -/
@[expose]
def RecursionFreeNet (net : Network) : Prop :=
  ∀ u ∈ net.procs, u.body.IsRecursionFree

private lemma procSize_pos (p : Proc) : 0 < procSize p := by
  cases p <;> simp [procSize]

private lemma closeAction_some_eq {p k : Proc} {ch : String}
    (h : closeAction p ch = some (some k)) : p = .close ch k := by
  rcases closeAction_eq_some_iff.1 h with ⟨_, hnone⟩ | ⟨k', hp, hsome⟩
  · cases hnone
  · cases hsome; exact hp

private lemma closeAction_some_size {p k : Proc} {ch : String}
    (h : closeAction p ch = some (some k)) : procSize k < procSize p := by
  rw [closeAction_some_eq h]
  simp [procSize]

private lemma optClose_sum_lt {u : ProcNode} {ch : String} {optK : Option Proc}
    {f : Proc → ProcNode} (hbody : ∀ k, (f k).body = k)
    (hact : closeAction u.body ch = some optK) :
    ((match optK with | some k => [f k] | none => []).map
      (fun p : ProcNode ↦ procSize p.body)).sum < procSize u.body := by
  cases optK with
  | none =>
    simp only [List.map_nil, List.sum_nil]
    exact procSize_pos u.body
  | some k =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hbody]
    exact closeAction_some_size hact

private lemma branchListMaxSize_ge_of_mem :
    ∀ {bs : List (String × Proc)} {k : String} {p : Proc},
      (k, p) ∈ bs → procSize p ≤ branchListMaxSize bs
  | [], _, _, h => nomatch h
  | (_, q) :: bs, k, p, h => by
    rcases List.mem_cons.1 h with heq | hmem
    · rcases Prod.mk.inj heq with ⟨_, rfl⟩
      exact le_max_left _ _
    · exact le_trans (branchListMaxSize_ge_of_mem hmem) (le_max_right _ _)

private lemma branchListIsRecursionFree_of_mem :
    ∀ {bs : List (String × Proc)} {k : String} {p : Proc},
      branchListIsRecursionFree bs → (k, p) ∈ bs → p.IsRecursionFree
  | [], _, _, _, h => nomatch h
  | (_, q) :: bs, k, p, hrf, h => by
    rcases List.mem_cons.1 h with heq | hmem
    · rcases Prod.mk.inj heq with ⟨_, rfl⟩
      exact hrf.1
    · exact branchListIsRecursionFree_of_mem hrf.2 hmem

private lemma mem_of_assocLookup_rf {α : Type} {l : List (String × α)} {k : String} {v : α}
    (h : assocLookup l k = some v) : (k, v) ∈ l :=
  mem_of_assocLookup_eq_some h

/-- The total process size of `initNetwork body` equals `procSize body`. -/
@[simp]
theorem networkSize_initNetwork (body : Proc) :
    networkSize (initNetwork body) = procSize body := by
  simp [networkSize]

private lemma networkSize_perm {l₁ l₂ : List ProcNode} (h : l₁.Perm l₂) :
    (l₁.map (fun u ↦ procSize u.body)).sum = (l₂.map (fun u ↦ procSize u.body)).sum :=
  (h.map _).sum_eq

/-- `RecursionFreeNet` is a transition invariant of `camplLTS prog`. -/
theorem recursionFreeNet_trInv (prog : Program) :
    (camplLTS prog).TrInv RecursionFreeNet := by
  intro net μ net' hstep hrf
  have hhead : ∀ {u : ProcNode} {rest : List ProcNode},
      net.procs.Perm (u :: rest) → u.body.IsRecursionFree :=
    fun hp ↦ hrf _ (hp.mem_iff.2 (List.mem_cons_self ..))
  have hsnd : ∀ {u v : ProcNode} {rest : List ProcNode},
      net.procs.Perm (u :: v :: rest) → v.body.IsRecursionFree :=
    fun hp ↦ hrf _ (hp.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hrest : ∀ {u v : ProcNode} {rest : List ProcNode} {q : ProcNode},
      net.procs.Perm (u :: v :: rest) → q ∈ rest → q.body.IsRecursionFree :=
    fun hp hq ↦ hrf _ (hp.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
  cases hstep with
  | commPut hpermP _ _ _ _ _ _ hbu hbv _ =>
    have hu := hhead hpermP; have hv := hsnd hpermP
    rw [hbu] at hu; rw [hbv] at hv
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hr
    · exact hu
    · exact hv
    · exact hrest hpermP hr
  | commGet hpermP _ _ _ _ _ _ hbv hbu _ =>
    have hu := hhead hpermP; have hv := hsnd hpermP
    rw [hbu] at hu; rw [hbv] at hv
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hr
    · exact hu
    · exact hv
    · exact hrest hpermP hr
  | handleProto hpermP _ _ _ _ _ _ hbu hbv _ hlook =>
    have hu := hhead hpermP; have hv := hsnd hpermP
    rw [hbu] at hu; rw [hbv] at hv
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hr
    · exact hu
    · exact branchListIsRecursionFree_of_mem hv (mem_of_assocLookup_rf hlook)
    · exact hrest hpermP hr
  | handleCoproto hpermP _ _ _ _ _ _ hbv hbu _ hlook =>
    have hu := hhead hpermP; have hv := hsnd hpermP
    rw [hbu] at hu; rw [hbv] at hv
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hr
    · exact branchListIsRecursionFree_of_mem hu (mem_of_assocLookup_rf hlook)
    · exact hv
    · exact hrest hpermP hr
  | closeTopBot hpermP _hpermC _hty _hout _hin _hpu _hpv hactU hactV _hnilU _hnilV =>
    rename_i u vNode _ _ _ _ _ _ _ optKU optKV
    have hu := hhead hpermP; have hv := hsnd hpermP
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with (hq1 | hq2) | hr
    · cases optKU with
      | none => simp at hq1
      | some kU =>
        simp only [List.mem_singleton] at hq1
        subst hq1
        rw [closeAction_some_eq hactU] at hu
        exact hu
    · cases optKV with
      | none => simp at hq2
      | some kV =>
        simp only [List.mem_singleton] at hq2
        subst hq2
        rw [closeAction_some_eq hactV] at hv
        exact hv
    · exact hrest hpermP hr
  | forkSplitTensor hpermP _ _ _ _ _ _ _ _ _ _ _ _ hbu hbv =>
    have hu := hhead hpermP; have hv := hsnd hpermP
    rw [hbu] at hu; rw [hbv] at hv
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | hr
    · exact hu.1
    · exact hu.2
    · exact hv
    · exact hrest hpermP hr
  | splitForkPar hpermP _ _ _ _ _ _ _ _ _ _ _ _ hbu hbv =>
    have hu := hhead hpermP; have hv := hsnd hpermP
    rw [hbu] at hu; rw [hbv] at hv
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | hr
    · exact hu
    · exact hv.1
    · exact hv.2
    · exact hrest hpermP hr
  | negFlip hpermP _ _ _ _ _ _ hbu hbv =>
    have hu := hhead hpermP; have hv := hsnd hpermP
    rw [hbu] at hu; rw [hbv] at hv
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hr
    · exact hu
    · exact hv
    · exact hrest hpermP hr
  | identFuse hpermP _ _ _ _ _ _ _ _ _ _ =>
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hr
    · dsimp only
      exact hrf _ (hpermP.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · dsimp only
      exact hrf _ (hpermP.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    · exact hrf _ (hpermP.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))
  | plugSpawn hpermP _ _ _ _ _ _ hbu =>
    have hu := hhead hpermP
    rw [hbu] at hu
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hr
    · exact hu.1
    · exact hu.2
    · exact hrf _ (hpermP.mem_iff.2 (List.mem_cons_of_mem _ hr))
  | racePut hpermP _ _ _ _ _ _ _ hbv hmem =>
    have hu := hhead hpermP; have hv := hsnd hpermP
    rw [hbv] at hv
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hr
    · exact hu
    · exact branchListIsRecursionFree_of_mem hv hmem
    · exact hrest hpermP hr
  | raceGet hpermP _ _ _ _ _ _ _ hbu hmem =>
    have hu := hhead hpermP; have hv := hsnd hpermP
    rw [hbu] at hu
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hr
    · exact branchListIsRecursionFree_of_mem hu hmem
    · exact hv
    · exact hrest hpermP hr
  | procCall hpermP hbu _ _ _ _ _ =>
    have hu := hhead hpermP
    rw [hbu] at hu
    exact False.elim hu
  | useStored hpermP hbu _ _ _ _ _ =>
    have hu := hhead hpermP
    rw [hbu] at hu
    exact False.elim hu

/-- Every transition from a `RecursionFreeNet` strictly decreases `networkSize`. -/
theorem step_decreases_networkSize {prog : Program} {net net' : Network} {μ : StepLabel}
    (hrf : RecursionFreeNet net) (hstep : Step prog net μ net') :
    networkSize net' < networkSize net := by
  have hhead : ∀ {u : ProcNode} {rest : List ProcNode},
      net.procs.Perm (u :: rest) → u.body.IsRecursionFree :=
    fun hp ↦ hrf _ (hp.mem_iff.2 (List.mem_cons_self ..))
  cases hstep with
  | commPut hpermP _ _ _ _ _ _ hbu hbv _ =>
    unfold networkSize
    rw [networkSize_perm hpermP]
    simp only [List.map_cons, List.sum_cons, hbu, hbv, procSize]
    omega
  | commGet hpermP _ _ _ _ _ _ hbv hbu _ =>
    unfold networkSize
    rw [networkSize_perm hpermP]
    simp only [List.map_cons, List.sum_cons, hbu, hbv, procSize]
    omega
  | handleProto hpermP _ _ _ _ _ _ hbu hbv _ hlook =>
    unfold networkSize
    rw [networkSize_perm hpermP]
    simp only [List.map_cons, List.sum_cons, hbu, hbv, procSize]
    have hle := branchListMaxSize_ge_of_mem (mem_of_assocLookup_rf hlook)
    omega
  | handleCoproto hpermP _ _ _ _ _ _ hbv hbu _ hlook =>
    unfold networkSize
    rw [networkSize_perm hpermP]
    simp only [List.map_cons, List.sum_cons, hbu, hbv, procSize]
    have hle := branchListMaxSize_ge_of_mem (mem_of_assocLookup_rf hlook)
    omega
  | closeTopBot hpermP _hpermC _hty _hout _hin _hpu _hpv hactU hactV _hnilU _hnilV =>
    rename_i u vNode _ _ _ _ _ restOutU restInV optKU optKV
    unfold networkSize
    rw [networkSize_perm hpermP]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have hU := optClose_sum_lt (f := fun kU ↦ { u with outBind := restOutU, body := kU })
      (fun _ ↦ rfl) hactU
    have hV := optClose_sum_lt (f := fun kV ↦ { vNode with inBind := restInV, body := kV })
      (fun _ ↦ rfl) hactV
    cases optKU <;> cases optKV <;> simp only [] at hU hV ⊢ <;> omega
  | forkSplitTensor hpermP _ _ _ _ _ _ _ _ _ _ _ _ hbu hbv =>
    unfold networkSize
    rw [networkSize_perm hpermP]
    simp only [List.map_cons, List.sum_cons, hbu, hbv, procSize]
    omega
  | splitForkPar hpermP _ _ _ _ _ _ _ _ _ _ _ _ hbu hbv =>
    unfold networkSize
    rw [networkSize_perm hpermP]
    simp only [List.map_cons, List.sum_cons, hbu, hbv, procSize]
    omega
  | negFlip hpermP _ _ _ _ _ _ hbu hbv =>
    unfold networkSize
    rw [networkSize_perm hpermP]
    simp only [List.map_cons, List.sum_cons, hbu, hbv, procSize]
    omega
  | identFuse hpermP _ hbu _ _ _ _ _ _ _ _ =>
    unfold networkSize
    rw [networkSize_perm hpermP]
    simp only [List.map_cons, List.sum_cons, hbu, procSize]
    omega
  | plugSpawn hpermP _ _ _ _ _ _ hbu =>
    unfold networkSize
    rw [networkSize_perm hpermP]
    simp only [List.map_cons, List.sum_cons, hbu, procSize]
    omega
  | racePut hpermP _ _ _ _ _ _ _ hbv hmem =>
    unfold networkSize
    rw [networkSize_perm hpermP]
    simp only [List.map_cons, List.sum_cons, hbv, procSize]
    have hle := branchListMaxSize_ge_of_mem hmem
    omega
  | raceGet hpermP _ _ _ _ _ _ _ hbu hmem =>
    unfold networkSize
    rw [networkSize_perm hpermP]
    simp only [List.map_cons, List.sum_cons, hbu, procSize]
    have hle := branchListMaxSize_ge_of_mem hmem
    omega
  | procCall hpermP hbu _ _ _ _ _ =>
    have hu := hhead hpermP; rw [hbu] at hu; exact False.elim hu
  | useStored hpermP hbu _ _ _ _ _ =>
    have hu := hhead hpermP; rw [hbu] at hu; exact False.elim hu

/-- **Livelock Freedom Theorem (`arXiv:2605.09491` Abstract L170–171, §1 L195–196)**:
no formal recursion-free CaMPL network admits an infinite execution (`Cslib.LTS.OmegaExecution`).
Every execution terminates in at most `networkSize net₀` steps. -/
theorem formal_livelock_freedom {prog : Program} {net₀ : Network}
    (h₀ : RecursionFreeNet net₀) :
    ¬ ∃ ss μs, (camplLTS prog).OmegaExecution ss μs ∧ ss 0 = net₀ := by
  rintro ⟨ss, μs, hω, hinit⟩
  have hInv : ∀ n, RecursionFreeNet (ss n) := by
    intro n
    induction n with
    | zero => simpa [hinit] using h₀
    | succ n ih => exact recursionFreeNet_trInv prog (ss n) (μs n) (ss (n + 1)) (hω n) ih
  have hstrict : ∀ n, networkSize (ss (n + 1)) < networkSize (ss n) :=
    fun n ↦ step_decreases_networkSize (hInv n) (hω n)
  have hle : ∀ n, networkSize (ss n) + n ≤ networkSize (ss 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hstrict n
      omega
  have hcontra := hle (networkSize (ss 0) + 1)
  omega

/-- Bounded termination length: every multistep trace from a `RecursionFreeNet` has length at most
`networkSize net₀`. -/
theorem recursionFree_trace_length_le {prog : Program} {net₀ net₁ : Network}
    {μs : List StepLabel} (h₀ : RecursionFreeNet net₀)
    (hmtr : (camplLTS prog).MTr net₀ μs net₁) :
    μs.length ≤ networkSize net₀ := by
  induction hmtr with
  | refl => simp
  | @stepL s₁ μ s₂ μs s₃ hstep _ ih =>
    have hrf₂ := recursionFreeNet_trInv prog s₁ μ s₂ hstep h₀
    have hlt := step_decreases_networkSize h₀ hstep
    have hih := ih hrf₂
    simp only [List.length_cons]
    omega

end Papers.arxiv_2605_09491
