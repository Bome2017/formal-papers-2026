module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Schulz, "Parallel Communicating Finite
   Automata: The Non-Forgetting Model", arXiv:2606.26684, https://arxiv.org/abs/2606.26684, DOI:
   https://doi.org/10.4204/EPTCS.446.6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26684.MultiHeadReturning

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Subsingleton
import Mathlib.Tactic.Linarith


/-!
# Non-Returning Multi-Head Simulations (Theorems 5–6 and Corollary 2)

Formalization of Theorems 5–6 and Corollary 2 (`main.tex:462-530`) of Jana Schulz,
*"Parallel Communicating Finite Automata: The Non-Forgetting Model"* (`arXiv:2606.26684`).

## Main results

* `kNFALang_subset_nfCPCFALang` (Theorem 5, `\label{Th-kFA-in-nfCPCFAk}`):
  `ℒ(k-NFA) ⊆ ℒ(nfCPCFA(k))` for all `k ≥ 1`.
* `nfCPCFALang_eq_kNFALang` (Corollary 2, `\label{Cor-nfCPCFAk=kNFA}`):
  `ℒ(nfCPCFA(k)) = ℒ(k-NFA)` for all `k ≥ 1`.
* `nfPCFA_family_equalities` (Theorem 6, `main.tex:519-530`):
  `ℒ(nfPCFA(k)) = ℒ(nfRPCFA(k)) = ℒ(k-NFA)` and `ℒ(nfDPCFA(k)) = ℒ(nfDRPCFA(k)) = ℒ(k-DFA)`
  for all `k ≥ 1` (including the direct deterministic non-centralized simulation
  `ℒ(k-DFA) ⊆ ℒ(nfDPCFA(k))`).
-/

public section

namespace Papers.arxiv_2606_26684

universe u v

private inductive StepN {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | zero (a : α) : StepN R 0 a a
  | succ {n : ℕ} {a b c : α} : R a b → StepN R n b c → StepN R (n + 1) a c

private theorem reflTransGen_iff_exists_stepN {α : Type*} {R : α → α → Prop} {a b : α} :
    Relation.ReflTransGen R a b ↔ ∃ n, StepN R n a b := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .zero _⟩
    | head hab _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, .succ hab hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | zero _ => exact .refl
    | succ hab _ ih => exact .head hab ih

/-! ### Construction B: `k-NFA → nfCPCFA(k)` (Theorem 5 & Corollary 2) -/

section NonReturningCentralized

variable {k : ℕ} {α : Type u} {S : Type v}

private def nextMod (hk : 1 ≤ k) (j : Fin k) : Fin k :=
  ⟨(j.val + 1) % k, Nat.mod_lt _ hk⟩

/-- Control-component states for the non-returning centralized simulation of a `k`-NFA
(Theorem 5, `main.tex:462-510`). -/
inductive NrCtrlState (k : ℕ) (α : Type u) (S : Type v) : Type (max u v)
  | init
  | run (cnt : Fin k) (s : S) (need : Fin k → Bool) (sym : Fin k → TapeSymbol α)

/-- Head-component states for the non-returning centralized simulation of a `k`-NFA. -/
inductive NrHeadState (k : ℕ) (α : Type u) : Type u
  | init
  | run (cnt : Fin k) (sym : TapeSymbol α) (moved : Bool)

instance instFiniteNrCtrlState [Finite α] [Finite S] : Finite (NrCtrlState k α S) := by
  refine Finite.of_equiv (Unit ⊕ (Fin k × S × (Fin k → Bool) × (Fin k → TapeSymbol α))) ?_
  exact
    { toFun := fun x => match x with
        | .inl () => .init
        | .inr (cnt, s, need, sym) => .run cnt s need sym
      invFun := fun st => match st with
        | .init => .inl ()
        | .run cnt s need sym => .inr (cnt, s, need, sym)
      left_inv := fun x => by cases x with | inl u => cases u; rfl | inr _ => rfl
      right_inv := fun st => by cases st <;> rfl }

instance instFiniteNrHeadState [Finite α] : Finite (NrHeadState k α) := by
  refine Finite.of_equiv (Unit ⊕ (Fin k × TapeSymbol α × Bool)) ?_
  exact
    { toFun := fun x => match x with
        | .inl () => .init
        | .inr (cnt, σ, m) => .run cnt σ m
      invFun := fun st => match st with
        | .init => .inl ()
        | .run cnt σ m => .inr (cnt, σ, m)
      left_inv := fun x => by cases x with | inl u => cases u; rfl | inr _ => rfl
      right_inv := fun st => by cases st <;> rfl }

/-- Simulate a `k`-NFA `M` (for `k ≥ 1`) by a centralized non-returning `nfCPCFA(k)`
(Theorem 5, `\label{Th-kFA-in-nfCPCFAk}`, `main.tex:462-510`). -/
def MultiHeadFA.toNfCPCFA (hk : 1 ≤ k) (M : MultiHeadFA k α S) :
    NfPCFA k α (fun _ => NrCtrlState k α S ⊕ NrHeadState k α) :=
  let c₀ : Fin k := ⟨0, hk⟩
  { δ := fun i st σ =>
      if hi : i = c₀ then
        match st with
        | .inr _ => ∅
        | .inl .init =>
          {(.innate (.inl (.run c₀ M.init (fun _ => true) (fun _ => σ))), .right)}
        | .inl (.run cnt s need sym) =>
          if hcnt : cnt = c₀ then
            { p | ∃ (t : S) (d : Fin k → Move), (t, d) ∈ M.δ s sym ∧
                p = (.innate (.inl (.run (nextMod hk c₀) t
                  (fun j => decide (d j = .right))
                  (Function.update sym c₀ (if d c₀ = .right then σ else sym c₀)))), d c₀) }
          else
            {(.query (.inl (.run cnt s need sym)) cnt (hi ▸ hcnt), .stay)}
      else
        match st with
        | .inl _ => ∅
        | .inr .init => {(.innate (.inr (.run c₀ σ true)), .right)}
        | .inr (.run cnt τ m) =>
          if cnt = c₀ then
            {(.innate (.inr (.run (nextMod hk c₀) σ true)), .right),
             (.innate (.inr (.run (nextMod hk c₀) τ false)), .stay)}
          else
            {(.innate (.inr (.run (nextMod hk cnt) τ m)), .stay)}
    κ := fun i st j s =>
      if i = c₀ then
        match st, s with
        | .inl (.run cnt s₀ need sym), .inr (.run _ σ' m') =>
          { q | j = cnt ∧ need cnt = m' ∧
            q = .inl (.run (nextMod hk cnt) s₀ need (Function.update sym cnt σ')) }
        | _, _ => ∅
      else ∅
    init := fun i => if i = c₀ then .inl .init else .inr .init
    accept := fun i =>
      if i = c₀ then
        { st | ∃ s need sym, st = .inl (.run c₀ s need sym) ∧ s ∈ M.accept }
      else ∅ }

theorem MultiHeadFA.isCentralized_toNfCPCFA (hk : 1 ≤ k) (M : MultiHeadFA k α S) :
    (M.toNfCPCFA hk).IsCentralized := by
  refine (NfPCFA.isCentralized_iff _).2 ⟨⟨0, hk⟩, (NfPCFA.isCentralizedAt_iff _ ⟨0, hk⟩).2 ?_⟩
  intro i hne st σ st' d hmem
  simp only [MultiHeadFA.toNfCPCFA, hne, ↓reduceDIte] at hmem
  cases st with
  | inl _ => exact False.elim hmem
  | inr hs =>
    cases hs with
    | init =>
      rw [Set.mem_singleton_iff] at hmem
      rcases Prod.mk.inj hmem with ⟨rfl, _⟩; rfl
    | run cnt τ m =>
      by_cases hc : cnt = ⟨0, hk⟩
      · simp only [hc, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h1 | h2
        · rcases Prod.mk.inj h1 with ⟨rfl, _⟩; rfl
        · rcases Prod.mk.inj h2 with ⟨rfl, _⟩; rfl
      · simp only [hc, ↓reduceIte, Set.mem_singleton_iff] at hmem
        rcases Prod.mk.inj hmem with ⟨rfl, _⟩; rfl

/-- Lockstep invariant for Construction B (`MultiHeadFA.toNfCPCFA`):
at counter `cnt = 0` (`⟨0, hk⟩`), `cA` mirrors `cM` exactly; at counter `cnt = r` (`1 ≤ r < k`),
components `1, ..., r - 1` have already been verified against `need` and updated in `sym`,
while components `r, ..., k - 1` hold their guessed move `moved j` and symbol `headSym (cM.tape j)`
when `moved j = need j`. -/
private def NrInv (hk : 1 ≤ k) (M : MultiHeadFA k α S) (w : List α)
    (cA : NfPCFAConfig k α (fun _ => NrCtrlState k α S ⊕ NrHeadState k α)) : Prop :=
  cA = (M.toNfCPCFA hk).initConfig w ∨
  -- Ready at counter `0`
  (∃ (cM : MultiHeadFAConfig k α S) (need : Fin k → Bool),
    Relation.ReflTransGen M.Step (M.initConfig w) cM ∧
    cA.state ⟨0, hk⟩ = .innate (.inl (.run ⟨0, hk⟩ cM.state need (fun i => headSym (cM.tape i)))) ∧
    cA.tape ⟨0, hk⟩ = advanceTape (cM.tape ⟨0, hk⟩) .right ∧
    ∀ j : Fin k, j ≠ ⟨0, hk⟩ →
      ∃ m : Bool,
        cA.state j = .innate (.inr (.run ⟨0, hk⟩ (headSym (cM.tape j)) m)) ∧
        cA.tape j = advanceTape (cM.tape j) .right) ∨
  -- Verification phase (innate) at counter `cnt ≠ 0`
  (∃ (cM : MultiHeadFAConfig k α S) (cnt : Fin k) (need : Fin k → Bool)
      (sym : Fin k → TapeSymbol α) (moved : Fin k → Bool) (hTape : Fin k → List α),
    cnt ≠ ⟨0, hk⟩ ∧
    Relation.ReflTransGen M.Step (M.initConfig w) cM ∧
    cA.state ⟨0, hk⟩ = .innate (.inl (.run cnt cM.state need sym)) ∧
    cA.tape ⟨0, hk⟩ = advanceTape (cM.tape ⟨0, hk⟩) .right ∧
    sym ⟨0, hk⟩ = headSym (cM.tape ⟨0, hk⟩) ∧
    (∀ j : Fin k, j ≠ ⟨0, hk⟩ → j.val < cnt.val →
      moved j = need j ∧ sym j = headSym (cM.tape j)) ∧
    (∀ j : Fin k, j ≠ ⟨0, hk⟩ →
      cA.state j = .innate (.inr (.run cnt (headSym (hTape j)) (moved j))) ∧
      cA.tape j = advanceTape (hTape j) .right ∧
      (moved j = need j → hTape j = cM.tape j))) ∨
  -- Querying component `cnt ≠ 0` (right before communication step)
  (∃ (cM : MultiHeadFAConfig k α S) (cnt : Fin k) (hne : cnt ≠ ⟨0, hk⟩) (need : Fin k → Bool)
      (sym : Fin k → TapeSymbol α) (moved : Fin k → Bool) (hTape : Fin k → List α),
    Relation.ReflTransGen M.Step (M.initConfig w) cM ∧
    cA.state ⟨0, hk⟩ = .query (.inl (.run cnt cM.state need sym)) cnt hne ∧
    cA.tape ⟨0, hk⟩ = advanceTape (cM.tape ⟨0, hk⟩) .right ∧
    sym ⟨0, hk⟩ = headSym (cM.tape ⟨0, hk⟩) ∧
    (∀ j : Fin k, j ≠ ⟨0, hk⟩ → j.val < cnt.val →
      moved j = need j ∧ sym j = headSym (cM.tape j)) ∧
    (∀ j : Fin k, j ≠ ⟨0, hk⟩ →
      cA.state j = .innate (.inr (.run (nextMod hk cnt) (headSym (hTape j)) (moved j))) ∧
      cA.tape j = advanceTape (hTape j) .right ∧
      (moved j = need j → hTape j = cM.tape j)))

private theorem nextMod_eq_zero_iff (hk : 1 ≤ k) (j : Fin k) :
    nextMod hk j = ⟨0, hk⟩ ↔ j.val + 1 = k := by
  constructor
  · intro h
    have hv : (j.val + 1) % k = 0 := congrArg Fin.val h
    have hle : j.val + 1 ≤ k := j.isLt
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · exact heq
  · intro h
    apply Fin.ext
    simp [nextMod, h]

private theorem nextMod_val_of_ne_zero (hk : 1 ≤ k) {j : Fin k} (hne : nextMod hk j ≠ ⟨0, hk⟩) :
    (nextMod hk j).val = j.val + 1 := by
  have hne' : j.val + 1 ≠ k := fun h => hne ((nextMod_eq_zero_iff hk j).2 h)
  have hlt : j.val + 1 < k := lt_of_le_of_ne j.isLt hne'
  simp [nextMod, Nat.mod_eq_of_lt hlt]

theorem MultiHeadFA.language_toNfCPCFA (hk : 1 ≤ k) (M : MultiHeadFA k α S) :
    (M.toNfCPCFA hk).language false = M.language := by
  ext w
  rw [NfPCFA.mem_language_iff, MultiHeadFA.mem_language_iff,
    NfPCFA.accepts_iff, MultiHeadFA.accepts_iff]
  constructor
  · -- Soundness
    rintro ⟨cEnd, hreach, hacc⟩
    rw [NfPCFA.isAcceptingConfig_iff] at hacc
    have hpres : ∀ c₁ c₂, Relation.ReflTransGen ((M.toNfCPCFA hk).Step false) c₁ c₂ →
        NrInv hk M w c₁ → NrInv hk M w c₂ := by
      intro c₁ c₂ hr
      induction hr with
      | refl => exact id
      | @tail cm cn _ hstep ih =>
        intro h1
        rcases ih h1 with rfl | ⟨cM, need, hrcM, hc0, ht0, hheads⟩ |
            ⟨cM, cnt, need, sym, moved, hTape, hcnt_ne, hrcM, hc0, ht0, hs0, hprev, hheads⟩ |
            ⟨cM, cnt, hne, need, sym, moved, hTape, hrcM, hc0, ht0, hs0, hprev, hheads⟩
        · -- Step from `initConfig w`
          cases hstep with
          | comm hq _ _ => rcases hq with ⟨i, hi⟩; simp at hi
          | ordinary _ hord =>
            right; left
            refine ⟨M.initConfig w, fun _ => true, .refl, ?_, ?_, ?_⟩
            · rcases hord ⟨0, hk⟩ with ⟨d, hm0, _⟩
              simp only [NfPCFA.initConfig_state, NfPCFA.initConfig_tape,
                CompState.innateState_innate, MultiHeadFA.toNfCPCFA, ↓reduceDIte, ↓reduceIte,
                Set.mem_singleton_iff] at hm0
              exact congrArg Prod.fst hm0
            · rcases hord ⟨0, hk⟩ with ⟨d, hm0, ht⟩
              simp only [NfPCFA.initConfig_state, NfPCFA.initConfig_tape,
                CompState.innateState_innate, MultiHeadFA.toNfCPCFA, ↓reduceDIte, ↓reduceIte,
                Set.mem_singleton_iff] at hm0
              rcases Prod.mk.inj hm0 with ⟨_, rfl⟩
              exact ht
            · intro j hjne
              rcases hord j with ⟨d, hmj, htj⟩
              simp only [NfPCFA.initConfig_state, NfPCFA.initConfig_tape,
                CompState.innateState_innate, MultiHeadFA.toNfCPCFA, hjne, ↓reduceDIte, ↓reduceIte,
                Set.mem_singleton_iff] at hmj
              rcases Prod.mk.inj hmj with ⟨hs', rfl⟩
              exact ⟨true, hs', htj⟩
        · -- Step from counter `0`
          cases hstep with
          | comm hq _ _ =>
            rcases hq with ⟨i, hi⟩
            by_cases h : i = ⟨0, hk⟩
            · rw [h, hc0] at hi; cases hi
            · rcases hheads i h with ⟨_, hsi, _⟩; rw [hsi] at hi; cases hi
          | ordinary _ hord =>
            rcases hord ⟨0, hk⟩ with ⟨d0, hm0, ht0'⟩
            simp only [hc0, CompState.innateState_innate, MultiHeadFA.toNfCPCFA, ↓reduceDIte] at hm0
            rcases hm0 with ⟨t, d, htM, hpair⟩
            rcases Prod.mk.inj hpair with ⟨hcn0, hd0⟩
            let cM' : MultiHeadFAConfig k α S :=
              { state := t, tape := fun i => advanceTape (cM.tape i) (d i) }
            have hstepM : M.Step cM cM' := (MultiHeadFA.step_iff _ _ _).2 ⟨d, htM, fun _ => rfl⟩
            have hcn_tape0 : cn.tape ⟨0, hk⟩ = advanceTape (cM'.tape ⟨0, hk⟩) .right := by
              rw [ht0', hd0, ht0]; cases hd : d ⟨0, hk⟩ <;> simp [cM', hd]
            by_cases hk1 : nextMod hk ⟨0, hk⟩ = ⟨0, hk⟩
            · -- `k = 1`: no non-zero components, stay at counter `0`
              have hk_eq : k = 1 := ((nextMod_eq_zero_iff hk ⟨0, hk⟩).1 hk1).symm
              right; left
              have hsym_eq : Function.update (fun i => headSym (cM.tape i)) ⟨0, hk⟩
                  (if d ⟨0, hk⟩ = .right then headSym (cm.tape ⟨0, hk⟩)
                   else headSym (cM.tape ⟨0, hk⟩)) =
                  fun i => headSym (cM'.tape i) := by
                funext i
                have hi : i = ⟨0, hk⟩ := Fin.ext (by simp only; omega)
                subst hi
                simp only [Function.update_self, ht0, cM']
                cases d ⟨0, hk⟩ <;> rfl
              refine ⟨cM', fun j => decide (d j = .right), .tail hrcM hstepM,
                by simpa [hk1, hsym_eq] using hcn0, hcn_tape0,
                fun j hjne => False.elim (hjne (Fin.ext (by simp only; omega)))⟩
            · -- `k ≥ 2`: enter verification phase at counter `1 = nextMod hk ⟨0, hk⟩`
              have hval1 : (nextMod hk ⟨0, hk⟩).val = 1 := nextMod_val_of_ne_zero hk hk1
              -- Extract each head component's guessed move and tape
              have hguess : ∀ j : Fin k, ∃ (mj : Bool) (tj : List α),
                  (j ≠ ⟨0, hk⟩ →
                    cn.state j = .innate (.inr (.run (nextMod hk ⟨0, hk⟩) (headSym tj) mj)) ∧
                    cn.tape j = advanceTape tj .right ∧
                    (mj = decide (d j = .right) → tj = cM'.tape j)) := by
                intro j
                by_cases hjne : j = ⟨0, hk⟩
                · exact ⟨false, [], fun h => False.elim (h hjne)⟩
                · rcases hheads j hjne with ⟨m0, hstj, htpj⟩
                  rcases hord j with ⟨dj, hmj, htj⟩
                  simp only [hstj, CompState.innateState_innate, MultiHeadFA.toNfCPCFA, hjne,
                    ↓reduceDIte, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hmj
                  rcases hmj with hp1 | hp2
                  · rcases Prod.mk.inj hp1 with ⟨hs', rfl⟩
                    refine ⟨true, advanceTape (cM.tape j) .right, fun _ =>
                      ⟨by simpa [htpj] using hs', by simpa [htpj] using htj, fun hm => ?_⟩⟩
                    have hdj' : d j = .right := of_decide_eq_true hm.symm
                    simp [cM', hdj']
                  · rcases Prod.mk.inj hp2 with ⟨hs', rfl⟩
                    refine ⟨false, cM.tape j, fun _ =>
                      ⟨hs', by simpa [htpj] using htj, fun hm => ?_⟩⟩
                    have hdj' : d j ≠ .right := of_decide_eq_false hm.symm
                    cases hd_j : d j with
                    | stay => simp [cM', hd_j]
                    | right => exact False.elim (hdj' hd_j)
              choose moved hTape hg using hguess
              right; right; left
              refine ⟨cM', nextMod hk ⟨0, hk⟩, fun j => decide (d j = .right),
                Function.update (fun i => headSym (cM.tape i)) ⟨0, hk⟩
                  (if d ⟨0, hk⟩ = .right then headSym (cm.tape ⟨0, hk⟩)
                   else headSym (cM.tape ⟨0, hk⟩)),
                moved, hTape, hk1, .tail hrcM hstepM, hcn0, hcn_tape0, ?_, ?_,
                fun j hjne => hg j hjne⟩
              · simp only [Function.update_self, ht0, cM']; cases d ⟨0, hk⟩ <;> rfl
              · intro j hjne hjlt
                rw [hval1] at hjlt
                exact False.elim (hjne (Fin.ext (by simp only; omega)))
        · -- Step from innate verification phase at `cnt ≠ 0` → querying `cnt`
          cases hstep with
          | comm hq _ _ =>
            rcases hq with ⟨i, hi⟩
            by_cases h : i = ⟨0, hk⟩
            · rw [h, hc0] at hi; cases hi
            · rw [(hheads i h).1] at hi; cases hi
          | ordinary _ hord =>
            rcases hord ⟨0, hk⟩ with ⟨d0, hm0, ht0'⟩
            simp only [hc0, CompState.innateState_innate, MultiHeadFA.toNfCPCFA, ↓reduceDIte,
              hcnt_ne, Set.mem_singleton_iff] at hm0
            rcases Prod.mk.inj hm0 with ⟨hs0', rfl⟩
            right; right; right
            refine ⟨cM, cnt, hcnt_ne, need, sym, moved, hTape, hrcM,
              hs0', by simpa [ht0] using ht0', hs0, hprev,
              fun j hjne => ?_⟩
            rcases hheads j hjne with ⟨hstj, htpj, hmvj⟩
            rcases hord j with ⟨dj, hmj, htj⟩
            simp only [hstj, CompState.innateState_innate, MultiHeadFA.toNfCPCFA, hjne,
              ↓reduceDIte, hcnt_ne, ↓reduceIte, Set.mem_singleton_iff] at hmj
            rcases Prod.mk.inj hmj with ⟨hsj', rfl⟩
            exact ⟨hsj', by simpa [htpj] using htj, hmvj⟩
        · -- Communication step from querying `cnt ≠ 0`
          cases hstep with
          | ordinary hinn _ =>
            have := (NfPCFAConfig.allInnate_iff _).1 hinn ⟨0, hk⟩
            rw [hc0] at this; exact Bool.noConfusion this
          | comm _ htape hstate =>
            rcases hheads cnt hne with ⟨hst_cnt, htp_cnt, hmv_cnt⟩
            rcases hstate ⟨0, hk⟩ with ⟨p0, hp0, _, hn0⟩
            have hni0 := hn0 (fun h => Bool.noConfusion h.1)
            simp only [hc0, hst_cnt, CompState.innateState_innate, MultiHeadFA.toNfCPCFA,
              ↓reduceIte] at hni0
            rcases hni0 with ⟨_, hmatch, hp0_eq⟩
            have hcnt_tape : hTape cnt = cM.tape cnt := hmv_cnt hmatch.symm
            have hhead_after : ∀ j : Fin k, j ≠ ⟨0, hk⟩ →
                cn.state j = .innate (.inr (.run (nextMod hk cnt) (headSym (hTape j)) (moved j))) ∧
                cn.tape j = advanceTape (hTape j) .right := by
              intro j hjne
              rcases hstate j with ⟨pj, hpj, _, hnj⟩
              have hni := hnj (fun h => Bool.noConfusion h.1)
              rw [(hheads j hjne).1] at hni
              exact ⟨by rw [hpj, hni], by rw [htape, (hheads j hjne).2.1]⟩
            by_cases hwrap : nextMod hk cnt = ⟨0, hk⟩
            · -- Finished checking all `k - 1` head components! Return to counter `0`
              have hlast : cnt.val + 1 = k := (nextMod_eq_zero_iff hk cnt).1 hwrap
              have hsym_all : Function.update sym cnt (headSym (hTape cnt)) =
                  fun i => headSym (cM.tape i) := by
                funext i
                by_cases hic : i = ⟨0, hk⟩
                · rw [hic, Function.update_of_ne hne.symm, hs0]
                · by_cases hi_cnt : i = cnt
                  · rw [hi_cnt, Function.update_self, hcnt_tape]
                  · have hlt : i.val < cnt.val := by
                      have : i.val ≠ cnt.val := fun h => hi_cnt (Fin.ext h)
                      omega
                    rw [Function.update_of_ne hi_cnt, (hprev i hic hlt).2]
              right; left
              refine ⟨cM, need, hrcM, by rw [hp0, hp0_eq, hwrap, hsym_all],
                by rw [htape, ht0], fun j hjne => ?_⟩
              have hmvj : moved j = need j := by
                by_cases hj_cnt : j = cnt
                · rw [hj_cnt, hmatch]
                · have hlt : j.val < cnt.val := by
                    have : j.val ≠ cnt.val := fun h => hj_cnt (Fin.ext h)
                    omega
                  exact (hprev j hjne hlt).1
              have htj_eq : hTape j = cM.tape j := (hheads j hjne).2.2 hmvj
              rcases hhead_after j hjne with ⟨hsj, htpj⟩
              exact ⟨moved j, by simpa [hwrap, htj_eq] using hsj, by simpa [htj_eq] using htpj⟩
            · -- Advance counter from `cnt` to `nextMod hk cnt`
              have hval_next : (nextMod hk cnt).val = cnt.val + 1 := nextMod_val_of_ne_zero hk hwrap
              right; right; left
              refine ⟨cM, nextMod hk cnt, need, Function.update sym cnt (headSym (hTape cnt)),
                moved, hTape, hwrap, hrcM, by rw [hp0, hp0_eq], by rw [htape, ht0],
                by rw [Function.update_of_ne hne.symm, hs0], ?_, fun j hjne =>
                  ⟨(hhead_after j hjne).1, (hhead_after j hjne).2, (hheads j hjne).2.2⟩⟩
              intro j hjne hjlt
              rw [hval_next] at hjlt
              rcases lt_or_eq_of_le (Nat.le_of_lt_succ hjlt) with hlt | heq
              · have hne' : j ≠ cnt := fun h => by subst h; omega
                exact ⟨(hprev j hjne hlt).1,
                  by rw [Function.update_of_ne hne', (hprev j hjne hlt).2]⟩
              · have hjeq : j = cnt := Fin.ext heq
                subst hjeq
                exact ⟨hmatch.symm, by rw [Function.update_self, hcnt_tape]⟩
    have hEnd := hpres _ _ hreach (Or.inl rfl)
    rcases hEnd with hinit | ⟨cM, need, hrcM, hc0, _, _⟩ |
        ⟨_, cnt, _, _, _, _, hcnt_ne, _, hc0, _, _, _, _⟩ |
        ⟨_, _, _, _, _, _, _, _, hc0, _, _, _, _⟩
    · rcases hacc.2 with ⟨i, hiacc, _⟩
      by_cases hi : i = ⟨0, hk⟩
      · subst hi
        simp only [hinit, NfPCFA.initConfig_state, CompState.innateState_innate,
          MultiHeadFA.toNfCPCFA, ↓reduceIte] at hiacc
        rcases hiacc with ⟨_, _, _, hcontra, _⟩; cases hcontra
      · simp [MultiHeadFA.toNfCPCFA, hi] at hiacc
    · rcases hacc.2 with ⟨i, hiacc, hiδ⟩
      by_cases hi : i = ⟨0, hk⟩
      · subst hi
        simp only [hc0, CompState.innateState_innate, MultiHeadFA.toNfCPCFA, ↓reduceIte,
          ↓reduceDIte] at hiacc hiδ
        rcases hiacc with ⟨s', need', sym', hst_eq, hsacc⟩
        cases Sum.inl.inj hst_eq
        refine ⟨cM, hrcM, (MultiHeadFA.isAcceptingConfig_iff _ _).2 ⟨hsacc, ?_⟩⟩
        ext ⟨t, d⟩
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hmem
        have : (CompState.innate (.inl (.run (nextMod hk ⟨0, hk⟩) t (fun j => decide (d j = .right))
            (Function.update (fun i => headSym (cM.tape i)) ⟨0, hk⟩
              (if d ⟨0, hk⟩ = .right then headSym (cEnd.tape ⟨0, hk⟩)
               else headSym (cM.tape ⟨0, hk⟩))))), d ⟨0, hk⟩) ∈
            (M.toNfCPCFA hk).δ ⟨0, hk⟩
              (.inl (.run ⟨0, hk⟩ cM.state need (fun i => headSym (cM.tape i))))
              (headSym (cEnd.tape ⟨0, hk⟩)) := by
          simp only [MultiHeadFA.toNfCPCFA, ↓reduceDIte]
          exact ⟨t, d, hmem, rfl⟩
        simp only [MultiHeadFA.toNfCPCFA, ↓reduceDIte] at this
        rw [hiδ] at this; exact this
      · simp [MultiHeadFA.toNfCPCFA, hi] at hiacc
    · rcases hacc.2 with ⟨i, hiacc, _⟩
      by_cases hi : i = ⟨0, hk⟩
      · subst hi
        simp only [hc0, CompState.innateState_innate, MultiHeadFA.toNfCPCFA, ↓reduceIte] at hiacc
        rcases hiacc with ⟨_, _, _, hst_eq, _⟩
        have hrun_eq := Sum.inl.inj hst_eq
        cases hrun_eq
        exact False.elim (hcnt_ne rfl)
      · simp [MultiHeadFA.toNfCPCFA, hi] at hiacc
    · have := (NfPCFAConfig.allInnate_iff _).1 hacc.1 ⟨0, hk⟩
      rw [hc0] at this; exact Bool.noConfusion this
  · -- Completeness: every accepting run of `M` is simulated by `M.toNfCPCFA hk`
    rintro ⟨cM, hreach, hacc⟩
    rw [MultiHeadFA.isAcceptingConfig_iff] at hacc
    let cStart : NfPCFAConfig k α (fun _ => NrCtrlState k α S ⊕ NrHeadState k α) :=
      { state := fun i =>
          if i = ⟨0, hk⟩ then
            .innate (.inl (.run ⟨0, hk⟩ M.init (fun _ => true) (fun _ => headSym w)))
          else .innate (.inr (.run ⟨0, hk⟩ (headSym w) true))
        tape := fun _ => advanceTape w .right }
    have hstep0 : (M.toNfCPCFA hk).Step false ((M.toNfCPCFA hk).initConfig w) cStart := by
      apply NfPCFA.Step.ordinary ((M.toNfCPCFA hk).initConfig_allInnate w)
      intro i
      by_cases hi : i = ⟨0, hk⟩
      · subst hi; refine ⟨.right, ?_, rfl⟩
        simp [MultiHeadFA.toNfCPCFA, cStart]
      · refine ⟨.right, ?_, rfl⟩
        simp [MultiHeadFA.toNfCPCFA, hi, cStart]
    -- Verification round helper: walk `cnt` from `r` (`1 ≤ r ≤ k`) to `k` (wrapping to `0`)
    have hverify : ∀ rem (cnt : Fin k) (cM' : MultiHeadFAConfig k α S)
        (need : Fin k → Bool) (sym : Fin k → TapeSymbol α),
        cnt ≠ ⟨0, hk⟩ → k - cnt.val = rem →
        sym ⟨0, hk⟩ = headSym (cM'.tape ⟨0, hk⟩) →
        (∀ j : Fin k, j ≠ ⟨0, hk⟩ → j.val < cnt.val → sym j = headSym (cM'.tape j)) →
        let cCur : NfPCFAConfig k α (fun _ => NrCtrlState k α S ⊕ NrHeadState k α) :=
          { state := fun i =>
              if i = ⟨0, hk⟩ then .innate (.inl (.run cnt cM'.state need sym))
              else .innate (.inr (.run cnt (headSym (cM'.tape i)) (need i)))
            tape := fun i => advanceTape (cM'.tape i) .right }
        let cDone : NfPCFAConfig k α (fun _ => NrCtrlState k α S ⊕ NrHeadState k α) :=
          { state := fun i =>
              if i = ⟨0, hk⟩ then
                .innate (.inl (.run ⟨0, hk⟩ cM'.state need (fun j => headSym (cM'.tape j))))
              else .innate (.inr (.run ⟨0, hk⟩ (headSym (cM'.tape i)) (need i)))
            tape := fun i => advanceTape (cM'.tape i) .right }
        Relation.ReflTransGen ((M.toNfCPCFA hk).Step false) cCur cDone := by
      intro rem
      induction rem with
      | zero =>
        intro cnt _ _ _ _ hrem
        have := cnt.isLt; omega
      | succ rem' ih =>
        intro cnt cM' need sym hne hrem hs0 hprev cCur cDone
        let cMid : NfPCFAConfig k α (fun _ => NrCtrlState k α S ⊕ NrHeadState k α) :=
          { state := fun i =>
              if hi : i = ⟨0, hk⟩ then .query (.inl (.run cnt cM'.state need sym)) cnt (hi ▸ hne)
              else .innate (.inr (.run (nextMod hk cnt) (headSym (cM'.tape i)) (need i)))
            tape := fun i => advanceTape (cM'.tape i) .right }
        let sym' := Function.update sym cnt (headSym (cM'.tape cnt))
        let cNext : NfPCFAConfig k α (fun _ => NrCtrlState k α S ⊕ NrHeadState k α) :=
          { state := fun i =>
              if i = ⟨0, hk⟩ then .innate (.inl (.run (nextMod hk cnt) cM'.state need sym'))
              else .innate (.inr (.run (nextMod hk cnt) (headSym (cM'.tape i)) (need i)))
            tape := fun i => advanceTape (cM'.tape i) .right }
        have hs1 : (M.toNfCPCFA hk).Step false cCur cMid := by
          apply NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 fun i => by
            by_cases hi : i = ⟨0, hk⟩ <;> simp [cCur, hi])
          intro i
          by_cases hi : i = ⟨0, hk⟩
          · subst hi
            refine ⟨.stay, ?_, by simp [cCur, cMid]⟩
            simp [cCur, cMid, MultiHeadFA.toNfCPCFA, hne]
          · refine ⟨.stay, ?_, by simp [cCur, cMid]⟩
            simp [cCur, cMid, MultiHeadFA.toNfCPCFA, hi, hne]
        have hs2 : (M.toNfCPCFA hk).Step false cMid cNext := by
          refine NfPCFA.Step.comm ⟨⟨0, hk⟩, by simp [cMid]⟩ rfl ?_
          intro i
          by_cases hi : i = ⟨0, hk⟩
          · subst hi
            refine ⟨.inl (.run (nextMod hk cnt) cM'.state need sym'), by simp [cNext],
              fun h => Bool.noConfusion h.1, fun _ => ?_⟩
            simp [cMid, hne, MultiHeadFA.toNfCPCFA, sym']
          · refine ⟨.inr (.run (nextMod hk cnt) (headSym (cM'.tape i)) (need i)),
              by simp [cNext, hi], fun h => Bool.noConfusion h.1, fun _ => by simp [cMid, hi]⟩
        by_cases hwrap : nextMod hk cnt = ⟨0, hk⟩
        · have hlast : cnt.val + 1 = k := (nextMod_eq_zero_iff hk cnt).1 hwrap
          have hsym_eq : sym' = fun j => headSym (cM'.tape j) := by
            funext j
            dsimp only [sym']
            by_cases hj0 : j = ⟨0, hk⟩
            · rw [hj0, Function.update_of_ne hne.symm, hs0]
            · by_cases hjc : j = cnt
              · rw [hjc, Function.update_self]
              · have hlt : j.val < cnt.val := by
                  have : j.val ≠ cnt.val := fun h => hjc (Fin.ext h)
                  omega
                rw [Function.update_of_ne hjc, hprev j hj0 hlt]
          have hceq : cNext = cDone := by
            apply NfPCFAConfig.ext
            · funext i
              by_cases hi : i = ⟨0, hk⟩ <;> simp [cNext, cDone, hi, hwrap, hsym_eq]
            · rfl
          rw [← hceq]
          exact .head hs1 (.head hs2 .refl)
        · have hval : (nextMod hk cnt).val = cnt.val + 1 := nextMod_val_of_ne_zero hk hwrap
          have hrem' : k - (nextMod hk cnt).val = rem' := by omega
          have hs0' : sym' ⟨0, hk⟩ = headSym (cM'.tape ⟨0, hk⟩) := by
            dsimp only [sym']
            rw [Function.update_of_ne hne.symm, hs0]
          have hprev' : ∀ j : Fin k, j ≠ ⟨0, hk⟩ → j.val < (nextMod hk cnt).val →
              sym' j = headSym (cM'.tape j) := by
            intro j hj0 hjlt
            dsimp only [sym']
            rw [hval] at hjlt
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hjlt) with hlt | heq
            · have hne' : j ≠ cnt := fun h => by subst h; omega
              rw [Function.update_of_ne hne', hprev j hj0 hlt]
            · rw [Fin.ext heq, Function.update_self]
          exact .head hs1 (.head hs2 (ih (nextMod hk cnt) cM' need sym' hwrap hrem' hs0' hprev'))
    -- Induct along `hreach`
    have hsim : ∀ cM₁ cM₂, Relation.ReflTransGen M.Step cM₁ cM₂ →
        ∀ need₁ : Fin k → Bool,
        let cA₁ : NfPCFAConfig k α (fun _ => NrCtrlState k α S ⊕ NrHeadState k α) :=
          { state := fun i =>
              if i = ⟨0, hk⟩ then
                .innate (.inl (.run ⟨0, hk⟩ cM₁.state need₁ (fun j => headSym (cM₁.tape j))))
              else .innate (.inr (.run ⟨0, hk⟩ (headSym (cM₁.tape i)) (need₁ i)))
            tape := fun i => advanceTape (cM₁.tape i) .right }
        ∃ need₂ : Fin k → Bool,
          let cA₂ : NfPCFAConfig k α (fun _ => NrCtrlState k α S ⊕ NrHeadState k α) :=
            { state := fun i =>
                if i = ⟨0, hk⟩ then
                  .innate (.inl (.run ⟨0, hk⟩ cM₂.state need₂ (fun j => headSym (cM₂.tape j))))
                else .innate (.inr (.run ⟨0, hk⟩ (headSym (cM₂.tape i)) (need₂ i)))
              tape := fun i => advanceTape (cM₂.tape i) .right }
          Relation.ReflTransGen ((M.toNfCPCFA hk).Step false) cA₁ cA₂ := by
      intro cM₁ cM₂ hr
      induction hr with
      | refl => intro need₁; exact ⟨need₁, .refl⟩
      | @tail cm cn _ hstep ih =>
        intro need₁
        rcases ih need₁ with ⟨needm, hrm⟩
        rw [MultiHeadFA.step_iff] at hstep
        rcases hstep with ⟨d, hd, htp⟩
        let need' : Fin k → Bool := fun j => decide (d j = .right)
        let sym' : Fin k → TapeSymbol α :=
          Function.update (fun j => headSym (cm.tape j)) ⟨0, hk⟩
            (if d ⟨0, hk⟩ = .right then headSym (advanceTape (cm.tape ⟨0, hk⟩) .right)
             else headSym (cm.tape ⟨0, hk⟩))
        let cMid : NfPCFAConfig k α (fun _ => NrCtrlState k α S ⊕ NrHeadState k α) :=
          { state := fun i =>
              if i = ⟨0, hk⟩ then .innate (.inl (.run (nextMod hk ⟨0, hk⟩) cn.state need' sym'))
              else .innate (.inr (.run (nextMod hk ⟨0, hk⟩) (headSym (cn.tape i)) (need' i)))
            tape := fun i => advanceTape (cn.tape i) .right }
        have hstep1 : (M.toNfCPCFA hk).Step false
            { state := fun i =>
                if i = ⟨0, hk⟩ then
                  .innate (.inl (.run ⟨0, hk⟩ cm.state needm (fun j => headSym (cm.tape j))))
                else .innate (.inr (.run ⟨0, hk⟩ (headSym (cm.tape i)) (needm i)))
              tape := fun i => advanceTape (cm.tape i) .right } cMid := by
          apply NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 fun i => by
            by_cases hi : i = ⟨0, hk⟩ <;> simp [hi])
          intro i
          by_cases hi : i = ⟨0, hk⟩
          · subst hi
            refine ⟨d ⟨0, hk⟩, ?_, ?_⟩
            · simp only [↓reduceIte, CompState.innateState_innate, MultiHeadFA.toNfCPCFA,
                ↓reduceDIte, cMid]
              exact ⟨cn.state, d, hd, rfl⟩
            · simp only [cMid, htp ⟨0, hk⟩]
              cases d ⟨0, hk⟩ <;> rfl
          · cases hdi : d i with
            | right =>
              refine ⟨.right, ?_, by simp [cMid, htp i, hdi]⟩
              simp only [hi, ↓reduceIte, CompState.innateState_innate, MultiHeadFA.toNfCPCFA,
                ↓reduceDIte, cMid, need', hdi, decide_true, htp i, Set.mem_insert_iff,
                Set.mem_singleton_iff]
              exact Or.inl trivial
            | stay =>
              refine ⟨.stay, ?_, by simp [cMid, htp i, hdi]⟩
              simp only [hi, ↓reduceIte, CompState.innateState_innate, MultiHeadFA.toNfCPCFA,
                ↓reduceDIte, cMid, need', hdi, reduceCtorEq, decide_false, htp i,
                Set.mem_insert_iff, Set.mem_singleton_iff]
              exact Or.inr rfl
        refine ⟨need', ?_⟩
        by_cases hk1 : nextMod hk ⟨0, hk⟩ = ⟨0, hk⟩
        · have hkeq : k = 1 := ((nextMod_eq_zero_iff hk ⟨0, hk⟩).1 hk1).symm
          have hsym_eq : sym' = fun j => headSym (cn.tape j) := by
            funext j
            have hj : j = ⟨0, hk⟩ := Fin.ext (by simp only; omega)
            subst hj
            simp only [sym', Function.update_self, htp ⟨0, hk⟩]
            cases d ⟨0, hk⟩ <;> rfl
          have hceq : cMid =
              { state := fun i =>
                  if i = ⟨0, hk⟩ then
                    .innate (.inl (.run ⟨0, hk⟩ cn.state need' (fun j => headSym (cn.tape j))))
                  else .innate (.inr (.run ⟨0, hk⟩ (headSym (cn.tape i)) (need' i)))
                tape := fun i => advanceTape (cn.tape i) .right } := by
            apply NfPCFAConfig.ext
            · funext i; by_cases hi : i = ⟨0, hk⟩ <;> simp [cMid, hi, hk1, hsym_eq]
            · rfl
          rw [← hceq]
          exact hrm.tail hstep1
        · have hval1 : (nextMod hk ⟨0, hk⟩).val = 1 := nextMod_val_of_ne_zero hk hk1
          have hs0' : sym' ⟨0, hk⟩ = headSym (cn.tape ⟨0, hk⟩) := by
            simp only [sym', Function.update_self, htp ⟨0, hk⟩]; cases d ⟨0, hk⟩ <;> rfl
          have hprev' : ∀ j : Fin k, j ≠ ⟨0, hk⟩ → j.val < (nextMod hk ⟨0, hk⟩).val →
              sym' j = headSym (cn.tape j) := by
            intro j hj0 hjlt
            rw [hval1] at hjlt
            exact False.elim (hj0 (Fin.ext (by simp only; omega)))
          exact (hrm.tail hstep1).trans
            (hverify (k - (nextMod hk ⟨0, hk⟩).val) (nextMod hk ⟨0, hk⟩)
              cn need' sym' hk1 rfl hs0' hprev')
    rcases hsim (M.initConfig w) cM hreach (fun _ => true) with ⟨needEnd, hrEnd⟩
    let cEnd : NfPCFAConfig k α (fun _ => NrCtrlState k α S ⊕ NrHeadState k α) :=
      { state := fun i =>
          if i = ⟨0, hk⟩ then
            .innate (.inl (.run ⟨0, hk⟩ cM.state needEnd (fun j => headSym (cM.tape j))))
          else .innate (.inr (.run ⟨0, hk⟩ (headSym (cM.tape i)) (needEnd i)))
        tape := fun i => advanceTape (cM.tape i) .right }
    refine ⟨cEnd, .head hstep0 hrEnd, (NfPCFA.isAcceptingConfig_iff _ _).2
      ⟨(NfPCFAConfig.allInnate_iff _).2 fun i => by by_cases hi : i = ⟨0, hk⟩ <;> simp [cEnd, hi],
       ⟨0, hk⟩, ?_, ?_⟩⟩
    · simp only [cEnd, ↓reduceIte, CompState.innateState_innate, MultiHeadFA.toNfCPCFA]
      exact ⟨cM.state, needEnd, fun j => headSym (cM.tape j), rfl, hacc.1⟩
    · simp only [cEnd, ↓reduceIte, CompState.innateState_innate, MultiHeadFA.toNfCPCFA, ↓reduceDIte]
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨t, d, htM, _⟩
      rw [hacc.2] at htM; exact htM

/-- **Theorem 5** (`\label{Th-kFA-in-nfCPCFAk}`, `main.tex:462-510`): for all `k ≥ 1`,
`ℒ(k-NFA) ⊆ ℒ(nfCPCFA(k))`. -/
theorem kNFALang_subset_nfCPCFALang {k : ℕ} (hk : 1 ≤ k) (α : Type u) [Finite α] :
    kNFALang k α ⊆ nfCPCFALang k α := by
  intro L hL
  rw [mem_kNFALang_iff] at hL
  rw [mem_nfPCFAFamily_iff]
  rcases hL with ⟨S, hfin, M, hlang⟩
  refine ⟨fun _ => NrCtrlState k α S ⊕ NrHeadState k α, fun _ => inferInstance,
    M.toNfCPCFA hk, fun h => Bool.noConfusion h,
    fun _ => M.isCentralized_toNfCPCFA hk, by rw [M.language_toNfCPCFA hk, hlang]⟩

/-- **Corollary 2** (`\label{Cor-nfCPCFAk=kNFA}`, `main.tex:512-517`): for all `k ≥ 1`,
`ℒ(nfCPCFA(k)) = ℒ(k-NFA)`. -/
theorem nfCPCFALang_eq_kNFALang {k : ℕ} (hk : 1 ≤ k) (α : Type u) [Finite α] :
    nfCPCFALang k α = kNFALang k α :=
  Set.Subset.antisymm (nfPCFAFamily_subset_kNFALang false true false k α)
    (kNFALang_subset_nfCPCFALang hk α)

end NonReturningCentralized

/-! ### Construction C: `k-DFA → nfDPCFA(k)` and Theorem 6 (`main.tex:519-530`) -/

section DeterministicNonCentralized

variable {k : ℕ} {α : Type u} {S : Type v}

/-- Control-component states for the deterministic non-centralized non-returning simulation of
a `k`-DFA (Theorem 6, `main.tex:519-530`). -/
inductive DetCtrlState (k : ℕ) (α : Type u) (S : Type v) : Type (max u v)
  | init
  | step (s : S) (sym : Fin k → TapeSymbol α)
  | broadcast (s : S) (need : Fin k → Bool) (sym : Fin k → TapeSymbol α)
  | collect (cnt : Fin k) (s : S) (sym : Fin k → TapeSymbol α)

/-- Head-component states for the deterministic non-centralized non-returning simulation. -/
inductive DetHeadState (k : ℕ) (α : Type u) : Type u
  | init
  | listen (σ : TapeSymbol α)
  | doMove (b : Bool) (σ : TapeSymbol α)
  | wait (cnt : Fin k) (σ : TapeSymbol α)

instance instFiniteDetCtrlState [Finite α] [Finite S] : Finite (DetCtrlState k α S) := by
  refine Finite.of_equiv (Unit ⊕ (S × (Fin k → TapeSymbol α)) ⊕
    (S × (Fin k → Bool) × (Fin k → TapeSymbol α)) ⊕
    (Fin k × S × (Fin k → TapeSymbol α))) ?_
  exact
    { toFun := fun x => match x with
        | .inl () => .init
        | .inr (.inl (s, sym)) => .step s sym
        | .inr (.inr (.inl (s, need, sym))) => .broadcast s need sym
        | .inr (.inr (.inr (cnt, s, sym))) => .collect cnt s sym
      invFun := fun st => match st with
        | .init => .inl ()
        | .step s sym => .inr (.inl (s, sym))
        | .broadcast s need sym => .inr (.inr (.inl (s, need, sym)))
        | .collect cnt s sym => .inr (.inr (.inr (cnt, s, sym)))
      left_inv := fun x => by
        rcases x with u | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
        · cases u; rfl
        · rfl
        · rfl
        · rfl
      right_inv := fun st => by cases st <;> rfl }

instance instFiniteDetHeadState [Finite α] : Finite (DetHeadState k α) := by
  refine Finite.of_equiv (Unit ⊕ TapeSymbol α ⊕ (Bool × TapeSymbol α) ⊕
    (Fin k × TapeSymbol α)) ?_
  exact
    { toFun := fun x => match x with
        | .inl () => .init
        | .inr (.inl σ) => .listen σ
        | .inr (.inr (.inl (b, σ))) => .doMove b σ
        | .inr (.inr (.inr (cnt, σ))) => .wait cnt σ
      invFun := fun st => match st with
        | .init => .inl ()
        | .listen σ => .inr (.inl σ)
        | .doMove b σ => .inr (.inr (.inl (b, σ)))
        | .wait cnt σ => .inr (.inr (.inr (cnt, σ)))
      left_inv := fun x => by
        rcases x with u | _ | ⟨_, _⟩ | ⟨_, _⟩
        · cases u; rfl
        · rfl
        · rfl
        · rfl
      right_inv := fun st => by cases st <;> rfl }

/-- Simulate a `k`-DFA `M` (for `k ≥ 2`) by a deterministic non-centralized non-returning
`nfDPCFA(k)` (needed to close Theorem 6 part 2, `main.tex:523`). -/
def MultiHeadFA.toNfDPCFA (hk : 2 ≤ k) (M : MultiHeadFA k α S) :
    NfPCFA k α (fun _ => DetCtrlState k α S ⊕ DetHeadState k α) :=
  let hk1 : 1 ≤ k := le_trans (by decide) hk
  let c₀ : Fin k := ⟨0, hk1⟩
  let c₁ : Fin k := ⟨1, hk⟩
  { δ := fun i st σ =>
      if hi : i = c₀ then
        match st with
        | .inr _ => ∅
        | .inl .init => {(.innate (.inl (.step M.init (fun _ => σ))), .right)}
        | .inl (.step s sym) =>
          { p | ∃ (t : S) (d : Fin k → Move), (t, d) ∈ M.δ s sym ∧
              p = (.innate (.inl (.broadcast t (fun j => decide (d j = .right))
                (Function.update sym c₀ (if d c₀ = .right then σ else sym c₀)))), d c₀) }
        | .inl (.broadcast s _ sym) => {(.innate (.inl (.collect c₁ s sym)), .stay)}
        | .inl (.collect cnt s sym) =>
          if hne : cnt = c₀ then ∅
          else {(.query (.inl (.collect cnt s sym)) cnt (hi ▸ hne), .stay)}
      else
        match st with
        | .inl _ => ∅
        | .inr .init => {(.innate (.inr (.listen σ)), .right)}
        | .inr (.listen τ) => {(.query (.inr (.listen τ)) c₀ (Ne.symm hi), .stay)}
        | .inr (.doMove b τ) =>
          if b then {(.innate (.inr (.wait c₁ σ)), .right)}
          else {(.innate (.inr (.wait c₁ τ)), .stay)}
        | .inr (.wait cnt τ) =>
          if nextMod hk1 cnt = c₀ then {(.innate (.inr (.listen τ)), .stay)}
          else {(.innate (.inr (.wait (nextMod hk1 cnt) τ)), .stay)}
    κ := fun i st j s =>
      if i = c₀ then
        match st, s with
        | .inl (.collect cnt s₀ sym), .inr (.wait _ σ') =>
          if nextMod hk1 cnt = c₀ then
            {.inl (.step s₀ (Function.update sym cnt σ'))}
          else
            {.inl (.collect (nextMod hk1 cnt) s₀ (Function.update sym cnt σ'))}
        | .inl (.collect cnt s₀ sym), .inr (.listen σ') =>
          if nextMod hk1 cnt = c₀ then
            {.inl (.step s₀ (Function.update sym cnt σ'))}
          else
            {.inl (.collect (nextMod hk1 cnt) s₀ (Function.update sym cnt σ'))}
        | _, _ => ∅
      else
        match st, s with
        | .inr (.listen τ), .inl (.broadcast _ need _) =>
          if j = c₀ then {.inr (.doMove (need i) τ)} else ∅
        | _, _ => ∅
    init := fun i => if i = c₀ then .inl .init else .inr .init
    accept := fun i =>
      if i = c₀ then { st | ∃ s sym, st = .inl (.step s sym) ∧ s ∈ M.accept }
      else ∅ }

theorem MultiHeadFA.isDeterministic_toNfDPCFA (hk : 2 ≤ k) {M : MultiHeadFA k α S}
    (hdet : M.IsDeterministic) : (M.toNfDPCFA hk).IsDeterministic := by
  rw [MultiHeadFA.isDeterministic_iff] at hdet
  rw [NfPCFA.isDeterministic_iff, NfPCFA.isSingleValuedKappa_iff]
  let hk1 : 1 ≤ k := le_trans (by decide) hk
  refine ⟨fun i st σ => ?_, fun i st j s => ?_⟩
  · by_cases hi : i = ⟨0, hk1⟩
    · simp only [MultiHeadFA.toNfDPCFA, hi, ↓reduceDIte]
      cases st with
      | inr _ => exact Set.subsingleton_empty
      | inl cs =>
        cases cs with
        | init => exact Set.subsingleton_singleton
        | step s sym =>
          rintro p₁ ⟨t₁, d₁, h1, rfl⟩ p₂ ⟨t₂, d₂, h2, rfl⟩
          rcases Prod.mk.inj (hdet s sym h1 h2) with ⟨rfl, rfl⟩
          rfl
        | broadcast _ _ _ => exact Set.subsingleton_singleton
        | collect cnt _ _ =>
          by_cases hc : cnt = ⟨0, hk1⟩
          · simp only [hc, ↓reduceDIte]; exact Set.subsingleton_empty
          · simp only [hc, ↓reduceDIte]; exact Set.subsingleton_singleton
    · simp only [MultiHeadFA.toNfDPCFA, hi, ↓reduceDIte]
      cases st with
      | inl _ => exact Set.subsingleton_empty
      | inr hs =>
        cases hs with
        | init => exact Set.subsingleton_singleton
        | listen _ => exact Set.subsingleton_singleton
        | doMove b _ => cases b <;> exact Set.subsingleton_singleton
        | wait cnt _ =>
          by_cases hw : nextMod hk1 cnt = ⟨0, hk1⟩ <;> simp only [hw, ↓reduceIte] <;>
            exact Set.subsingleton_singleton
  · by_cases hi : i = ⟨0, hk1⟩
    · simp only [MultiHeadFA.toNfDPCFA, hi, ↓reduceIte]
      cases st with
      | inr _ => exact Set.subsingleton_empty
      | inl cs =>
        cases cs with
        | collect cnt s₀ sym =>
          cases s with
          | inl _ => exact Set.subsingleton_empty
          | inr hs =>
            cases hs with
            | init => exact Set.subsingleton_empty
            | doMove _ _ => exact Set.subsingleton_empty
            | listen _ =>
              by_cases hw : nextMod hk1 cnt = ⟨0, hk1⟩ <;> simp only [hw, ↓reduceIte] <;>
                exact Set.subsingleton_singleton
            | wait _ _ =>
              by_cases hw : nextMod hk1 cnt = ⟨0, hk1⟩ <;> simp only [hw, ↓reduceIte] <;>
                exact Set.subsingleton_singleton
        | _ => exact Set.subsingleton_empty
    · simp only [MultiHeadFA.toNfDPCFA, hi, ↓reduceIte]
      cases st with
      | inl _ => exact Set.subsingleton_empty
      | inr hs =>
        cases hs with
        | listen τ =>
          cases s with
          | inr _ => exact Set.subsingleton_empty
          | inl cs =>
            cases cs with
            | broadcast _ _ _ =>
              by_cases hj : j = ⟨0, hk1⟩ <;> simp only [hj, ↓reduceIte]
              · exact Set.subsingleton_singleton
              · exact Set.subsingleton_empty
            | _ => exact Set.subsingleton_empty
        | _ => exact Set.subsingleton_empty

/-- Exact macro-step simulation of one `M.Step` in `M.toNfDPCFA hk`. -/
private theorem toNfDPCFA_macro_step (hk : 2 ≤ k) (M : MultiHeadFA k α S)
    {cm cn : MultiHeadFAConfig k α S} (hstep : M.Step cm cn) :
    let hk1 : 1 ≤ k := le_trans (by decide) hk
      let mkStep (c : MultiHeadFAConfig k α S) :
        NfPCFAConfig k α (fun _ => DetCtrlState k α S ⊕ DetHeadState k α) :=
      { state := fun i =>
          if i = ⟨0, hk1⟩ then .innate (.inl (.step c.state (fun j => headSym (c.tape j))))
          else .innate (.inr (.listen (headSym (c.tape i))))
        tape := fun i => advanceTape (c.tape i) .right }
    ∃ m, 0 < m ∧ StepN ((M.toNfDPCFA hk).Step false) m (mkStep cm) (mkStep cn) := by
  intro hk1 mkStep
  rw [MultiHeadFA.step_iff] at hstep
  rcases hstep with ⟨d, hd, htp⟩
  let need : Fin k → Bool := fun j => decide (d j = .right)
  let sym0 : Fin k → TapeSymbol α :=
    Function.update (fun j => headSym (cm.tape j)) ⟨0, hk1⟩
      (if d ⟨0, hk1⟩ = .right then headSym (advanceTape (cm.tape ⟨0, hk1⟩) .right)
       else headSym (cm.tape ⟨0, hk1⟩))
  let cB1 : NfPCFAConfig k α (fun _ => DetCtrlState k α S ⊕ DetHeadState k α) :=
    { state := fun i =>
        if hi : i = ⟨0, hk1⟩ then .innate (.inl (.broadcast cn.state need sym0))
        else .query (.inr (.listen (headSym (cm.tape i)))) ⟨0, hk1⟩ (Ne.symm hi)
      tape := fun i =>
        if i = ⟨0, hk1⟩ then advanceTape (cn.tape ⟨0, hk1⟩) .right
        else advanceTape (cm.tape i) .right }
  let cB2 : NfPCFAConfig k α (fun _ => DetCtrlState k α S ⊕ DetHeadState k α) :=
    { state := fun i =>
        if i = ⟨0, hk1⟩ then .innate (.inl (.broadcast cn.state need sym0))
        else .innate (.inr (.doMove (need i) (headSym (cm.tape i))))
      tape := cB1.tape }
  let cCol1 : NfPCFAConfig k α (fun _ => DetCtrlState k α S ⊕ DetHeadState k α) :=
    { state := fun i =>
        if i = ⟨0, hk1⟩ then .innate (.inl (.collect ⟨1, hk⟩ cn.state sym0))
        else .innate (.inr (.wait ⟨1, hk⟩ (headSym (cn.tape i))))
      tape := fun i => advanceTape (cn.tape i) .right }
  -- Step 1: `mkStep cm ⊢ cB1` (control steps via `M.δ`; all head components query `⟨0, hk1⟩`)
  have hs1 : (M.toNfDPCFA hk).Step false (mkStep cm) cB1 := by
    apply NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 fun i => by
      by_cases hi : i = ⟨0, hk1⟩ <;> simp [mkStep, hi])
    intro i
    by_cases hi : i = ⟨0, hk1⟩
    · subst hi
      refine ⟨d ⟨0, hk1⟩, ?_, ?_⟩
      · simp only [mkStep, ↓reduceIte, CompState.innateState_innate, MultiHeadFA.toNfDPCFA,
          ↓reduceDIte, cB1]
        exact ⟨cn.state, d, hd, rfl⟩
      · simp only [cB1, ↓reduceIte, mkStep, htp ⟨0, hk1⟩]
        cases d ⟨0, hk1⟩ <;> rfl
    · refine ⟨.stay, ?_, by simp [cB1, mkStep, hi]⟩
      simp [mkStep, cB1, hi, MultiHeadFA.toNfDPCFA]
  -- Step 2: `cB1 ⊢ cB2` (communication step: all head components learn `need i`)
  have hs2 : (M.toNfDPCFA hk).Step false cB1 cB2 := by
    have hc1ne : (⟨1, hk⟩ : Fin k) ≠ ⟨0, hk1⟩ := fun h =>
      Nat.one_ne_zero (congrArg Fin.val h)
    refine NfPCFA.Step.comm ⟨⟨1, hk⟩, by simp [cB1, hc1ne]⟩ rfl ?_
    intro i
    by_cases hi : i = ⟨0, hk1⟩
    · subst hi
      exact ⟨.inl (.broadcast cn.state need sym0), by simp [cB2],
        fun h => Bool.noConfusion h.1, fun _ => by simp [cB1]⟩
    · refine ⟨.inr (.doMove (need i) (headSym (cm.tape i))), by simp [cB2, hi],
        fun h => Bool.noConfusion h.1, fun _ => ?_⟩
      simp [cB1, hi, MultiHeadFA.toNfDPCFA]
  -- Step 3: `cB2 ⊢ cCol1` (all head components execute `doMove (need i)`)
  have hs3 : (M.toNfDPCFA hk).Step false cB2 cCol1 := by
    apply NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 fun i => by
      by_cases hi : i = ⟨0, hk1⟩ <;> simp [cB2, hi])
    intro i
    by_cases hi : i = ⟨0, hk1⟩
    · subst hi
      refine ⟨.stay, ?_, by simp [cB2, cB1, cCol1]⟩
      simp [cB2, cCol1, MultiHeadFA.toNfDPCFA]
    · cases hdi : d i with
      | right =>
        refine ⟨.right, ?_, by simp [cB2, cB1, cCol1, hi, htp i, hdi]⟩
        simp [cB2, cB1, cCol1, hi, MultiHeadFA.toNfDPCFA, need, hdi, htp i]
      | stay =>
        refine ⟨.stay, ?_, by simp [cB2, cB1, cCol1, hi, htp i, hdi]⟩
        simp [cB2, cB1, cCol1, hi, MultiHeadFA.toNfDPCFA, need, hdi, htp i]
  -- Steps 4+: collect round from `cnt = 1` up to `k - 1`
  have hcollect : ∀ rem (cnt : Fin k) (sym : Fin k → TapeSymbol α),
      cnt ≠ ⟨0, hk1⟩ → k - cnt.val = rem →
      sym ⟨0, hk1⟩ = headSym (cn.tape ⟨0, hk1⟩) →
      (∀ j : Fin k, j ≠ ⟨0, hk1⟩ → j.val < cnt.val → sym j = headSym (cn.tape j)) →
      Relation.ReflTransGen ((M.toNfDPCFA hk).Step false)
        { state := fun i =>
            if i = ⟨0, hk1⟩ then .innate (.inl (.collect cnt cn.state sym))
            else .innate (.inr (.wait cnt (headSym (cn.tape i))))
          tape := fun i => advanceTape (cn.tape i) .right }
        (mkStep cn) := by
    intro rem
    induction rem with
    | zero => intro cnt _ _ hrem; have := cnt.isLt; omega
    | succ rem' ih =>
      intro cnt sym hne hrem hs0 hprev
      let cCur : NfPCFAConfig k α (fun _ => DetCtrlState k α S ⊕ DetHeadState k α) :=
        { state := fun i =>
            if i = ⟨0, hk1⟩ then .innate (.inl (.collect cnt cn.state sym))
            else .innate (.inr (.wait cnt (headSym (cn.tape i))))
          tape := fun i => advanceTape (cn.tape i) .right }
      let cMid : NfPCFAConfig k α (fun _ => DetCtrlState k α S ⊕ DetHeadState k α) :=
        { state := fun i =>
            if hi : i = ⟨0, hk1⟩ then .query (.inl (.collect cnt cn.state sym)) cnt (hi ▸ hne)
            else if nextMod hk1 cnt = ⟨0, hk1⟩ then .innate (.inr (.listen (headSym (cn.tape i))))
            else .innate (.inr (.wait (nextMod hk1 cnt) (headSym (cn.tape i))))
          tape := fun i => advanceTape (cn.tape i) .right }
      let sym' := Function.update sym cnt (headSym (cn.tape cnt))
      have hq1 : (M.toNfDPCFA hk).Step false cCur cMid := by
        apply NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 fun i => by
          by_cases hi : i = ⟨0, hk1⟩ <;> simp [cCur, hi])
        intro i
        by_cases hi : i = ⟨0, hk1⟩
        · subst hi; refine ⟨.stay, ?_, by simp [cCur, cMid]⟩
          simp [cCur, cMid, MultiHeadFA.toNfDPCFA, hne]
        · refine ⟨.stay, ?_, by simp [cCur, cMid]⟩
          by_cases hw : nextMod hk1 cnt = ⟨0, hk1⟩ <;>
            simp [cCur, cMid, MultiHeadFA.toNfDPCFA, hi, hw]
      by_cases hw : nextMod hk1 cnt = ⟨0, hk1⟩
      · have hlast : cnt.val + 1 = k := (nextMod_eq_zero_iff hk1 cnt).1 hw
        have hsym_eq : sym' = fun j => headSym (cn.tape j) := by
          funext j
          dsimp only [sym']
          by_cases hj0 : j = ⟨0, hk1⟩
          · rw [hj0, Function.update_of_ne hne.symm, hs0]
          · by_cases hjc : j = cnt
            · rw [hjc, Function.update_self]
            · have hlt : j.val < cnt.val := by
                have : j.val ≠ cnt.val := fun h => hjc (Fin.ext h)
                omega
              rw [Function.update_of_ne hjc, hprev j hj0 hlt]
        have hq2 : (M.toNfDPCFA hk).Step false cMid (mkStep cn) := by
          refine NfPCFA.Step.comm ⟨⟨0, hk1⟩, by simp [cMid]⟩ rfl ?_
          intro i
          by_cases hi : i = ⟨0, hk1⟩
          · subst hi
            refine ⟨.inl (.step cn.state (fun j => headSym (cn.tape j))),
              by simp [mkStep], fun h => Bool.noConfusion h.1, fun _ => ?_⟩
            simp [cMid, hne, hw, MultiHeadFA.toNfDPCFA, ← hsym_eq, sym']
          · refine ⟨.inr (.listen (headSym (cn.tape i))), by simp [mkStep, hi],
              fun h => Bool.noConfusion h.1, fun _ => by simp [cMid, hi, hw]⟩
        exact .head hq1 (.head hq2 .refl)
      · let cNext : NfPCFAConfig k α (fun _ => DetCtrlState k α S ⊕ DetHeadState k α) :=
          { state := fun i =>
              if i = ⟨0, hk1⟩ then .innate (.inl (.collect (nextMod hk1 cnt) cn.state sym'))
              else .innate (.inr (.wait (nextMod hk1 cnt) (headSym (cn.tape i))))
            tape := fun i => advanceTape (cn.tape i) .right }
        have hq2 : (M.toNfDPCFA hk).Step false cMid cNext := by
          refine NfPCFA.Step.comm ⟨⟨0, hk1⟩, by simp [cMid]⟩ rfl ?_
          intro i
          by_cases hi : i = ⟨0, hk1⟩
          · subst hi
            refine ⟨.inl (.collect (nextMod hk1 cnt) cn.state sym'), by simp [cNext],
              fun h => Bool.noConfusion h.1, fun _ => ?_⟩
            simp [cMid, hne, hw, MultiHeadFA.toNfDPCFA, sym']
          · refine ⟨.inr (.wait (nextMod hk1 cnt) (headSym (cn.tape i))), by simp [cNext, hi],
              fun h => Bool.noConfusion h.1, fun _ => by simp [cMid, hi, hw]⟩
        have hval : (nextMod hk1 cnt).val = cnt.val + 1 := nextMod_val_of_ne_zero hk1 hw
        have hrem' : k - (nextMod hk1 cnt).val = rem' := by omega
        have hs0' : sym' ⟨0, hk1⟩ = headSym (cn.tape ⟨0, hk1⟩) := by
          dsimp only [sym']
          rw [Function.update_of_ne hne.symm, hs0]
        have hprev' : ∀ j : Fin k, j ≠ ⟨0, hk1⟩ → j.val < (nextMod hk1 cnt).val →
            sym' j = headSym (cn.tape j) := by
          intro j hj0 hjlt
          dsimp only [sym']
          rw [hval] at hjlt
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hjlt) with hlt | heq
          · have hne' : j ≠ cnt := fun h => by subst h; omega
            rw [Function.update_of_ne hne', hprev j hj0 hlt]
          · rw [Fin.ext heq, Function.update_self]
        exact .head hq1 (.head hq2 (ih (nextMod hk1 cnt) sym' hw hrem' hs0' hprev'))
  have hc1ne : (⟨1, hk⟩ : Fin k) ≠ ⟨0, hk1⟩ := fun h =>
    Nat.one_ne_zero (congrArg Fin.val h)
  have hs0' : sym0 ⟨0, hk1⟩ = headSym (cn.tape ⟨0, hk1⟩) := by
    simp only [sym0, Function.update_self, htp ⟨0, hk1⟩]; cases d ⟨0, hk1⟩ <;> rfl
  have hprev0 : ∀ j : Fin k, j ≠ ⟨0, hk1⟩ → j.val < (⟨1, hk⟩ : Fin k).val →
      sym0 j = headSym (cn.tape j) := by
    intro j hj0 hjlt
    exact False.elim (hj0 (Fin.ext (by simp only at hjlt ⊢; omega)))
  rcases reflTransGen_iff_exists_stepN.1
      (hcollect (k - (⟨1, hk⟩ : Fin k).val) ⟨1, hk⟩ sym0 hc1ne rfl hs0' hprev0) with ⟨r, hr⟩
  exact ⟨r + 3, by omega, .succ hs1 (.succ hs2 (.succ hs3 hr))⟩

/-- Since `M.toNfDPCFA hk` is deterministic, checking that every `M`-run is simulated
deterministically and halts iff `M` halts yields exact language equality. -/
theorem MultiHeadFA.language_toNfDPCFA (hk : 2 ≤ k) {M : MultiHeadFA k α S}
    (hdet : M.IsDeterministic) :
    (M.toNfDPCFA hk).language false = M.language := by
  let hk1 : 1 ≤ k := le_trans (by decide) hk
  let mkStep (c : MultiHeadFAConfig k α S) :
      NfPCFAConfig k α (fun _ => DetCtrlState k α S ⊕ DetHeadState k α) :=
    { state := fun i =>
        if i = ⟨0, hk1⟩ then .innate (.inl (.step c.state (fun j => headSym (c.tape j))))
        else .innate (.inr (.listen (headSym (c.tape i))))
      tape := fun i => advanceTape (c.tape i) .right }
  have hdetA : (M.toNfDPCFA hk).IsDeterministic := M.isDeterministic_toNfDPCFA hk hdet
  -- Key deterministic uniqueness: if `x ⊢* y` and `x ⊢* z` and `y` halts, then `z ⊢* y`
  have hdet_halt : ∀ {x y z : NfPCFAConfig k α (fun _ => DetCtrlState k α S ⊕ DetHeadState k α)},
      Relation.ReflTransGen ((M.toNfDPCFA hk).Step false) x y →
      Relation.ReflTransGen ((M.toNfDPCFA hk).Step false) x z →
      (∀ w, ¬ (M.toNfDPCFA hk).Step false y w) →
      (∀ w, ¬ (M.toNfDPCFA hk).Step false z w) →
      y = z := by
    intro x y z hxy hxz hy hz
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl =>
      cases hxz using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hs _ => exact False.elim (hy _ hs)
    | head hs1 _ ih =>
      cases hxz using Relation.ReflTransGen.head_induction_on with
      | refl => exact False.elim (hz _ hs1)
      | head hs2 hrest2 =>
        rw [NfPCFA.Step.deterministic hdetA false hs1 hs2] at ih
        exact ih hrest2
  ext w
  rw [NfPCFA.mem_language_iff, MultiHeadFA.mem_language_iff,
    NfPCFA.accepts_iff, MultiHeadFA.accepts_iff]
  have hstep0 : (M.toNfDPCFA hk).Step false ((M.toNfDPCFA hk).initConfig w)
      (mkStep (M.initConfig w)) := by
    apply NfPCFA.Step.ordinary ((M.toNfDPCFA hk).initConfig_allInnate w)
    intro i
    by_cases hi : i = ⟨0, hk1⟩ <;> refine ⟨.right, ?_, rfl⟩ <;>
      simp [MultiHeadFA.toNfDPCFA, hi, mkStep]
  have hmk_acc : ∀ cM, (M.toNfDPCFA hk).IsAcceptingConfig (mkStep cM) ↔ M.IsAcceptingConfig cM := by
    intro cM
    rw [NfPCFA.isAcceptingConfig_iff, MultiHeadFA.isAcceptingConfig_iff]
    constructor
    · rintro ⟨_, i, hiacc, hiδ⟩
      by_cases hi : i = ⟨0, hk1⟩
      · subst hi
        simp only [mkStep, ↓reduceIte, CompState.innateState_innate, MultiHeadFA.toNfDPCFA,
          ↓reduceDIte] at hiacc hiδ
        rcases hiacc with ⟨s', sym', hst, hsacc⟩
        cases Sum.inl.inj hst
        refine ⟨hsacc, ?_⟩
        ext ⟨t, d⟩
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hmem
        have : (CompState.innate (Sum.inl (DetCtrlState.broadcast t
            (fun j => decide (d j = .right))
            (Function.update (fun j => headSym (cM.tape j)) ⟨0, hk1⟩
              (if d ⟨0, hk1⟩ = .right then headSym (advanceTape (cM.tape ⟨0, hk1⟩) .right)
               else headSym (cM.tape ⟨0, hk1⟩)))) :
            DetCtrlState k α S ⊕ DetHeadState k α), d ⟨0, hk1⟩) ∈
            { p : CompState k (DetCtrlState k α S ⊕ DetHeadState k α) ⟨0, hk1⟩ × Move |
              ∃ (t : S) (d : Fin k → Move),
              (t, d) ∈ M.δ cM.state (fun j => headSym (cM.tape j)) ∧
              p = (CompState.innate (Sum.inl (DetCtrlState.broadcast t
                (fun j => decide (d j = .right))
                (Function.update (fun j => headSym (cM.tape j)) ⟨0, hk1⟩
                  (if d ⟨0, hk1⟩ = .right then headSym (advanceTape (cM.tape ⟨0, hk1⟩) .right)
                   else headSym (cM.tape ⟨0, hk1⟩))))), d ⟨0, hk1⟩) } := ⟨t, d, hmem, rfl⟩
        rw [hiδ] at this; exact this
      · simp [MultiHeadFA.toNfDPCFA, hi] at hiacc
    · rintro ⟨hsacc, hδ⟩
      refine ⟨(NfPCFAConfig.allInnate_iff _).2
        fun i => by by_cases hi : i = ⟨0, hk1⟩ <;> simp [mkStep, hi],
        ⟨0, hk1⟩, ?_, ?_⟩
      · simp only [mkStep, ↓reduceIte, CompState.innateState_innate, MultiHeadFA.toNfDPCFA]
        exact ⟨cM.state, fun j => headSym (cM.tape j), rfl, hsacc⟩
      · simp only [mkStep, ↓reduceIte, CompState.innateState_innate, MultiHeadFA.toNfDPCFA,
          ↓reduceDIte]
        ext x; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨t, d, htM, _⟩; rw [hδ] at htM; exact htM
  constructor
  · -- Soundness: induct on the number of steps of `A` from `mkStep cM` to accepting `cEnd`
    rintro ⟨cEnd, hreach, hacc⟩
    have hfromInit : Relation.ReflTransGen ((M.toNfDPCFA hk).Step false)
        (mkStep (M.initConfig w)) cEnd := by
      cases hreach using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rw [NfPCFA.isAcceptingConfig_iff] at hacc
        rcases hacc.2 with ⟨i, hiacc, _⟩
        by_cases hi : i = ⟨0, hk1⟩
        · subst hi
          simp only [NfPCFA.initConfig_state, CompState.innateState_innate, MultiHeadFA.toNfDPCFA,
            ↓reduceIte] at hiacc
          rcases hiacc with ⟨_, _, hcontra, _⟩; cases hcontra
        · simp [MultiHeadFA.toNfDPCFA, hi] at hiacc
      | head hs hrest =>
        rw [NfPCFA.Step.deterministic hdetA false hs hstep0] at hrest
        exact hrest
    -- Follow `M` step by step while bounding the remaining `A`-steps to `cEnd`
    have hsound : ∀ n cM, StepN ((M.toNfDPCFA hk).Step false) n (mkStep cM) cEnd →
        ∃ cM', Relation.ReflTransGen M.Step cM cM' ∧ M.IsAcceptingConfig cM' := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro cM hsteps
        by_cases hMstep : ∃ cM', M.Step cM cM'
        · rcases hMstep with ⟨cM', hstepM⟩
          rcases toNfDPCFA_macro_step hk M hstepM with ⟨m, hm_pos, hm⟩
          -- `mkStep cM` takes `m > 0` steps to `mkStep cM'`, and since `A` is deterministic and
          -- `cEnd` halts, `hm` must be a prefix of `hsteps`!
          have hprefix : ∀ {a b e :
              NfPCFAConfig k α (fun _ => DetCtrlState k α S ⊕ DetHeadState k α)}
              {m r : ℕ}, StepN ((M.toNfDPCFA hk).Step false) m a b →
              StepN ((M.toNfDPCFA hk).Step false) r a e →
              (∀ u, ¬ (M.toNfDPCFA hk).Step false e u) →
              m ≤ r ∧ StepN ((M.toNfDPCFA hk).Step false) (r - m) b e := by
            intro a b e m r hm'
            induction hm' generalizing r with
            | zero _ => intro hr _; exact ⟨Nat.zero_le r, hr⟩
            | succ hs1 _ ihm =>
              intro hr he
              cases hr with
              | zero _ => exact False.elim (he _ hs1)
              | succ hs2 hrest =>
                rw [NfPCFA.Step.deterministic hdetA false hs1 hs2] at ihm
                rcases ihm hrest he with ⟨hle, hrem⟩
                exact ⟨Nat.succ_le_succ hle, by simpa using hrem⟩
          rcases hprefix hm hsteps
              (fun _ hs => NfPCFA.not_step_of_isAcceptingConfig _ _ hacc hs) with ⟨hle, hrem⟩
          have hlt : n - m < n := by omega
          rcases ih (n - m) hlt cM' hrem with ⟨cM'', hr'', hacc''⟩
          exact ⟨cM'', .head hstepM hr'', hacc''⟩
        · -- `M` halts at `cM`, so `mkStep cM` also halts!
          have hhaltA : ∀ u, ¬ (M.toNfDPCFA hk).Step false (mkStep cM) u := by
            rintro u (⟨_, hord⟩ | ⟨⟨i, hi⟩, _, _⟩)
            · rcases hord ⟨0, hk1⟩ with ⟨d0, hm0, _⟩
              simp only [mkStep, ↓reduceIte, CompState.innateState_innate,
                MultiHeadFA.toNfDPCFA, ↓reduceDIte] at hm0
              rcases hm0 with ⟨t, d, htM, _⟩
              exact hMstep ⟨{ state := t, tape := fun i => advanceTape (cM.tape i) (d i) },
                (MultiHeadFA.step_iff _ _ _).2 ⟨d, htM, fun _ => rfl⟩⟩
            · by_cases hi0 : i = ⟨0, hk1⟩ <;> simp [mkStep, hi0] at hi
          have heq : mkStep cM = cEnd :=
            hdet_halt .refl (reflTransGen_iff_exists_stepN.2 ⟨n, hsteps⟩) hhaltA
              (fun _ hs => NfPCFA.not_step_of_isAcceptingConfig _ _ hacc hs)
          rw [← heq] at hacc
          exact ⟨cM, .refl, (hmk_acc cM).1 hacc⟩
    rcases reflTransGen_iff_exists_stepN.1 hfromInit with ⟨n, hn⟩
    exact hsound n (M.initConfig w) hn
  · -- Completeness
    rintro ⟨cM, hreach, hacc⟩
    have hsim : ∀ c1 c2, Relation.ReflTransGen M.Step c1 c2 →
        Relation.ReflTransGen ((M.toNfDPCFA hk).Step false) (mkStep c1) (mkStep c2) := by
      intro c1 c2 hr
      induction hr with
      | refl => exact .refl
      | tail _ hstep ih =>
        rcases toNfDPCFA_macro_step hk M hstep with ⟨m, _, hm⟩
        exact ih.trans (reflTransGen_iff_exists_stepN.2 ⟨m, hm⟩)
    exact ⟨mkStep cM, .head hstep0 (hsim _ _ hreach), (hmk_acc cM).2 hacc⟩

/-- For all `k ≥ 1`, `ℒ(k-DFA) ⊆ ℒ(nfDPCFA(k))`. -/
theorem kDFALang_subset_nfDPCFALang {k : ℕ} (hk : 1 ≤ k) (α : Type u) [Finite α] :
    kDFALang k α ⊆ nfDPCFALang k α := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [← nfDCPCFA_one_eq_oneDFA]
    exact nfPCFAFamily_mono_cent (by decide) 1 α
  · intro L hL
    rw [mem_kDFALang_iff] at hL
    rw [mem_nfPCFAFamily_iff]
    rcases hL with ⟨S, hfin, M, hdet, hlang⟩
    refine ⟨fun _ => DetCtrlState k α S ⊕ DetHeadState k α, fun _ => inferInstance,
      M.toNfDPCFA hk2, fun _ => M.isDeterministic_toNfDPCFA hk2 hdet,
      fun h => Bool.noConfusion h, by rw [M.language_toNfDPCFA hk2 hdet, hlang]⟩

/-- **Theorem 6** (`main.tex:519-530`): for all `k ≥ 1`,
1. `ℒ(nfPCFA(k)) = ℒ(nfRPCFA(k)) = ℒ(k-NFA)` and
2. `ℒ(nfDPCFA(k)) = ℒ(nfDRPCFA(k)) = ℒ(k-DFA)`. -/
theorem nfPCFA_family_equalities {k : ℕ} (hk : 1 ≤ k) (α : Type u) [Finite α] :
    (nfPCFALang k α = kNFALang k α ∧ nfRPCFALang k α = kNFALang k α) ∧
    (nfDPCFALang k α = kDFALang k α ∧ nfDRPCFALang k α = kDFALang k α) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply Set.Subset.antisymm (nfPCFAFamily_subset_kNFALang false false false k α)
    rw [← nfCPCFALang_eq_kNFALang hk α]
    exact nfPCFAFamily_mono_cent (by decide) k α
  · apply Set.Subset.antisymm (nfPCFAFamily_subset_kNFALang false false true k α)
    rw [← nfRCPCFALang_eq_kNFALang hk α]
    exact nfPCFAFamily_mono_cent (by decide) k α
  · exact Set.Subset.antisymm (nfPCFAFamily_det_subset_kDFALang false false k α)
      (kDFALang_subset_nfDPCFALang hk α)
  · apply Set.Subset.antisymm (nfPCFAFamily_det_subset_kDFALang false true k α)
    rw [← nfDRCPCFALang_eq_kDFALang hk α]
    exact nfPCFAFamily_mono_cent (by decide) k α

end DeterministicNonCentralized

end Papers.arxiv_2606_26684
