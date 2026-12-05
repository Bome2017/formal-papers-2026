module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Grätz, "A Denotational Semantics for
   Synchronized Regular Expressions (extended version)", arXiv:2608.18007,
   https://arxiv.org/abs/2608.18007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18007.PSPACEPartialEval
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Simultaneous Task Validity and Savitch Halving for Star Chains

This module defines simultaneous-task validity (`ValidTasks`), arbitrary-length synchronized star
chains (`StarChainValid`), and Savitch-halved star reachability (`StarReach`), proving the
pigeonhole chain-shortening equivalence (`starReach_iff_starChainValid`) and disjoint-union
concretization gluing (`exists_glued_concretization`) needed for Appendix A (`sec:lemma:inPSPACE`,
`main.tex:975-1064`).

## Main definitions

* `Papers.arxiv_2608_18007.ValidTasks`: simultaneous concretization validity for a batch of tasks.
* `Papers.arxiv_2608_18007.StarChainValid`: arbitrary-length synchronized star iteration chains.
* `Papers.arxiv_2608_18007.StarReach`: Savitch-halved star reachability of depth `d`.

## Main results

* `Papers.arxiv_2608_18007.validTasks_root_iff`: root task validity equals intersection
  non-emptiness `(s, α) ∈ pureRegInterNonempty`.
* `Papers.arxiv_2608_18007.starReach_iff_starChainValid`: Savitch halving equivalence via
  pigeonhole shortening to length `≤ |Q|^k ≤ 2^d`.
* `Papers.arxiv_2608_18007.exists_glued_concretization`: disjoint-union gluing of per-label
  child concretizations for pure sregexes.
-/

public section

namespace Papers.arxiv_2608_18007

/-! ### Simultaneous Validity, One-Level `Match` Decomposition, and Savitch Halving -/

section SimultaneousSemantics

/-- Semantic validity of a batch of simultaneous `(subexpression, startState, endState)` tasks:
there exists a single full, injective concretization `C` whose root world evaluates every task's
subexpression to a word accepted by `A` between the task's start and end states. -/
@[expose] def ValidTasks (A : NFAData) (s : PureSRegex Bool ℕ)
    (tasks : List (ℕ × ℕ × ℕ)) : Prop :=
  ∃ (I : Type) (C : Concretization I ℕ),
    ∀ t ∈ tasks, ∃ (hk : t.1 < s.size) (w : List Bool),
      C.evalPure ((pureSubexprs s)[t.1]'(by rw [length_pureSubexprs]; exact hk)) C.init = some w ∧
      NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 t.2.1 t.2.2 w

/-- Root simultaneous-task validity matches `(s, α) ∈ pureRegInterNonempty`. -/
theorem validTasks_root_iff (s : PureSRegex Bool ℕ) (α : RegularExpression Bool) :
    let A := thompsonNFA (regexToRPN α)
    ValidTasks A s [(s.size - 1, A.2.1.1, A.2.1.2)] ↔ (s, α) ∈ pureRegInterNonempty := by
  intro A
  have hA := thompsonNFA_spec α
  have hpos := PureSRegex.size_pos s
  have hlast : (pureSubexprs s)[s.size - 1]'(by rw [length_pureSubexprs]; omega) = s := by
    have h1 := List.getElem?_eq_getElem (l := pureSubexprs s) (i := s.size - 1)
      (by rw [length_pureSubexprs]; omega)
    rw [pureSubexprs_last s] at h1
    exact (Option.some.inj h1).symm
  constructor
  · rintro ⟨I, C, htasks⟩
    obtain ⟨hk, w, hev, hacc⟩ := htasks _ List.mem_cons_self
    simp only [hlast] at hev
    exact ⟨w, (PureSRegex.mem_lang_iff s w).mpr ⟨I, C, hev⟩,
      (hA.2.2.2.2.2.2 w).mp hacc⟩
  · rintro ⟨w, hw_s, hw_α⟩
    rw [PureSRegex.mem_lang_iff] at hw_s
    rcases hw_s with ⟨I, C, hev⟩
    refine ⟨I, C, fun t ht => ?_⟩
    rw [List.mem_singleton] at ht; subst ht
    exact ⟨by omega, w, by simpa [hlast] using hev, (hA.2.2.2.2.2.2 w).mpr hw_α⟩

/-- Semantic star-chain validity: either `0` iterations suffice (every task is ε-reachable), or
there is a chain of `m ≥ 1` synchronized iterations whose intermediate state vectors all lie in
`[0, A.1)` and each step satisfies `ValidTasks`. -/
@[expose] def StarChainValid (A : NFAData) (s : PureSRegex Bool ℕ)
    (starTasks : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ t ∈ starTasks, NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 t.2.1 t.2.2 []) ∨
  ∃ (m : ℕ) (vs : Fin (m + 1) → Fin starTasks.length → ℕ),
    0 < m ∧
    (∀ r i, vs r i < A.1) ∧
    (∀ i : Fin starTasks.length, vs ⟨0, Nat.zero_lt_succ m⟩ i = (starTasks[i.val]).2.1) ∧
    (∀ i : Fin starTasks.length, vs ⟨m, Nat.lt_succ_self m⟩ i = (starTasks[i.val]).2.2) ∧
    ∀ (r : Fin m),
      ValidTasks A s ((List.finRange starTasks.length).map fun i =>
        ((starTasks[i.val]).1, vs ⟨r.val, by omega⟩ i, vs ⟨r.val + 1, by omega⟩ i))

/-- Savitch-halved star reachability of depth `d`:
* `d = 0`: either all tasks are ε-reachable (`0` iterations) or `ValidTasks` holds (`1` iteration);
* `d + 1`: there exists a midpoint state vector `zs` (`zs.length = starTasks.length`, all `< A.1`)
  such that both the left half `(os, zs)` and the right half `(zs, fs)` satisfy `StarReach d`. -/
@[expose] def StarReach (A : NFAData) (s : PureSRegex Bool ℕ) :
    ℕ → List (ℕ × ℕ × ℕ) → Prop
  | 0, tasks =>
    (∀ t ∈ tasks, NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 t.2.1 t.2.2 []) ∨ ValidTasks A s tasks
  | d + 1, tasks =>
    ∃ zs : List ℕ, zs.length = tasks.length ∧ (∀ z ∈ zs, z < A.1) ∧
      StarReach A s d ((List.finRange tasks.length).map fun i =>
        ((tasks[i.val]).1, (tasks[i.val]).2.1, zs.getD i.val 0)) ∧
      StarReach A s d ((List.finRange tasks.length).map fun i =>
        ((tasks[i.val]).1, zs.getD i.val 0, (tasks[i.val]).2.2))

/-- `ValidTasks` is invariant under pre- and post-composition with ε-paths on each task. -/
theorem validTasks_eps_congr {A : NFAData} {s : PureSRegex Bool ℕ}
    {ts₁ ts₂ : List (ℕ × ℕ × ℕ)} (hlen : ts₁.length = ts₂.length)
    (hnode : ∀ i (hi : i < ts₁.length), (ts₁[i]'hi).1 = (ts₂[i]'(by omega)).1)
    (hpre : ∀ i (hi : i < ts₁.length),
      NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 (ts₂[i]'(by omega)).2.1 (ts₁[i]'hi).2.1 [])
    (hpost : ∀ i (hi : i < ts₁.length),
      NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 (ts₁[i]'hi).2.2 (ts₂[i]'(by omega)).2.2 [])
    (hv : ValidTasks A s ts₁) : ValidTasks A s ts₂ := by
  rcases hv with ⟨I, C, htasks⟩
  refine ⟨I, C, fun t ht => ?_⟩
  rw [List.mem_iff_getElem] at ht
  rcases ht with ⟨idx, hidx, rfl⟩
  have hidx1 : idx < ts₁.length := by omega
  obtain ⟨hk, w, hev, hacc⟩ := htasks (ts₁[idx]'hidx1) (List.getElem_mem hidx1)
  have h1 := hnode idx hidx1
  refine ⟨by omega, w, ?_, ?_⟩
  · have hsub : (pureSubexprs s)[(ts₂[idx]'hidx).1]'(by rw [length_pureSubexprs]; omega) =
        (pureSubexprs s)[(ts₁[idx]'hidx1).1]'(by rw [length_pureSubexprs]; exact hk) := by
      congr 1; exact h1.symm
    rw [hsub]; exact hev
  · simpa using (hpre idx hidx1).trans (hacc.trans (hpost idx hidx1))

/-- Concatenating two `StarChainValid` segments on the same subexpression list yields a single
`StarChainValid` segment. -/
private theorem starChainValid_trans {A : NFAData} {s : PureSRegex Bool ℕ}
    {tasks : List (ℕ × ℕ × ℕ)} {zs : List ℕ} (htwf : TaskWF A s tasks)
    (hL : StarChainValid A s ((List.finRange tasks.length).map fun i =>
      ((tasks[i.val]).1, (tasks[i.val]).2.1, zs.getD i.val 0)))
    (hR : StarChainValid A s ((List.finRange tasks.length).map fun i =>
      ((tasks[i.val]).1, zs.getD i.val 0, (tasks[i.val]).2.2))) :
    StarChainValid A s tasks := by
  set L := (List.finRange tasks.length).map fun i =>
    ((tasks[i.val]).1, (tasks[i.val]).2.1, zs.getD i.val 0)
  set R := (List.finRange tasks.length).map fun i =>
    ((tasks[i.val]).1, zs.getD i.val 0, (tasks[i.val]).2.2)
  have hLlen : L.length = tasks.length := by simp [L]
  have hRlen : R.length = tasks.length := by simp [R]
  have hLget : ∀ i (hi : i < tasks.length),
      L[i]'(by rw [hLlen]; exact hi) = ((tasks[i]'hi).1, (tasks[i]'hi).2.1, zs.getD i 0) := by
    intro i hi; simp [L]
  have hRget : ∀ i (hi : i < tasks.length),
      R[i]'(by rw [hRlen]; exact hi) = ((tasks[i]'hi).1, zs.getD i 0, (tasks[i]'hi).2.2) := by
    intro i hi; simp [R]
  rcases hL with hL0 | ⟨m₁, vs₁, hm₁, hbd₁, hst₁, hen₁, hval₁⟩
  · rcases hR with hR0 | ⟨m₂, vs₂, hm₂, hbd₂, hst₂, hen₂, hval₂⟩
    · refine Or.inl fun t ht => ?_
      rw [List.mem_iff_getElem] at ht
      rcases ht with ⟨idx, hidx, rfl⟩
      have ha := hL0 (L[idx]'(by rw [hLlen]; exact hidx)) (List.getElem_mem _)
      have hb := hR0 (R[idx]'(by rw [hRlen]; exact hidx)) (List.getElem_mem _)
      rw [hLget idx hidx] at ha; rw [hRget idx hidx] at hb
      simpa using ha.trans hb
    · -- Absorb `hL0` (ε-paths from `o_i` to `z_i`) into the first step of `vs₂`.
      refine Or.inr ⟨m₂, fun r i => if r.val = 0 then (tasks[i.val]).2.1
        else vs₂ r ⟨i.val, by rw [hRlen]; exact i.isLt⟩, hm₂, ?_, ?_, ?_, ?_⟩
      · intro r i
        dsimp only
        split_ifs
        · exact (htwf _ (List.getElem_mem _)).2.1
        · exact hbd₂ r _
      · intro i; simp
      · intro i
        simp only [show m₂ ≠ 0 by omega, ↓reduceIte]
        have := hen₂ ⟨i.val, by rw [hRlen]; exact i.isLt⟩
        simpa [hRget i.val i.isLt] using this
      · intro r
        by_cases hr0 : r.val = 0
        · refine validTasks_eps_congr (by simp [hRlen]) ?_ ?_ ?_ (hval₂ r)
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hRlen] at hidx
            simp [hRget idx hidx]
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hRlen] at hidx
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, hr0, ↓reduceIte]
            have hstart := hst₂ ⟨idx, by rw [hRlen]; exact hidx⟩
            simp only [hRget idx hidx] at hstart
            rw [hstart]
            have ha := hL0 (L[idx]'(by rw [hLlen]; exact hidx)) (List.getElem_mem _)
            simpa [hLget idx hidx] using ha
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hRlen] at hidx
            simp only [List.getElem_map, List.getElem_finRange,
              Nat.succ_ne_zero, ↓reduceIte]
            exact .refl _
        · refine validTasks_eps_congr (by simp [hRlen]) ?_ ?_ ?_ (hval₂ r)
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hRlen] at hidx
            simp [hRget idx hidx]
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hRlen] at hidx
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, hr0, ↓reduceIte]
            exact .refl _
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hRlen] at hidx
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            exact .refl _
  · rcases hR with hR0 | ⟨m₂, vs₂, hm₂, hbd₂, hst₂, hen₂, hval₂⟩
    · -- Absorb `hR0` (ε-paths from `z_i` to `f_i`) into the last step of `vs₁`.
      refine Or.inr ⟨m₁, fun r i => if r.val = m₁ then (tasks[i.val]).2.2
        else vs₁ r ⟨i.val, by rw [hLlen]; exact i.isLt⟩, hm₁, ?_, ?_, ?_, ?_⟩
      · intro r i
        dsimp only
        split_ifs
        · exact (htwf _ (List.getElem_mem _)).2.2
        · exact hbd₁ r _
      · intro i
        simp only [show (0 : ℕ) ≠ m₁ by omega, ↓reduceIte]
        have := hst₁ ⟨i.val, by rw [hLlen]; exact i.isLt⟩
        simpa [hLget i.val i.isLt] using this
      · intro i; simp
      · intro r
        by_cases hrlast : r.val + 1 = m₁
        · refine validTasks_eps_congr (by simp [hLlen]) ?_ ?_ ?_ (hval₁ r)
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hLlen] at hidx
            simp [hLget idx hidx]
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hLlen] at hidx
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk,
              show r.val ≠ m₁ by omega, ↓reduceIte]
            exact .refl _
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hLlen] at hidx
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, hrlast, ↓reduceIte]
            have hend := hen₁ ⟨idx, by rw [hLlen]; exact hidx⟩
            simp only [hLget idx hidx] at hend
            rw [hend]
            have hb := hR0 (R[idx]'(by rw [hRlen]; exact hidx)) (List.getElem_mem _)
            simpa [hRget idx hidx] using hb
        · refine validTasks_eps_congr (by simp [hLlen]) ?_ ?_ ?_ (hval₁ r)
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hLlen] at hidx
            simp [hLget idx hidx]
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hLlen] at hidx
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk,
              show r.val ≠ m₁ by omega, ↓reduceIte]
            exact .refl _
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hLlen] at hidx
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, hrlast, ↓reduceIte]
            exact .refl _
    · -- Concatenate chains of lengths `m₁` and `m₂` meeting at `zs`.
      refine Or.inr ⟨m₁ + m₂, fun r i =>
        if h : r.val ≤ m₁ then vs₁ ⟨r.val, by omega⟩ ⟨i.val, by rw [hLlen]; exact i.isLt⟩
        else vs₂ ⟨r.val - m₁, by omega⟩ ⟨i.val, by rw [hRlen]; exact i.isLt⟩,
        by omega, ?_, ?_, ?_, ?_⟩
      · intro r i
        dsimp only
        split_ifs
        · exact hbd₁ _ _
        · exact hbd₂ _ _
      · intro i
        simp only [Nat.zero_le, ↓reduceDIte]
        have := hst₁ ⟨i.val, by rw [hLlen]; exact i.isLt⟩
        simpa [hLget i.val i.isLt] using this
      · intro i
        simp only [show ¬(m₁ + m₂ ≤ m₁) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
        have := hen₂ ⟨i.val, by rw [hRlen]; exact i.isLt⟩
        simpa [hRget i.val i.isLt] using this
      · intro r
        by_cases hr : r.val < m₁
        · refine validTasks_eps_congr (by simp [hLlen]) ?_ ?_ ?_ (hval₁ ⟨r.val, hr⟩)
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hLlen] at hidx
            simp [hLget idx hidx]
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hLlen] at hidx
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk,
              show r.val ≤ m₁ by omega, ↓reduceDIte]
            exact .refl _
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hLlen] at hidx
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk,
              show r.val + 1 ≤ m₁ by omega, ↓reduceDIte]
            exact .refl _
        · refine validTasks_eps_congr (by simp [hRlen]) ?_ ?_ ?_ (hval₂ ⟨r.val - m₁, by omega⟩)
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hRlen] at hidx
            simp [hRget idx hidx]
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hRlen] at hidx
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
            split_ifs with hle
            · have heq : r.val = m₁ := by omega
              have h1 : vs₁ ⟨r.val, by omega⟩ ⟨idx, by rw [hLlen]; exact hidx⟩ =
                  vs₁ ⟨m₁, Nat.lt_succ_self m₁⟩ ⟨idx, by rw [hLlen]; exact hidx⟩ :=
                congrArg (fun x => vs₁ x ⟨idx, by rw [hLlen]; exact hidx⟩) (Fin.ext heq)
              have h2 : vs₂ ⟨r.val - m₁, by omega⟩ ⟨idx, by rw [hRlen]; exact hidx⟩ =
                  vs₂ ⟨0, Nat.zero_lt_succ m₂⟩ ⟨idx, by rw [hRlen]; exact hidx⟩ :=
                congrArg (fun x => vs₂ x ⟨idx, by rw [hRlen]; exact hidx⟩)
                  (Fin.ext (by simp [heq]))
              rw [h1, h2]
              have ha := hen₁ ⟨idx, by rw [hLlen]; exact hidx⟩
              have hb := hst₂ ⟨idx, by rw [hRlen]; exact hidx⟩
              rw [hLget idx hidx] at ha; rw [hRget idx hidx] at hb
              rw [ha, hb]; exact .refl _
            · exact .refl _
          · intro idx hidx
            simp only [List.length_map, List.length_finRange, hRlen] at hidx
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk,
              show ¬(r.val + 1 ≤ m₁) by omega, ↓reduceDIte]
            have hsub : r.val + 1 - m₁ = r.val - m₁ + 1 := by omega
            simp only [hsub]; exact .refl _

/-- Soundness of Savitch halving: `StarReach d` implies `StarChainValid`. -/
theorem starChainValid_of_starReach {A : NFAData} {s : PureSRegex Bool ℕ} :
    ∀ d tasks, TaskWF A s tasks → StarReach A s d tasks → StarChainValid A s tasks := by
  intro d
  induction d with
  | zero =>
    intro tasks htwf hr
    rcases hr with h0 | h1
    · exact Or.inl h0
    · refine Or.inr ⟨1, fun r i =>
        if r.val = 0 then (tasks[i.val]).2.1 else (tasks[i.val]).2.2,
        Nat.zero_lt_one, fun r i => by
          dsimp only
          split_ifs
          · exact (htwf _ (List.getElem_mem _)).2.1
          · exact (htwf _ (List.getElem_mem _)).2.2,
        fun i => by simp, fun i => by simp, fun r => ?_⟩
      have hr0 : r.val = 0 := by omega
      refine validTasks_eps_congr (by simp) (fun idx hidx => by simp)
        (fun idx hidx => by
          simp only [List.getElem_map, List.getElem_finRange, hr0, ↓reduceIte]
          exact .refl _)
        (fun idx hidx => by
          simp only [List.getElem_map, List.getElem_finRange, hr0, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceIte]
          exact .refl _) h1
  | succ d ih =>
    intro tasks htwf ⟨zs, hzlen, hzbd, hL, hR⟩
    have hLwf : TaskWF A s ((List.finRange tasks.length).map fun i =>
        ((tasks[i.val]).1, (tasks[i.val]).2.1, zs.getD i.val 0)) := by
      intro t ht
      rw [List.mem_map] at ht
      rcases ht with ⟨i, _, rfl⟩
      refine ⟨(htwf _ (List.getElem_mem _)).1, (htwf _ (List.getElem_mem _)).2.1, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hzbd _ (List.getElem_mem _)
    have hRwf : TaskWF A s ((List.finRange tasks.length).map fun i =>
        ((tasks[i.val]).1, zs.getD i.val 0, (tasks[i.val]).2.2)) := by
      intro t ht
      rw [List.mem_map] at ht
      rcases ht with ⟨i, _, rfl⟩
      refine ⟨(htwf _ (List.getElem_mem _)).1, ?_, (htwf _ (List.getElem_mem _)).2.2⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hzbd _ (List.getElem_mem _)
    exact starChainValid_trans htwf (ih _ hLwf hL) (ih _ hRwf hR)

/-- Completeness of Savitch halving for chains of length `≤ 2 ^ d`. -/
private theorem starReach_of_bounded_chain {A : NFAData} {s : PureSRegex Bool ℕ} :
    ∀ d tasks, TaskWF A s tasks →
      ((∀ t ∈ tasks, NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 t.2.1 t.2.2 []) ∨
       ∃ (m : ℕ) (vs : Fin (m + 1) → Fin tasks.length → ℕ),
         0 < m ∧ m ≤ 2 ^ d ∧
         (∀ r i, vs r i < A.1) ∧
         (∀ i : Fin tasks.length, vs ⟨0, Nat.zero_lt_succ m⟩ i = (tasks[i.val]).2.1) ∧
         (∀ i : Fin tasks.length, vs ⟨m, Nat.lt_succ_self m⟩ i = (tasks[i.val]).2.2) ∧
         ∀ (r : Fin m),
           ValidTasks A s ((List.finRange tasks.length).map fun i =>
             ((tasks[i.val]).1, vs ⟨r.val, by omega⟩ i, vs ⟨r.val + 1, by omega⟩ i))) →
      StarReach A s d tasks := by
  intro d
  induction d with
  | zero =>
    intro tasks _ h
    rcases h with h0 | ⟨m, vs, hmpos, hmle, _, hst, hen, hval⟩
    · exact Or.inl h0
    · have hm1 : m = 1 := by simp at hmle; omega
      subst hm1
      refine Or.inr (validTasks_eps_congr (by simp) (fun idx hidx => by simp)
        (fun idx hidx => by
          have hidx' : idx < tasks.length := by simpa using hidx
          have hst' := hst ⟨idx, hidx'⟩
          simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
          rw [hst']; exact .refl _)
        (fun idx hidx => by
          have hidx' : idx < tasks.length := by simpa using hidx
          have hen' := hen ⟨idx, hidx'⟩
          simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
          rw [hen']; exact .refl _)
        (hval ⟨0, Nat.zero_lt_one⟩))
  | succ d ih =>
    intro tasks htwf h
    rcases h with h0 | ⟨m, vs, hmpos, hmle, hbd, hst, hen, hval⟩
    · -- `0` iterations: pick midpoint `zs = os`.
      let zs := tasks.map fun t => t.2.1
      have hzlen : zs.length = tasks.length := by simp [zs]
      have hzbd : ∀ z ∈ zs, z < A.1 := by
        intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨t, ht, rfl⟩; exact (htwf t ht).2.1
      have hget : ∀ idx (hidx : idx < tasks.length), zs.getD idx 0 = (tasks[idx]'hidx).2.1 := by
        intro idx hidx
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hzlen]; exact hidx),
          Option.getD_some]
        simp [zs]
      refine ⟨zs, hzlen, hzbd, ?_, ?_⟩
      · refine ih _ (fun t ht => by
          rw [List.mem_map] at ht; rcases ht with ⟨i, _, rfl⟩
          rw [hget i.val i.isLt]; exact ⟨(htwf _ (List.getElem_mem _)).1,
            (htwf _ (List.getElem_mem _)).2.1, (htwf _ (List.getElem_mem _)).2.1⟩)
          (Or.inl fun t ht => by
            rw [List.mem_map] at ht; rcases ht with ⟨i, _, rfl⟩
            rw [hget i.val i.isLt]; exact .refl _)
      · refine ih _ (fun t ht => by
          rw [List.mem_map] at ht; rcases ht with ⟨i, _, rfl⟩
          rw [hget i.val i.isLt]; exact htwf _ (List.getElem_mem _))
          (Or.inl fun t ht => by
            rw [List.mem_map] at ht; rcases ht with ⟨i, _, rfl⟩
            rw [hget i.val i.isLt]; exact h0 _ (List.getElem_mem _))
    · by_cases hsmall : m ≤ 2 ^ d
      · -- Fits in left half alone; right half is 0 iterations at `fs`.
        let zs := tasks.map fun t => t.2.2
        have hzlen : zs.length = tasks.length := by simp [zs]
        have hzbd : ∀ z ∈ zs, z < A.1 := by
          intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨t, ht, rfl⟩; exact (htwf t ht).2.2
        have hget : ∀ idx (hidx : idx < tasks.length), zs.getD idx 0 = (tasks[idx]'hidx).2.2 := by
          intro idx hidx
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hzlen]; exact hidx),
            Option.getD_some]
          simp [zs]
        set L := (List.finRange tasks.length).map fun i =>
          ((tasks[i.val]).1, (tasks[i.val]).2.1, zs.getD i.val 0)
        have hL_eq : L = tasks := by
          refine List.ext_getElem (by simp [L]) fun idx h1 h2 => ?_
          simp only [L, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
          rw [hget idx h2]
        refine ⟨zs, hzlen, hzbd, ?_, ?_⟩
        · change StarReach A s d L
          rw [hL_eq]
          exact ih tasks htwf (Or.inr ⟨m, vs, hmpos, hsmall, hbd, hst, hen, hval⟩)
        · refine ih _ (fun t ht => by
            rw [List.mem_map] at ht; rcases ht with ⟨i, _, rfl⟩
            rw [hget i.val i.isLt]; exact ⟨(htwf _ (List.getElem_mem _)).1,
              (htwf _ (List.getElem_mem _)).2.2, (htwf _ (List.getElem_mem _)).2.2⟩)
            (Or.inl fun t ht => by
              rw [List.mem_map] at ht; rcases ht with ⟨i, _, rfl⟩
              rw [hget i.val i.isLt]; exact .refl _)
      · -- Split at `m₁ = 2 ^ d`, `m₂ = m - 2 ^ d` (both positive and `≤ 2 ^ d`).
        set m₁ : ℕ := 2 ^ d
        set m₂ : ℕ := m - m₁
        have hm₁_pos : 0 < m₁ := Nat.two_pow_pos d
        have hm₂_pos : 0 < m₂ := by omega
        have hm₂_le : m₂ ≤ 2 ^ d := by rw [Nat.pow_succ] at hmle; omega
        let zs := (List.finRange tasks.length).map fun i => vs ⟨m₁, by omega⟩ i
        have hzlen : zs.length = tasks.length := by simp [zs]
        have hzbd : ∀ z ∈ zs, z < A.1 := by
          intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨i, _, rfl⟩; exact hbd _ i
        have hget : ∀ idx (hidx : idx < tasks.length),
            zs.getD idx 0 = vs ⟨m₁, by omega⟩ ⟨idx, hidx⟩ := by
          intro idx hidx
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hzlen]; exact hidx),
            Option.getD_some]
          simp [zs]
        set L := (List.finRange tasks.length).map fun i =>
          ((tasks[i.val]).1, (tasks[i.val]).2.1, zs.getD i.val 0)
        set R := (List.finRange tasks.length).map fun i =>
          ((tasks[i.val]).1, zs.getD i.val 0, (tasks[i.val]).2.2)
        have hLlen : L.length = tasks.length := by simp [L]
        have hRlen : R.length = tasks.length := by simp [R]
        refine ⟨zs, hzlen, hzbd, ?_, ?_⟩
        · refine ih L (fun t ht => by
            rw [List.mem_map] at ht; rcases ht with ⟨i, _, rfl⟩
            rw [hget i.val i.isLt]; exact ⟨(htwf _ (List.getElem_mem _)).1,
              (htwf _ (List.getElem_mem _)).2.1, hbd _ i⟩) ?_
          refine Or.inr ⟨m₁, fun r i => vs ⟨r.val, by omega⟩ ⟨i.val, by rw [← hLlen]; exact i.isLt⟩,
            hm₁_pos, le_rfl, fun r i => hbd _ _, ?_, ?_, ?_⟩
          · intro i
            simp only [L, List.getElem_map, List.getElem_finRange]
            exact hst ⟨i.val, by rw [← hLlen]; exact i.isLt⟩
          · intro i
            simp only [L, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
            rw [hget i.val (by rw [← hLlen]; exact i.isLt)]
          · intro r
            have := hval ⟨r.val, by omega⟩
            refine validTasks_eps_congr (by simp [hLlen]) ?_ ?_ ?_ this
            · intro idx hidx; simp only [List.length_map, List.length_finRange] at hidx
              simp [L]
            · intro idx hidx; simp only [List.length_map, List.length_finRange] at hidx
              simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]; exact .refl _
            · intro idx hidx; simp only [List.length_map, List.length_finRange] at hidx
              simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]; exact .refl _
        · refine ih R (fun t ht => by
            rw [List.mem_map] at ht; rcases ht with ⟨i, _, rfl⟩
            rw [hget i.val i.isLt]; exact ⟨(htwf _ (List.getElem_mem _)).1,
              hbd _ i, (htwf _ (List.getElem_mem _)).2.2⟩) ?_
          refine Or.inr ⟨m₂, fun r i =>
            vs ⟨m₁ + r.val, by omega⟩ ⟨i.val, by rw [← hRlen]; exact i.isLt⟩,
            hm₂_pos, hm₂_le, fun r i => hbd _ _, ?_, ?_, ?_⟩
          · intro i
            simp only [R, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Nat.add_zero]
            rw [hget i.val (by rw [← hRlen]; exact i.isLt)]
          · intro i
            simp only [R, List.getElem_map, List.getElem_finRange]
            have hadd : (⟨m₁ + m₂, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
              Fin.ext (by simp [m₂]; omega)
            rw [hadd]; exact hen ⟨i.val, by rw [← hRlen]; exact i.isLt⟩
          · intro r
            have := hval ⟨m₁ + r.val, by omega⟩
            refine validTasks_eps_congr (by simp [hRlen]) ?_ ?_ ?_ this
            · intro idx hidx; simp only [List.length_map, List.length_finRange] at hidx
              simp [R]
            · intro idx hidx; simp only [List.length_map, List.length_finRange] at hidx
              simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]; exact .refl _
            · intro idx hidx; simp only [List.length_map, List.length_finRange] at hidx
              simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Nat.add_assoc]
              exact .refl _

/-- Pigeonhole shortening of a `StarChainValid` chain: any chain of length `m` can be shortened to
length `≤ A.1 ^ tasks.length`, hence `StarReach A s d tasks` holds whenever
`A.1 ^ tasks.length ≤ 2 ^ d`. -/
theorem starReach_iff_starChainValid {A : NFAData} {s : PureSRegex Bool ℕ} {d : ℕ}
    {tasks : List (ℕ × ℕ × ℕ)} (htwf : TaskWF A s tasks) (hd : A.1 ^ tasks.length ≤ 2 ^ d) :
    StarReach A s d tasks ↔ StarChainValid A s tasks := by
  refine ⟨starChainValid_of_starReach d tasks htwf, fun hchain => ?_⟩
  refine starReach_of_bounded_chain d tasks htwf ?_
  rcases hchain with h0 | ⟨m, vs, hmpos, hbd, hst, hen, hval⟩
  · exact Or.inl h0
  · -- Strong induction on `m` to excise repeated intermediate state vectors.
    suffices ∀ m, ∀ (vs : Fin (m + 1) → Fin tasks.length → ℕ),
        0 < m → (∀ r i, vs r i < A.1) →
        (∀ i : Fin tasks.length, vs ⟨0, Nat.zero_lt_succ m⟩ i = (tasks[i.val]).2.1) →
        (∀ i : Fin tasks.length, vs ⟨m, Nat.lt_succ_self m⟩ i = (tasks[i.val]).2.2) →
        (∀ r : Fin m, ValidTasks A s ((List.finRange tasks.length).map fun i =>
          ((tasks[i.val]).1, vs ⟨r.val, by omega⟩ i, vs ⟨r.val + 1, by omega⟩ i))) →
        (∀ t ∈ tasks, NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 t.2.1 t.2.2 []) ∨
        ∃ (m' : ℕ) (vs' : Fin (m' + 1) → Fin tasks.length → ℕ),
          0 < m' ∧ m' ≤ A.1 ^ tasks.length ∧
          (∀ r i, vs' r i < A.1) ∧
          (∀ i : Fin tasks.length, vs' ⟨0, Nat.zero_lt_succ m'⟩ i = (tasks[i.val]).2.1) ∧
          (∀ i : Fin tasks.length, vs' ⟨m', Nat.lt_succ_self m'⟩ i = (tasks[i.val]).2.2) ∧
          ∀ r : Fin m', ValidTasks A s ((List.finRange tasks.length).map fun i =>
            ((tasks[i.val]).1, vs' ⟨r.val, by omega⟩ i, vs' ⟨r.val + 1, by omega⟩ i)) by
      rcases this m vs hmpos hbd hst hen hval with h0 | ⟨m', vs', hm', hle', h1, h2, h3, h4⟩
      · exact Or.inl h0
      · exact Or.inr ⟨m', vs', hm', hle'.trans hd, h1, h2, h3, h4⟩
    intro m₀
    induction m₀ using Nat.strong_induction_on with
    | _ m₀ ih =>
      intro vs hm₀ hbd hst hen hval
      by_cases hle : m₀ ≤ A.1 ^ tasks.length
      · exact Or.inr ⟨m₀, vs, hm₀, hle, hbd, hst, hen, hval⟩
      · -- `m₀ + 1 > A.1 ^ tasks.length`, so `r ↦ (fun i => ⟨vs r i, hbd r i⟩)` is not injective.
        let cfg : Fin (m₀ + 1) → (Fin tasks.length → Fin A.1) :=
          fun r i => ⟨vs r i, hbd r i⟩
        have hnotinj : ¬ Function.Injective cfg := fun hinj => by
          have hcard := Fintype.card_le_of_injective cfg hinj
          simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
            Finset.card_univ] at hcard
          omega
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        obtain ⟨r₁, r₂, hcfg, hne⟩ := hnotinj
        wlog hlt : r₁.val < r₂.val generalizing r₁ r₂
        · exact this r₂ r₁ hcfg.symm hne.symm
            (by have : r₁.val ≠ r₂.val := fun h => hne (Fin.ext h); omega)
        have hvs_eq : ∀ i, vs r₁ i = vs r₂ i := fun i => congrArg Fin.val (congrFun hcfg i)
        have hr1_lt : r₁.val < m₀ + 1 := r₁.isLt
        have hr2_lt : r₂.val < m₀ + 1 := r₂.isLt
        set m' : ℕ := m₀ - (r₂.val - r₁.val)
        have hm'_def : m' = m₀ - (r₂.val - r₁.val) := rfl
        by_cases hm'0 : m' = 0
        · -- `r₁ = 0` and `r₂ = m₀`, so `o_i = f_i` for every task (`0` iterations suffice!).
          have hr1 : r₁ = ⟨0, Nat.zero_lt_succ m₀⟩ := Fin.ext (by dsimp only; omega)
          have hr2 : r₂ = ⟨m₀, Nat.lt_succ_self m₀⟩ := Fin.ext (by dsimp only; omega)
          refine Or.inl fun t ht => ?_
          rw [List.mem_iff_getElem] at ht
          rcases ht with ⟨idx, hidx, rfl⟩
          have heq := hvs_eq ⟨idx, hidx⟩
          rw [hr1, hr2, hst, hen] at heq
          rw [heq]; exact .refl _
        · -- Excise `(r₁, r₂]` to obtain a strictly shorter chain of length `m' < m₀`.
          let vs' : Fin (m' + 1) → Fin tasks.length → ℕ := fun r i =>
            if r.val ≤ r₁.val then vs ⟨r.val, by omega⟩ i
            else vs ⟨r.val + (r₂.val - r₁.val), by omega⟩ i
          refine ih m' (by omega) vs' (by omega) ?_ ?_ ?_ ?_
          · intro r i; dsimp only [vs']; split_ifs <;> exact hbd _ _
          · intro i; dsimp only [vs']; simp only [Nat.zero_le, ↓reduceIte]; exact hst i
          · intro i
            dsimp only [vs']
            by_cases hle' : m' ≤ r₁.val
            · -- `r₂ = m₀` and `r₁ = m'`: `vs r₁ i = vs r₂ i = f_i`.
              have hr2 : r₂ = ⟨m₀, Nat.lt_succ_self m₀⟩ := Fin.ext (by dsimp only; omega)
              have hr1 : (⟨m', by omega⟩ : Fin (m₀ + 1)) = r₁ := Fin.ext (by dsimp only; omega)
              simp only [hle', ↓reduceIte, hr1, hvs_eq i, hr2, hen i]
            · simp only [hle', ↓reduceIte]
              have hadd : (⟨m' + (r₂.val - r₁.val), by omega⟩ : Fin (m₀ + 1)) =
                  ⟨m₀, Nat.lt_succ_self m₀⟩ := Fin.ext (by dsimp only; omega)
              rw [hadd, hen i]
          · intro r
            have hr_lt : r.val < m' := r.isLt
            by_cases hr : r.val < r₁.val
            · refine validTasks_eps_congr (by simp) (fun _ _ => by simp)
                (fun idx hidx => by
                  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
                  dsimp only [vs']
                  split_ifs
                  · exact .refl _
                  · omega)
                (fun idx hidx => by
                  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
                  dsimp only [vs']
                  split_ifs
                  · exact .refl _
                  · omega)
                (hval ⟨r.val, by omega⟩)
            · refine validTasks_eps_congr (by simp) (fun _ _ => by simp)
                (fun idx hidx => by
                  simp only [List.length_map, List.length_finRange] at hidx
                  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
                  dsimp only [vs']
                  split_ifs with hle1
                  · have hr1 : (⟨r.val, by omega⟩ : Fin (m₀ + 1)) = r₁ :=
                      Fin.ext (by dsimp only; omega)
                    have hr2 : (⟨r.val + (r₂.val - r₁.val), by omega⟩ : Fin (m₀ + 1)) = r₂ :=
                      Fin.ext (by dsimp only; omega)
                    have h1 := congrArg (fun x => vs x ⟨idx, hidx⟩) hr1
                    have h2 := congrArg (fun x => vs x ⟨idx, hidx⟩) hr2
                    rw [h1, h2, hvs_eq ⟨idx, hidx⟩]; exact .refl _
                  · exact .refl _)
                (fun idx hidx => by
                  simp only [List.length_map, List.length_finRange] at hidx
                  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
                  dsimp only [vs']
                  split_ifs
                  · omega
                  · have heq_vs :
                        vs ⟨r.val + (r₂.val - r₁.val) + 1, by omega⟩ ⟨idx, hidx⟩ =
                        vs ⟨r.val + 1 + (r₂.val - r₁.val), by omega⟩ ⟨idx, hidx⟩ :=
                      congrArg (fun x => vs x ⟨idx, hidx⟩) (Fin.ext (by dsimp only; omega))
                    rw [heq_vs]; exact .refl _)
                (hval ⟨r.val + (r₂.val - r₁.val), by omega⟩)

/-- Helper: splitting an ε-NFA run along a flattened list of words `ws` yields intermediate states
matching each word in `ws`. -/
theorem nfaAccepts_flatten_iff (A : NFAData) (hA : NFAWF A) :
    ∀ (ws : List (List Bool)) (o f : ℕ), o < A.1 → f < A.1 →
      (NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 o f ws.flatten ↔
        (ws = [] ∧ NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 o f []) ∨
        (0 < ws.length ∧ ∃ gs : List ℕ, gs.length = ws.length - 1 ∧ (∀ q ∈ gs, q < A.1) ∧
          ∀ idx (hidx : idx < ws.length),
            let u := if idx = 0 then o else gs.getD (idx - 1) 0
            let v := if idx + 1 = ws.length then f else gs.getD idx 0
            NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 u v (ws[idx]'hidx))) := by
  intro ws
  induction ws with
  | nil =>
    intro o f _ _
    simp
  | cons w ws ih =>
    intro o f ho hf
    cases ws with
    | nil =>
      constructor
      · intro h
        refine Or.inr ⟨Nat.zero_lt_one, [], rfl, fun _ hm => (by cases hm), fun idx hidx => ?_⟩
        have h0 : idx = 0 := by simp at hidx; omega
        subst h0; simpa using h
      · rintro (⟨h, _⟩ | ⟨_, _, _, _, hall⟩)
        · cases h
        · simpa using hall 0 Nat.zero_lt_one
    | cons w₂ ws' =>
      have hbd_mid : ∀ {u v w'}, u < A.1 → NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 u v w' →
          v < A.1 := by
        intro u v w' hu hrun
        induction hrun with
        | refl => exact hu
        | eps he _ ih' => exact ih' (hA.2.2.2.1 _ he).2
        | step_false he _ ih' => exact ih' (hA.2.2.2.2.1 _ he).2
        | step_true he _ ih' => exact ih' (hA.2.2.2.2.2 _ he).2
      constructor
      · intro h
        simp only [List.flatten_cons] at h
        obtain ⟨q, h1, h2⟩ := h.split_append
        have hq : q < A.1 := hbd_mid ho h1
        rcases (ih q f hq hf).mp h2 with ⟨hc, _⟩ | ⟨_, gs, hglen, hgbd, hrest⟩
        · cases hc
        · refine Or.inr ⟨Nat.zero_lt_succ _, q :: gs, by simp [hglen],
            fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hq
              · exact hgbd x hx',
            fun idx hidx => ?_⟩
          cases idx with
          | zero => simpa using h1
          | succ idx' =>
            have hidx' : idx' < (w₂ :: ws').length := by
              simp only [List.length_cons] at hidx ⊢; omega
            have hstep := hrest idx' hidx'
            cases idx' with
            | zero => simpa using hstep
            | succ idx'' => simpa using hstep
      · rintro (⟨h, _⟩ | ⟨_, gs, hglen, hgbd, hall⟩)
        · cases h
        · cases gs with
          | nil => simp at hglen
          | cons q gs' =>
            have hq : q < A.1 := hgbd q List.mem_cons_self
            have h1 : NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 o q w := by
              simpa using hall 0 (Nat.zero_lt_succ _)
            have h2 : NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 q f (w₂ :: ws').flatten := by
              refine (ih q f hq hf).mpr (Or.inr ⟨Nat.zero_lt_succ _, gs', by simpa using hglen,
                fun x hx => hgbd x (List.mem_cons_of_mem _ hx), fun idx hidx => ?_⟩)
              have hstep := hall (idx + 1) (by simp only [List.length_cons] at hidx ⊢; omega)
              cases idx with
              | zero => simpa using hstep
              | succ idx' => simpa using hstep
            simpa [List.flatten_cons] using h1.trans h2

/-- Disjoint-union concretization gluing for pure sregexes: given root alternation choices `altFn`
and, for each star label `l`, a finite list of child concretizations `(I_{l, r}, C_{l, r})`,
assemble a single concretization whose root has choices `altFn` and whose `l`-star children
evaluate subexpressions identically to `C_{l, r}`. -/
theorem exists_glued_concretization (altFn : ℕ → Choice)
    (children : ℕ → List (Σ I : Type, Concretization I ℕ)) :
    ∃ (I : Type) (C : Concretization I ℕ),
      (∀ l, C.alt l C.init = altFn l) ∧
      ∀ l, ∃ hlen : (C.star l C.init).length = (children l).length,
        ∀ (r : ℕ) (hr : r < (children l).length) (e : PureSRegex Bool ℕ),
          C.evalPure e ((C.star l C.init)[r]'(by rw [hlen]; exact hr)) =
            ((children l)[r]'hr).2.evalPure e ((children l)[r]'hr).2.init := by
  let I : Type := Unit ⊕ (Σ (l : ℕ) (r : Fin (children l).length), ((children l)[r.val]).1)
  let emb (l : ℕ) (r : Fin (children l).length) (x : ((children l)[r.val]).1) : I :=
    Sum.inr ⟨l, r, x⟩
  let C : Concretization I ℕ :=
    { init := Sum.inl ()
      alt := fun l i => match i with
        | Sum.inl () => altFn l
        | Sum.inr ⟨l', r, x⟩ => ((children l')[r.val]).2.alt l x
      star := fun l i => match i with
        | Sum.inl () =>
          (List.finRange (children l).length).map fun r =>
            emb l r ((children l)[r.val]).2.init
        | Sum.inr ⟨l', r, x⟩ =>
          (((children l')[r.val]).2.star l x).map (emb l' r) }
  have heval_emb : ∀ l r x (e : PureSRegex Bool ℕ),
      C.evalPure e (emb l r x) = ((children l)[r.val]).2.evalPure e x := by
    intro l r x e
    exact (Concretization.evalPure_hom ((children l)[r.val]).2 C (emb l r) e
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) x).symm
  refine ⟨I, C, fun _ => rfl, fun l => ⟨by simp [C], fun r hr e => ?_⟩⟩
  have hget :
      (C.star l C.init)[r]'(by simp only [C, List.length_map, List.length_finRange]; exact hr) =
      emb l ⟨r, hr⟩ ((children l)[r]'hr).2.init := by
    dsimp only [C]
    rw [List.getElem_map]
    exact congrArg (fun rf : Fin (children l).length => emb l rf ((children l)[rf.val]).2.init)
      (List.getElem_finRange (n := (children l).length) (i := r)
        (by simp only [List.length_finRange]; exact hr))
  rw [hget]
  exact heval_emb l ⟨r, hr⟩ ((children l)[r]'hr).2.init e

end SimultaneousSemantics

end Papers.arxiv_2608_18007

end
