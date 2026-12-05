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

public import Papers.arxiv_2608_18007.PSPACESavitch

/-!
# One-Level `Match` Decomposition for PSPACE Intersection Decidability

This module proves the one-level `Match` decomposition (`validTasks_iff_match`) and strict
potential decrease (`filterStarTasks_wf_and_potential`) linking simultaneous-task validity
`ValidTasks` to single-world partial evaluation `pevalTable`, intermediate NFA state matching
`matchAllTasks`, and per-label `StarChainValid` (Appendix A, `main.tex:975-1064`).

## Main results

* `Papers.arxiv_2608_18007.validTasks_iff_match`: exact one-level `Match` decomposition.
* `Papers.arxiv_2608_18007.filterStarTasks_wf_and_potential`: strict potential decrease on every
  star recursive call.
-/

public section

namespace Papers.arxiv_2608_18007

section MatchDecomposition

/-- Characterization of `matchAllTasks` fold across a task list `ts`. -/
theorem matchAllTasks_spec {A : NFAData} (hA : NFAWF A) (s : PureSRegex Bool ℕ)
    (altBits : List Bool) (ts : List (ℕ × ℕ × ℕ)) (guesses : List ℕ)
    (htwf : TaskWF A s ts) (hpot : taskPotential s ts ≤ guesses.length)
    (hgbd : ∀ q ∈ guesses, q < A.1) :
    let nodes := buildRPNNodes (pureToRPN s)
    let tbl := pevalTable nodes altBits
    let res := matchAllTasks A tbl ts guesses
    (res.1 = true ↔
      ∀ idx (hidx : idx < ts.length),
        ∃ atoms, tbl.getD (ts[idx]'hidx).1 none = some atoms ∧
          let offset := ((ts.take idx).map fun t =>
            ((tbl.getD t.1 none).elim 0 fun as => as.length - 1)).sum
          (matchAtoms A (ts[idx]'hidx).2.1 (ts[idx]'hidx).2.2 atoms (guesses.drop offset)).1 =
            true) ∧
    (res.1 = true →
      (∀ st ∈ res.2, st.1 < s.size ∧ st.2.1 < A.1 ∧ st.2.2 < A.1) ∧
      (res.2.map fun st => ((pureSubexprs s).getD st.1 .empty).size).sum ≤ taskPotential s ts ∧
      res.2 = ((List.finRange ts.length).flatMap fun i =>
        let offset := ((ts.take i.val).map fun t =>
          ((tbl.getD t.1 none).elim 0 fun as => as.length - 1)).sum
        (tbl.getD (ts[i.val]).1 none).elim [] fun atoms =>
          (matchAtoms A (ts[i.val]).2.1 (ts[i.val]).2.2 atoms (guesses.drop offset)).2.2)) := by
  intro nodes
  revert guesses htwf hpot hgbd
  induction ts with
    | nil =>
      intro guesses _ _ _
      exact ⟨⟨fun _ _ h => (by simp at h), fun _ => rfl⟩,
        fun _ => ⟨fun _ h => (by cases h), by simp [matchAllTasks_eq, taskPotential_eq_sum], rfl⟩⟩
    | cons t rest ih =>
      intro guesses htwf' hpot' hgbd'
      set tbl := pevalTable nodes altBits
      have ht_wf := htwf' t List.mem_cons_self
      have hrest_wf : TaskWF A s rest := fun x hx => htwf' x (List.mem_cons_of_mem _ hx)
      have hpot_split : taskPotential s (t :: rest) =
          ((pureSubexprs s).getD t.1 .empty).size + taskPotential s rest := by
        simp [taskPotential_eq_sum]
      have ht_sub_eq : (pureSubexprs s).getD t.1 .empty =
          (pureSubexprs s)[t.1]'(by rw [length_pureSubexprs]; exact ht_wf.1) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [length_pureSubexprs]; exact ht_wf.1), Option.getD_some]
      have hfold_false : ∀ (xs : List (ℕ × ℕ × ℕ)) (g : List ℕ) (st : List (ℕ × ℕ × ℕ)),
          (xs.foldl (fun (acc : Bool × List ℕ × List (ℕ × ℕ × ℕ)) (x : ℕ × ℕ × ℕ) =>
            if !acc.1 then acc
            else (tbl.getD x.1 none).elim (false, acc.2.1, acc.2.2) fun atoms =>
              let r := matchAtoms A x.2.1 x.2.2 atoms acc.2.1
              (r.1, r.2.1, acc.2.2 ++ r.2.2)) (false, g, st)).1 = false := by
        intro xs
        induction xs with
        | nil => intro _ _; rfl
        | cons _ xs' ihx =>
          intro g st
          simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]
          exact ihx g st
      have hfold_shift : ∀ (xs : List (ℕ × ℕ × ℕ)) (g : List ℕ) (st₀ : List (ℕ × ℕ × ℕ)),
          let f := fun (acc : Bool × List ℕ × List (ℕ × ℕ × ℕ)) (x : ℕ × ℕ × ℕ) =>
            if !acc.1 then acc
            else (tbl.getD x.1 none).elim (false, acc.2.1, acc.2.2) fun atoms =>
              let r := matchAtoms A x.2.1 x.2.2 atoms acc.2.1
              (r.1, r.2.1, acc.2.2 ++ r.2.2)
          (xs.foldl f (true, g, st₀)).1 = (xs.foldl f (true, g, [])).1 ∧
          (xs.foldl f (true, g, st₀)).2.2 = st₀ ++ (xs.foldl f (true, g, [])).2.2 := by
        intro xs
        set f : Bool × List ℕ × List (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ →
            Bool × List ℕ × List (ℕ × ℕ × ℕ) :=
          fun acc x =>
            if !acc.1 then acc
            else (tbl.getD x.1 none).elim (false, acc.2.1, acc.2.2) fun atoms =>
              let r := matchAtoms A x.2.1 x.2.2 atoms acc.2.1
              (r.1, r.2.1, acc.2.2 ++ r.2.2)
        have hfalse_id : ∀ (ys : List (ℕ × ℕ × ℕ)) (g' st' : _),
            ys.foldl f (false, g', st') = (false, g', st') := by
          intro ys; induction ys with
          | nil => intro _ _; rfl
          | cons _ ys' ihy =>
            intro g' st'
            simp only [List.foldl_cons, f, Bool.not_false, ↓reduceIte]
            exact ihy g' st'
        induction xs with
        | nil => intro _ _; simp
        | cons x xs' ihx =>
          intro g st₀
          dsimp only
          simp only [List.foldl_cons]
          have hf_step : ∀ st', f (true, g, st') x =
              (tbl.getD x.1 none).elim (false, g, st') fun atoms =>
                let r := matchAtoms A x.2.1 x.2.2 atoms g
                (r.1, r.2.1, st' ++ r.2.2) := fun _ => rfl
          rw [hf_step st₀, hf_step []]
          cases htx : tbl.getD x.1 none with
          | none =>
            simp only [Option.elim_none]
            rw [hfalse_id xs' g st₀, hfalse_id xs' g []]
            exact ⟨rfl, by simp⟩
          | some atoms =>
            simp only [Option.elim_some]
            set r := matchAtoms A x.2.1 x.2.2 atoms g
            cases hr1 : r.1
            · rw [hfalse_id xs' r.2.1 (st₀ ++ r.2.2), hfalse_id xs' r.2.1 ([] ++ r.2.2)]
              exact ⟨rfl, by simp⟩
            · obtain ⟨ha, hb⟩ := ihx r.2.1 (st₀ ++ r.2.2)
              obtain ⟨ha', hb'⟩ := ihx r.2.1 ([] ++ r.2.2)
              simp only [List.nil_append] at ha' hb' ⊢
              exact ⟨ha.trans ha'.symm, by rw [hb, hb', List.append_assoc]⟩
      cases ht_tbl : tbl.getD t.1 none with
      | none =>
        have hres_f : (matchAllTasks A tbl (t :: rest) guesses).1 = false := by
          simp only [matchAllTasks_eq, List.foldl_cons, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte,
            ht_tbl, Option.elim_none]
          exact hfold_false rest guesses []
        refine ⟨⟨fun h => (by rw [hres_f] at h; cases h), fun hall => ?_⟩,
          fun h => (by rw [hres_f] at h; cases h)⟩
        obtain ⟨_, h0, _⟩ := hall 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at h0
        rw [ht_tbl] at h0; cases h0
      | some atoms =>
        have hlen_at : atoms.length ≤
          ((pureSubexprs s)[t.1]'(by rw [length_pureSubexprs]; exact ht_wf.1)).size :=
          length_le_of_pevalTable s altBits ht_wf.1 ht_tbl
        have hwt_at : (atoms.map (atomWeight s)).sum ≤
            ((pureSubexprs s)[t.1]'(by rw [length_pureSubexprs]; exact ht_wf.1)).size :=
          ((pevalTable_spec s altBits t.1 ht_wf.1).1 atoms ht_tbl).2
        have hwf_at : ∀ a ∈ atoms, a = (0, 0) ∨ a = (0, 1) ∨ (a.1 = 1 ∧ a.2 < s.size) := by
          intro a ha
          rcases ((pevalTable_spec s altBits t.1 ht_wf.1).1 atoms ht_tbl).1 a ha with
            h | h | ⟨h1, h2, _⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨h1, h2⟩)
        set r := matchAtoms A t.2.1 t.2.2 atoms guesses
        have hr_drop : r.2.1 = guesses.drop (atoms.length - 1) ∧
            (∀ st ∈ r.2.2, st.1 < s.size ∧ st.2.1 < A.1 ∧ st.2.2 < A.1) ∧
            (r.2.2.map fun st => ((pureSubexprs s).getD st.1 .empty).size).sum ≤
              ((pureSubexprs s).getD t.1 .empty).size := by
          by_cases h0 : atoms.length = 0
          · simp only [r, matchAtoms_eq, beq_iff_eq.mpr h0, ↓reduceIte]
            exact ⟨by simp [h0], fun _ h => (by cases h), by simp⟩
          · have hgl : atoms.length ≤ guesses.length := by
              rw [hpot_split, ht_sub_eq] at hpot'; omega
            have hsp := foldl_matchAtomStep_spec A hA s atoms hwf_at t.2.1 t.2.2 ht_wf.2.1
              ht_wf.2.2 (by omega) atoms.length le_rfl guesses hgl hgbd'
            simp only [r, matchAtoms_eq, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by simpa using hsp.2.1, hsp.2.2.1, ?_⟩
            have htk : atoms.take atoms.length = atoms := List.take_length
            have h1 := hsp.2.2.2.1
            rw [htk] at h1
            rw [ht_sub_eq]; exact h1.trans hwt_at
        have hrest_pot : taskPotential s rest ≤ (guesses.drop (atoms.length - 1)).length := by
          rw [List.length_drop]
          rw [hpot_split, ht_sub_eq] at hpot'
          omega
        have hrest_gbd : ∀ q ∈ guesses.drop (atoms.length - 1), q < A.1 :=
          fun q hq => hgbd' q (List.mem_of_mem_drop hq)
        obtain ⟨ih_ok, ih_out⟩ := ih (guesses.drop (atoms.length - 1)) hrest_wf hrest_pot hrest_gbd
        have hstep_eq :
            (matchAllTasks A tbl (t :: rest) guesses).1 =
              (r.1 && (matchAllTasks A tbl rest (guesses.drop (atoms.length - 1))).1) := by
          simp only [matchAllTasks_eq, List.foldl_cons, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte,
            ht_tbl, Option.elim_some]
          cases hr1 : r.1
          · simp only [Bool.false_and]
            exact hfold_false rest r.2.1 ([] ++ r.2.2)
          · simp only [Bool.true_and]
            change (rest.foldl _ (true, r.2.1, [] ++ r.2.2)).1 = _
            rw [hr_drop.1]
            exact (hfold_shift rest (guesses.drop (atoms.length - 1)) ([] ++ r.2.2)).1
        have hstep_stars : r.1 = true →
            (matchAllTasks A tbl (t :: rest) guesses).2 =
              r.2.2 ++ (matchAllTasks A tbl rest (guesses.drop (atoms.length - 1))).2 := by
          intro hr1
          simp only [matchAllTasks_eq, List.foldl_cons, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte,
            ht_tbl, Option.elim_some]
          change (rest.foldl _ (r.1, r.2.1, [] ++ r.2.2)).2.2 = _
          rw [hr1, hr_drop.1, List.nil_append]
          exact (hfold_shift rest (guesses.drop (atoms.length - 1)) r.2.2).2
        constructor
        · rw [hstep_eq, Bool.and_eq_true, ih_ok]
          constructor
          · rintro ⟨hr1, hrest1⟩ idx hidx
            cases idx with
            | zero => exact ⟨atoms, ht_tbl, by simpa using hr1⟩
            | succ idx' =>
              obtain ⟨as', has', hok'⟩ := hrest1 idx' (by simpa using hidx)
              refine ⟨as', has', ?_⟩
              simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons,
                List.sum_cons, ht_tbl, Option.elim_some]
              rw [← List.drop_drop]
              exact hok'
          · intro hall
            have h0 := hall 0 (Nat.zero_lt_succ _)
            rcases h0 with ⟨as0, has0, hok0⟩
            simp only [List.getElem_cons_zero, ht_tbl, Option.some.injEq] at has0
            subst has0
            refine ⟨by simpa using hok0, fun idx' hidx' => ?_⟩
            obtain ⟨as', has', hok'⟩ := hall (idx' + 1) (by simpa using hidx')
            refine ⟨as', has', ?_⟩
            simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons,
              List.sum_cons, ht_tbl, Option.elim_some] at hok'
            rw [← List.drop_drop] at hok'
            exact hok'
        · intro hok
          rw [hstep_eq, Bool.and_eq_true] at hok
          obtain ⟨hr1, hrest1⟩ := hok
          obtain ⟨hwf_r, hpot_r, hflat_r⟩ := ih_out hrest1
          rw [hstep_stars hr1]
          refine ⟨fun st hst => ?_, ?_, ?_⟩
          · rcases List.mem_append.mp hst with h1 | h2
            · exact hr_drop.2.1 st h1
            · exact hwf_r st h2
          · simp only [List.map_append, List.sum_append, hpot_split]
            have := hr_drop.2.2
            omega
          · have hfr : List.finRange (t :: rest).length =
                ⟨0, Nat.zero_lt_succ rest.length⟩ ::
                (List.finRange rest.length).map Fin.succ := by
              exact List.finRange_succ
            rw [hfr, List.flatMap_cons, List.flatMap_map]
            simp only [List.getElem_cons_zero, List.take_zero, List.map_nil,
              List.sum_nil, List.drop_zero, ht_tbl, Option.elim_some]
            congr 1
            rw [hflat_r]
            congr 1; funext i
            simp only [Fin.val_succ, List.getElem_cons_succ,
              List.take_succ_cons, List.map_cons, List.sum_cons, ht_tbl, Option.elim_some,
              List.drop_drop]

/-- Existential witness specification for one-level `Match` decomposition. -/
private def MatchWitness (A : NFAData) (s : PureSRegex Bool ℕ) (tasks : List (ℕ × ℕ × ℕ)) : Prop :=
  let nodes := buildRPNNodes (pureToRPN s)
  ∃ (altBits : List Bool) (guesses : List ℕ),
    altBits.length = s.size ∧
    altConsistent nodes altBits = true ∧
    guesses.length = s.size ∧
    (∀ q ∈ guesses, q < A.1) ∧
    (matchAllTasks A (pevalTable nodes altBits) tasks guesses).1 = true ∧
    ∀ st ∈ (matchAllTasks A (pevalTable nodes altBits) tasks guesses).2,
      StarChainValid A s (filterStarTasks nodes
        (matchAllTasks A (pevalTable nodes altBits) tasks guesses).2
        (nodes.getD st.1 (0, (0, 0))).1)

/-- Forward direction of one-level `Match` decomposition. -/
private theorem validTasks_to_match {A : NFAData} (hA : NFAWF A) (s : PureSRegex Bool ℕ)
    {tasks : List (ℕ × ℕ × ℕ)} (htwf : TaskWF A s tasks) (hpot : taskPotential s tasks ≤ s.size) :
    ValidTasks A s tasks → MatchWitness A s tasks := by
    let nodes := buildRPNNodes (pureToRPN s)
    obtain ⟨_, hmatch_nd⟩ := buildRPNNodes_pure_spec s
    rintro ⟨I, C, htasks⟩
    obtain ⟨halt_len, halt_cons, halt_agree⟩ := altConsistent_of_altFn s (fun l => C.alt l C.init)
    set altBits := (List.range s.size).map fun k =>
      match C.alt (((nodes.getD k (0, (0, 0))).1 - 6) / 2) C.init with
      | .left => false | .right => true
    set tbl := pevalTable nodes altBits
    -- For each task `t ∈ tasks`, obtain its atom list `atoms` and intermediate NFA states `gs_t`.
    have hper_task : ∀ t ∈ tasks,
        ∃ (atoms : List (ℕ × ℕ)) (gs : List ℕ) (ws : List (List Bool))
          (hlen_ws : ws.length = atoms.length),
          tbl.getD t.1 none = some atoms ∧
          gs.length = atoms.length - 1 ∧
          (∀ q ∈ gs, q < A.1) ∧
          (∀ idx (hidx : idx < atoms.length),
            (atoms[idx]'hidx = (0, 0) → ws[idx]'(by omega) = [false]) ∧
            (atoms[idx]'hidx = (0, 1) → ws[idx]'(by omega) = [true]) ∧
            (∀ j, atoms[idx]'hidx = (1, j) →
              ∃ (hj : j < s.size),
                C.evalPure ((pureSubexprs s)[j]'(by rw [length_pureSubexprs]; exact hj)) C.init =
                  some (ws[idx]'(by omega)))) ∧
          (atoms = [] → NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 t.2.1 t.2.2 []) ∧
          (0 < atoms.length →
            ∀ idx (hidx : idx < atoms.length),
              let u := if idx = 0 then t.2.1 else gs.getD (idx - 1) 0
              let v := if idx + 1 = atoms.length then t.2.2 else gs.getD idx 0
              NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 u v (ws[idx]'(by omega))) := by
      intro t ht
      obtain ⟨hk, w, hev, hacc⟩ := htasks t ht
      obtain ⟨atoms, hatoms, ws, hlen_ws, hw_eq, hws⟩ :=
        ((pevalTable_spec s altBits t.1 hk).2 C C.init halt_agree w).mp hev
      rw [hw_eq] at hacc
      rcases (nfaAccepts_flatten_iff A hA ws t.2.1 t.2.2 (htwf t ht).2.1 (htwf t ht).2.2).mp hacc
        with ⟨hws_nil, heps⟩ | ⟨hws_pos, gs, hglen, hgbd, hruns⟩
      · have hat_nil : atoms = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen_ws, hws_nil]; rfl)
        exact ⟨atoms, [], ws, hlen_ws, hatoms, by simp [hat_nil], fun _ h => (by cases h), hws,
          fun _ => heps, fun h => (by rw [hat_nil] at h; simp at h)⟩
      · refine ⟨atoms, gs, ws, hlen_ws, hatoms, by omega, hgbd, hws,
          fun h => (by rw [h] at hlen_ws; simp only [List.length_nil] at hlen_ws; omega),
          fun _ idx hidx => ?_⟩
        simpa [hlen_ws] using hruns idx (by rw [hlen_ws]; exact hidx)
    classical
    choose atomsOf gsOf wsOf hwsLenOf hatomsOf hgsLenOf hgsBdOf hwsOf hepsOf hrunsOf using
      fun (i : Fin tasks.length) => hper_task (tasks[i.val]) (List.getElem_mem i.isLt)
    -- Concatenate all `gsOf i` and pad with `0 < A.1` to exact length `s.size`.
    let rawGuesses : List ℕ := (List.finRange tasks.length).flatMap fun i => gsOf i
    have hraw_len : rawGuesses.length ≤ s.size := by
      have hsum : rawGuesses.length =
        ((List.finRange tasks.length).map fun i => (gsOf i).length).sum := by
        simp [rawGuesses, List.length_flatMap]
      rw [hsum]
      have hle : ((List.finRange tasks.length).map fun i => (gsOf i).length).sum ≤
          taskPotential s tasks := by
        have h1 : taskPotential s tasks =
            ((List.finRange tasks.length).map fun i =>
              ((pureSubexprs s).getD (tasks[i.val]).1 .empty).size).sum := by
          simp only [taskPotential_eq_sum]
          congr 1
          refine List.ext_getElem (by simp) fun j h1 h2 => by simp
        rw [h1]
        refine List.sum_le_sum fun i _ => ?_
        have hti := htwf (tasks[i.val]) (List.getElem_mem i.isLt)
        have hle' := length_le_of_pevalTable s altBits hti.1 (hatomsOf i)
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [length_pureSubexprs]; exact hti.1), Option.getD_some]
        have := hgsLenOf i
        omega
      exact hle.trans hpot
    let guesses : List ℕ := rawGuesses ++ List.replicate (s.size - rawGuesses.length) 0
    have hglen : guesses.length = s.size := by simp [guesses]; omega
    have hgbd : ∀ q ∈ guesses, q < A.1 := by
      intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · rw [List.mem_flatMap] at h1
        rcases h1 with ⟨i, _, hqi⟩
        exact hgsBdOf i q hqi
      · rw [List.mem_replicate] at h2; rw [h2.2]; exact lt_of_lt_of_le (by omega) hA.1
    have hdrop_eq : ∀ (i : Fin tasks.length),
        let offset := ((tasks.take i.val).map fun t =>
          ((tbl.getD t.1 none).elim 0 fun as => as.length - 1)).sum
        ∀ idx < (gsOf i).length, (guesses.drop offset).getD idx 0 = (gsOf i).getD idx 0 := by
      intro i offset idx hidx
      have hoff : offset =
        (((List.finRange tasks.length).take i.val).flatMap fun j => gsOf j).length := by
        rw [List.length_flatMap]
        have h1 : (tasks.take i.val) =
            ((List.finRange tasks.length).take i.val).map fun j => tasks[j.val] := by
          refine List.ext_getElem (by simp) fun m h1 h2 => ?_
          simp [List.getElem_take]
        have hmap_eq : (tasks.take i.val).map (fun t =>
            (tbl.getD t.1 none).elim 0 fun as => as.length - 1) =
            ((List.finRange tasks.length).take i.val).map fun j => (gsOf j).length := by
          rw [h1, List.map_map]
          apply List.map_congr_left
          intro j _
          dsimp only [Function.comp_def]
          rw [hatomsOf j, Option.elim_some, hgsLenOf j]
        exact congrArg List.sum hmap_eq
      have hsplit : rawGuesses =
          (((List.finRange tasks.length).take i.val).flatMap fun j => gsOf j) ++
          gsOf i ++
          (((List.finRange tasks.length).drop (i.val + 1)).flatMap fun j => gsOf j) := by
        have hfr : List.finRange tasks.length =
            (List.finRange tasks.length).take i.val ++
            [i] ++
            (List.finRange tasks.length).drop (i.val + 1) := by
          rw [List.append_assoc, List.singleton_append]
          have hd : i :: (List.finRange tasks.length).drop (i.val + 1) =
              (List.finRange tasks.length).drop i.val := by
            conv_rhs => rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; exact i.isLt)]
            congr 1
            exact Fin.ext (by simp)
          rw [hd, List.take_append_drop]
        conv_lhs => rw [show rawGuesses =
          (List.finRange tasks.length).flatMap fun j => gsOf j from rfl, hfr]
        simp [List.flatMap_append]
      rw [show guesses = rawGuesses ++ List.replicate (s.size - rawGuesses.length) 0 from rfl,
        hsplit, hoff, List.append_assoc, List.append_assoc, List.drop_left]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx, ← List.getD_eq_getElem?_getD]
    obtain ⟨hmatch_ok_iff, hmatch_out⟩ :=
      matchAllTasks_spec hA s altBits tasks guesses htwf (by omega) hgbd
    -- Verify each task passes `matchAtoms` and record each emitted star's NFA run.
    have htask_ok : ∀ (i : Fin tasks.length),
        let offset := ((tasks.take i.val).map fun t =>
          ((tbl.getD t.1 none).elim 0 fun as => as.length - 1)).sum
        (matchAtoms A (tasks[i.val]).2.1 (tasks[i.val]).2.2 (atomsOf i) (guesses.drop offset)).1 =
          true ∧
        ∀ j o' f', (j, o', f') ∈
          (matchAtoms A (tasks[i.val]).2.1 (tasks[i.val]).2.2 (atomsOf i)
            (guesses.drop offset)).2.2 →
          ∃ (hj : j < s.size) (w' : List Bool),
            C.evalPure ((pureSubexprs s)[j]'(by rw [length_pureSubexprs]; exact hj)) C.init =
              some w' ∧
            NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 o' f' w' := by
      intro i offset
      have hti := htwf (tasks[i.val]) (List.getElem_mem i.isLt)
      by_cases h0 : (atomsOf i).length = 0
      · have hnil : atomsOf i = [] := List.eq_nil_of_length_eq_zero h0
        simp only [matchAtoms_eq, beq_iff_eq.mpr h0, ↓reduceIte]
        refine ⟨(epsReach_eq_true_iff (fe := A.2.2.2.1) (te := A.2.2.2.2)
          hA.2.2.2.1 hti.2.1 hti.2.2).mpr (hepsOf i hnil), fun _ _ _ h => (by cases h)⟩
      · have hwf_at : ∀ a ∈ atomsOf i, a = (0, 0) ∨ a = (0, 1) ∨ (a.1 = 1 ∧ a.2 < s.size) := by
          intro a ha
          rcases ((pevalTable_spec s altBits (tasks[i.val]).1 hti.1).1 (atomsOf i)
            (hatomsOf i)).1 a ha with h | h | ⟨h1, h2, _⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨h1, h2⟩)
        have hdrop_len : (atomsOf i).length ≤ (guesses.drop offset).length := by
          rw [List.length_drop, hglen]
          have hsum_le : offset + (atomsOf i).length ≤ taskPotential s tasks := by
            have h1 : offset ≤ taskPotential s (tasks.take i.val) := by
              simp only [offset, taskPotential_eq_sum]
              refine List.sum_le_sum fun t ht => ?_
              have htw := htwf t (List.mem_of_mem_take ht)
              cases hta : tbl.getD t.1 none with
              | none => simp
              | some as' =>
                simp only [Option.elim_some]
                have := length_le_of_pevalTable s altBits htw.1 hta
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by rw [length_pureSubexprs]; exact htw.1),
                  Option.getD_some]
                omega
            have h2 : (atomsOf i).length ≤
              ((pureSubexprs s).getD (tasks[i.val]).1 .empty).size := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [length_pureSubexprs]; exact hti.1),
                  Option.getD_some]
              exact length_le_of_pevalTable s altBits hti.1 (hatomsOf i)
            have h3 : taskPotential s (tasks.take i.val) +
                ((pureSubexprs s).getD (tasks[i.val]).1 .empty).size ≤ taskPotential s tasks := by
              have hsp : tasks = tasks.take i.val ++ [tasks[i.val]] ++ tasks.drop (i.val + 1) := by
                rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons i.isLt,
                  List.take_append_drop]
              conv_rhs => rw [hsp]
              simp only [taskPotential_eq_sum, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton]
              omega
            omega
          omega
        have hsp := foldl_matchAtomStep_spec A hA s (atomsOf i) hwf_at
          (tasks[i.val]).2.1 (tasks[i.val]).2.2 hti.2.1 hti.2.2 (by omega)
          (atomsOf i).length le_rfl (guesses.drop offset) hdrop_len
          (fun q hq => hgbd q (List.mem_of_mem_drop hq))
        have hst_agree : ∀ idx ≤ (atomsOf i).length,
            (if idx = 0 then (tasks[i.val]).2.1
             else if idx = (atomsOf i).length then (tasks[i.val]).2.2
             else (guesses.drop offset).getD (idx - 1) 0) =
            (if idx = 0 then (tasks[i.val]).2.1
             else if idx = (atomsOf i).length then (tasks[i.val]).2.2
             else (gsOf i).getD (idx - 1) 0) := by
          intro idx hidx
          split_ifs with h1 h2
          · rfl
          · rfl
          · exact hdrop_eq i (idx - 1) (by have := hgsLenOf i; omega)
        simp only [matchAtoms_eq, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hsp.2.2.2.2.2.mpr fun idx hidx => ?_, fun j o' f' hmem => ?_⟩
        · have hrun := hrunsOf i (by omega) idx hidx
          dsimp only
          rw [hst_agree idx (by omega), hst_agree (idx + 1) (by omega)]
          have h0_ne : idx ≠ (atomsOf i).length := by omega
          have h1 : (if idx + 1 = 0 then (tasks[i.val]).2.1
              else if idx + 1 = (atomsOf i).length then (tasks[i.val]).2.2
              else (gsOf i).getD (idx + 1 - 1) 0) =
              (if idx + 1 = (atomsOf i).length then (tasks[i.val]).2.2
              else (gsOf i).getD idx 0) := by simp
          simp only [h0_ne, ↓reduceIte, h1]
          refine ⟨fun ha0 => ?_, fun ha1 => ?_⟩
          · have hw := (hwsOf i idx hidx).1 ha0
            rwa [hw] at hrun
          · have hw := (hwsOf i idx hidx).2.1 ha1
            rwa [hw] at hrun
        · obtain ⟨idx, hidx, hat1, ho', hf'⟩ := (hsp.2.2.2.2.1 j o' f').mp hmem
          obtain ⟨hj, hev_j⟩ := (hwsOf i idx hidx).2.2 j hat1
          refine ⟨hj, (wsOf i)[idx]'(by have := hwsLenOf i; omega), hev_j, ?_⟩
          rw [ho', hf']
          dsimp only
          rw [hst_agree idx (by omega), hst_agree (idx + 1) (by omega)]
          have h0_ne : idx ≠ (atomsOf i).length := by omega
          have h1 : (if idx + 1 = 0 then (tasks[i.val]).2.1
              else if idx + 1 = (atomsOf i).length then (tasks[i.val]).2.2
              else (gsOf i).getD (idx + 1 - 1) 0) =
              (if idx + 1 = (atomsOf i).length then (tasks[i.val]).2.2
              else (gsOf i).getD idx 0) := by simp
          simp only [h0_ne, ↓reduceIte, h1]
          exact hrunsOf i (by omega) idx hidx
    have hok_all : (matchAllTasks A tbl tasks guesses).1 = true :=
      hmatch_ok_iff.mpr fun idx hidx => ⟨atomsOf ⟨idx, hidx⟩, hatomsOf ⟨idx, hidx⟩,
        (htask_ok ⟨idx, hidx⟩).1⟩
    obtain ⟨hp_wf, _, hp_flat⟩ := hmatch_out hok_all
    refine ⟨altBits, guesses, halt_len, halt_cons, hglen, hgbd, hok_all, fun st hst => ?_⟩
    -- Every star obligation `(j, o', f')` in `pendingStars` with token `tok = 2*l + 7` evaluates
    -- `(.star l body)` in `C.init` using the SAME child list `C.star l C.init`!
    have hpend_eval : ∀ p ∈ (matchAllTasks A tbl tasks guesses).2,
        ∃ (hj : p.1 < s.size) (w' : List Bool),
          C.evalPure ((pureSubexprs s)[p.1]'(by rw [length_pureSubexprs]; exact hj)) C.init =
            some w' ∧
          NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 p.2.1 p.2.2 w' := by
      intro p hp
      rw [hp_flat, List.mem_flatMap] at hp
      rcases hp with ⟨i, _, hp'⟩
      change p ∈ ((tbl.getD (tasks[i.val]).1 none).elim [] fun atoms => _) at hp'
      rw [hatomsOf i] at hp'
      exact (htask_ok i).2 p.1 p.2.1 p.2.2 hp'
    -- Identify the star label `l` of `st`.
    have hst_lt : st.1 < s.size := (hp_wf st hst).1
    have hst_atom : ∃ l body, (pureSubexprs s)[st.1]? = some (.star l body) := by
      rw [hp_flat, List.mem_flatMap] at hst
      rcases hst with ⟨i, _, hst'⟩
      change st ∈ ((tbl.getD (tasks[i.val]).1 none).elim [] fun atoms => _) at hst'
      rw [hatomsOf i] at hst'
      have hti := htwf (tasks[i.val]) (List.getElem_mem i.isLt)
      by_cases h0 : (atomsOf i).length = 0
      · simp only [Option.elim_some, matchAtoms_eq, beq_iff_eq.mpr h0, ↓reduceIte] at hst'
        cases hst'
      · have hwf_at := ((pevalTable_spec s altBits (tasks[i.val]).1 hti.1).1 (atomsOf i)
          (hatomsOf i)).1
        set off := ((tasks.take i.val).map fun t =>
          ((tbl.getD t.1 none).elim 0 fun as => as.length - 1)).sum
        have hdrop_len : (atomsOf i).length ≤ (guesses.drop off).length := by
          rw [List.length_drop, hglen]
          have hsum_le : off + (atomsOf i).length ≤ taskPotential s tasks := by
            have h1 : off ≤ taskPotential s (tasks.take i.val) := by
              simp only [off, taskPotential_eq_sum]
              refine List.sum_le_sum fun t ht => ?_
              have htw := htwf t (List.mem_of_mem_take ht)
              cases hta : tbl.getD t.1 none with
              | none => simp
              | some as' =>
                simp only [Option.elim_some]
                have := length_le_of_pevalTable s altBits htw.1 hta
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by rw [length_pureSubexprs]; exact htw.1),
                  Option.getD_some]; omega
            have h2 : (atomsOf i).length ≤
              ((pureSubexprs s).getD (tasks[i.val]).1 .empty).size := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [length_pureSubexprs]; exact hti.1),
                  Option.getD_some]
              exact length_le_of_pevalTable s altBits hti.1 (hatomsOf i)
            have h3 : taskPotential s (tasks.take i.val) +
                ((pureSubexprs s).getD (tasks[i.val]).1 .empty).size ≤ taskPotential s tasks := by
              have hsp : tasks = tasks.take i.val ++ [tasks[i.val]] ++ tasks.drop (i.val + 1) := by
                rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons i.isLt,
                  List.take_append_drop]
              conv_rhs => rw [hsp]
              simp only [taskPotential_eq_sum, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton]; omega
            omega
          omega
        have hsp := foldl_matchAtomStep_spec A hA s (atomsOf i)
          (fun a ha => by rcases hwf_at a ha with h | h | ⟨h1, h2, _⟩
                          · exact Or.inl h
                          · exact Or.inr (Or.inl h)
                          · exact Or.inr (Or.inr ⟨h1, h2⟩))
          (tasks[i.val]).2.1 (tasks[i.val]).2.2 hti.2.1 hti.2.2 (by omega)
          (atomsOf i).length le_rfl (guesses.drop off) hdrop_len
          (fun q hq => hgbd q (List.mem_of_mem_drop hq))
        simp only [Option.elim_some, matchAtoms_eq, beq_false_of_ne h0,
          Bool.false_eq_true, ↓reduceIte] at hst'
        obtain ⟨idx, hidx, hat1, _, _⟩ := (hsp.2.2.2.2.1 st.1 st.2.1 st.2.2).mp hst'
        rcases hwf_at ((atomsOf i)[idx]'hidx) (List.getElem_mem hidx) with h | h | ⟨_, _, hl⟩
        · rw [hat1] at h; cases h
        · rw [hat1] at h; cases h
        · rw [hat1] at hl; exact hl
    rcases hst_atom with ⟨l, body₀, hsub_st⟩
    have htok_st : (nodes.getD st.1 (0, (0, 0))).1 = 2 * l + 7 := by
      have hm := hmatch_nd st.1 hst_lt
      simp only [pureNodeMatches_iff, hsub_st] at hm; exact hm.1
    rw [htok_st]
    set pend := (matchAllTasks A tbl tasks guesses).2
    set filt := pend.filter fun p => (nodes.getD p.1 (0, (0, 0))).1 == 2 * l + 7
    set ftasks := filterStarTasks nodes pend (2 * l + 7)
    have hft_len : ftasks.length = filt.length := by simp [ftasks, filterStarTasks_eq_map, filt]
    -- Every `p ∈ filt` is a star node with label `l`, whose body is at `(nodes.getD p.1 _).2.1`.
    have hfilt_star : ∀ p ∈ filt,
        ∃ (hb_lt : (nodes.getD p.1 (0, (0, 0))).2.1 < s.size) (w' : List Bool),
          C.evalPure (.star l ((pureSubexprs s)[(nodes.getD p.1 (0, (0, 0))).2.1]'(by
            rw [length_pureSubexprs]; exact hb_lt))) C.init = some w' ∧
          NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 p.2.1 p.2.2 w' := by
      intro p hp
      rw [List.mem_filter, beq_iff_eq] at hp
      obtain ⟨hp_mem, hp_tok⟩ := hp
      obtain ⟨hj, w', hev, hacc⟩ := hpend_eval p hp_mem
      have hm := hmatch_nd p.1 hj
      change PureNodeMatches s p.1 (nodes.getD p.1 (0, (0, 0))) at hm
      have hget := List.getElem?_eq_getElem (l := pureSubexprs s) (i := p.1)
        (by rw [length_pureSubexprs]; exact hj)
      simp only [pureNodeMatches_iff, hget] at hm
      cases hcur : (pureSubexprs s)[p.1]'(by rw [length_pureSubexprs]; exact hj) with
      | empty | epsilon => simp only [hcur] at hm; omega
      | char a => cases a <;> (simp only [hcur] at hm; omega)
      | concat _ _ => simp only [hcur] at hm; omega
      | alt _ _ _ => simp only [hcur] at hm; omega
      | star l' r' =>
        simp only [hcur] at hm
        have hl' : l' = l := by omega
        subst hl'
        have hb_lt : (nodes.getD p.1 (0, (0, 0))).2.1 < s.size := lt_trans hm.2.1 hj
        have hbody_eq : (pureSubexprs s)[(nodes.getD p.1 (0, (0, 0))).2.1]'(by
            rw [length_pureSubexprs]; exact hb_lt) = r' := by
          have h1 := List.getElem?_eq_getElem (l := pureSubexprs s)
            (i := (nodes.getD p.1 (0, (0, 0))).2.1) (by rw [length_pureSubexprs]; exact hb_lt)
          rw [hm.2.2] at h1; exact (Option.some.inj h1).symm
        rw [hcur] at hev
        exact ⟨hb_lt, w', by rwa [hbody_eq], hacc⟩
    set js := C.star l C.init
    cases hjs : js with
    | nil =>
      refine Or.inl fun ft hft => ?_
      simp only [ftasks, filterStarTasks_eq_map, List.mem_map] at hft
      rcases hft with ⟨p, hp, rfl⟩
      obtain ⟨_, w', hev, hacc⟩ := hfilt_star p hp
      rw [Concretization.evalPure_star_eq_some] at hev
      rcases hev with ⟨ws, hmap, hw'⟩
      have hws_nil : ws = [] := by
        have h1 : (C.star l C.init).length = ws.length :=
          ((Concretization.list_mapM_option_eq_some _ _ _).mp hmap).1
        change js.length = ws.length at h1
        rw [hjs] at h1; exact List.eq_nil_of_length_eq_zero (by simpa using h1.symm)
      rw [hw', hws_nil] at hacc; simpa using hacc
    | cons j₀ js' =>
      set m := (j₀ :: js').length
      have hm_pos : 0 < m := Nat.zero_lt_succ _
      -- For each `idx : Fin ftasks.length`, unpack the `m` words and intermediate NFA states.
      have hidx_data : ∀ i : Fin ftasks.length,
          ∃ (ws : List (List Bool)) (gs : List ℕ) (hlen_ws : ws.length = m),
            gs.length = m - 1 ∧ (∀ q ∈ gs, q < A.1) ∧
            (∀ r : Fin m,
              ∃ (hk : (ftasks[i.val]).1 < s.size),
                C.evalPure ((pureSubexprs s)[(ftasks[i.val]).1]'(by
                  rw [length_pureSubexprs]; exact hk)) ((j₀ :: js')[r.val]) =
                  some (ws[r.val]'(by omega))) ∧
            ∀ r : Fin m,
              let u := if r.val = 0 then (ftasks[i.val]).2.1 else gs.getD (r.val - 1) 0
              let v := if r.val + 1 = m then (ftasks[i.val]).2.2 else gs.getD r.val 0
              NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 u v (ws[r.val]'(by omega)) := by
        intro i
        have hp_mem : filt[i.val]'(by rw [← hft_len]; exact i.isLt) ∈ filt := List.getElem_mem _
        have hft_eq : ftasks[i.val] =
            ((nodes.getD (filt[i.val]'(by rw [← hft_len]; exact i.isLt)).1 (0, (0, 0))).2.1,
             (filt[i.val]'(by rw [← hft_len]; exact i.isLt)).2.1,
             (filt[i.val]'(by rw [← hft_len]; exact i.isLt)).2.2) := by
          simp [ftasks, filterStarTasks_eq_map, filt]
        obtain ⟨hb_lt, w', hev, hacc⟩ := hfilt_star _ hp_mem
        rw [Concretization.evalPure_star_eq_some] at hev
        rcases hev with ⟨ws, hmap, rfl⟩
        have hlen_ws : ws.length = m := by
          have h1 := ((Concretization.list_mapM_option_eq_some _ _ _).mp hmap).1
          change js.length = ws.length at h1
          rw [hjs] at h1; exact h1.symm
        have hp_bd := hp_wf _ (List.mem_of_mem_filter hp_mem)
        rcases (nfaAccepts_flatten_iff A hA ws _ _ hp_bd.2.1 hp_bd.2.2).mp hacc with
          ⟨h0, _⟩ | ⟨_, gs, hglen, hgbd, hruns⟩
        · rw [h0] at hlen_ws; simp [m] at hlen_ws
        · refine ⟨ws, gs, hlen_ws, by omega, hgbd, fun r => ?_, fun r => ?_⟩
          · refine ⟨by rw [hft_eq]; exact hb_lt, ?_⟩
            have hstep := ((Concretization.list_mapM_option_eq_some _ _ _).mp hmap).2 r.val
              (by change r.val < js.length; rw [hjs]; exact r.isLt)
            have hget_js :
                (C.star l C.init)[r.val]'(by change r.val < js.length; rw [hjs]; exact r.isLt) =
                (j₀ :: js')[r.val] := by
              change js[r.val]'(by rw [hjs]; exact r.isLt) = _; simp [hjs]
            rw [hget_js] at hstep
            simpa [hft_eq] using hstep
          · simpa [hft_eq, hlen_ws] using hruns r.val (by rw [hlen_ws]; exact r.isLt)
      choose wsF gsF hwsF_len hgsF_len hgsF_bd hwsF_eval hwsF_run using hidx_data
      refine Or.inr ⟨m, fun r i =>
        if r.val = 0 then (ftasks[i.val]).2.1
        else if r.val = m then (ftasks[i.val]).2.2
        else (gsF i).getD (r.val - 1) 0,
        hm_pos, ?_, fun i => by simp, fun i => by simp [show m ≠ 0 by omega], fun r => ?_⟩
      · intro r i
        have hp_mem : filt[i.val]'(by rw [← hft_len]; exact i.isLt) ∈ filt := List.getElem_mem _
        have hp_bd := hp_wf _ (List.mem_of_mem_filter hp_mem)
        have hft_eq : ftasks[i.val] =
            ((nodes.getD (filt[i.val]'(by rw [← hft_len]; exact i.isLt)).1 (0, (0, 0))).2.1,
             (filt[i.val]'(by rw [← hft_len]; exact i.isLt)).2.1,
             (filt[i.val]'(by rw [← hft_len]; exact i.isLt)).2.2) := by
          simp [ftasks, filterStarTasks_eq_map, filt]
        dsimp only
        split_ifs
        · rw [hft_eq]; exact hp_bd.2.1
        · rw [hft_eq]; exact hp_bd.2.2
        · have hlt : r.val - 1 < (gsF i).length := by rw [hgsF_len i]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact hgsF_bd i _ (List.getElem_mem hlt)
      · -- Concretization rooted at world `(j₀ :: js')[r.val]` witnesses iteration `r`!
        let j_r := (j₀ :: js')[r.val]
        refine ⟨I, C.withInit j_r, fun t ht => ?_⟩
        rw [List.mem_map] at ht
        rcases ht with ⟨i, _, rfl⟩
        obtain ⟨hk, hev⟩ := hwsF_eval i r
        refine ⟨hk, (wsF i)[r.val]'(by rw [hwsF_len i]; exact r.isLt), ?_, ?_⟩
        · set e := (pureSubexprs s)[(ftasks[i.val]).1]'(by rw [length_pureSubexprs]; exact hk)
          have hw_eq : (C.withInit j_r).evalPure e (C.withInit j_r).init =
              C.evalPure e j_r :=
            (Concretization.evalPure_hom C (C.withInit j_r) id e
              (fun _ _ _ => rfl) (fun _ _ _ => List.map_id _) j_r).symm
          rw [hw_eq]; exact hev
        · have hrun := hwsF_run i r
          simpa [show r.val ≠ m by omega, Nat.succ_ne_zero] using hrun

/-- Reverse direction of one-level `Match` decomposition. -/
private theorem validTasks_of_match {A : NFAData} (hA : NFAWF A) (s : PureSRegex Bool ℕ)
    {tasks : List (ℕ × ℕ × ℕ)} (htwf : TaskWF A s tasks) (hpot : taskPotential s tasks ≤ s.size) :
    MatchWitness A s tasks → ValidTasks A s tasks := by
    let nodes := buildRPNNodes (pureToRPN s)
    obtain ⟨_, hmatch_nd⟩ := buildRPNNodes_pure_spec s
    rintro ⟨altBits, guesses, _, halt_cons, hglen, hgbd, hok_all, hstars_valid⟩
    set tbl := pevalTable nodes altBits
    obtain ⟨altFn, halt_agree⟩ := exists_altFn_of_altConsistent s altBits halt_cons
    obtain ⟨hmatch_ok_iff, hmatch_out⟩ :=
      matchAllTasks_spec hA s altBits tasks guesses htwf (by omega) hgbd
    obtain ⟨hp_wf, _, hp_flat⟩ := hmatch_out hok_all
    set pend := (matchAllTasks A tbl tasks guesses).2
    -- For every star label `l`, choose child concretizations witnessing `StarChainValid` on
    -- `filterStarTasks nodes pend (2 * l + 7)`.
    classical
    have hlabel_children : ∀ l : ℕ,
        ∃ (cs : List (Σ I : Type, Concretization I ℕ)),
          ∀ p ∈ pend, (nodes.getD p.1 (0, (0, 0))).1 = 2 * l + 7 →
            ∃ (hb_lt : (nodes.getD p.1 (0, (0, 0))).2.1 < s.size) (ws : List (List Bool))
              (hws_len : ws.length = cs.length),
              (∀ r (hr : r < cs.length),
                (cs[r]'hr).2.evalPure
                  ((pureSubexprs s)[(nodes.getD p.1 (0, (0, 0))).2.1]'(by
                    rw [length_pureSubexprs]; exact hb_lt))
                  (cs[r]'hr).2.init = some (ws[r]'(by omega))) ∧
              NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 p.2.1 p.2.2 ws.flatten := by
      intro l
      by_cases hex : ∃ st ∈ pend, (nodes.getD st.1 (0, (0, 0))).1 = 2 * l + 7
      · rcases hex with ⟨st₀, hst₀, htok₀⟩
        have hchain := hstars_valid st₀ hst₀
        rw [htok₀] at hchain
        set filt := pend.filter fun p => (nodes.getD p.1 (0, (0, 0))).1 == 2 * l + 7
        set ftasks := filterStarTasks nodes pend (2 * l + 7)
        have hft_len : ftasks.length = filt.length := by simp [ftasks, filterStarTasks_eq_map, filt]
        have hhb_lt : ∀ p ∈ pend, (nodes.getD p.1 (0, (0, 0))).1 = 2 * l + 7 →
            (nodes.getD p.1 (0, (0, 0))).2.1 < s.size := by
          intro p hp hptok
          have hp_lt := (hp_wf p hp).1
          have hm := hmatch_nd p.1 hp_lt
          change PureNodeMatches s p.1 (nodes.getD p.1 (0, (0, 0))) at hm
          have hget := List.getElem?_eq_getElem (l := pureSubexprs s) (i := p.1)
            (by rw [length_pureSubexprs]; exact hp_lt)
          simp only [pureNodeMatches_iff, hget] at hm
          cases hcur : (pureSubexprs s)[p.1]'(by rw [length_pureSubexprs]; exact hp_lt) with
          | empty | epsilon => simp only [hcur] at hm; omega
          | char a => cases a <;> (simp only [hcur] at hm; omega)
          | concat _ _ => simp only [hcur] at hm; omega
          | alt _ _ _ => simp only [hcur] at hm; omega
          | star _ _ => simp only [hcur] at hm; exact lt_trans hm.2.1 hp_lt
        rcases hchain with h0 | ⟨m, vs, hm_pos, hbd, hst, hen, hval⟩
        · refine ⟨[], fun p hp hptok =>
              ⟨hhb_lt p hp hptok, [], rfl, fun _ hr => (by simp at hr), ?_⟩⟩
          have hmem_ft : ((nodes.getD p.1 (0, (0, 0))).2.1, p.2.1, p.2.2) ∈ ftasks :=
            List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, beq_iff_eq.mpr hptok⟩, rfl⟩
          exact h0 ((nodes.getD p.1 (0, (0, 0))).2.1, p.2.1, p.2.2) hmem_ft
        · choose I_r C_r htasks_r using hval
          let cs : List (Σ I : Type, Concretization I ℕ) :=
            (List.finRange m).map fun r => ⟨I_r r, C_r r⟩
          refine ⟨cs, fun p hp hptok => ?_⟩
          have hp_filt : p ∈ filt := List.mem_filter.mpr ⟨hp, beq_iff_eq.mpr hptok⟩
          rw [List.mem_iff_getElem] at hp_filt
          rcases hp_filt with ⟨idx, hidx, hpeq⟩
          have hidx_ft : idx < ftasks.length := by rw [hft_len]; exact hidx
          have hft_eq : ftasks[idx]'hidx_ft =
              ((nodes.getD p.1 (0, (0, 0))).2.1, p.2.1, p.2.2) := by
            simp only [ftasks, filterStarTasks_eq_map, List.getElem_map]
            change ((nodes.getD (filt[idx]'hidx).1 (0, (0, 0))).2.1, (filt[idx]'hidx).2.1,
              (filt[idx]'hidx).2.2) = _
            rw [hpeq]
          have hstep : ∀ r : Fin m,
              ∃ w : List Bool,
                (C_r r).evalPure
                  ((pureSubexprs s)[(nodes.getD p.1 (0, (0, 0))).2.1]'(by
                    rw [length_pureSubexprs]; exact hhb_lt p hp hptok))
                  (C_r r).init = some w ∧
                NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2
                  (vs ⟨r.val, by omega⟩ ⟨idx, hidx_ft⟩)
                  (vs ⟨r.val + 1, by omega⟩ ⟨idx, hidx_ft⟩) w := by
            intro r
            have hmem_r :
                ((ftasks[idx]'hidx_ft).1, vs ⟨r.val, by omega⟩ ⟨idx, hidx_ft⟩,
                 vs ⟨r.val + 1, by omega⟩ ⟨idx, hidx_ft⟩) ∈
                ((List.finRange ftasks.length).map fun i =>
                  ((ftasks[i.val]).1, vs ⟨r.val, by omega⟩ i, vs ⟨r.val + 1, by omega⟩ i)) :=
              List.mem_map.mpr ⟨⟨idx, hidx_ft⟩, List.mem_finRange _, rfl⟩
            obtain ⟨_, w, hev, hacc⟩ := htasks_r r _ hmem_r
            exact ⟨w, by simpa [hft_eq] using hev, hacc⟩
          choose w_r hw_eval hw_acc using hstep
          let ws := (List.finRange m).map w_r
          refine ⟨hhb_lt p hp hptok, ws, by simp [ws, cs], fun r hr => ?_, ?_⟩
          · have hr_m : r < m := by
              simp only [cs, List.length_map, List.length_finRange] at hr; exact hr
            dsimp only [cs, ws]
            rw [List.getElem_map, List.getElem_map]
            exact hw_eval ((List.finRange m)[r]'(by simp only [List.length_finRange]; exact hr_m))
          · -- Compose the `m` NFA runs along `vs 0 idx → vs 1 idx → ... → vs m idx`.
            have hcompose : ∀ k (hk : k ≤ m),
                NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2
                  (vs ⟨0, Nat.zero_lt_succ m⟩ ⟨idx, hidx_ft⟩)
                  (vs ⟨k, by omega⟩ ⟨idx, hidx_ft⟩)
                  (((List.finRange m).take k).map w_r).flatten := by
              intro k
              induction k with
              | zero =>
                intro _
                simp only [Fin.zero_eta, List.take_zero, List.map_nil, List.flatten_nil]
                exact .refl _
              | succ k ihk =>
                intro hk
                rw [List.take_succ_eq_append_getElem (by simp; omega), List.map_append,
                  List.flatten_append, List.map_singleton, List.flatten_singleton]
                simpa using (ihk (by omega)).trans (hw_acc ⟨k, by omega⟩)
            have hfinal := hcompose m le_rfl
            rw [List.take_of_length_le (by simp)] at hfinal
            have h1 := hst ⟨idx, hidx_ft⟩
            have h2 := hen ⟨idx, hidx_ft⟩
            rw [hft_eq] at h1 h2
            rw [h1, h2] at hfinal
            exact hfinal
      · refine ⟨[], fun p hp hptok => (hex ⟨p, hp, hptok⟩).elim⟩
    choose children hchildren using hlabel_children
    obtain ⟨I, C, haltC, hstarC⟩ := exists_glued_concretization altFn children
    have hagreeC : ∀ j < s.size, ∀ l r t, (pureSubexprs s)[j]? = some (.alt l r t) →
        altBits.getD j false = match C.alt l C.init with | .left => false | .right => true := by
      intro j hj l r t hsub; rw [haltC l]; exact halt_agree j hj l r t hsub
    refine ⟨I, C, fun t ht => ?_⟩
    rw [List.mem_iff_getElem] at ht
    rcases ht with ⟨idx, hidx, rfl⟩
    have hti := htwf (tasks[idx]'hidx) (List.getElem_mem hidx)
    obtain ⟨atoms, hatoms, hok_t⟩ := hmatch_ok_iff.mp hok_all idx hidx
    set offset := ((tasks.take idx).map fun t' =>
      ((tbl.getD t'.1 none).elim 0 fun as => as.length - 1)).sum
    -- Show `t` produces a word matching `atoms` and accepted by `A` from `t.2.1` to `t.2.2`.
    by_cases h0 : atoms.length = 0
    · have hnil : atoms = [] := List.eq_nil_of_length_eq_zero h0
      simp only [matchAtoms_eq, beq_iff_eq.mpr h0, ↓reduceIte] at hok_t
      have heps := (epsReach_eq_true_iff (fe := A.2.2.2.1) (te := A.2.2.2.2)
        hA.2.2.2.1 hti.2.1 hti.2.2).mp hok_t
      have hev : C.evalPure ((pureSubexprs s)[(tasks[idx]'hidx).1]'(by
          rw [length_pureSubexprs]; exact hti.1)) C.init = some [] :=
        ((pevalTable_spec s altBits (tasks[idx]'hidx).1 hti.1).2 C C.init hagreeC []).mpr
          ⟨[], by rw [← hnil]; exact hatoms, [], rfl, rfl, fun _ h => (by simp at h)⟩
      exact ⟨hti.1, [], hev, heps⟩
    · have hwf_at := ((pevalTable_spec s altBits (tasks[idx]'hidx).1 hti.1).1 atoms hatoms).1
      have hdrop_len : atoms.length ≤ (guesses.drop offset).length := by
        rw [List.length_drop, hglen]
        have hsum_le : offset + atoms.length ≤ taskPotential s tasks := by
          have h1 : offset ≤ taskPotential s (tasks.take idx) := by
            simp only [offset, taskPotential_eq_sum]
            refine List.sum_le_sum fun t' ht' => ?_
            have htw := htwf t' (List.mem_of_mem_take ht')
            cases hta : tbl.getD t'.1 none with
            | none => simp
            | some as' =>
              simp only [Option.elim_some]
              have := length_le_of_pevalTable s altBits htw.1 hta
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [length_pureSubexprs]; exact htw.1),
                Option.getD_some]; omega
          have h2 : atoms.length ≤ ((pureSubexprs s).getD (tasks[idx]'hidx).1 .empty).size := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [length_pureSubexprs]; exact hti.1), Option.getD_some]
            exact length_le_of_pevalTable s altBits hti.1 hatoms
          have h3 : taskPotential s (tasks.take idx) +
              ((pureSubexprs s).getD (tasks[idx]'hidx).1 .empty).size ≤ taskPotential s tasks := by
            have hsp : tasks = tasks.take idx ++ [tasks[idx]'hidx] ++ tasks.drop (idx + 1) := by
              rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hidx,
                List.take_append_drop]
            conv_rhs => rw [hsp]
            simp only [taskPotential_eq_sum, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton]; omega
          omega
        omega
      have hsp := foldl_matchAtomStep_spec A hA s atoms
        (fun a ha => by rcases hwf_at a ha with h | h | ⟨h1, h2, _⟩
                        · exact Or.inl h
                        · exact Or.inr (Or.inl h)
                        · exact Or.inr (Or.inr ⟨h1, h2⟩))
        (tasks[idx]'hidx).2.1 (tasks[idx]'hidx).2.2 hti.2.1 hti.2.2 (by omega)
        atoms.length le_rfl (guesses.drop offset) hdrop_len
        (fun q hq => hgbd q (List.mem_of_mem_drop hq))
      simp only [matchAtoms_eq, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hok_t
      have hchars := hsp.2.2.2.2.2.mp hok_t
      set stateAt : ℕ → ℕ := fun pos =>
        if pos = 0 then (tasks[idx]'hidx).2.1
        else if pos = atoms.length then (tasks[idx]'hidx).2.2
        else (guesses.drop offset).getD (pos - 1) 0
      -- Produce one word per atom `pos < atoms.length`.
      have hper_atom : ∀ pos : Fin atoms.length,
          ∃ w : List Bool,
            (atoms[pos.val] = (0, 0) → w = [false]) ∧
            (atoms[pos.val] = (0, 1) → w = [true]) ∧
            (∀ j, atoms[pos.val] = (1, j) →
              ∃ (hj : j < s.size),
                C.evalPure ((pureSubexprs s)[j]'(by rw [length_pureSubexprs]; exact hj)) C.init =
                  some w) ∧
            NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 (stateAt pos.val) (stateAt (pos.val + 1)) w := by
        intro pos
        rcases hwf_at (atoms[pos.val]) (List.getElem_mem pos.isLt) with h00 | h01 | ⟨h1a, h2a, hl⟩
        · exact ⟨[false], fun _ => rfl, fun h => (by rw [h00] at h; cases h),
            fun j h => (by rw [h00] at h; cases h), (hchars pos.val pos.isLt).1 h00⟩
        · exact ⟨[true], fun h => (by rw [h01] at h; cases h), fun _ => rfl,
            fun j h => (by rw [h01] at h; cases h), (hchars pos.val pos.isLt).2 h01⟩
        · rcases hl with ⟨l, body, hsub_j⟩
          set j := (atoms[pos.val]).2
          have hat_eq : atoms[pos.val] = (1, j) := Prod.ext h1a rfl
          have hmem_loc : (j, stateAt pos.val, stateAt (pos.val + 1)) ∈
              ((List.range atoms.length).foldl (matchAtomStep A atoms (tasks[idx]'hidx).2.2)
                (true, (tasks[idx]'hidx).2.1, guesses.drop offset, [])).2.2.2 :=
            (hsp.2.2.2.2.1 j _ _).mpr ⟨pos.val, pos.isLt, hat_eq, rfl, rfl⟩
          have hmem_pend : (j, stateAt pos.val, stateAt (pos.val + 1)) ∈ pend := by
            rw [hp_flat, List.mem_flatMap]
            refine ⟨⟨idx, hidx⟩, List.mem_finRange _, ?_⟩
            change (j, stateAt pos.val, stateAt (pos.val + 1)) ∈
              ((tbl.getD (tasks[idx]'hidx).1 none).elim [] fun as' => _)
            rw [hatoms]
            simp only [Option.elim_some, matchAtoms_eq, beq_false_of_ne h0,
              Bool.false_eq_true, ↓reduceIte]
            exact hmem_loc
          have hm_j := hmatch_nd j h2a
          simp only [pureNodeMatches_iff, hsub_j] at hm_j
          obtain ⟨hb_lt, ws, hws_len, hws_eval, hacc_ws⟩ := hchildren l _ hmem_pend hm_j.1
          have hbody_eq : (pureSubexprs s)[(nodes.getD j (0, (0, 0))).2.1]'(by
              rw [length_pureSubexprs]; exact hb_lt) = body := by
            have h1 := List.getElem?_eq_getElem (l := pureSubexprs s)
              (i := (nodes.getD j (0, (0, 0))).2.1) (by rw [length_pureSubexprs]; exact hb_lt)
            rw [hm_j.2.2] at h1; exact (Option.some.inj h1).symm
          obtain ⟨hstar_len, hstar_eval⟩ := hstarC l
          have hev_star : C.evalPure (.star l body) C.init = some ws.flatten := by
            rw [Concretization.evalPure_star_eq_some]
            refine ⟨ws, (Concretization.list_mapM_option_eq_some _ _ _).mpr
              ⟨by rw [hstar_len, hws_len], fun r hr => ?_⟩, rfl⟩
            have hsc := hstar_eval r (by rwa [← hstar_len]) body
            have hev_r := hws_eval r (by rwa [← hstar_len])
            rw [hbody_eq] at hev_r
            exact hsc.trans hev_r
          have hj_eq : (pureSubexprs s)[j]'(by rw [length_pureSubexprs]; exact h2a) =
            .star l body := by
            have h1 := List.getElem?_eq_getElem (l := pureSubexprs s) (i := j)
              (by rw [length_pureSubexprs]; exact h2a)
            rw [hsub_j] at h1; exact (Option.some.inj h1).symm
          refine ⟨ws.flatten, fun h => (by rw [hat_eq] at h; cases h),
            fun h => (by rw [hat_eq] at h; cases h), fun j' hj' => ?_, hacc_ws⟩
          rw [hat_eq] at hj'; cases hj'
          exact ⟨h2a, by rw [hj_eq]; exact hev_star⟩
      choose w_a hw00 hw01 hw1 hw_acc using hper_atom
      let ws := (List.finRange atoms.length).map w_a
      have hev_t : C.evalPure ((pureSubexprs s)[(tasks[idx]'hidx).1]'(by
          rw [length_pureSubexprs]; exact hti.1)) C.init = some ws.flatten := by
        refine ((pevalTable_spec s altBits (tasks[idx]'hidx).1 hti.1).2 C C.init hagreeC
          ws.flatten).mpr ⟨atoms, hatoms, ws, by simp [ws], rfl, fun pos hpos => ?_⟩
        simp only [ws, List.getElem_map, List.getElem_finRange]
        exact ⟨hw00 ⟨pos, hpos⟩, hw01 ⟨pos, hpos⟩, hw1 ⟨pos, hpos⟩⟩
      have hacc_t : NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2
          (tasks[idx]'hidx).2.1 (tasks[idx]'hidx).2.2 ws.flatten := by
        have hcomp : ∀ k (hk : k ≤ atoms.length),
            NFAAccepts A.2.2.1 A.2.2.2.1 A.2.2.2.2 (stateAt 0) (stateAt k)
              (((List.finRange atoms.length).take k).map w_a).flatten := by
          intro k
          induction k with
          | zero =>
            intro _
            simp only [List.take_zero, List.map_nil, List.flatten_nil]
            exact .refl _
          | succ k ihk =>
            intro hk
            rw [List.take_succ_eq_append_getElem (by simp; omega), List.map_append,
              List.flatten_append, List.map_singleton, List.flatten_singleton]
            simpa using (ihk (by omega)).trans (hw_acc ⟨k, by omega⟩)
        have hf := hcomp atoms.length le_rfl
        rw [List.take_of_length_le (by simp)] at hf
        simpa [stateAt, show atoms.length ≠ 0 by omega] using hf
      exact ⟨hti.1, ws.flatten, hev_t, hacc_t⟩

/-- **One-level `Match` decomposition** (Appendix A, `main.tex:1020-1060`):
for any well-formed task batch `tasks` with `taskPotential s tasks ≤ s.size`, `ValidTasks A s tasks`
holds iff there exist label-consistent root alternation bits `altBits` (length `s.size`) and
intermediate NFA state guesses `guesses` (length `s.size`, all `< A.1`) such that `matchAllTasks`
succeeds with pending star obligations `pendingStars` and every star label appearing in
`pendingStars` satisfies `StarChainValid`. -/
theorem validTasks_iff_match {A : NFAData} (hA : NFAWF A) (s : PureSRegex Bool ℕ)
    {tasks : List (ℕ × ℕ × ℕ)} (htwf : TaskWF A s tasks) (hpot : taskPotential s tasks ≤ s.size) :
    let nodes := buildRPNNodes (pureToRPN s)
    ValidTasks A s tasks ↔
      ∃ (altBits : List Bool) (guesses : List ℕ),
        altBits.length = s.size ∧
        altConsistent nodes altBits = true ∧
        guesses.length = s.size ∧
        (∀ q ∈ guesses, q < A.1) ∧
        (matchAllTasks A (pevalTable nodes altBits) tasks guesses).1 = true ∧
        ∀ st ∈ (matchAllTasks A (pevalTable nodes altBits) tasks guesses).2,
          StarChainValid A s (filterStarTasks nodes
            (matchAllTasks A (pevalTable nodes altBits) tasks guesses).2
            (nodes.getD st.1 (0, (0, 0))).1) :=
  ⟨validTasks_to_match hA s htwf hpot, validTasks_of_match hA s htwf hpot⟩

/-- Filtering `pendingStars` by any star label token `tok` yields well-formed body tasks whose
potential strictly decreases (when nonempty) compared to `tasks`. -/
theorem filterStarTasks_wf_and_potential {A : NFAData} (hA : NFAWF A) (s : PureSRegex Bool ℕ)
    {altBits : List Bool} {tasks : List (ℕ × ℕ × ℕ)} {guesses : List ℕ}
    (htwf : TaskWF A s tasks) (hpot : taskPotential s tasks ≤ guesses.length)
    (hgbd : ∀ q ∈ guesses, q < A.1)
    (hok : (matchAllTasks A (pevalTable (buildRPNNodes (pureToRPN s)) altBits) tasks guesses).1 =
      true)
    {st : ℕ × ℕ × ℕ}
    (hst : st ∈
      (matchAllTasks A (pevalTable (buildRPNNodes (pureToRPN s)) altBits) tasks guesses).2) :
    let nodes := buildRPNNodes (pureToRPN s)
    let ftasks := filterStarTasks nodes
      (matchAllTasks A (pevalTable nodes altBits) tasks guesses).2
      (nodes.getD st.1 (0, (0, 0))).1
    TaskWF A s ftasks ∧ taskPotential s ftasks < taskPotential s tasks := by
  intro nodes ftasks
  obtain ⟨hlen_nd, hmatch_nd⟩ := buildRPNNodes_pure_spec s
  set tbl := pevalTable nodes altBits
  -- Bound the pending star potential directly by induction on `tasks`!
  have hpend_spec : ∀ (ts : List (ℕ × ℕ × ℕ)) (g : List ℕ),
      TaskWF A s ts → taskPotential s ts ≤ g.length → (∀ q ∈ g, q < A.1) →
      (matchAllTasks A tbl ts g).1 = true →
      (∀ p ∈ (matchAllTasks A tbl ts g).2,
        p.1 < s.size ∧ p.2.1 < A.1 ∧ p.2.2 < A.1 ∧
        ∃ l body, (pureSubexprs s)[p.1]? = some (.star l body)) ∧
      ((matchAllTasks A tbl ts g).2.map fun p =>
        ((pureSubexprs s).getD p.1 .empty).size).sum ≤ taskPotential s ts := by
    intro ts
    induction ts with
    | nil =>
      intro g _ _ _ _
      exact ⟨fun _ h => (by cases h), by simp [matchAllTasks_eq, taskPotential_eq_sum]⟩
    | cons t rest ih =>
      intro g htwf' hpot' hgbd' hok'
      have ht_wf := htwf' t List.mem_cons_self
      have hrest_wf : TaskWF A s rest := fun x hx => htwf' x (List.mem_cons_of_mem _ hx)
      have ht_sub_eq : (pureSubexprs s).getD t.1 .empty =
          (pureSubexprs s)[t.1]'(by rw [length_pureSubexprs]; exact ht_wf.1) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [length_pureSubexprs]; exact ht_wf.1), Option.getD_some]
      have hfold_false : ∀ (xs : List (ℕ × ℕ × ℕ)) (g' : List ℕ) (st' : List (ℕ × ℕ × ℕ)),
          (xs.foldl (fun (acc : Bool × List ℕ × List (ℕ × ℕ × ℕ)) (x : ℕ × ℕ × ℕ) =>
            if !acc.1 then acc
            else (tbl.getD x.1 none).elim (false, acc.2.1, acc.2.2) fun atoms =>
              let r := matchAtoms A x.2.1 x.2.2 atoms acc.2.1
              (r.1, r.2.1, acc.2.2 ++ r.2.2)) (false, g', st')).1 = false := by
        intro xs; induction xs with
        | nil => intro _ _; rfl
        | cons _ xs' ihx =>
          intro g' st'
          simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]
          exact ihx g' st'
      have hfold_shift : ∀ (xs : List (ℕ × ℕ × ℕ)) (g' : List ℕ) (st₀ : List (ℕ × ℕ × ℕ)),
          let f := fun (acc : Bool × List ℕ × List (ℕ × ℕ × ℕ)) (x : ℕ × ℕ × ℕ) =>
            if !acc.1 then acc
            else (tbl.getD x.1 none).elim (false, acc.2.1, acc.2.2) fun atoms =>
              let r := matchAtoms A x.2.1 x.2.2 atoms acc.2.1
              (r.1, r.2.1, acc.2.2 ++ r.2.2)
          (xs.foldl f (true, g', st₀)).1 = (xs.foldl f (true, g', [])).1 ∧
          (xs.foldl f (true, g', st₀)).2.2 = st₀ ++ (xs.foldl f (true, g', [])).2.2 := by
        intro xs
        set f : Bool × List ℕ × List (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ →
            Bool × List ℕ × List (ℕ × ℕ × ℕ) :=
          fun acc x =>
            if !acc.1 then acc
            else (tbl.getD x.1 none).elim (false, acc.2.1, acc.2.2) fun atoms =>
              let r := matchAtoms A x.2.1 x.2.2 atoms acc.2.1
              (r.1, r.2.1, acc.2.2 ++ r.2.2)
        have hfalse_id : ∀ (ys : List (ℕ × ℕ × ℕ)) (g'' st'' : _),
            ys.foldl f (false, g'', st'') = (false, g'', st'') := by
          intro ys; induction ys with
          | nil => intro _ _; rfl
          | cons _ ys' ihy =>
            intro g'' st''
            simp only [List.foldl_cons, f, Bool.not_false, ↓reduceIte]
            exact ihy g'' st''
        induction xs with
        | nil => intro _ _; simp
        | cons x xs' ihx =>
          intro g' st₀
          dsimp only
          simp only [List.foldl_cons]
          have hf_step : ∀ st', f (true, g', st') x =
              (tbl.getD x.1 none).elim (false, g', st') fun atoms =>
                let r := matchAtoms A x.2.1 x.2.2 atoms g'
                (r.1, r.2.1, st' ++ r.2.2) := fun _ => rfl
          rw [hf_step st₀, hf_step []]
          cases htx : tbl.getD x.1 none with
          | none =>
            simp only [Option.elim_none]
            rw [hfalse_id xs' g' st₀, hfalse_id xs' g' []]
            exact ⟨rfl, by simp⟩
          | some atoms =>
            simp only [Option.elim_some]
            set r := matchAtoms A x.2.1 x.2.2 atoms g'
            cases hr1 : r.1
            · rw [hfalse_id xs' r.2.1 (st₀ ++ r.2.2), hfalse_id xs' r.2.1 ([] ++ r.2.2)]
              exact ⟨rfl, by simp⟩
            · obtain ⟨ha, hb⟩ := ihx r.2.1 (st₀ ++ r.2.2)
              obtain ⟨ha', hb'⟩ := ihx r.2.1 ([] ++ r.2.2)
              simp only [List.nil_append] at ha' hb' ⊢
              exact ⟨ha.trans ha'.symm, by rw [hb, hb', List.append_assoc]⟩
      cases ht_tbl : tbl.getD t.1 none with
      | none =>
        simp only [matchAllTasks_eq, List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ht_tbl, Option.elim_none] at hok'
        rw [hfold_false] at hok'; cases hok'
      | some atoms =>
        obtain ⟨hwf_at_full, hwt_at⟩ := (pevalTable_spec s altBits t.1 ht_wf.1).1 atoms ht_tbl
        have hlen_at := length_le_of_pevalTable s altBits ht_wf.1 ht_tbl
        set r := matchAtoms A t.2.1 t.2.2 atoms g
        have hr1 : r.1 = true := by
          by_contra hne
          have hrf : r.1 = false := Bool.eq_false_iff.mpr hne
          simp only [matchAllTasks_eq, List.foldl_cons, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte,
            ht_tbl, Option.elim_some] at hok'
          change (rest.foldl _ (r.1, r.2.1, [] ++ r.2.2)).1 = true at hok'
          rw [hrf, hfold_false] at hok'; cases hok'
        have hr_info : r.2.1 = g.drop (atoms.length - 1) ∧
            (∀ p ∈ r.2.2, p.1 < s.size ∧ p.2.1 < A.1 ∧ p.2.2 < A.1 ∧
              ∃ l body, (pureSubexprs s)[p.1]? = some (.star l body)) ∧
            (r.2.2.map fun p => ((pureSubexprs s).getD p.1 .empty).size).sum ≤
              ((pureSubexprs s).getD t.1 .empty).size := by
          by_cases h0 : atoms.length = 0
          · simp only [r, matchAtoms_eq, beq_iff_eq.mpr h0, ↓reduceIte]
            exact ⟨by simp [h0], fun _ h => (by cases h), by simp⟩
          · have hgl : atoms.length ≤ g.length := by
              simp only [taskPotential_eq_sum, List.map_cons, List.sum_cons] at hpot'
              rw [ht_sub_eq] at hpot'; omega
            have hsp := foldl_matchAtomStep_spec A hA s atoms
              (fun a ha => by rcases hwf_at_full a ha with h | h | ⟨h1, h2, _⟩
                              · exact Or.inl h
                              · exact Or.inr (Or.inl h)
                              · exact Or.inr (Or.inr ⟨h1, h2⟩))
              t.2.1 t.2.2 ht_wf.2.1 ht_wf.2.2 (by omega) atoms.length le_rfl g hgl hgbd'
            simp only [r, matchAtoms_eq, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by simpa using hsp.2.1, fun p hp => ?_, ?_⟩
            · have hbd := hsp.2.2.1 p hp
              obtain ⟨idx, hidx, hat1, _, _⟩ := (hsp.2.2.2.2.1 p.1 p.2.1 p.2.2).mp hp
              rcases hwf_at_full (atoms[idx]'hidx) (List.getElem_mem hidx) with h | h | ⟨_, _, hl⟩
              · rw [hat1] at h; cases h
              · rw [hat1] at h; cases h
              · rw [hat1] at hl; exact ⟨hbd.1, hbd.2.1, hbd.2.2, hl⟩
            · have h1 := hsp.2.2.2.1
              rw [List.take_length] at h1
              rw [ht_sub_eq]; exact h1.trans hwt_at
        have hok_rest : (matchAllTasks A tbl rest (g.drop (atoms.length - 1))).1 = true := by
          simp only [matchAllTasks_eq, List.foldl_cons, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte,
            ht_tbl, Option.elim_some] at hok'
          change (rest.foldl _ (r.1, r.2.1, [] ++ r.2.2)).1 = true at hok'
          rw [hr1, hr_info.1] at hok'
          have hsh := (hfold_shift rest (g.drop (atoms.length - 1)) ([] ++ r.2.2)).1
          dsimp only at hsh
          simp only [matchAllTasks_eq]
          rw [← hsh]
          exact hok'
        have hstars_eq : (matchAllTasks A tbl (t :: rest) g).2 =
            r.2.2 ++ (matchAllTasks A tbl rest (g.drop (atoms.length - 1))).2 := by
          simp only [matchAllTasks_eq, List.foldl_cons, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte,
            ht_tbl, Option.elim_some]
          change (rest.foldl _ (r.1, r.2.1, [] ++ r.2.2)).2.2 = _
          rw [hr1, hr_info.1, List.nil_append]
          exact (hfold_shift rest (g.drop (atoms.length - 1)) r.2.2).2
        have hpot_rest : taskPotential s rest ≤ (g.drop (atoms.length - 1)).length := by
          rw [List.length_drop]
          simp only [taskPotential_eq_sum, List.map_cons, List.sum_cons] at hpot' ⊢
          rw [ht_sub_eq] at hpot'; omega
        obtain ⟨ih1, ih2⟩ := ih (g.drop (atoms.length - 1)) hrest_wf hpot_rest
          (fun q hq => hgbd' q (List.mem_of_mem_drop hq)) hok_rest
        rw [hstars_eq]
        refine ⟨fun p hp => ?_, ?_⟩
        · rcases List.mem_append.mp hp with h1 | h2
          · exact hr_info.2.1 p h1
          · exact ih1 p h2
        · simp only [List.map_append, List.sum_append, taskPotential_eq_sum, List.map_cons,
            List.sum_cons]
          have h1 := hr_info.2.2
          simp only [taskPotential_eq_sum] at ih2
          omega
  obtain ⟨hp_info, hp_pot⟩ := hpend_spec tasks guesses htwf hpot hgbd hok
  set pend := (matchAllTasks A tbl tasks guesses).2
  set tok := (nodes.getD st.1 (0, (0, 0))).1
  set filt := pend.filter fun p => (nodes.getD p.1 (0, (0, 0))).1 == tok
  have hst_filt : st ∈ filt := List.mem_filter.mpr ⟨hst, beq_self_eq_true _⟩
  have hbody_drop : ∀ p ∈ pend,
      (nodes.getD p.1 (0, (0, 0))).2.1 < s.size ∧
      ((pureSubexprs s).getD (nodes.getD p.1 (0, (0, 0))).2.1 .empty).size + 1 =
        ((pureSubexprs s).getD p.1 .empty).size := by
    intro p hp
    obtain ⟨hp_lt, _, _, l, body, hsub⟩ := hp_info p hp
    have hm := hmatch_nd p.1 hp_lt
    simp only [pureNodeMatches_iff, hsub] at hm
    have hb_lt : (nodes.getD p.1 (0, (0, 0))).2.1 < s.size := lt_trans hm.2.1 hp_lt
    refine ⟨hb_lt, ?_⟩
    have hg1 := List.getD_eq_getElem?_getD (l := pureSubexprs s) (i := p.1) (a := .empty)
    have hg2 := List.getD_eq_getElem?_getD (l := pureSubexprs s)
      (i := (nodes.getD p.1 (0, (0, 0))).2.1) (a := .empty)
    rw [hg1, hg2, hsub, hm.2.2]
    rfl
  refine ⟨fun ft hft => ?_, ?_⟩
  · simp only [ftasks, filterStarTasks_eq_map, List.mem_map, List.mem_filter] at hft
    rcases hft with ⟨p, ⟨hp, _⟩, rfl⟩
    exact ⟨(hbody_drop p hp).1, (hp_info p hp).2.1, (hp_info p hp).2.2.1⟩
  · -- `taskPotential s ftasks + filt.length = ∑_{p ∈ filt} sub[p.1].size ≤ ∑_{p ∈ pend} ...`.
    have hsum_drop : taskPotential s ftasks + filt.length =
        (filt.map fun p => ((pureSubexprs s).getD p.1 .empty).size).sum := by
      have h1 : ∀ xs : List (ℕ × ℕ × ℕ), (∀ p ∈ xs, p ∈ pend) →
          ((xs.map fun p => ((nodes.getD p.1 (0, (0, 0))).2.1, p.2.1, p.2.2)).map
            fun t => ((pureSubexprs s).getD t.1 .empty).size).sum + xs.length =
          (xs.map fun p => ((pureSubexprs s).getD p.1 .empty).size).sum := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons x xs' ihx =>
          intro hxs
          have hhd := (hbody_drop x (hxs x List.mem_cons_self)).2
          have htl := ihx fun y hy => hxs y (List.mem_cons_of_mem _ hy)
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
      simpa [taskPotential_eq_sum, ftasks, filterStarTasks_eq_map, filt, tok, pend] using
        h1 filt fun p hp => List.mem_of_mem_filter hp
    have hfilt_le : (filt.map fun p => ((pureSubexprs s).getD p.1 .empty).size).sum ≤
        (pend.map fun p => ((pureSubexprs s).getD p.1 .empty).size).sum := by
      have hsubl : filt.Sublist pend := List.filter_sublist
      exact (hsubl.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
    have hfilt_pos : 0 < filt.length := List.length_pos_of_mem hst_filt
    omega

end MatchDecomposition

end Papers.arxiv_2608_18007

end
