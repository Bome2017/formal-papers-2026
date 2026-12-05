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

public import Papers.arxiv_2608_18007.PSPACENFA
public import CslibFrontier.Computability.Complexity.Classes.Space
import Papers.arxiv_2608_18007.PSPACESemantics
import Papers.arxiv_2608_18007.PSPACEPolyTime
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
import CslibFrontier.Computability.Complexity.Classes.Alternation.TQBF
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.List.Binary

/-!
# PSPACE Membership of Pure Sregex / Regular Expression Intersection Emptiness

This module proves Theorem `lemma:inPSPACE` (`main.tex:830-832`, Appendix A `main.tex:975-1064`):
given a pure synchronized regular expression `s` and a regular expression `α`, deciding whether
`L(s) ∩ L(α) ≠ ∅` (and hence whether `L(s) ∩ L(α) = ∅`) belongs to `PSPACE`.

The proof connects the deterministic polynomial-time alternating game verifier `pspaceVerifier`
(`PSPACEPolyTime.lean`) with the semantic characterization of simultaneous task matching and
Savitch-halved star reachability (`PSPACESemantics.lean`, `PSPACESavitch.lean`), then applies
`Cslib.Complexity.IsGameVerifier.mem_PSPACE` (via `AP ⊆ PSPACE`) and
`Cslib.Complexity.compl_mem_PSPACE`.

## Main results

* `Papers.arxiv_2608_18007.pureRegInterNonempty_mem_PSPACE`: non-emptiness of `L(s) ∩ L(α)` is in
  `PSPACE` (Theorem `lemma:inPSPACE`, complement form).
* `Papers.arxiv_2608_18007.pureRegInterEmpty_mem_PSPACE`: emptiness of `L(s) ∩ L(α)` is in
  `PSPACE` (Theorem `lemma:inPSPACE`, `main.tex:830-832`).
-/

public section

namespace Papers.arxiv_2608_18007

open Cslib.Complexity
open Cslib.BitString
open Turing.MultiTapeTM

section AlternationBlocks

private theorem extractEx_zero (w : List Bool) : extractEx 0 w = [] := rfl

private theorem extractAll_zero (w : List Bool) : extractAll 0 w = [] := rfl

private theorem extractEx_succ_cons_cons (k : ℕ) (x y : Bool) (v : List Bool) :
    extractEx (k + 1) (x :: y :: v) = x :: extractEx k v := by
  simp only [extractEx_eq_map, List.range_succ_eq_map, List.map_cons, List.map_map,
    Nat.mul_zero, List.getD_cons_zero]
  rfl

private theorem extractAll_succ_cons_cons (k : ℕ) (x y : Bool) (v : List Bool) :
    extractAll (k + 1) (x :: y :: v) = y :: extractAll k v := by
  simp only [extractAll_eq_map, List.range_succ_eq_map, List.map_cons, List.map_map,
    Nat.mul_zero, List.getD_cons_succ, List.getD_cons_zero]
  rfl

private theorem drop_two_mul_succ_cons_cons (k : ℕ) (x y : Bool) (v : List Bool) :
    (x :: y :: v).drop (2 * (k + 1)) = v.drop (2 * k) := by
  have h : 2 * (k + 1) = (2 * k) + 2 := by omega
  rw [h, List.drop_succ_cons, List.drop_succ_cons]

private theorem alternation_ex_block (k m : ℕ) (P : List Bool → List Bool → Prop) :
    Alternation true (List.replicate (2 * (k + m)) 1)
      (fun w => P (extractEx k w) (w.drop (2 * k))) ↔
    ∃ bs : List Bool, bs.length = k ∧
      Alternation true (List.replicate (2 * m) 1) (fun v => P bs v) := by
  induction k generalizing P with
  | zero =>
    simp only [Nat.zero_add, extractEx_zero, Nat.mul_zero, List.drop_zero,
      List.length_eq_zero_iff, exists_eq_left]
  | succ k ih =>
    have heq : 2 * (k + 1 + m) = 2 * ((k + m) + 1) := by omega
    rw [heq, alternation_replicate_succ]
    have hstep : ∀ x y : Bool,
        Alternation true (List.replicate (2 * (k + m)) 1)
          (fun v => P (extractEx (k + 1) (x :: y :: v)) ((x :: y :: v).drop (2 * (k + 1)))) ↔
        Alternation true (List.replicate (2 * (k + m)) 1)
          (fun v => P (x :: extractEx k v) (v.drop (2 * k))) := by
      intro x y
      refine alternation_congr_of_length fun v _ => ?_
      rw [extractEx_succ_cons_cons, drop_two_mul_succ_cons_cons]
    simp only [hstep, forall_const]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨bs, hlen, hP⟩ := (ih (fun bs v => P (x :: bs) v)).mp hx
      exact ⟨x :: bs, by simp [hlen], hP⟩
    · rintro ⟨bs, hlen, hP⟩
      cases bs with
      | nil => simp at hlen
      | cons x rest =>
        refine ⟨x, (ih (fun r v => P (x :: r) v)).mpr ⟨rest, by simpa using hlen, hP⟩⟩

private theorem alternation_all_block (k m : ℕ) (P : List Bool → List Bool → Prop) :
    Alternation true (List.replicate (2 * (k + m)) 1)
      (fun w => P (extractAll k w) (w.drop (2 * k))) ↔
    ∀ bs : List Bool, bs.length = k →
      Alternation true (List.replicate (2 * m) 1) (fun v => P bs v) := by
  induction k generalizing P with
  | zero =>
    simp only [Nat.zero_add, extractAll_zero, Nat.mul_zero, List.drop_zero,
      List.length_eq_zero_iff, forall_eq]
  | succ k ih =>
    have heq : 2 * (k + 1 + m) = 2 * ((k + m) + 1) := by omega
    rw [heq, alternation_replicate_succ]
    have hstep : ∀ x y : Bool,
        Alternation true (List.replicate (2 * (k + m)) 1)
          (fun v => P (extractAll (k + 1) (x :: y :: v)) ((x :: y :: v).drop (2 * (k + 1)))) ↔
        Alternation true (List.replicate (2 * (k + m)) 1)
          (fun v => P (y :: extractAll k v) (v.drop (2 * k))) := by
      intro x y
      refine alternation_congr_of_length fun v _ => ?_
      rw [extractAll_succ_cons_cons, drop_two_mul_succ_cons_cons]
    simp only [hstep, exists_const]
    constructor
    · intro h bs hlen
      cases bs with
      | nil => simp at hlen
      | cons y rest => exact (ih (fun r v => P (y :: r) v)).mp (h y) rest (by simpa using hlen)
    · intro h y
      exact (ih (fun r v => P (y :: r) v)).mpr fun rest hlen => h (y :: rest) (by simp [hlen])

private theorem alternation_one_ex (m : ℕ) (P : Bool → List Bool → Prop) :
    Alternation true (List.replicate (2 * (1 + m)) 1)
      (fun w => P (w.getD 0 false) (w.drop 2)) ↔
    ∃ b : Bool, Alternation true (List.replicate (2 * m) 1) (fun v => P b v) := by
  have heq : 2 * (1 + m) = 2 * (m + 1) := by omega
  rw [heq, alternation_replicate_succ]
  simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, forall_const]

private theorem alternation_one_all (m : ℕ) (P : Bool → List Bool → Prop) :
    Alternation true (List.replicate (2 * (1 + m)) 1)
      (fun w => P (w.getD 1 false) (w.drop 2)) ↔
    ∀ b : Bool, Alternation true (List.replicate (2 * m) 1) (fun v => P b v) := by
  have heq : 2 * (1 + m) = 2 * (m + 1) := by omega
  rw [heq, alternation_replicate_succ]
  simp only [List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
    exists_const]

end AlternationBlocks

section DecodingHelpers

private theorem decodeStates_surj {count width : ℕ} {vs : List ℕ}
    (hlen : vs.length = count) (hbd : ∀ v ∈ vs, v < width) :
    ∃ bs : List Bool, bs.length = count * width ∧ decodeStates count width bs = vs := by
  let rows : List (List Bool) := vs.map (binaryWord width)
  have hrow_len : ∀ r ∈ rows, r.length = width := by
    intro r hr
    rw [List.mem_map] at hr
    rcases hr with ⟨v, hv, rfl⟩
    exact length_binaryWord (lt_trans (hbd v hv) Nat.lt_two_pow_self)
  refine ⟨rows.flatten, ?_, ?_⟩
  · have h1 : (rows.map List.length).sum = rows.length * width := by
      have hmap : rows.map List.length = List.replicate rows.length width := by
        refine List.ext_getElem (by simp) fun i hi1 _ => ?_
        simp only [List.getElem_map, List.getElem_replicate]
        exact hrow_len _ (List.getElem_mem _)
      rw [hmap, List.sum_replicate, smul_eq_mul]
    rw [List.length_flatten, h1, List.length_map, hlen]
  · have hrows_eq : listRows count width rows.flatten = rows := by
      have hc : rows.length = count := by simp [rows, hlen]
      rw [← hc]
      exact listRows_flatten rows hrow_len
    simp only [decodeStates_eq_map, hrows_eq, rows, List.map_map]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, Function.comp_apply, boundedBinaryValue_eq, binaryValue_binaryWord]
    exact Nat.min_eq_right (le_of_lt (hbd _ (List.getElem_mem hi2)))

private theorem splitTasks_eq_finRange_false (tasks : List (ℕ × ℕ × ℕ)) (zs : List ℕ) :
    splitTasks tasks zs false =
      (List.finRange tasks.length).map fun i =>
        ((tasks[i.val]).1, (tasks[i.val]).2.1, zs.getD i.val 0) := by
  refine List.ext_getElem (by simp [splitTasks_eq_map]) fun i hi1 hi2 => ?_
  simp only [splitTasks_eq_map, List.length_map, List.length_range] at hi1
  simp only [splitTasks_eq_map, List.getElem_map, List.getElem_range, List.getElem_finRange,
    Fin.cast_mk,
    Bool.false_eq_true, ↓reduceIte]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]

private theorem splitTasks_eq_finRange_true (tasks : List (ℕ × ℕ × ℕ)) (zs : List ℕ) :
    splitTasks tasks zs true =
      (List.finRange tasks.length).map fun i =>
        ((tasks[i.val]).1, zs.getD i.val 0, (tasks[i.val]).2.2) := by
  refine List.ext_getElem (by simp [splitTasks_eq_map]) fun i hi1 hi2 => ?_
  simp only [splitTasks_eq_map, List.length_map, List.length_range] at hi1
  simp only [splitTasks_eq_map, List.getElem_map, List.getElem_range, List.getElem_finRange,
    Fin.cast_mk,
    ↓reduceIte]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]

private theorem splitTasks_take_eq {tasks : List (ℕ × ℕ × ℕ)} {zs : List ℕ} {dir : Bool} :
    splitTasks tasks (zs.take tasks.length) dir = splitTasks tasks zs dir := by
  refine List.ext_getElem (by simp [splitTasks_eq_map]) fun i hi1 _ => ?_
  simp only [splitTasks_eq_map, List.length_map, List.length_range] at hi1
  simp only [splitTasks_eq_map, List.getElem_map, List.getElem_range]
  have hget : (zs.take tasks.length).getD i 0 = zs.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi1]
  rw [hget]

private theorem length_le_taskPotential (s : PureSRegex Bool ℕ) (tasks : List (ℕ × ℕ × ℕ)) :
    tasks.length ≤ taskPotential s tasks := by
  induction tasks with
  | nil => simp [taskPotential_eq_sum]
  | cons t ts ih =>
    simp only [List.length_cons, taskPotential_eq_sum, List.map_cons, List.sum_cons] at ih ⊢
    have hpos := PureSRegex.size_pos ((pureSubexprs s).getD t.1 .empty)
    omega

private theorem taskPotential_splitTasks (s : PureSRegex Bool ℕ) (tasks : List (ℕ × ℕ × ℕ))
    (zs : List ℕ) (dir : Bool) :
    taskPotential s (splitTasks tasks zs dir) = taskPotential s tasks := by
  simp only [taskPotential_eq_sum, splitTasks_eq_map, List.map_map]
  have h1 : (List.range tasks.length).map
      ((fun t : ℕ × ℕ × ℕ => ((pureSubexprs s).getD t.1 .empty).size) ∘ fun i =>
        if dir = true then
          ((tasks.getD i (0, (0, 0))).1, zs.getD i 0, (tasks.getD i (0, (0, 0))).2.2)
        else
          ((tasks.getD i (0, (0, 0))).1, (tasks.getD i (0, (0, 0))).2.1, zs.getD i 0)) =
      tasks.map fun t => ((pureSubexprs s).getD t.1 .empty).size := by
    refine List.ext_getElem (by simp) fun i hi1 _ => ?_
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    have hget : tasks.getD i (0, (0, 0)) = tasks[i]'hi1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
    rw [hget]
    cases dir <;> rfl
  exact congrArg List.sum h1

private theorem taskWF_splitTasks {A : NFAData} {s : PureSRegex Bool ℕ}
    {tasks : List (ℕ × ℕ × ℕ)} {zs : List ℕ} {dir : Bool}
    (htwf : TaskWF A s tasks) (hglen : tasks.length ≤ zs.length) (hzbd : ∀ z ∈ zs, z < A.1) :
    TaskWF A s (splitTasks tasks zs dir) := by
  intro t ht
  simp only [splitTasks_eq_map, List.mem_map, List.mem_range] at ht
  rcases ht with ⟨i, hi, rfl⟩
  have hti := htwf _ (List.getElem_mem hi)
  have hget : tasks.getD i (0, (0, 0)) = tasks[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hzi : zs.getD i 0 < A.1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hzbd _ (List.getElem_mem _)
  rw [hget]
  cases dir
  · exact ⟨hti.1, hti.2.1, hzi⟩
  · exact ⟨hti.1, hzi, hti.2.2⟩

end DecodingHelpers

section GameEquivalence

/-- Number of `(∃, ∀)` move pairs consumed per outer `levelStep` round. -/
private def pairsPerLevel (S n : ℕ) : ℕ :=
  S + S * n + S + (S * n) * (S * n + 1) + 1

private theorem savitchStep_done (S n : ℕ) (ok : Bool) (ts : List (ℕ × ℕ × ℕ)) (w : List Bool) :
    savitchStep S n (true, ok, ts, w) = (true, ok, ts, w) := rfl

private theorem iterate_savitchStep_done (S n k : ℕ) (ok : Bool) (ts : List (ℕ × ℕ × ℕ))
    (w : List Bool) :
    (savitchStep S n)^[k] (true, ok, ts, w) = (true, ok, ts, w) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, savitchStep_done, ih]

private theorem levelStep_done (par : NFAData × PureSRegex Bool ℕ) (ok : Bool)
    (ts : List (ℕ × ℕ × ℕ)) (w : List Bool) :
    levelStep par (true, ok, ts, w) = (true, ok, ts, w) := rfl

private theorem iterate_levelStep_done (par : NFAData × PureSRegex Bool ℕ) (k : ℕ) (ok : Bool)
    (ts : List (ℕ × ℕ × ℕ)) (w : List Bool) :
    (levelStep par)^[k] (true, ok, ts, w) = (true, ok, ts, w) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, levelStep_done, ih]

private theorem savitch_alternation_iff
    {A : NFAData} (hA : NFAWF A) (s : PureSRegex Bool ℕ)
    (r' pad : ℕ)
    (hstep_iff : ∀ tasks, TaskWF A s tasks → taskPotential s tasks ≤ r' →
      (Alternation true (List.replicate (2 * (r' * pairsPerLevel s.size A.1 + pad)) 1)
        (fun w =>
          let res := (levelStep (A, s))^[r'] (false, true, tasks, w)
          res.1 = true ∧ res.2.1 = true) ↔
      ValidTasks A s tasks)) :
    ∀ d tasks,
      TaskWF A s tasks → taskPotential s tasks ≤ r' → tasks.length ≤ s.size →
      (Alternation true
        (List.replicate (2 * (d * (s.size * A.1 + 1) + 1 + r' * pairsPerLevel s.size A.1 + pad)) 1)
        (fun w =>
          let st1 := (savitchStep s.size A.1)^[d] (false, true, tasks, w)
          let st2 := levelZeroPhase A st1
          let res := (levelStep (A, s))^[r'] st2
          res.1 = true ∧ res.2.1 = true) ↔
      StarReach A s d tasks) := by
  intro d
  induction d with
  | zero =>
    intro tasks htwf hpot _
    have hm : 0 * (s.size * A.1 + 1) + 1 + r' * pairsPerLevel s.size A.1 + pad =
        1 + (r' * pairsPerLevel s.size A.1 + pad) := by omega
    rw [hm]
    have hbody : ∀ w : List Bool,
        (let st1 := (savitchStep s.size A.1)^[0] (false, true, tasks, w)
         let st2 := levelZeroPhase A st1
         let res := (levelStep (A, s))^[r'] st2
         res.1 = true ∧ res.2.1 = true) ↔
        (if w.getD 0 false = true then
           tasks.all (fun t => epsReach A.1 A.2.2.1 t.2.1 t.2.2) = true
         else
           let res := (levelStep (A, s))^[r'] (false, true, tasks, w.drop 2)
           res.1 = true ∧ res.2.1 = true) := by
      intro w
      simp only [Function.iterate_zero_apply, levelZeroPhase_eq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simp only [iterate_levelStep_done, true_and]
      · rfl
    rw [alternation_congr_of_length (fun w _ => hbody w),
      alternation_one_ex (P := fun b v =>
        if b = true then tasks.all (fun t => epsReach A.1 A.2.2.1 t.2.1 t.2.2) = true
        else let res := (levelStep (A, s))^[r'] (false, true, tasks, v);
          res.1 = true ∧ res.2.1 = true)]
    constructor
    · rintro ⟨b, hb⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb
        exact Or.inr ((hstep_iff tasks htwf hpot).mp hb)
      · simp only [↓reduceIte, alternation_const, List.all_eq_true] at hb
        refine Or.inl fun t ht => ?_
        have hti := htwf t ht
        exact (epsReach_eq_true_iff hA.2.2.2.1 hti.2.1 hti.2.2).mp (hb t ht)
    · rintro (h0 | h1)
      · refine ⟨true, ?_⟩
        simp only [↓reduceIte, alternation_const, List.all_eq_true]
        intro t ht
        have hti := htwf t ht
        exact (epsReach_eq_true_iff hA.2.2.2.1 hti.2.1 hti.2.2).mpr (h0 t ht)
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (hstep_iff tasks htwf hpot).mpr h1
  | succ d ih =>
    intro tasks htwf hpot hlen_le
    set rest := d * (s.size * A.1 + 1) + 1 + r' * pairsPerLevel s.size A.1 + pad
    have hm : (d + 1) * (s.size * A.1 + 1) + 1 + r' * pairsPerLevel s.size A.1 + pad =
        s.size * A.1 + (1 + rest) := by
      dsimp only [rest]; ring
    rw [hm]
    have hstep_rw : ∀ w : List Bool,
        (let st1 := (savitchStep s.size A.1)^[d + 1] (false, true, tasks, w)
         let st2 := levelZeroPhase A st1
         let res := (levelStep (A, s))^[r'] st2
         res.1 = true ∧ res.2.1 = true) ↔
        (let zsFull := decodeStates s.size A.1 (extractEx (s.size * A.1) w)
         let rem1 := w.drop (2 * (s.size * A.1))
         if (zsFull.all fun z => decide (z < A.1)) = true then
           let st1 := (savitchStep s.size A.1)^[d]
             (false, true, splitTasks tasks zsFull (rem1.getD 1 false), rem1.drop 2)
           let st2 := levelZeroPhase A st1
           let res := (levelStep (A, s))^[r'] st2
           res.1 = true ∧ res.2.1 = true
         else False) := by
      intro w
      rw [Function.iterate_succ_apply]
      simp only [savitchStep_eq, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · rfl
      · simp [iterate_savitchStep_done, levelZeroPhase_eq, iterate_levelStep_done]
    rw [alternation_congr_of_length (fun w _ => hstep_rw w),
      alternation_ex_block (P := fun bs rem1 =>
        let zsFull := decodeStates s.size A.1 bs
        if (zsFull.all fun z => decide (z < A.1)) = true then
          let st1 := (savitchStep s.size A.1)^[d]
            (false, true, splitTasks tasks zsFull (rem1.getD 1 false), rem1.drop 2)
          let st2 := levelZeroPhase A st1
          let res := (levelStep (A, s))^[r'] st2
          res.1 = true ∧ res.2.1 = true
        else False)]
    have hinner : ∀ bs : List Bool, bs.length = s.size * A.1 →
        ((Alternation true (List.replicate (2 * (1 + rest)) 1) fun rem1 =>
          let zsFull := decodeStates s.size A.1 bs
          if (zsFull.all fun z => decide (z < A.1)) = true then
            let st1 := (savitchStep s.size A.1)^[d]
              (false, true, splitTasks tasks zsFull (rem1.getD 1 false), rem1.drop 2)
            let st2 := levelZeroPhase A st1
            let res := (levelStep (A, s))^[r'] st2
            res.1 = true ∧ res.2.1 = true
          else False) ↔
        ((∀ z ∈ decodeStates s.size A.1 bs, z < A.1) ∧
          StarReach A s d (splitTasks tasks (decodeStates s.size A.1 bs) false) ∧
          StarReach A s d (splitTasks tasks (decodeStates s.size A.1 bs) true))) := by
      intro bs _
      dsimp only
      set zsFull := decodeStates s.size A.1 bs
      have hzf_len : zsFull.length = s.size := by
        simp [zsFull, decodeStates_eq_map, length_listRows]
      by_cases hok : (zsFull.all fun z => decide (z < A.1)) = true
      · simp only [hok, ↓reduceIte]
        have hzbd : ∀ z ∈ zsFull, z < A.1 := by
          simpa [List.all_eq_true, decide_eq_true_eq] using hok
        rw [alternation_one_all (P := fun dir v =>
          let st1 := (savitchStep s.size A.1)^[d] (false, true, splitTasks tasks zsFull dir, v)
          let st2 := levelZeroPhase A st1
          let res := (levelStep (A, s))^[r'] st2
          res.1 = true ∧ res.2.1 = true)]
        have hdir : ∀ dir : Bool,
            Alternation true (List.replicate (2 * rest) 1)
              (fun v =>
                let st1 := (savitchStep s.size A.1)^[d]
                  (false, true, splitTasks tasks zsFull dir, v)
                let st2 := levelZeroPhase A st1
                let res := (levelStep (A, s))^[r'] st2
                res.1 = true ∧ res.2.1 = true) ↔
            StarReach A s d (splitTasks tasks zsFull dir) := by
          intro dir
          exact ih (splitTasks tasks zsFull dir)
            (taskWF_splitTasks htwf (by omega) hzbd)
            (by rw [taskPotential_splitTasks]; exact hpot)
            (by simp [splitTasks_eq_map, hlen_le])
        simp only [hdir, Bool.forall_bool]
        exact ⟨fun h => ⟨hzbd, h⟩, fun h => h.2⟩
      · simp only [hok, Bool.false_eq_true, ↓reduceIte, alternation_const, false_iff, not_and]
        intro hall
        have htr : (zsFull.all fun z => decide (z < A.1)) = true := by
          simp only [List.all_eq_true, decide_eq_true_eq]
          exact hall
        exact (hok htr).elim
    constructor
    · rintro ⟨bs, hbs_len, hbs⟩
      obtain ⟨hzbd, hL, hR⟩ := (hinner bs hbs_len).mp hbs
      set zsFull := decodeStates s.size A.1 bs
      have hzf_len : zsFull.length = s.size := by
        simp [zsFull, decodeStates_eq_map, length_listRows]
      refine ⟨zsFull.take tasks.length, by simp [hzf_len, hlen_le],
        fun z hz => hzbd z (List.mem_of_mem_take hz), ?_, ?_⟩
      · rw [← splitTasks_eq_finRange_false, splitTasks_take_eq]; exact hL
      · rw [← splitTasks_eq_finRange_true, splitTasks_take_eq]; exact hR
    · rintro ⟨zs, hzlen, hzbd, hL, hR⟩
      let zsFull := zs ++ List.replicate (s.size - tasks.length) 0
      have hzf_len : zsFull.length = s.size := by simp [zsFull, hzlen]; omega
      have hzf_bd : ∀ z ∈ zsFull, z < A.1 := by
        intro z hz
        rcases List.mem_append.mp hz with h1 | h2
        · exact hzbd z h1
        · rw [List.eq_of_mem_replicate h2]; exact hA.1
      obtain ⟨bs, hbs_len, hbs_dec⟩ := decodeStates_surj hzf_len hzf_bd
      refine ⟨bs, hbs_len, (hinner bs hbs_len).mpr ⟨by rw [hbs_dec]; exact hzf_bd, ?_, ?_⟩⟩
      · rw [hbs_dec, ← splitTasks_take_eq]
        have htk : zsFull.take tasks.length = zs := by simp [zsFull, hzlen]
        rw [htk, splitTasks_eq_finRange_false]; exact hL
      · rw [hbs_dec, ← splitTasks_take_eq]
        have htk : zsFull.take tasks.length = zs := by simp [zsFull, hzlen]
        rw [htk, splitTasks_eq_finRange_true]; exact hR

private theorem level_alternation_iff
    {A : NFAData} (hA : NFAWF A) (s : PureSRegex Bool ℕ) :
    ∀ (r' pad : ℕ) (tasks : List (ℕ × ℕ × ℕ)),
      TaskWF A s tasks → taskPotential s tasks ≤ r' + 1 → r' + 1 ≤ s.size →
      (Alternation true (List.replicate (2 * ((r' + 1) * pairsPerLevel s.size A.1 + pad)) 1)
        (fun w =>
          let res := (levelStep (A, s))^[r' + 1] (false, true, tasks, w)
          res.1 = true ∧ res.2.1 = true) ↔
      ValidTasks A s tasks) := by
  intro r'
  induction r' with
  | zero =>
    intro pad tasks htwf hpot hle
    have hlen_nd : (buildRPNNodes (pureToRPN s)).length = s.size := (buildRPNNodes_pure_spec s).1
    set nodes := buildRPNNodes (pureToRPN s)
    set tail := (s.size * A.1) * (s.size * A.1 + 1) + 1 + 0 * pairsPerLevel s.size A.1 + pad
    have hm : 1 * pairsPerLevel s.size A.1 + pad = s.size + (s.size * A.1 + (s.size + tail)) := by
      dsimp only [pairsPerLevel, tail]; ring
    rw [hm]
    have hstep_rw : ∀ w : List Bool,
        (let res := (levelStep (A, s))^[1] (false, true, tasks, w)
         res.1 = true ∧ res.2.1 = true) ↔
        (let altBits := extractEx s.size w
         let rem1 := w.drop (2 * s.size)
         let guesses := decodeStates s.size A.1 (extractEx (s.size * A.1) rem1)
         let rem2 := rem1.drop (2 * (s.size * A.1))
         let mRes := matchAllTasks A (pevalTable nodes altBits) tasks guesses
         if altConsistent nodes altBits && (guesses.all fun q => decide (q < A.1)) && mRes.1 then
           let uIdx := boundedBinaryValue s.size (extractAll s.size rem2)
           let rem3 := rem2.drop (2 * s.size)
           if decide (uIdx < mRes.2.length) then
             let tok := (nodes.getD (mRes.2.getD uIdx (0, (0, 0))).1 (0, (0, 0))).1
             let st1 := (savitchStep s.size A.1)^[s.size * A.1]
               (false, true, filterStarTasks nodes mRes.2 tok, rem3)
             let st2 := levelZeroPhase A st1
             st2.1 = true ∧ st2.2.1 = true
           else True
         else False) := by
      intro w
      rw [Function.iterate_one]
      simp only [levelStep_eq, levelMatchPhase_eq]
      rw [hlen_nd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hc hu
      · simp only [levelSavitchPhase_eq]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [levelSavitchPhase_eq, levelZeroPhase_eq]; simp only [↓reduceIte, and_self]
      · simp only [levelSavitchPhase_eq, levelZeroPhase_eq]
        simp only [↓reduceIte, Bool.false_eq_true, and_false]
    rw [alternation_congr_of_length (fun w _ => hstep_rw w),
      alternation_ex_block (P := fun altBits rem1 =>
        let guesses := decodeStates s.size A.1 (extractEx (s.size * A.1) rem1)
        let rem2 := rem1.drop (2 * (s.size * A.1))
        let mRes := matchAllTasks A (pevalTable nodes altBits) tasks guesses
        if altConsistent nodes altBits && (guesses.all fun q => decide (q < A.1)) && mRes.1 then
          let uIdx := boundedBinaryValue s.size (extractAll s.size rem2)
          let rem3 := rem2.drop (2 * s.size)
          if decide (uIdx < mRes.2.length) then
            let tok := (nodes.getD (mRes.2.getD uIdx (0, (0, 0))).1 (0, (0, 0))).1
            let st1 := (savitchStep s.size A.1)^[s.size * A.1]
              (false, true, filterStarTasks nodes mRes.2 tok, rem3)
            let st2 := levelZeroPhase A st1
            st2.1 = true ∧ st2.2.1 = true
          else True
        else False)]
    have hmid : ∀ altBits : List Bool, altBits.length = s.size →
        ((Alternation true (List.replicate (2 * (s.size * A.1 + (s.size + tail))) 1) fun rem1 =>
          let guesses := decodeStates s.size A.1 (extractEx (s.size * A.1) rem1)
          let rem2 := rem1.drop (2 * (s.size * A.1))
          let mRes := matchAllTasks A (pevalTable nodes altBits) tasks guesses
          if altConsistent nodes altBits && (guesses.all fun q => decide (q < A.1)) && mRes.1 then
            let uIdx := boundedBinaryValue s.size (extractAll s.size rem2)
            let rem3 := rem2.drop (2 * s.size)
            if decide (uIdx < mRes.2.length) then
              let tok := (nodes.getD (mRes.2.getD uIdx (0, (0, 0))).1 (0, (0, 0))).1
              let st1 := (savitchStep s.size A.1)^[s.size * A.1]
                (false, true, filterStarTasks nodes mRes.2 tok, rem3)
              let st2 := levelZeroPhase A st1
              st2.1 = true ∧ st2.2.1 = true
            else True
          else False) ↔
        ∃ guesses : List ℕ, guesses.length = s.size ∧
          altConsistent nodes altBits = true ∧
          (∀ q ∈ guesses, q < A.1) ∧
          (matchAllTasks A (pevalTable nodes altBits) tasks guesses).1 = true ∧
          ∀ st ∈ (matchAllTasks A (pevalTable nodes altBits) tasks guesses).2,
            StarChainValid A s (filterStarTasks nodes
              (matchAllTasks A (pevalTable nodes altBits) tasks guesses).2
              (nodes.getD st.1 (0, (0, 0))).1)) := by
      intro altBits _
      rw [alternation_ex_block (P := fun gBits rem2 =>
        let guesses := decodeStates s.size A.1 gBits
        let mRes := matchAllTasks A (pevalTable nodes altBits) tasks guesses
        if altConsistent nodes altBits && (guesses.all fun q => decide (q < A.1)) && mRes.1 then
          let uIdx := boundedBinaryValue s.size (extractAll s.size rem2)
          let rem3 := rem2.drop (2 * s.size)
          if decide (uIdx < mRes.2.length) then
            let tok := (nodes.getD (mRes.2.getD uIdx (0, (0, 0))).1 (0, (0, 0))).1
            let st1 := (savitchStep s.size A.1)^[s.size * A.1]
              (false, true, filterStarTasks nodes mRes.2 tok, rem3)
            let st2 := levelZeroPhase A st1
            st2.1 = true ∧ st2.2.1 = true
          else True
        else False)]
      have hcond_iff : ∀ gBits : List Bool, gBits.length = s.size * A.1 →
          ((Alternation true (List.replicate (2 * (s.size + tail)) 1) fun rem2 =>
            let guesses := decodeStates s.size A.1 gBits
            let mRes := matchAllTasks A (pevalTable nodes altBits) tasks guesses
            if altConsistent nodes altBits && (guesses.all fun q => decide (q < A.1)) && mRes.1 then
              let uIdx := boundedBinaryValue s.size (extractAll s.size rem2)
              let rem3 := rem2.drop (2 * s.size)
              if decide (uIdx < mRes.2.length) then
                let tok := (nodes.getD (mRes.2.getD uIdx (0, (0, 0))).1 (0, (0, 0))).1
                let st1 := (savitchStep s.size A.1)^[s.size * A.1]
                  (false, true, filterStarTasks nodes mRes.2 tok, rem3)
                let st2 := levelZeroPhase A st1
                st2.1 = true ∧ st2.2.1 = true
              else True
            else False) ↔
          (altConsistent nodes altBits = true ∧
           (∀ q ∈ decodeStates s.size A.1 gBits, q < A.1) ∧
           (matchAllTasks A (pevalTable nodes altBits) tasks
             (decodeStates s.size A.1 gBits)).1 = true ∧
           ∀ st ∈ (matchAllTasks A (pevalTable nodes altBits) tasks
             (decodeStates s.size A.1 gBits)).2,
             StarChainValid A s (filterStarTasks nodes
               (matchAllTasks A (pevalTable nodes altBits) tasks
                 (decodeStates s.size A.1 gBits)).2
               (nodes.getD st.1 (0, (0, 0))).1))) := by
        intro gBits _
        dsimp only
        set guesses := decodeStates s.size A.1 gBits
        have hglen : guesses.length = s.size := by
          simp [guesses, decodeStates_eq_map, length_listRows]
        set mRes := matchAllTasks A (pevalTable nodes altBits) tasks guesses
        cases hc : (altConsistent nodes altBits &&
            (guesses.all fun q => decide (q < A.1)) && mRes.1)
        · simp only [Bool.false_eq_true, ↓reduceIte, alternation_const, false_iff]
          intro ⟨h1, h2, h3, _⟩
          have htr : (altConsistent nodes altBits &&
              (guesses.all fun q => decide (q < A.1)) && mRes.1) = true := by
            simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
            exact ⟨⟨h1, h2⟩, h3⟩
          rw [hc] at htr; cases htr
        · simp only [↓reduceIte]
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
          -- Since `taskPotential s tasks ≤ 1`, `mRes.2` MUST be empty!
          have hempty : mRes.2 = [] := by
            by_contra hne
            obtain ⟨st, hst⟩ := List.exists_mem_of_ne_nil mRes.2 hne
            obtain ⟨_, hfpot⟩ := filterStarTasks_wf_and_potential hA s htwf (by omega) hc.1.2
              hc.2 hst
            set tok := (nodes.getD st.1 (0, (0, 0))).1
            have hmem_f : ((nodes.getD st.1 (0, (0, 0))).2.1, st.2.1, st.2.2) ∈
                filterStarTasks nodes mRes.2 tok := by
              simp only [filterStarTasks_eq_map, List.mem_map, List.mem_filter]
              exact ⟨st, ⟨hst, beq_self_eq_true _⟩, rfl⟩
            have hpos := List.length_pos_of_mem hmem_f
            have hle_pot := length_le_taskPotential s (filterStarTasks nodes mRes.2 tok)
            have hfpot' : taskPotential s (filterStarTasks nodes mRes.2 tok) <
                taskPotential s tasks := hfpot
            omega
          simp only [hempty, List.length_nil, Nat.not_lt_zero, decide_false, Bool.false_eq_true,
            ↓reduceIte, alternation_const, List.not_mem_nil, false_implies, implies_true,
            hc.1.1, hc.2, and_self, true_and]
          exact ⟨fun _ => ⟨hc.1.2, trivial⟩, fun _ => trivial⟩
      constructor
      · rintro ⟨gBits, hgl, hg⟩
        obtain ⟨h1, h2, h3, h4⟩ := (hcond_iff gBits hgl).mp hg
        exact ⟨decodeStates s.size A.1 gBits, by simp [decodeStates_eq_map, length_listRows],
          h1, h2, h3, h4⟩
      · rintro ⟨guesses, hglen, h1, h2, h3, h4⟩
        obtain ⟨gBits, hgl, hdec⟩ := decodeStates_surj hglen h2
        refine ⟨gBits, hgl, (hcond_iff gBits hgl).mpr ?_⟩
        rw [hdec]; exact ⟨h1, h2, h3, h4⟩
    have hvm := validTasks_iff_match hA s htwf (by omega)
    dsimp only at hvm
    rw [hvm]
    constructor
    · rintro ⟨altBits, halt_len, halt⟩
      obtain ⟨guesses, hglen, h1, h2, h3, h4⟩ := (hmid altBits halt_len).mp halt
      exact ⟨altBits, guesses, halt_len, h1, hglen, h2, h3, h4⟩
    · rintro ⟨altBits, guesses, halt_len, h1, hglen, h2, h3, h4⟩
      exact ⟨altBits, halt_len, (hmid altBits halt_len).mpr ⟨guesses, hglen, h1, h2, h3, h4⟩⟩
  | succ r'' ih =>
    intro pad tasks htwf hpot hle
    have hlen_nd : (buildRPNNodes (pureToRPN s)).length = s.size := (buildRPNNodes_pure_spec s).1
    set nodes := buildRPNNodes (pureToRPN s)
    set tail := (s.size * A.1) * (s.size * A.1 + 1) + 1 +
      (r'' + 1) * pairsPerLevel s.size A.1 + pad
    have hm : (r'' + 1 + 1) * pairsPerLevel s.size A.1 + pad =
        s.size + (s.size * A.1 + (s.size + tail)) := by
      dsimp only [pairsPerLevel, tail]; ring
    rw [hm]
    have hstep_rw : ∀ w : List Bool,
        (let res := (levelStep (A, s))^[r'' + 1 + 1] (false, true, tasks, w)
         res.1 = true ∧ res.2.1 = true) ↔
        (let altBits := extractEx s.size w
         let rem1 := w.drop (2 * s.size)
         let guesses := decodeStates s.size A.1 (extractEx (s.size * A.1) rem1)
         let rem2 := rem1.drop (2 * (s.size * A.1))
         let mRes := matchAllTasks A (pevalTable nodes altBits) tasks guesses
         if altConsistent nodes altBits && (guesses.all fun q => decide (q < A.1)) && mRes.1 then
           let uIdx := boundedBinaryValue s.size (extractAll s.size rem2)
           let rem3 := rem2.drop (2 * s.size)
           if decide (uIdx < mRes.2.length) then
             let tok := (nodes.getD (mRes.2.getD uIdx (0, (0, 0))).1 (0, (0, 0))).1
             let st1 := (savitchStep s.size A.1)^[s.size * A.1]
               (false, true, filterStarTasks nodes mRes.2 tok, rem3)
             let st2 := levelZeroPhase A st1
             let res := (levelStep (A, s))^[r'' + 1] st2
             res.1 = true ∧ res.2.1 = true
           else True
         else False) := by
      intro w
      rw [Function.iterate_succ_apply]
      simp only [levelStep_eq, levelMatchPhase_eq]
      rw [hlen_nd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hc hu
      · simp only [levelSavitchPhase_eq]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [levelSavitchPhase_eq, levelZeroPhase_eq]
        simp only [↓reduceIte, iterate_levelStep_done, and_self]
      · simp only [levelSavitchPhase_eq, levelZeroPhase_eq]
        simp only [↓reduceIte, iterate_levelStep_done, Bool.false_eq_true, and_false]
    rw [alternation_congr_of_length (fun w _ => hstep_rw w),
      alternation_ex_block (P := fun altBits rem1 =>
        let guesses := decodeStates s.size A.1 (extractEx (s.size * A.1) rem1)
        let rem2 := rem1.drop (2 * (s.size * A.1))
        let mRes := matchAllTasks A (pevalTable nodes altBits) tasks guesses
        if altConsistent nodes altBits && (guesses.all fun q => decide (q < A.1)) && mRes.1 then
          let uIdx := boundedBinaryValue s.size (extractAll s.size rem2)
          let rem3 := rem2.drop (2 * s.size)
          if decide (uIdx < mRes.2.length) then
            let tok := (nodes.getD (mRes.2.getD uIdx (0, (0, 0))).1 (0, (0, 0))).1
            let st1 := (savitchStep s.size A.1)^[s.size * A.1]
              (false, true, filterStarTasks nodes mRes.2 tok, rem3)
            let st2 := levelZeroPhase A st1
            let res := (levelStep (A, s))^[r'' + 1] st2
            res.1 = true ∧ res.2.1 = true
          else True
        else False)]
    have hsav := savitch_alternation_iff hA s (r'' + 1) pad
      (fun ts htw hpt => ih pad ts htw hpt (by omega)) (s.size * A.1)
    have hmid : ∀ altBits : List Bool, altBits.length = s.size →
        ((Alternation true (List.replicate (2 * (s.size * A.1 + (s.size + tail))) 1) fun rem1 =>
          let guesses := decodeStates s.size A.1 (extractEx (s.size * A.1) rem1)
          let rem2 := rem1.drop (2 * (s.size * A.1))
          let mRes := matchAllTasks A (pevalTable nodes altBits) tasks guesses
          if altConsistent nodes altBits && (guesses.all fun q => decide (q < A.1)) && mRes.1 then
            let uIdx := boundedBinaryValue s.size (extractAll s.size rem2)
            let rem3 := rem2.drop (2 * s.size)
            if decide (uIdx < mRes.2.length) then
              let tok := (nodes.getD (mRes.2.getD uIdx (0, (0, 0))).1 (0, (0, 0))).1
              let st1 := (savitchStep s.size A.1)^[s.size * A.1]
                (false, true, filterStarTasks nodes mRes.2 tok, rem3)
              let st2 := levelZeroPhase A st1
              let res := (levelStep (A, s))^[r'' + 1] st2
              res.1 = true ∧ res.2.1 = true
            else True
          else False) ↔
        ∃ guesses : List ℕ, guesses.length = s.size ∧
          altConsistent nodes altBits = true ∧
          (∀ q ∈ guesses, q < A.1) ∧
          (matchAllTasks A (pevalTable nodes altBits) tasks guesses).1 = true ∧
          ∀ st ∈ (matchAllTasks A (pevalTable nodes altBits) tasks guesses).2,
            StarChainValid A s (filterStarTasks nodes
              (matchAllTasks A (pevalTable nodes altBits) tasks guesses).2
              (nodes.getD st.1 (0, (0, 0))).1)) := by
      intro altBits _
      rw [alternation_ex_block (P := fun gBits rem2 =>
        let guesses := decodeStates s.size A.1 gBits
        let mRes := matchAllTasks A (pevalTable nodes altBits) tasks guesses
        if altConsistent nodes altBits && (guesses.all fun q => decide (q < A.1)) && mRes.1 then
          let uIdx := boundedBinaryValue s.size (extractAll s.size rem2)
          let rem3 := rem2.drop (2 * s.size)
          if decide (uIdx < mRes.2.length) then
            let tok := (nodes.getD (mRes.2.getD uIdx (0, (0, 0))).1 (0, (0, 0))).1
            let st1 := (savitchStep s.size A.1)^[s.size * A.1]
              (false, true, filterStarTasks nodes mRes.2 tok, rem3)
            let st2 := levelZeroPhase A st1
            let res := (levelStep (A, s))^[r'' + 1] st2
            res.1 = true ∧ res.2.1 = true
          else True
        else False)]
      have hcond_iff : ∀ gBits : List Bool, gBits.length = s.size * A.1 →
          ((Alternation true (List.replicate (2 * (s.size + tail)) 1) fun rem2 =>
            let guesses := decodeStates s.size A.1 gBits
            let mRes := matchAllTasks A (pevalTable nodes altBits) tasks guesses
            if altConsistent nodes altBits && (guesses.all fun q => decide (q < A.1)) && mRes.1 then
              let uIdx := boundedBinaryValue s.size (extractAll s.size rem2)
              let rem3 := rem2.drop (2 * s.size)
              if decide (uIdx < mRes.2.length) then
                let tok := (nodes.getD (mRes.2.getD uIdx (0, (0, 0))).1 (0, (0, 0))).1
                let st1 := (savitchStep s.size A.1)^[s.size * A.1]
                  (false, true, filterStarTasks nodes mRes.2 tok, rem3)
                let st2 := levelZeroPhase A st1
                let res := (levelStep (A, s))^[r'' + 1] st2
                res.1 = true ∧ res.2.1 = true
              else True
            else False) ↔
          (altConsistent nodes altBits = true ∧
           (∀ q ∈ decodeStates s.size A.1 gBits, q < A.1) ∧
           (matchAllTasks A (pevalTable nodes altBits) tasks
             (decodeStates s.size A.1 gBits)).1 = true ∧
           ∀ st ∈ (matchAllTasks A (pevalTable nodes altBits) tasks
             (decodeStates s.size A.1 gBits)).2,
             StarChainValid A s (filterStarTasks nodes
               (matchAllTasks A (pevalTable nodes altBits) tasks
                 (decodeStates s.size A.1 gBits)).2
               (nodes.getD st.1 (0, (0, 0))).1))) := by
        intro gBits _
        dsimp only
        set guesses := decodeStates s.size A.1 gBits
        have hglen : guesses.length = s.size := by
          simp [guesses, decodeStates_eq_map, length_listRows]
        set mRes := matchAllTasks A (pevalTable nodes altBits) tasks guesses
        cases hc : (altConsistent nodes altBits &&
            (guesses.all fun q => decide (q < A.1)) && mRes.1)
        · simp only [Bool.false_eq_true, ↓reduceIte, alternation_const, false_iff]
          intro ⟨h1, h2, h3, _⟩
          have htr : (altConsistent nodes altBits &&
              (guesses.all fun q => decide (q < A.1)) && mRes.1) = true := by
            simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
            exact ⟨⟨h1, h2⟩, h3⟩
          rw [hc] at htr; cases htr
        · simp only [↓reduceIte]
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
          rw [alternation_all_block (P := fun uBits rem3 =>
            let uIdx := boundedBinaryValue s.size uBits
            if decide (uIdx < mRes.2.length) then
              let tok := (nodes.getD (mRes.2.getD uIdx (0, (0, 0))).1 (0, (0, 0))).1
              let st1 := (savitchStep s.size A.1)^[s.size * A.1]
                (false, true, filterStarTasks nodes mRes.2 tok, rem3)
              let st2 := levelZeroPhase A st1
              let res := (levelStep (A, s))^[r'' + 1] st2
              res.1 = true ∧ res.2.1 = true
            else True)]
          have hm2_len : mRes.2.length ≤ s.size := by
            have hspec := (matchAllTasks_spec hA s altBits tasks guesses htwf
              (by omega) hc.1.2).2 hc.2
            have hlp := length_le_taskPotential s mRes.2
            have h1 : taskPotential s mRes.2 ≤ taskPotential s tasks := hspec.2.1
            omega
          have hu_iff : ∀ u : ℕ, (hu : u < mRes.2.length) →
              let tok := (nodes.getD (mRes.2.getD u (0, (0, 0))).1 (0, (0, 0))).1
              (Alternation true (List.replicate (2 * tail) 1) (fun rem3 =>
                let st1 := (savitchStep s.size A.1)^[s.size * A.1]
                  (false, true, filterStarTasks nodes mRes.2 tok, rem3)
                let st2 := levelZeroPhase A st1
                let res := (levelStep (A, s))^[r'' + 1] st2
                res.1 = true ∧ res.2.1 = true) ↔
              StarChainValid A s (filterStarTasks nodes mRes.2 tok)) := by
            intro u hu tok
            have hget : mRes.2.getD u (0, (0, 0)) = mRes.2[u]'hu := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
            have hst_mem : mRes.2.getD u (0, (0, 0)) ∈ mRes.2 := by
              rw [hget]; exact List.getElem_mem hu
            obtain ⟨hfwf, hfpot⟩ := filterStarTasks_wf_and_potential hA s htwf (by omega)
              hc.1.2 hc.2 hst_mem
            have hfpot' : taskPotential s (filterStarTasks nodes mRes.2 tok) <
                taskPotential s tasks := hfpot
            have hflen : (filterStarTasks nodes mRes.2 tok).length ≤ s.size :=
              (length_le_taskPotential s _).trans (by omega)
            have hpow : A.1 ^ (filterStarTasks nodes mRes.2 tok).length ≤ 2 ^ (s.size * A.1) := by
              calc A.1 ^ (filterStarTasks nodes mRes.2 tok).length
                  ≤ (2 ^ A.1) ^ (filterStarTasks nodes mRes.2 tok).length :=
                    Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) _
                _ = 2 ^ (A.1 * (filterStarTasks nodes mRes.2 tok).length) :=
                    (Nat.pow_mul 2 A.1 _).symm
                _ ≤ 2 ^ (A.1 * s.size) :=
                    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left A.1 hflen)
                _ = 2 ^ (s.size * A.1) := by rw [Nat.mul_comm]
            exact (hsav _ hfwf (by omega) hflen).trans (starReach_iff_starChainValid hfwf hpow)
          simp only [hc.1.1, hc.2, true_and]
          constructor
          · intro hall
            refine ⟨hc.1.2, fun st hst => ?_⟩
            obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hst
            have hu_lt_pow : u < 2 ^ s.size := lt_trans (lt_of_lt_of_le hu hm2_len)
              Nat.lt_two_pow_self
            have hstep := hall (binaryWord s.size u) (length_binaryWord hu_lt_pow)
            have hval : boundedBinaryValue s.size (binaryWord s.size u) = u := by
              rw [boundedBinaryValue_eq, binaryValue_binaryWord]
              exact Nat.min_eq_right (le_of_lt (lt_of_lt_of_le hu hm2_len))
            simp only [hval, decide_eq_true hu, ↓reduceIte] at hstep
            have hres := (hu_iff u hu).mp hstep
            have hget : mRes.2.getD u (0, (0, 0)) = mRes.2[u]'hu := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
            rw [hget] at hres
            exact hres
          · intro ⟨_, hall⟩ uBits _
            set u := boundedBinaryValue s.size uBits
            by_cases hu : u < mRes.2.length
            · simp only [decide_eq_true hu, ↓reduceIte]
              have hget : mRes.2.getD u (0, (0, 0)) = mRes.2[u]'hu := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
              refine (hu_iff u hu).mpr ?_
              rw [hget]
              exact hall _ (List.getElem_mem hu)
            · simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte, alternation_const]
      constructor
      · rintro ⟨gBits, hgl, hg⟩
        obtain ⟨h1, h2, h3, h4⟩ := (hcond_iff gBits hgl).mp hg
        exact ⟨decodeStates s.size A.1 gBits, by simp [decodeStates_eq_map, length_listRows],
          h1, h2, h3, h4⟩
      · rintro ⟨guesses, hglen, h1, h2, h3, h4⟩
        obtain ⟨gBits, hgl, hdec⟩ := decodeStates_surj hglen h2
        refine ⟨gBits, hgl, (hcond_iff gBits hgl).mpr ?_⟩
        rw [hdec]; exact ⟨h1, h2, h3, h4⟩
    have hvm := validTasks_iff_match hA s htwf (by omega)
    dsimp only at hvm
    rw [hvm]
    constructor
    · rintro ⟨altBits, halt_len, halt⟩
      obtain ⟨guesses, hglen, h1, h2, h3, h4⟩ := (hmid altBits halt_len).mp halt
      exact ⟨altBits, guesses, halt_len, h1, hglen, h2, h3, h4⟩
    · rintro ⟨altBits, guesses, halt_len, h1, hglen, h2, h3, h4⟩
      exact ⟨altBits, halt_len, (hmid altBits halt_len).mpr ⟨guesses, hglen, h1, h2, h3, h4⟩⟩

private theorem pspaceVerifier_isGameVerifier :
    IsGameVerifier encPureRegInstance (Polynomial.C 20 * (Polynomial.X + 1) ^ 5)
      pspaceVerifier pureRegInterNonempty := by
  intro ⟨s, α⟩
  set A := thompsonNFA (regexToRPN α)
  set L := (encPureRegInstance (s, α)).length
  have hA_wf := nfaWF_thompsonNFA α
  have hlen_nd : (buildRPNNodes (pureToRPN s)).length = s.size := (buildRPNNodes_pure_spec s).1
  have hpos := PureSRegex.size_pos s
  have hs_le : s.size ≤ L := by
    have h1 := length_le_encPair_left encPureSRegex encRegularExpression (s, α)
    have h2 := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) (pureToRPN s)
    rw [length_pureToRPN] at h2
    change (encList encNat (pureToRPN s)).length ≤ L at h1
    omega
  have hA_le : A.1 ≤ 2 * L := by
    have h1 := length_le_encPair_right encPureSRegex encRegularExpression (s, α)
    have h2 := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) (regexToRPN α)
    have h3 : A.1 ≤ 2 * regexSize α := (thompsonNFA_spec α).1
    rw [length_regexToRPN] at h2
    change (encList encNat (regexToRPN α)).length ≤ L at h1
    omega
  have heval : (Polynomial.C 20 * (Polynomial.X + 1) ^ 5 : Polynomial ℕ).eval L =
      20 * (L + 1) ^ 5 := by
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
  have hbound : s.size * pairsPerLevel s.size A.1 ≤ 20 * (L + 1) ^ 5 := by
    have hSn : s.size * A.1 ≤ 2 * L ^ 2 := by nlinarith
    have hSn2 : (s.size * A.1) * (s.size * A.1 + 1) ≤ (2 * L ^ 2) * (2 * L ^ 2 + 1) :=
      Nat.mul_le_mul hSn (by omega)
    have h4 : (L + 1) ^ 4 = L ^ 4 + 4 * L ^ 3 + 6 * L ^ 2 + 4 * L + 1 := by ring
    have hppl : pairsPerLevel s.size A.1 ≤ 11 * (L + 1) ^ 4 := by
      unfold pairsPerLevel
      have hsq : (2 * L ^ 2) * (2 * L ^ 2 + 1) = 4 * L ^ 4 + 2 * L ^ 2 := by ring
      omega
    have hmul : s.size * pairsPerLevel s.size A.1 ≤ L * (11 * (L + 1) ^ 4) :=
      Nat.mul_le_mul hs_le hppl
    have h5 : (L + 1) ^ 5 = (L + 1) * (L + 1) ^ 4 := by ring
    nlinarith [pow_nonneg (Nat.zero_le (L + 1)) 4]
  set pad := 20 * (L + 1) ^ 5 - s.size * pairsPerLevel s.size A.1
  have hrounds : (Polynomial.C 20 * (Polynomial.X + 1) ^ 5 : Polynomial ℕ).eval L =
      (s.size - 1 + 1) * pairsPerLevel s.size A.1 + pad := by
    rw [heval, Nat.sub_add_cancel hpos]; omega
  have hroot : ValidTasks A s [(s.size - 1, A.2.1.1, A.2.1.2)] ↔
      (s, α) ∈ pureRegInterNonempty := validTasks_root_iff s α
  rw [← hroot, hrounds]
  have htwf : TaskWF A s [(s.size - 1, A.2.1.1, A.2.1.2)] := by
    intro t ht
    rw [List.mem_singleton] at ht; subst ht
    exact ⟨by omega, hA_wf.2.1, hA_wf.2.2.1⟩
  have hpot : taskPotential s [(s.size - 1, A.2.1.1, A.2.1.2)] ≤ s.size - 1 + 1 := by
    simp only [taskPotential_eq_sum, List.map_singleton, List.sum_singleton,
      List.getD_eq_getElem?_getD, pureSubexprs_last, Option.getD_some]
    omega
  have hmain := level_alternation_iff hA_wf s (s.size - 1) pad
    [(s.size - 1, A.2.1.1, A.2.1.2)] htwf hpot (by omega)
  refine hmain.symm.trans (alternation_congr_of_length fun w _ => ?_)
  simp only [pspaceVerifier_eq, hlen_nd, Nat.sub_add_cancel hpos, Bool.and_eq_true]
  rfl

end GameEquivalence

/-! ### Theorem `lemma:inPSPACE` (`main.tex:830-832`) -/

/-- **Theorem `lemma:inPSPACE` (non-emptiness form)**: given a pure synchronized regular
expression `s` and a regular expression `α`, deciding whether `L(s) ∩ L(α) ≠ ∅` lies in
`PSPACE`. -/
theorem pureRegInterNonempty_mem_PSPACE :
    pureRegInterNonempty ∈ PSPACE encPureRegInstance :=
  pspaceVerifier_isGameVerifier.mem_PSPACE computableInPolyTime_pspaceVerifier

/-- **Theorem `lemma:inPSPACE` (`main.tex:830-832`)**: given a pure synchronized regular
expression `s` and a regular expression `α`, deciding whether `L(s) ∩ L(α) = ∅` lies in
`PSPACE`. -/
theorem pureRegInterEmpty_mem_PSPACE :
    pureRegInterEmpty ∈ PSPACE encPureRegInstance := by
  rw [pureRegInterEmpty_eq_compl]
  exact compl_mem_PSPACE pureRegInterNonempty_mem_PSPACE

end Papers.arxiv_2608_18007

end
