module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zena M. Ariola, Paul Downen, Hugo Herbelin,
   "Proving and Computing: The Infinite Pigeonhole Principle and Countable Choice",
   arXiv:2603.04006, https://arxiv.org/abs/2603.04006, DOI: https://doi.org/10.4204/EPTCS.441.1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Stream.Defs
public import Papers.arxiv_2603_04006.ControlMachine
public import Papers.arxiv_2603_04006.ControlSoundness

import Mathlib.Data.Stream.Init
import Mathlib.Tactic.Linarith

/-!
# Universal Operational Soundness of Figure 4 (`infinite_bool_coiter`)

Universal termination, soundness, and asymmetric consecutive-run characterization for Figure 4
(`infinite_bool_coiter`, Section 5.1, `main.tex:1362-1407`) of Zena M. Ariola, Paul Downen, and
Hugo Herbelin, *"Proving and Computing: The Infinite Pigeonhole Principle and Countable Choice"*
(`arXiv:2603.04006`).

## Main definitions

- `firstCoiterPrefixAux`, `firstCoiterPrefix`: pure asymmetric specification computing either the
  first `n` occurrences of `bs.head` or the first consecutive run of `n` occurrences of `!bs.head`.

## Main results

- `firstCoiterPrefix_spec`: `firstCoiterPrefix bs n` has length `n`, is strictly increasing, and
  either points exclusively to `bs.head` or forms a consecutive run pointing to `!bs.head`.
- `infiniteBoolCoiter_eval_take` and `infiniteBoolCoiter_sound`: universal termination and
  soundness of Figure 4 (`infiniteBoolCoiterExpr`) for every `bs : Stream' Bool` and `n : ℕ`.
-/

public section

namespace Papers.arxiv_2603_04006

/-! ### Pure Asymmetric Specification `firstCoiterPrefix` -/

/-- Auxiliary scanner for `firstCoiterPrefix`: accumulates `acc₀` (occurrences of `bs.head`) and
`run₁` (current consecutive run of `!bs.head`, reset to `[]` whenever `bs.head` is seen). -/
def firstCoiterPrefixAux (bs : Stream' Bool) (n d : ℕ) (acc₀ run₁ : List ℕ) : List ℕ :=
  if acc₀.length ≥ n then acc₀
  else if run₁.length ≥ n then run₁
  else if bs.get d == bs.head then
    firstCoiterPrefixAux bs n (d + 1) (acc₀ ++ [d]) []
  else
    firstCoiterPrefixAux bs n (d + 1) acc₀ (run₁ ++ [d])
termination_by (n - acc₀.length) * (n + 1) + (n - run₁.length)
decreasing_by
  · simp only [List.length_append, List.length_singleton, List.length_nil, Nat.sub_zero]
    have h1 : n - (acc₀.length + 1) + 1 = n - acc₀.length := by omega
    nlinarith
  · simp only [List.length_append, List.length_singleton]
    omega

/-- Pure specification of Figure 4 (`infinite_bool_coiter`): returns either the first `n`
occurrences of `bs.head`, or the first consecutive `n`-run of `!bs.head`, whichever completes
first. -/
def firstCoiterPrefix (bs : Stream' Bool) (n : ℕ) : List ℕ :=
  firstCoiterPrefixAux bs n 0 [] []

private def firstCoiterSpec (bs : Stream' Bool) (n : ℕ) (L : List ℕ) : Prop :=
  L.length = n ∧
  (∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → L[i] < L[j]) ∧
  ((∀ x ∈ L, bs.get x = bs.head) ∨
    ((∀ x ∈ L, bs.get x = !bs.head) ∧
      ∀ i, (hi : i + 1 < L.length) → L[i + 1] = L[i] + 1))

private theorem firstCoiterPrefixAux_spec_ind (bs : Stream' Bool) (n : ℕ) :
    ∀ (m d : ℕ) (acc₀ run₁ : List ℕ),
      (n - acc₀.length) * (n + 1) + (n - run₁.length) ≤ m →
      acc₀.length ≤ n → run₁.length ≤ n →
      (∀ i j, (hi : i < acc₀.length) → (hj : j < acc₀.length) → i < j → acc₀[i] < acc₀[j]) →
      (∀ i, (hi : i < run₁.length) → run₁[i] + run₁.length = d + i) →
      (∀ x ∈ acc₀, x < d ∧ bs.get x = bs.head) →
      (∀ x ∈ run₁, x < d ∧ bs.get x = !bs.head) →
      firstCoiterSpec bs n (firstCoiterPrefixAux bs n d acc₀ run₁) := by
  intro m
  induction m with
  | zero =>
    intro d acc₀ run₁ hm hlen₀ hlen₁ hmono₀ _ hmem₀ _
    have hge : acc₀.length ≥ n := by
      have : (n - acc₀.length) * (n + 1) = 0 := by omega
      have hpos : 0 < n + 1 := Nat.succ_pos n
      have h0 : n - acc₀.length = 0 := (Nat.mul_eq_zero.mp this).resolve_right (by omega)
      omega
    rw [firstCoiterPrefixAux]
    simp only [hge, ↓reduceIte]
    exact ⟨by omega, hmono₀, Or.inl fun x hx ↦ (hmem₀ x hx).2⟩
  | succ m ih =>
    intro d acc₀ run₁ hm hlen₀ hlen₁ hmono₀ hrun₁ hmem₀ hmem₁
    rw [firstCoiterPrefixAux]
    split_ifs with h0 h1 hcol
    · exact ⟨by omega, hmono₀, Or.inl fun x hx ↦ (hmem₀ x hx).2⟩
    · refine ⟨by omega, fun i j hi hj hij ↦ ?_, Or.inr ⟨fun x hx ↦ (hmem₁ x hx).2, fun i hi ↦ ?_⟩⟩
      · have hi' := hrun₁ i hi
        have hj' := hrun₁ j hj
        omega
      · have hi1 := hrun₁ i (by omega)
        have hi2 := hrun₁ (i + 1) hi
        omega
    · have hbd : bs.get d = bs.head := by simpa using hcol
      have hm' : (n - (acc₀ ++ [d]).length) * (n + 1) + (n - ([] : List ℕ).length) ≤ m := by
        simp only [List.length_append, List.length_singleton, List.length_nil, Nat.sub_zero]
        have h1' : n - (acc₀.length + 1) + 1 = n - acc₀.length := by omega
        have h2' : 1 ≤ n - run₁.length := by omega
        nlinarith
      apply ih (d + 1) (acc₀ ++ [d]) [] hm' (by simp; omega) (Nat.zero_le n)
      · intro i j hi hj hij
        simp only [List.length_append, List.length_singleton] at hi hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjl | rfl
        · have hil : i < acc₀.length := by omega
          rw [List.getElem_append_left hil, List.getElem_append_left hjl]
          exact hmono₀ i j hil hjl hij
        · have hil : i < acc₀.length := by omega
          rw [List.getElem_append_left hil, List.getElem_append_right (Nat.le_refl _)]
          simpa using (hmem₀ acc₀[i] (List.getElem_mem hil)).1
      · intro i hi; simp at hi
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact ⟨Nat.lt_succ_of_lt (hmem₀ x hx).1, (hmem₀ x hx).2⟩
        · exact ⟨Nat.lt_succ_self _, hbd⟩
      · intro x hx; simp at hx
    · have hbd : bs.get d = !bs.head := by
        cases hb : bs.get d <;> cases h0' : bs.head <;> simp [hb, h0'] at hcol ⊢
      have hm' : (n - acc₀.length) * (n + 1) + (n - (run₁ ++ [d]).length) ≤ m := by
        simp only [List.length_append, List.length_singleton]
        omega
      apply ih (d + 1) acc₀ (run₁ ++ [d]) hm' hlen₀ (by simp; omega) hmono₀
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi ⊢
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | rfl
        · rw [List.getElem_append_left hil]
          have := hrun₁ i hil
          omega
        · rw [List.getElem_append_right (Nat.le_refl _)]
          simp; omega
      · intro x hx
        exact ⟨Nat.lt_succ_of_lt (hmem₀ x hx).1, (hmem₀ x hx).2⟩
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact ⟨Nat.lt_succ_of_lt (hmem₁ x hx).1, (hmem₁ x hx).2⟩
        · exact ⟨Nat.lt_succ_self _, hbd⟩

/-- Combinatorial soundness of `firstCoiterPrefix`: length `n`, strictly increasing, and either
all entries equal `bs.head` or all entries equal `!bs.head` and form a consecutive run. -/
theorem firstCoiterPrefix_spec (bs : Stream' Bool) (n : ℕ) :
    let L := firstCoiterPrefix bs n
    L.length = n ∧
    (∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → L[i] < L[j]) ∧
    ((∀ x ∈ L, bs.get x = bs.head) ∨
      ((∀ x ∈ L, bs.get x = !bs.head) ∧
        ∀ i, (hi : i + 1 < L.length) → L[i + 1] = L[i] + 1)) :=
  firstCoiterPrefixAux_spec_ind bs n (n * (n + 1) + n) 0 [] [] (by simp)
    (Nat.zero_le n) (Nat.zero_le n)
    (fun _ _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ h => by simp at h) (fun _ h => by simp at h)

/-! ### Universal Operational Soundness of Figure 4 (`infinite_bool_coiter`) -/

private def ibcInNextBody : CtrlExpr :=
  .letIn (.fst (.var 0)) <|
  .letIn (.snd (.var 1)) <|
    .ifThenElse (.boolEq (.bsHead (.var 0)) (.var 8))
      (.app (.var 3) (.pair (.succ (.var 1)) (.bsTail (.var 0))))
      (.pair (.succ (.var 1)) (.bsTail (.var 0)))

private def ibcOutNextBody : CtrlExpr :=
  .letIn (.fst (.var 0)) <|
  .letIn (.snd (.var 1)) <|
    .ifThenElse (.boolEq (.bsHead (.var 0)) (.var 4))
      (.pair (.succ (.var 1)) (.bsTail (.var 0)))
      (.callcc <|
        .app (.var 4) <|
          .coiter (.lam (.fst (.var 0))) (.lam ibcInNextBody)
            (.pair (.succ (.var 2)) (.bsTail (.var 1))))

private def ibcOutBase (b₀ : Bool) (vStart : CtrlVal) : CtrlVal :=
  .clos (.extend vStart (.extend (.bool b₀) .empty)) (.fst (.var 0))

private def ibcOutNext (b₀ : Bool) (vStart : CtrlVal) : CtrlVal :=
  .clos (.extend vStart (.extend (.bool b₀) .empty)) ibcOutNextBody

private def ibcOutStream (b₀ : Bool) (vStart : CtrlVal)
    (d : ℕ) (rest : Stream' Bool) : CtrlVal :=
  .stream (.nat d)
    (.extend (.pair (.nat d) (.bstream rest))
      (.extend (ibcOutNext b₀ vStart) (.extend (ibcOutBase b₀ vStart) .empty)))
    coiterTailExpr

private def ibcInStream (envC : CtrlEnv) (d : ℕ) (rest : Stream' Bool) : CtrlVal :=
  let vInBase := CtrlVal.clos envC (.fst (.var 0))
  let vInNext := CtrlVal.clos envC ibcInNextBody
  .stream (.nat d)
    (.extend (.pair (.nat d) (.bstream rest))
      (.extend vInNext (.extend vInBase .empty)))
    coiterTailExpr

private theorem ctrlSteps_ibcOut_init (b₀ : Bool) (vStart : CtrlVal)
    (d : ℕ) (rest : Stream' Bool) (k : CtrlKont) :
    CtrlSteps
      (.ret (.pair (.nat d) (.bstream rest))
        (.coiterInit (ibcOutBase b₀ vStart) (ibcOutNext b₀ vStart) k))
      (.ret (ibcOutStream b₀ vStart d rest) k) := by
  repeat first
    | exact Relation.ReflTransGen.refl
    | refine Relation.ReflTransGen.head rfl ?_

private theorem ctrlSteps_ibcOut_step_same (b₀ : Bool) (vStart : CtrlVal)
    (d : ℕ) (rest : Stream' Bool) (m : ℕ) (k : CtrlKont)
    (hhead : rest.head = b₀) :
    CtrlSteps
      (.ret (ibcOutStream b₀ vStart d rest) (.takeRest (m + 2) k))
      (.ret (ibcOutStream b₀ vStart (d + 1) rest.tail)
        (.takeRest (m + 1) (.consArg2 (.nat d) k))) := by
  let k1 : CtrlKont := .takeRest (m + 1) (.consArg2 (.nat d) k)
  let vSt := CtrlVal.pair (.nat d) (.bstream rest)
  let envBranch := CtrlEnv.extend (.bstream rest) (.extend (.nat d)
    (.extend vSt (.extend vStart (.extend (.bool b₀) .empty))))
  have h1 : CtrlSteps (.ret (ibcOutStream b₀ vStart d rest) (.takeRest (m + 2) k))
      (.ret (.bool (rest.head == b₀))
        (.ifBranch envBranch
          (.pair (.succ (.var 1)) (.bsTail (.var 0)))
          (.callcc <| .app (.var 4) <| .coiter (.lam (.fst (.var 0))) (.lam ibcInNextBody)
            (.pair (.succ (.var 2)) (.bsTail (.var 1))))
          (.coiterInit (ibcOutBase b₀ vStart) (ibcOutNext b₀ vStart) k1))) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  have hbeq : (rest.head == b₀) = true := by simp [hhead]
  rw [hbeq] at h1
  have h2 : CtrlSteps
      (.ret (.bool true)
        (.ifBranch envBranch
          (.pair (.succ (.var 1)) (.bsTail (.var 0)))
          (.callcc <| .app (.var 4) <| .coiter (.lam (.fst (.var 0))) (.lam ibcInNextBody)
            (.pair (.succ (.var 2)) (.bsTail (.var 1))))
          (.coiterInit (ibcOutBase b₀ vStart) (ibcOutNext b₀ vStart) k1)))
      (.ret (ibcOutStream b₀ vStart (d + 1) rest.tail) k1) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  exact h1.trans h2

private theorem ctrlSteps_ibcOut_step_switch (b₀ : Bool) (vStart : CtrlVal)
    (d : ℕ) (rest : Stream' Bool) (m : ℕ) (k : CtrlKont)
    (hhead : rest.head = !b₀) :
    let k1 : CtrlKont := .takeRest (m + 1) (.consArg2 (.nat d) k)
    let kRestart : CtrlKont := .coiterInit (ibcOutBase b₀ vStart) (ibcOutNext b₀ vStart) k1
    let vSt := CtrlVal.pair (.nat d) (.bstream rest)
    let envC := CtrlEnv.extend (.cont kRestart) (.extend (.bstream rest) (.extend (.nat d)
      (.extend vSt (.extend vStart (.extend (.bool b₀) .empty)))))
    CtrlSteps
      (.ret (ibcOutStream b₀ vStart d rest) (.takeRest (m + 2) k))
      (.ret (ibcInStream envC (d + 1) rest.tail) (.appArg vStart kRestart)) := by
  let k1 : CtrlKont := .takeRest (m + 1) (.consArg2 (.nat d) k)
  let kRestart : CtrlKont := .coiterInit (ibcOutBase b₀ vStart) (ibcOutNext b₀ vStart) k1
  let vSt := CtrlVal.pair (.nat d) (.bstream rest)
  let envBranch := CtrlEnv.extend (.bstream rest) (.extend (.nat d)
    (.extend vSt (.extend vStart (.extend (.bool b₀) .empty))))
  let envC := CtrlEnv.extend (.cont kRestart) envBranch
  have h1 : CtrlSteps (.ret (ibcOutStream b₀ vStart d rest) (.takeRest (m + 2) k))
      (.ret (.bool (rest.head == b₀))
        (.ifBranch envBranch
          (.pair (.succ (.var 1)) (.bsTail (.var 0)))
          (.callcc <| .app (.var 4) <| .coiter (.lam (.fst (.var 0))) (.lam ibcInNextBody)
            (.pair (.succ (.var 2)) (.bsTail (.var 1))))
          kRestart)) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  have hbeq : (rest.head == b₀) = false := by cases b₀ <;> simp [hhead]
  rw [hbeq] at h1
  have h2 : CtrlSteps
      (.ret (.bool false)
        (.ifBranch envBranch
          (.pair (.succ (.var 1)) (.bsTail (.var 0)))
          (.callcc <| .app (.var 4) <| .coiter (.lam (.fst (.var 0))) (.lam ibcInNextBody)
            (.pair (.succ (.var 2)) (.bsTail (.var 1))))
          kRestart))
      (.ret (ibcInStream envC (d + 1) rest.tail) (.appArg vStart kRestart)) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  exact h1.trans h2

private theorem ctrlSteps_ibcIn_step_same (b₀ : Bool) (envC : CtrlEnv)
    (d : ℕ) (rest : Stream' Bool) (m : ℕ) (k : CtrlKont)
    (hb0 : envC.lookup 5 = some (.bool b₀)) (hhead : rest.head = !b₀) :
    CtrlSteps
      (.ret (ibcInStream envC d rest) (.takeRest (m + 2) k))
      (.ret (ibcInStream envC (d + 1) rest.tail)
        (.takeRest (m + 1) (.consArg2 (.nat d) k))) := by
  let vInBase := CtrlVal.clos envC (.fst (.var 0))
  let vInNext := CtrlVal.clos envC ibcInNextBody
  let vCur := CtrlVal.pair (.nat d) (.bstream rest)
  let k1 : CtrlKont := .takeRest (m + 1) (.consArg2 (.nat d) k)
  let envIf := CtrlEnv.extend (.bstream rest) (.extend (.nat d) (.extend vCur envC))
  have hlookup : envIf.lookup 8 = some (.bool b₀) := hb0
  have h1 : CtrlSteps (.ret (ibcInStream envC d rest) (.takeRest (m + 2) k))
      (.eval (.var 8) envIf
        (.boolEqArg2 rest.head
          (.ifBranch envIf
            (.app (.var 3) (.pair (.succ (.var 1)) (.bsTail (.var 0))))
            (.pair (.succ (.var 1)) (.bsTail (.var 0)))
            (.coiterInit vInBase vInNext k1)))) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  have h2 : ctrlStep
      (.eval (.var 8) envIf
        (.boolEqArg2 rest.head
          (.ifBranch envIf
            (.app (.var 3) (.pair (.succ (.var 1)) (.bsTail (.var 0))))
            (.pair (.succ (.var 1)) (.bsTail (.var 0)))
            (.coiterInit vInBase vInNext k1)))) =
      some (.ret (.bool b₀)
        (.boolEqArg2 rest.head
          (.ifBranch envIf
            (.app (.var 3) (.pair (.succ (.var 1)) (.bsTail (.var 0))))
            (.pair (.succ (.var 1)) (.bsTail (.var 0)))
            (.coiterInit vInBase vInNext k1)))) :=
    ctrlStep_eval_var hlookup
  have h3 : CtrlSteps
      (.ret (.bool b₀)
        (.boolEqArg2 rest.head
          (.ifBranch envIf
            (.app (.var 3) (.pair (.succ (.var 1)) (.bsTail (.var 0))))
            (.pair (.succ (.var 1)) (.bsTail (.var 0)))
            (.coiterInit vInBase vInNext k1))))
      (.ret (.bool (rest.head == b₀))
        (.ifBranch envIf
          (.app (.var 3) (.pair (.succ (.var 1)) (.bsTail (.var 0))))
          (.pair (.succ (.var 1)) (.bsTail (.var 0)))
          (.coiterInit vInBase vInNext k1))) :=
    Relation.ReflTransGen.single rfl
  have hbeq : (rest.head == b₀) = false := by cases b₀ <;> simp [hhead]
  rw [hbeq] at h3
  have h4 : CtrlSteps
      (.ret (.bool false)
        (.ifBranch envIf
          (.app (.var 3) (.pair (.succ (.var 1)) (.bsTail (.var 0))))
          (.pair (.succ (.var 1)) (.bsTail (.var 0)))
          (.coiterInit vInBase vInNext k1)))
      (.ret (ibcInStream envC (d + 1) rest.tail) k1) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  exact h1.trans (Relation.ReflTransGen.head h2 (h3.trans h4))

private theorem ctrlSteps_ibcIn_step_switch (b₀ : Bool) (envC : CtrlEnv) (vRestart : CtrlVal)
    (d : ℕ) (rest : Stream' Bool) (m : ℕ) (k : CtrlKont)
    (hrest : envC.lookup 0 = some vRestart)
    (hb0 : envC.lookup 5 = some (.bool b₀)) (hhead : rest.head = b₀) :
    let vInBase := CtrlVal.clos envC (.fst (.var 0))
    let vInNext := CtrlVal.clos envC ibcInNextBody
    let k1 : CtrlKont := .takeRest (m + 1) (.consArg2 (.nat d) k)
    CtrlSteps
      (.ret (ibcInStream envC d rest) (.takeRest (m + 2) k))
      (.ret (.pair (.nat (d + 1)) (.bstream rest.tail))
        (.appArg vRestart (.coiterInit vInBase vInNext k1))) := by
  let vInBase := CtrlVal.clos envC (.fst (.var 0))
  let vInNext := CtrlVal.clos envC ibcInNextBody
  let vCur := CtrlVal.pair (.nat d) (.bstream rest)
  let k1 : CtrlKont := .takeRest (m + 1) (.consArg2 (.nat d) k)
  let envIf := CtrlEnv.extend (.bstream rest) (.extend (.nat d) (.extend vCur envC))
  have hlookupB : envIf.lookup 8 = some (.bool b₀) := hb0
  have hlookupR : envIf.lookup 3 = some vRestart := hrest
  have h1 : CtrlSteps (.ret (ibcInStream envC d rest) (.takeRest (m + 2) k))
      (.eval (.var 8) envIf
        (.boolEqArg2 rest.head
          (.ifBranch envIf
            (.app (.var 3) (.pair (.succ (.var 1)) (.bsTail (.var 0))))
            (.pair (.succ (.var 1)) (.bsTail (.var 0)))
            (.coiterInit vInBase vInNext k1)))) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  have h2 : ctrlStep
      (.eval (.var 8) envIf
        (.boolEqArg2 rest.head
          (.ifBranch envIf
            (.app (.var 3) (.pair (.succ (.var 1)) (.bsTail (.var 0))))
            (.pair (.succ (.var 1)) (.bsTail (.var 0)))
            (.coiterInit vInBase vInNext k1)))) =
      some (.ret (.bool b₀)
        (.boolEqArg2 rest.head
          (.ifBranch envIf
            (.app (.var 3) (.pair (.succ (.var 1)) (.bsTail (.var 0))))
            (.pair (.succ (.var 1)) (.bsTail (.var 0)))
            (.coiterInit vInBase vInNext k1)))) :=
    ctrlStep_eval_var hlookupB
  have h3 : CtrlSteps
      (.ret (.bool b₀)
        (.boolEqArg2 rest.head
          (.ifBranch envIf
            (.app (.var 3) (.pair (.succ (.var 1)) (.bsTail (.var 0))))
            (.pair (.succ (.var 1)) (.bsTail (.var 0)))
            (.coiterInit vInBase vInNext k1))))
      (.ret (.bool (rest.head == b₀))
        (.ifBranch envIf
          (.app (.var 3) (.pair (.succ (.var 1)) (.bsTail (.var 0))))
          (.pair (.succ (.var 1)) (.bsTail (.var 0)))
          (.coiterInit vInBase vInNext k1))) :=
    Relation.ReflTransGen.single rfl
  have hbeq : (rest.head == b₀) = true := by simp [hhead]
  rw [hbeq] at h3
  have h4 : CtrlSteps
      (.ret (.bool true)
        (.ifBranch envIf
          (.app (.var 3) (.pair (.succ (.var 1)) (.bsTail (.var 0))))
          (.pair (.succ (.var 1)) (.bsTail (.var 0)))
          (.coiterInit vInBase vInNext k1)))
      (.eval (.var 3) envIf
        (.appFun envIf (.pair (.succ (.var 1)) (.bsTail (.var 0)))
          (.coiterInit vInBase vInNext k1))) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  have h5 : ctrlStep
      (.eval (.var 3) envIf
        (.appFun envIf (.pair (.succ (.var 1)) (.bsTail (.var 0)))
          (.coiterInit vInBase vInNext k1))) =
      some (.ret vRestart
        (.appFun envIf (.pair (.succ (.var 1)) (.bsTail (.var 0)))
          (.coiterInit vInBase vInNext k1))) :=
    ctrlStep_eval_var hlookupR
  have h6 : CtrlSteps
      (.ret vRestart
        (.appFun envIf (.pair (.succ (.var 1)) (.bsTail (.var 0)))
          (.coiterInit vInBase vInNext k1)))
      (.ret (.pair (.nat (d + 1)) (.bstream rest.tail))
        (.appArg vRestart (.coiterInit vInBase vInNext k1))) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  exact h1.trans (Relation.ReflTransGen.head h2
    (h3.trans (h4.trans (Relation.ReflTransGen.head h5 h6))))

/-- Main simultaneous induction proving Figure 4 (`infinite_bool_coiter`) computes
`firstCoiterPrefixAux` from both outer and inner `coiter` modes. -/
private theorem infiniteBoolCoiter_main_ind (bs : Stream' Bool) (n : ℕ) (vStart : CtrlVal)
    (κ : CtrlKont)
    (hStart : ∀ vStream k' c,
      c ≠ .ret vStream (.takeRest n κ) →
      CtrlSteps (.ret vStream (.takeRest n κ)) c →
      CtrlSteps (.ret vStream (.appArg vStart k')) c) :
    ∀ (m d : ℕ) (acc₀ run₁ : List ℕ),
      acc₀.length < n → run₁.length < n →
      (n - acc₀.length) * (n + 1) + (n - run₁.length) ≤ m →
      (bs.get d = bs.head →
        run₁ = [] →
        CtrlSteps
          (.ret (ibcOutStream bs.head vStart d (bs.drop (d + 1)))
            (.takeRest (n - acc₀.length) (listKont acc₀ κ)))
          (.ret (valOfNatList (firstCoiterPrefixAux bs n d acc₀ [])) κ)) ∧
      (bs.get d = !bs.head →
        ∀ (envC : CtrlEnv) (vRestart : CtrlVal),
          envC.lookup 0 = some vRestart →
          envC.lookup 5 = some (.bool bs.head) →
          (∀ vSt k', CtrlSteps (.ret vSt (.appArg vRestart k'))
            (.ret vSt (.coiterInit (ibcOutBase bs.head vStart) (ibcOutNext bs.head vStart)
              (.takeRest (n - acc₀.length) (listKont acc₀ κ))))) →
          CtrlSteps
            (.ret (ibcInStream envC d (bs.drop (d + 1)))
              (.takeRest (n - run₁.length) (listKont run₁ κ)))
            (.ret (valOfNatList (firstCoiterPrefixAux bs n d acc₀ run₁)) κ)) := by
  intro m
  induction m with
  | zero =>
    intro d acc₀ run₁ h0 h1 hm
    have : 1 ≤ n - run₁.length := by omega
    omega
  | succ m ih =>
    intro d acc₀ run₁ h0 h1 hm
    have hn_pos : 0 < n := by omega
    have hnil_lt : ([] : List ℕ).length < n := by simpa using hn_pos
    constructor
    · -- Outer mode (`bs.get d = bs.head`, `run₁ = []`)
      intro hbd hrun
      subst hrun
      have hspec : firstCoiterPrefixAux bs n d acc₀ [] =
          firstCoiterPrefixAux bs n (d + 1) (acc₀ ++ [d]) [] := by
        rw [firstCoiterPrefixAux]
        have hlt0 : ¬ acc₀.length ≥ n := by omega
        have hlt1 : ¬ ([] : List ℕ).length ≥ n := by simp; omega
        have hbeq : (bs.get d == bs.head) = true := by simp [hbd]
        simp only [hlt0, hlt1, hbeq, ↓reduceIte]
      rw [hspec]
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h0) with heq0 | hlt0'
      · have hrem : n - acc₀.length = 1 := by omega
        have hdone : firstCoiterPrefixAux bs n (d + 1) (acc₀ ++ [d]) [] = acc₀ ++ [d] := by
          rw [firstCoiterPrefixAux]
          have hge : (acc₀ ++ [d]).length ≥ n := by simp; omega
          simp only [hge, ↓reduceIte]
        rw [hrem, hdone]
        have htake1 : CtrlSteps
            (.ret (ibcOutStream bs.head vStart d (bs.drop (d + 1)))
              (.takeRest 1 (listKont acc₀ κ)))
            (.ret (valOfNatList [d]) (listKont acc₀ κ)) :=
          Relation.ReflTransGen.single rfl
        exact htake1.trans (ctrlSteps_listKont_ret acc₀ [d] κ)
      · obtain ⟨r, hr⟩ : ∃ r, n - acc₀.length = r + 2 := ⟨n - acc₀.length - 2, by omega⟩
        rw [hr]
        have hdropHead : (bs.drop (d + 1)).head = bs.get (d + 1) := Stream'.head_drop bs (d + 1)
        have hdropTail : (bs.drop (d + 1)).tail = bs.drop (d + 2) := by
          rw [Stream'.tail_drop']
        have hsub : r + 1 = n - (acc₀ ++ [d]).length := by simp; omega
        have hacc0' : (acc₀ ++ [d]).length < n := by simp; omega
        have hm' : (n - (acc₀ ++ [d]).length) * (n + 1) + (n - ([] : List ℕ).length) ≤ m := by
          simp only [List.length_append, List.length_singleton, List.length_nil,
            Nat.sub_zero] at hm ⊢
          have h1' : n - (acc₀.length + 1) + 1 = n - acc₀.length := by omega
          nlinarith
        cases hbnext : bs.get (d + 1) == bs.head
        · have hne : bs.get (d + 1) = !bs.head := by
            cases h1' : bs.get (d + 1) <;> cases h2' : bs.head <;> simp [h1', h2'] at hbnext ⊢
          have hstep := ctrlSteps_ibcOut_step_switch bs.head vStart d (bs.drop (d + 1)) r
            (listKont acc₀ κ) (hdropHead.trans hne)
          rw [hdropTail] at hstep
          let k1 : CtrlKont := .takeRest (r + 1) (.consArg2 (.nat d) (listKont acc₀ κ))
          let kRestart : CtrlKont :=
            .coiterInit (ibcOutBase bs.head vStart) (ibcOutNext bs.head vStart) k1
          let vSt := CtrlVal.pair (.nat d) (.bstream (bs.drop (d + 1)))
          let envC := CtrlEnv.extend (.cont kRestart) (.extend (.bstream (bs.drop (d + 1)))
            (.extend (.nat d) (.extend vSt (.extend vStart (.extend (.bool bs.head) .empty)))))
          have hrec := (ih (d + 1) (acc₀ ++ [d]) [] hacc0' hnil_lt hm').2 hne envC
            (.cont kRestart) rfl rfl (by
              intro vS k'
              have hjump : CtrlSteps (.ret vS (.appArg (.cont kRestart) k')) (.ret vS kRestart) :=
                Relation.ReflTransGen.single rfl
              rw [listKont_append_singleton, ← hsub]
              exact hjump)
          have hrec' : CtrlSteps
              (.ret (ibcInStream envC (d + 1) (bs.drop (d + 2))) (.takeRest n κ))
              (.ret (valOfNatList (firstCoiterPrefixAux bs n (d + 1) (acc₀ ++ [d]) [])) κ) := by
            simpa [listKont_nil] using hrec
          have hne_cfg :
              CtrlConfig.ret
                (valOfNatList (firstCoiterPrefixAux bs n (d + 1) (acc₀ ++ [d]) [])) κ ≠
              .ret (ibcInStream envC (d + 1) (bs.drop (d + 2))) (.takeRest n κ) :=
            fun h ↦ valOfNatList_ne_stream _ _ _ _ (CtrlConfig.ret.inj h).1
          exact hstep.trans (hStart _ kRestart _ hne_cfg hrec')
        · have heq : bs.get (d + 1) = bs.head := by simpa using hbnext
          have hstep := ctrlSteps_ibcOut_step_same bs.head vStart d (bs.drop (d + 1)) r
            (listKont acc₀ κ) (hdropHead.trans heq)
          rw [hdropTail, ← listKont_append_singleton, hsub] at hstep
          have hrec := (ih (d + 1) (acc₀ ++ [d]) [] hacc0' hnil_lt hm').1 heq rfl
          exact hstep.trans hrec
    · -- Inner mode (`bs.get d = !bs.head`)
      intro hbd envC vRestart hlookR hlookB hRestart
      have hspec : firstCoiterPrefixAux bs n d acc₀ run₁ =
          firstCoiterPrefixAux bs n (d + 1) acc₀ (run₁ ++ [d]) := by
        rw [firstCoiterPrefixAux]
        have hlt0 : ¬ acc₀.length ≥ n := by omega
        have hlt1 : ¬ run₁.length ≥ n := by omega
        have hbeq : (bs.get d == bs.head) = false := by
          cases h1' : bs.get d <;> cases h2' : bs.head <;> simp [h1', h2'] at hbd ⊢
        simp only [hlt0, hlt1, hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [hspec]
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with heq1 | hlt1'
      · have hrem : n - run₁.length = 1 := by omega
        have hdone : firstCoiterPrefixAux bs n (d + 1) acc₀ (run₁ ++ [d]) = run₁ ++ [d] := by
          rw [firstCoiterPrefixAux]
          have hlt0 : ¬ acc₀.length ≥ n := by omega
          have hge1 : (run₁ ++ [d]).length ≥ n := by simp; omega
          simp only [hlt0, hge1, ↓reduceIte]
        rw [hrem, hdone]
        have htake1 : CtrlSteps
            (.ret (ibcInStream envC d (bs.drop (d + 1)))
              (.takeRest 1 (listKont run₁ κ)))
            (.ret (valOfNatList [d]) (listKont run₁ κ)) :=
          Relation.ReflTransGen.single rfl
        exact htake1.trans (ctrlSteps_listKont_ret run₁ [d] κ)
      · obtain ⟨r, hr⟩ : ∃ r, n - run₁.length = r + 2 := ⟨n - run₁.length - 2, by omega⟩
        rw [hr]
        have hdropHead : (bs.drop (d + 1)).head = bs.get (d + 1) := Stream'.head_drop bs (d + 1)
        have hdropTail : (bs.drop (d + 1)).tail = bs.drop (d + 2) := by
          rw [Stream'.tail_drop']
        have hsub : r + 1 = n - (run₁ ++ [d]).length := by simp; omega
        have hrun1' : (run₁ ++ [d]).length < n := by simp; omega
        cases hbnext : bs.get (d + 1) == bs.head
        · have hne : bs.get (d + 1) = !bs.head := by
            cases h1' : bs.get (d + 1) <;> cases h2' : bs.head <;> simp [h1', h2'] at hbnext ⊢
          have hm' : (n - acc₀.length) * (n + 1) + (n - (run₁ ++ [d]).length) ≤ m := by
            simp only [List.length_append, List.length_singleton]
            omega
          have hstep := ctrlSteps_ibcIn_step_same bs.head envC d (bs.drop (d + 1)) r
            (listKont run₁ κ) hlookB (hdropHead.trans hne)
          rw [hdropTail, ← listKont_append_singleton, hsub] at hstep
          have hrec := (ih (d + 1) acc₀ (run₁ ++ [d]) h0 hrun1' hm').2 hne envC vRestart
            hlookR hlookB hRestart
          exact hstep.trans hrec
        · have heq : bs.get (d + 1) = bs.head := by simpa using hbnext
          have hreset : firstCoiterPrefixAux bs n (d + 1) acc₀ (run₁ ++ [d]) =
              firstCoiterPrefixAux bs n (d + 2) (acc₀ ++ [d + 1]) [] := by
            rw [firstCoiterPrefixAux]
            have hlt0 : ¬ acc₀.length ≥ n := by omega
            have hlt1 : ¬ (run₁ ++ [d]).length ≥ n := by omega
            have hbeq : (bs.get (d + 1) == bs.head) = true := by simp [heq]
            simp only [hlt0, hlt1, hbeq, ↓reduceIte]
          rw [hreset]
          have hstep := ctrlSteps_ibcIn_step_switch bs.head envC vRestart d (bs.drop (d + 1)) r
            (listKont run₁ κ) hlookR hlookB (hdropHead.trans heq)
          rw [hdropTail] at hstep
          let vInBase := CtrlVal.clos envC (.fst (.var 0))
          let vInNext := CtrlVal.clos envC ibcInNextBody
          let k1 : CtrlKont := .takeRest (r + 1) (.consArg2 (.nat d) (listKont run₁ κ))
          have hrst := hRestart (.pair (.nat (d + 1)) (.bstream (bs.drop (d + 2))))
            (.coiterInit vInBase vInNext k1)
          have hinit := ctrlSteps_ibcOut_init bs.head vStart (d + 1) (bs.drop (d + 2))
            (.takeRest (n - acc₀.length) (listKont acc₀ κ))
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h0) with heq0 | hlt0'
          · have hrem0 : n - acc₀.length = 1 := by omega
            have hdone0 :
                firstCoiterPrefixAux bs n (d + 2) (acc₀ ++ [d + 1]) [] = acc₀ ++ [d + 1] := by
              rw [firstCoiterPrefixAux]
              have hge : (acc₀ ++ [d + 1]).length ≥ n := by simp; omega
              simp only [hge, ↓reduceIte]
            rw [hdone0]
            have htake1 : CtrlSteps
                (.ret (ibcOutStream bs.head vStart (d + 1) (bs.drop (d + 2)))
                  (.takeRest (n - acc₀.length) (listKont acc₀ κ)))
                (.ret (valOfNatList [d + 1]) (listKont acc₀ κ)) := by
              rw [hrem0]
              exact Relation.ReflTransGen.single rfl
            exact hstep.trans (hrst.trans (hinit.trans
              (htake1.trans (ctrlSteps_listKont_ret acc₀ [d + 1] κ))))
          · obtain ⟨r0, hr0⟩ : ∃ r0, n - acc₀.length = r0 + 2 := ⟨n - acc₀.length - 2, by omega⟩
            have hdropH2 : (bs.drop (d + 2)).head = bs.get (d + 2) := Stream'.head_drop bs (d + 2)
            have hdropT2 : (bs.drop (d + 2)).tail = bs.drop (d + 3) := by
              rw [Stream'.tail_drop']
            have hsub0 : r0 + 1 = n - (acc₀ ++ [d + 1]).length := by simp; omega
            have hacc0' : (acc₀ ++ [d + 1]).length < n := by simp; omega
            have hm'' :
                (n - (acc₀ ++ [d + 1]).length) * (n + 1) + (n - ([] : List ℕ).length) ≤ m := by
              simp only [List.length_append, List.length_singleton, List.length_nil, Nat.sub_zero]
              have h1' : n - (acc₀.length + 1) + 1 = n - acc₀.length := by omega
              have h2' : 1 ≤ n - run₁.length := by omega
              nlinarith
            cases hb2 : bs.get (d + 2) == bs.head
            · have hne2 : bs.get (d + 2) = !bs.head := by
                cases h1' : bs.get (d + 2) <;> cases h2' : bs.head <;> simp [h1', h2'] at hb2 ⊢
              have hstep2 : CtrlSteps
                  (.ret (ibcOutStream bs.head vStart (d + 1) (bs.drop (d + 2)))
                    (.takeRest (n - acc₀.length) (listKont acc₀ κ)))
                  (.ret (ibcInStream
                    (.extend (.cont (.coiterInit (ibcOutBase bs.head vStart)
                      (ibcOutNext bs.head vStart)
                      (.takeRest (r0 + 1) (.consArg2 (.nat (d + 1)) (listKont acc₀ κ)))))
                      (.extend (.bstream (bs.drop (d + 2)))
                        (.extend (.nat (d + 1))
                          (.extend (.pair (.nat (d + 1)) (.bstream (bs.drop (d + 2))))
                            (.extend vStart (.extend (.bool bs.head) .empty))))))
                    (d + 2) (bs.drop (d + 3)))
                    (.appArg vStart (.coiterInit (ibcOutBase bs.head vStart)
                      (ibcOutNext bs.head vStart)
                      (.takeRest (r0 + 1) (.consArg2 (.nat (d + 1)) (listKont acc₀ κ)))))) := by
                rw [hr0]
                have h := ctrlSteps_ibcOut_step_switch bs.head vStart (d + 1) (bs.drop (d + 2))
                  r0 (listKont acc₀ κ) (hdropH2.trans hne2)
                rw [hdropT2] at h
                exact h
              let k1' : CtrlKont := .takeRest (r0 + 1) (.consArg2 (.nat (d + 1)) (listKont acc₀ κ))
              let kRst' : CtrlKont :=
                .coiterInit (ibcOutBase bs.head vStart) (ibcOutNext bs.head vStart) k1'
              let vSt' := CtrlVal.pair (.nat (d + 1)) (.bstream (bs.drop (d + 2)))
              let envC' := CtrlEnv.extend (.cont kRst') (.extend (.bstream (bs.drop (d + 2)))
                (.extend (.nat (d + 1))
                  (.extend vSt' (.extend vStart (.extend (.bool bs.head) .empty)))))
              have hrec2 := (ih (d + 2) (acc₀ ++ [d + 1]) [] hacc0' hnil_lt hm'').2 hne2 envC'
                (.cont kRst') rfl rfl (by
                  intro vS k'
                  have hjump : CtrlSteps (.ret vS (.appArg (.cont kRst') k')) (.ret vS kRst') :=
                    Relation.ReflTransGen.single rfl
                  rw [listKont_append_singleton, ← hsub0]
                  exact hjump)
              have hrec2' : CtrlSteps
                  (.ret (ibcInStream envC' (d + 2) (bs.drop (d + 3))) (.takeRest n κ))
                  (.ret
                    (valOfNatList (firstCoiterPrefixAux bs n (d + 2) (acc₀ ++ [d + 1]) [])) κ) := by
                simpa [listKont_nil] using hrec2
              have hne_cfg :
                  CtrlConfig.ret
                    (valOfNatList (firstCoiterPrefixAux bs n (d + 2) (acc₀ ++ [d + 1]) [])) κ ≠
                  .ret (ibcInStream envC' (d + 2) (bs.drop (d + 3))) (.takeRest n κ) :=
                fun h ↦ valOfNatList_ne_stream _ _ _ _ (CtrlConfig.ret.inj h).1
              exact hstep.trans (hrst.trans (hinit.trans
                (hstep2.trans (hStart _ kRst' _ hne_cfg hrec2'))))
            · have heq2 : bs.get (d + 2) = bs.head := by simpa using hb2
              have hstep2 : CtrlSteps
                  (.ret (ibcOutStream bs.head vStart (d + 1) (bs.drop (d + 2)))
                    (.takeRest (n - acc₀.length) (listKont acc₀ κ)))
                  (.ret (ibcOutStream bs.head vStart (d + 2) (bs.drop (d + 3)))
                    (.takeRest (n - (acc₀ ++ [d + 1]).length) (listKont (acc₀ ++ [d + 1]) κ))) := by
                rw [hr0]
                have h := ctrlSteps_ibcOut_step_same bs.head vStart (d + 1) (bs.drop (d + 2))
                  r0 (listKont acc₀ κ) (hdropH2.trans heq2)
                rw [hdropT2, ← listKont_append_singleton, hsub0] at h
                exact h
              have hrec2 := (ih (d + 2) (acc₀ ++ [d + 1]) [] hacc0' hnil_lt hm'').1 heq2 rfl
              exact hstep.trans (hrst.trans (hinit.trans (hstep2.trans hrec2)))

/-- **Universal operational equivalence of Figure 4 (`infinite_bool_coiter`,
`main.tex:1366-1386`)**: for every Boolean stream `bs` and every observation length `n`,
`take (infinite_bool_coiter bs) n` evaluates under delimited control to
`firstCoiterPrefix bs n`. -/
theorem infiniteBoolCoiter_eval_take (bs : Stream' Bool) (n : ℕ) :
    CtrlEval (.take (infiniteBoolCoiterExpr bs) (.nat n))
      (valOfNatList (firstCoiterPrefix bs n)) := by
  apply ctrlEval_of_steps
  let kStart : CtrlKont := .takeStream .empty (.nat n) .halt
  let vStart : CtrlVal := .cont kStart
  have hboot : CtrlSteps (.eval (.take (infiniteBoolCoiterExpr bs) (.nat n)) .empty .halt)
      (.ret (.nat n) (.takeCount (ibcOutStream bs.head vStart 0 bs.tail) .halt)) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  cases n with
  | zero =>
    have hspec : firstCoiterPrefix bs 0 = [] := by
      unfold firstCoiterPrefix
      rw [firstCoiterPrefixAux]; simp
    rw [hspec]
    exact hboot.trans (Relation.ReflTransGen.single rfl)
  | succ m =>
    have htail_eq : bs.tail = bs.drop 1 := Stream'.tail_eq_drop bs
    have hStart : ∀ vStream k' c,
        c ≠ .ret vStream (.takeRest (m + 1) .halt) →
        CtrlSteps (.ret vStream (.takeRest (m + 1) .halt)) c →
        CtrlSteps (.ret vStream (.appArg vStart k')) c := by
      intro vStream k' c hne hcont
      have h1 : CtrlSteps (.ret vStream (.appArg vStart k'))
          (.ret (.nat (m + 1)) (.takeCount vStream .halt)) := by
        repeat first
          | exact Relation.ReflTransGen.refl
          | refine Relation.ReflTransGen.head rfl ?_
      exact h1.trans (ctrlSteps_takeCount_of_takeRest hcont hne)
    have hmain := (infiniteBoolCoiter_main_ind bs (m + 1) vStart .halt hStart
      ((m + 1) * (m + 2) + (m + 1)) 0 [] [] (Nat.succ_pos m) (Nat.succ_pos m)
      (by simp)).1 rfl rfl
    have htr := ctrlSteps_takeCount_of_takeRest
      (by simpa [htail_eq, listKont_nil, firstCoiterPrefix] using hmain)
      (fun h ↦ CtrlKont.noConfusion (CtrlConfig.ret.inj h).2)
    exact hboot.trans htr

/-- **Universal soundness of Figure 4 (`infinite_bool_coiter`, `main.tex:1366-1386`)**: for
every Boolean stream `bs` and every `n : ℕ`, `take (infinite_bool_coiter bs) n` terminates and
outputs a strictly increasing, monochromatic list of `n` indices — either all pointing to
`bs.head` or forming a consecutive run pointing to `!bs.head`. -/
theorem infiniteBoolCoiter_sound (bs : Stream' Bool) (n : ℕ) :
    ∃ L : List ℕ,
      CtrlEval (.take (infiniteBoolCoiterExpr bs) (.nat n)) (valOfNatList L) ∧
      L.length = n ∧
      (∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → L[i] < L[j]) ∧
      ((∀ x ∈ L, bs.get x = bs.head) ∨
        ((∀ x ∈ L, bs.get x = !bs.head) ∧
          ∀ i, (hi : i + 1 < L.length) → L[i + 1] = L[i] + 1)) := by
  rcases firstCoiterPrefix_spec bs n with ⟨hlen, hmono, hasym⟩
  exact ⟨firstCoiterPrefix bs n, infiniteBoolCoiter_eval_take bs n, hlen, hmono, hasym⟩

end Papers.arxiv_2603_04006
