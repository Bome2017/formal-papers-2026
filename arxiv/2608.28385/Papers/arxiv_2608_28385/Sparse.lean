module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, "Separating Words with
   Automata in the Half-adversarial Case", arXiv:2608.28385, https://arxiv.org/abs/2608.28385.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_28385.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_28385.Chase
import Papers.arxiv_2608_28385.NumberTheory

/-!
# Separating Sparse Binary Words (Section 4.1)

This module formalizes Section 4.1 of Gabriel Bathie,
*"Separating Words with Automata in the Half-adversarial Case"* (`arXiv:2608.28385`),
establishing **Lemma 4.2** (`lemma:sparse`): any `t`-sparse binary word `u` of length `n` can be
separated from any other word `v` of length at most `n` by a DFA with
`O(log n · t^{1/3} · (log t)^3)` states.

## Main definitions

- `Papers.arxiv_2608_28385.runLengthEncode`: run-length encoding of a binary word as a list of
  alternating positive runs `(b, k)`.
- `Papers.arxiv_2608_28385.transitionCountDFA`: `2p`-state DFA counting letter transitions
  modulo `p` (Case 1).
- `Papers.arxiv_2608_28385.trailingRunDFA`: `2p`-state DFA counting the length of the trailing
  monochromatic run modulo `p` (Case 2).
- `Papers.arxiv_2608_28385.runModTransducer`: `2p`-state deterministic finite transducer
  emitting indicators of whether each non-final run length is congruent to a target residue modulo
  `p` (Case 3).

## Main results

- `Papers.arxiv_2608_28385.lemma_sparse_explicit`: explicit bound valid for all `t : ℕ`.
- `Papers.arxiv_2608_28385.lemma_sparse`: Lemma 4.2 (`main.tex` `\label{lemma:sparse}`).
-/

public section

namespace Papers.arxiv_2608_28385

section RunLengthEncoding

/-- Run-length encoding of a binary word into maximal nonempty monochromatic runs `(b, k)`. -/
def runLengthEncode : List Bool → List (Bool × ℕ)
  | [] => []
  | a :: rest =>
    match runLengthEncode rest with
    | [] => [(a, 1)]
    | (b, k) :: rs => if a = b then (b, k + 1) :: rs else (a, 1) :: (b, k) :: rs

@[simp]
theorem runLengthEncode_nil : runLengthEncode [] = [] := by rfl

private theorem runLengthEncode_cons_eq_nil (a : Bool) (rest : List Bool)
    (h : runLengthEncode rest = []) : runLengthEncode (a :: rest) = [(a, 1)] := by
  simp [runLengthEncode, h]

private theorem runLengthEncode_cons_eq_cons (a b : Bool) (k : ℕ) (rs : List (Bool × ℕ))
    (rest : List Bool) (h : runLengthEncode rest = (b, k) :: rs) :
    runLengthEncode (a :: rest) =
      if a = b then (b, k + 1) :: rs else (a, 1) :: (b, k) :: rs := by
  simp [runLengthEncode, h]

theorem runLengthEncode_eq_nil_iff (u : List Bool) : runLengthEncode u = [] ↔ u = [] := by
  cases u with
  | nil => simp
  | cons a rest =>
    simp only [reduceCtorEq, iff_false]
    cases h : runLengthEncode rest with
    | nil => rw [runLengthEncode_cons_eq_nil a rest h]; simp
    | cons p rs =>
      rcases p with ⟨b, k⟩
      rw [runLengthEncode_cons_eq_cons a b k rs rest h]
      split_ifs <;> simp

theorem runLengthEncode_pos (u : List Bool) : ∀ p ∈ runLengthEncode u, 0 < p.2 := by
  induction u with
  | nil => simp
  | cons a rest ih =>
    cases h : runLengthEncode rest with
    | nil =>
      rw [runLengthEncode_cons_eq_nil a rest h]
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      omega
    | cons q rs =>
      rcases q with ⟨b, k⟩
      rw [runLengthEncode_cons_eq_cons a b k rs rest h]
      have hq : 0 < k := ih (b, k) (by rw [h]; simp)
      have hrs : ∀ p ∈ rs, 0 < p.2 := fun p hp => ih p (by rw [h]; simp [hp])
      split_ifs
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · omega
        · exact hrs p hp'
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp'
        · omega
        · exact hq
        · exact hrs p hp'

/-- Adjacent runs in `runLengthEncode u` have distinct letters. -/
theorem runLengthEncode_adj_ne (u : List Bool) :
    ∀ i (h : i + 1 < (runLengthEncode u).length),
      (runLengthEncode u)[i].1 ≠ (runLengthEncode u)[i + 1].1 := by
  induction u with
  | nil => simp
  | cons a rest ih =>
    cases h : runLengthEncode rest with
    | nil =>
      intro i hi
      simp only [runLengthEncode_cons_eq_nil a rest h, List.length_singleton] at hi
      omega
    | cons q rs =>
      rcases q with ⟨b, k⟩
      simp only [h] at ih
      by_cases hab : a = b
      · have heq : runLengthEncode (a :: rest) = (b, k + 1) :: rs := by
          rw [runLengthEncode_cons_eq_cons a b k rs rest h]
          simp [hab]
        intro i hi
        simp only [heq]
        cases i with
        | zero =>
          have hi' : 0 + 1 < ((b, k) :: rs).length := by
            simp only [heq, List.length_cons] at hi
            simpa using hi
          exact ih 0 hi'
        | succ i' =>
          have hi' : i' + 1 + 1 < ((b, k) :: rs).length := by
            simp only [heq, List.length_cons] at hi
            simpa using hi
          exact ih (i' + 1) hi'
      · have heq : runLengthEncode (a :: rest) = (a, 1) :: (b, k) :: rs := by
          rw [runLengthEncode_cons_eq_cons a b k rs rest h]
          simp [hab]
        intro i hi
        simp only [heq]
        cases i with
        | zero => exact hab
        | succ i' =>
          have hi' : i' + 1 < ((b, k) :: rs).length := by
            simp only [heq, List.length_cons] at hi ⊢
            omega
          exact ih i' hi'

/-- For a nonempty word `a :: rest`, the first run of `runLengthEncode (a :: rest)` has letter
`a` and positive length. -/
theorem runLengthEncode_cons_head (a : Bool) (rest : List Bool) :
    ∃ k rs, runLengthEncode (a :: rest) = (a, k) :: rs ∧ 0 < k := by
  cases h : runLengthEncode rest with
  | nil =>
    rw [runLengthEncode_cons_eq_nil a rest h]
    exact ⟨1, [], rfl, by omega⟩
  | cons q rs =>
    rcases q with ⟨b, k⟩
    rw [runLengthEncode_cons_eq_cons a b k rs rest h]
    split_ifs with hab
    · subst hab
      exact ⟨k + 1, rs, rfl, by omega⟩
    · exact ⟨1, (b, k) :: rs, rfl, by omega⟩

/-- Flattening the runs of `runLengthEncode u` recovers `u` identically. -/
theorem runLengthEncode_flatten (u : List Bool) :
    ((runLengthEncode u).map (fun p => List.replicate p.2 p.1)).flatten = u := by
  induction u with
  | nil => simp
  | cons a rest ih =>
    cases h : runLengthEncode rest with
    | nil =>
      rw [runLengthEncode_cons_eq_nil a rest h]
      have hnil : rest = [] := (runLengthEncode_eq_nil_iff rest).mp h
      subst hnil
      simp
    | cons q rs =>
      rcases q with ⟨b, k⟩
      rw [runLengthEncode_cons_eq_cons a b k rs rest h]
      rw [h] at ih
      split_ifs with hab
      · subst hab
        simp only [List.map_cons, List.flatten_cons, List.replicate_succ] at ih ⊢
        simpa [List.cons_append] using congrArg (a :: ·) ih
      · simp only [List.map_cons, List.flatten_cons, List.replicate_one] at ih ⊢
        simpa [List.cons_append] using congrArg (a :: ·) ih

theorem runLengthEncode_injective {u v : List Bool}
    (h : runLengthEncode u = runLengthEncode v) : u = v := by
  rw [← runLengthEncode_flatten u, ← runLengthEncode_flatten v, h]

theorem runLengthEncode_sum_eq_length (u : List Bool) :
    ((runLengthEncode u).map Prod.snd).sum = u.length := by
  have hlen := congrArg List.length (runLengthEncode_flatten u)
  rw [List.length_flatten, List.map_map] at hlen
  have hfn : (List.length ∘ fun p : Bool × ℕ => List.replicate p.2 p.1) = Prod.snd := by
    funext p
    simp
  rwa [hfn] at hlen

theorem runLengthEncode_snd_le_length {u : List Bool} {p : Bool × ℕ}
    (hp : p ∈ runLengthEncode u) : p.2 ≤ u.length := by
  rw [← runLengthEncode_sum_eq_length u]
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)

theorem runLengthEncode_length_le_length (u : List Bool) :
    (runLengthEncode u).length ≤ u.length := by
  rw [← runLengthEncode_sum_eq_length u]
  have hgen : ∀ rs : List (Bool × ℕ), (∀ p ∈ rs, 0 < p.2) →
      rs.length ≤ (rs.map Prod.snd).sum := by
    intro rs hrs
    induction rs with
    | nil => simp
    | cons p rest ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hp := hrs p (by simp)
      have hrest := ih fun q hq => hrs q (by simp [hq])
      omega
  exact hgen (runLengthEncode u) (runLengthEncode_pos u)

/-- The letter of the first run of a nonempty word `u` equals `u[0]`. -/
theorem runLengthEncode_head_fst {u : List Bool} (hu : u ≠ []) :
    ((runLengthEncode u)[0]'(List.length_pos_of_ne_nil
      ((runLengthEncode_eq_nil_iff u).not.mpr hu))).1 =
      u[0]'(List.length_pos_of_ne_nil hu) := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a rest =>
    obtain ⟨k, rs, h, _⟩ := runLengthEncode_cons_head a rest
    simp [h]

/-- Any alternating Boolean list has length at most `2 * count true + 1`. -/
private theorem alternating_length_le (bs : List Bool)
    (hadj : ∀ i (h : i + 1 < bs.length), bs[i] ≠ bs[i + 1]) :
    bs.length ≤ 2 * bs.count true + 1 := by
  suffices h : ∀ n (l : List Bool), l.length = n →
      (∀ i (h : i + 1 < l.length), l[i] ≠ l[i + 1]) → l.length ≤ 2 * l.count true + 1 from
    h bs.length bs rfl hadj
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen hadj'
    match l with
    | [] => simp
    | [_b] => simp
    | b₁ :: b₂ :: rest =>
      have hne : b₁ ≠ b₂ := by simpa using hadj' 0 (by simp)
      have hadj_rest : ∀ i (h : i + 1 < rest.length), rest[i] ≠ rest[i + 1] := by
        intro i hi
        exact hadj' (i + 2) (by simp; omega)
      have hih := ih rest.length (by simp at hlen; omega) rest rfl hadj_rest
      have hcnt : (b₁ :: b₂ :: rest).count true = rest.count true + 1 := by
        cases b₁ <;> cases b₂ <;> simp_all
      simp only [List.length_cons, hcnt]
      omega

/-- Each `(true, k)` run in `runLengthEncode u` contributes at least one `true` to `u`. -/
private theorem count_true_fst_rle_le (u : List Bool) :
    ((runLengthEncode u).map Prod.fst).count true ≤ u.count true := by
  have hflat : ∀ rs : List (Bool × ℕ), (∀ p ∈ rs, 0 < p.2) →
      (rs.map Prod.fst).count true ≤
        ((rs.map (fun p => List.replicate p.2 p.1)).flatten).count true := by
    intro rs hrs
    induction rs with
    | nil => simp
    | cons p rest ih =>
      rcases p with ⟨b, k⟩
      have hk : 0 < k := hrs (b, k) (by simp)
      have hrest : ∀ q ∈ rest, 0 < q.2 := fun q hq => hrs q (by simp [hq])
      have hih := ih hrest
      simp only [List.map_cons, List.flatten_cons, List.count_cons, List.count_append,
        List.count_replicate]
      cases b <;> simp <;> omega
  have h := hflat (runLengthEncode u) (runLengthEncode_pos u)
  rwa [runLengthEncode_flatten u] at h

/-- A `t`-sparse word has at most `2 * t + 1` maximal monochromatic runs. -/
theorem runLengthEncode_length_le_of_sparse {t : ℕ} {u : List Bool} (hsp : IsSparse t u) :
    (runLengthEncode u).length ≤ 2 * t + 1 := by
  have hadj : ∀ i (h : i + 1 < ((runLengthEncode u).map Prod.fst).length),
      ((runLengthEncode u).map Prod.fst)[i] ≠ ((runLengthEncode u).map Prod.fst)[i + 1] := by
    intro i hi
    rw [List.length_map] at hi
    rw [List.getElem_map, List.getElem_map]
    exact runLengthEncode_adj_ne u i hi
  have h1 := alternating_length_le ((runLengthEncode u).map Prod.fst) hadj
  rw [List.length_map] at h1
  have h2 := count_true_fst_rle_le u
  have h3 : u.count true ≤ t := (isSparse_iff t u).mp hsp
  omega

/-- Because the alphabet is binary, the letter of the `i`-th run is uniquely determined by the
first run's letter and the parity of `i`. -/
theorem runLengthEncode_fst_eq {u v : List Bool}
    (hu : runLengthEncode u ≠ []) (hv : runLengthEncode v ≠ [])
    (hhead : ((runLengthEncode u)[0]'(List.length_pos_of_ne_nil hu)).1 =
      ((runLengthEncode v)[0]'(List.length_pos_of_ne_nil hv)).1)
    {i : ℕ} (hiu : i < (runLengthEncode u).length) (hiv : i < (runLengthEncode v).length) :
    (runLengthEncode u)[i].1 = (runLengthEncode v)[i].1 := by
  induction i with
  | zero => exact hhead
  | succ j ih =>
    have hprev := ih (by omega) (by omega)
    have hne_u := runLengthEncode_adj_ne u j hiu
    have hne_v := runLengthEncode_adj_ne v j hiv
    cases ha : (runLengthEncode u)[j].1 <;>
    cases hb : (runLengthEncode u)[j + 1].1 <;>
    cases hc : (runLengthEncode v)[j + 1].1 <;> simp_all

end RunLengthEncoding

section Case1AndCase2Automata

/-- `2p`-state DFA counting the number of letter transitions modulo `p` (for words starting with
`init`). Used in Case 1 of Lemma 4.2 (`main.tex` L291–292). -/
def transitionCountDFA (init : Bool) (p : ℕ) (hp : 0 < p) (target : Fin p) :
    DFA Bool (Bool × Fin p) where
  step q x :=
    if x = q.1 then q
    else (x, ⟨(q.2.val + 1) % p, Nat.mod_lt _ hp⟩)
  start := (init, ⟨0, hp⟩)
  accept := {q | q.2 = target}

private theorem transitionCountDFA_evalFrom_replicate (init : Bool) (p : ℕ) (hp : 0 < p)
    (target : Fin p) (b : Bool) (c : Fin p) (k : ℕ) :
    (transitionCountDFA init p hp target).evalFrom (b, c) (List.replicate k b) = (b, c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons]
    simp only [transitionCountDFA, ite_true]
    exact ih

private lemma run_cons_step_data {b prev : Bool} {k : ℕ} {rest : List (Bool × ℕ)}
    (hpos : ∀ q ∈ (b, k) :: rest, 0 < q.2)
    (hadj : ∀ i (h : i + 1 < ((b, k) :: rest).length),
      ((b, k) :: rest)[i].1 ≠ ((b, k) :: rest)[i + 1].1)
    (hprev : ∀ h : (b, k) :: rest ≠ [],
      prev ≠ (((b, k) :: rest)[0]'(List.length_pos_of_ne_nil h)).1) :
    0 < k ∧ prev ≠ b ∧ List.replicate k b = b :: List.replicate (k - 1) b ∧
      (∀ q' ∈ rest, 0 < q'.2) ∧
      (∀ i (h : i + 1 < rest.length), rest[i].1 ≠ rest[i + 1].1) ∧
      (∀ h : rest ≠ [], b ≠ (rest[0]'(List.length_pos_of_ne_nil h)).1) := by
  have hk : 0 < k := hpos (b, k) (by simp)
  have hne : prev ≠ b := by simpa using hprev (by simp)
  have hrep : List.replicate k b = b :: List.replicate (k - 1) b := by
    cases k with
    | zero => omega
    | succ k' => simp [List.replicate_succ]
  refine ⟨hk, hne, hrep, fun q' hq' => hpos q' (by simp [hq']), ?_, ?_⟩
  · intro i hi
    exact hadj (i + 1) (by simp; omega)
  · intro hne_r
    have := List.length_pos_of_ne_nil hne_r
    simpa using hadj 0 (by simp; omega)

private theorem transitionCountDFA_evalFrom_runs (init : Bool) (p : ℕ) (hp : 0 < p)
    (target : Fin p) :
    ∀ (rs : List (Bool × ℕ)) (prev : Bool) (c : Fin p),
      (∀ q ∈ rs, 0 < q.2) →
      (∀ i (h : i + 1 < rs.length), rs[i].1 ≠ rs[i + 1].1) →
      (∀ h : rs ≠ [], prev ≠ (rs[0]'(List.length_pos_of_ne_nil h)).1) →
      ((transitionCountDFA init p hp target).evalFrom (prev, c)
        (rs.map (fun q => List.replicate q.2 q.1)).flatten).2 =
        ⟨(c.val + rs.length) % p, Nat.mod_lt _ hp⟩ := by
  intro rs
  induction rs with
  | nil =>
    intro prev c _ _ _
    apply Fin.ext
    simp [Nat.mod_eq_of_lt c.isLt]
  | cons q rest ih =>
    intro prev c hpos hadj hprev
    rcases q with ⟨b, k⟩
    obtain ⟨_, hne, hrep, hpos_rest, hadj_rest, hprev_rest⟩ :=
      run_cons_step_data hpos hadj hprev
    simp only [List.map_cons, List.flatten_cons, DFA.evalFrom_of_append, hrep, DFA.evalFrom_cons]
    have hstep : (transitionCountDFA init p hp target).step (prev, c) b =
        (b, ⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩) := by
      simp [transitionCountDFA, hne.symm]
    rw [hstep, transitionCountDFA_evalFrom_replicate]
    rw [ih b ⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩ hpos_rest hadj_rest hprev_rest]
    apply Fin.ext
    simp only [List.length_cons, Nat.mod_add_mod]
    congr 1
    omega

private lemma runLengthEncode_unpack_nonempty {init : Bool} {u : List Bool}
    (hu : u ≠ []) (hinit : u[0]'(List.length_pos_of_ne_nil hu) = init) :
    ∃ k rs, runLengthEncode u = (init, k) :: rs ∧ 0 < k ∧
      u = List.replicate k init ++ (rs.map (fun q => List.replicate q.2 q.1)).flatten ∧
      (∀ q ∈ rs, 0 < q.2) ∧
      (∀ i (h : i + 1 < rs.length), rs[i].1 ≠ rs[i + 1].1) ∧
      (∀ h : rs ≠ [], init ≠ (rs[0]'(List.length_pos_of_ne_nil h)).1) := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a rest =>
    simp only [List.getElem_cons_zero] at hinit
    subst hinit
    obtain ⟨k, rs, hrle, hk⟩ := runLengthEncode_cons_head a rest
    have hflat := runLengthEncode_flatten (a :: rest)
    rw [hrle, List.map_cons, List.flatten_cons] at hflat
    refine ⟨k, rs, hrle, hk, hflat.symm, fun q hq =>
      runLengthEncode_pos (a :: rest) q (by rw [hrle]; simp [hq]), ?_, ?_⟩
    · intro i hi
      have := runLengthEncode_adj_ne (a :: rest) (i + 1) (by rw [hrle]; simp; omega)
      simpa [hrle] using this
    · intro hne_rs
      have hpos := List.length_pos_of_ne_nil hne_rs
      have := runLengthEncode_adj_ne (a :: rest) 0 (by rw [hrle]; simp; omega)
      simpa [hrle] using this

theorem transitionCountDFA_eval_snd (init : Bool) (p : ℕ) (hp : 0 < p) (target : Fin p)
    {u : List Bool} (hu : u ≠ []) (hinit : u[0]'(List.length_pos_of_ne_nil hu) = init) :
    ((transitionCountDFA init p hp target).eval u).2 =
      ⟨((runLengthEncode u).length - 1) % p, Nat.mod_lt _ hp⟩ := by
  obtain ⟨k, rs, hrle, _, hflat, hpos_rs, hadj_rs, hprev_rs⟩ :=
    runLengthEncode_unpack_nonempty hu hinit
  rw [DFA.eval]
  conv_lhs => rw [hflat]
  rw [DFA.evalFrom_of_append]
  change ((transitionCountDFA init p hp target).evalFrom
    ((transitionCountDFA init p hp target).evalFrom (init, ⟨0, hp⟩) (List.replicate k init))
    (rs.map (fun q => List.replicate q.2 q.1)).flatten).2 = _
  rw [transitionCountDFA_evalFrom_replicate,
    transitionCountDFA_evalFrom_runs init p hp target rs init ⟨0, hp⟩ hpos_rs hadj_rs hprev_rs]
  apply Fin.ext
  simp [hrle]

/-- `2p`-state DFA tracking the length of the trailing monochromatic run modulo `p` (for words
starting with `init`). Used in Case 2 of Lemma 4.2 (`main.tex` L294–296). -/
def trailingRunDFA (init : Bool) (p : ℕ) (hp : 0 < p) (target : Fin p) :
    DFA Bool (Bool × Fin p) where
  step q x :=
    if x = q.1 then (q.1, ⟨(q.2.val + 1) % p, Nat.mod_lt _ hp⟩)
    else (x, ⟨1 % p, Nat.mod_lt _ hp⟩)
  start := (init, ⟨0, hp⟩)
  accept := {q | q.2 = target}

private theorem trailingRunDFA_evalFrom_replicate (init : Bool) (p : ℕ) (hp : 0 < p)
    (target : Fin p) (b : Bool) (c : Fin p) (k : ℕ) :
    (trailingRunDFA init p hp target).evalFrom (b, c) (List.replicate k b) =
      (b, ⟨(c.val + k) % p, Nat.mod_lt _ hp⟩) := by
  induction k generalizing c with
  | zero =>
    simp [Nat.mod_eq_of_lt c.isLt]
  | succ k ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons]
    have hstep : (trailingRunDFA init p hp target).step (b, c) b =
        (b, ⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩) := by
      simp [trailingRunDFA]
    rw [hstep, ih]
    refine Prod.ext rfl (Fin.ext ?_)
    simp only [Nat.mod_add_mod]
    congr 1
    omega

private theorem trailingRunDFA_evalFrom_runs (init : Bool) (p : ℕ) (hp : 0 < p)
    (target : Fin p) :
    ∀ (rs : List (Bool × ℕ)) (prev : Bool) (prevLen : ℕ),
      (∀ q ∈ rs, 0 < q.2) →
      (∀ i (h : i + 1 < rs.length), rs[i].1 ≠ rs[i + 1].1) →
      (∀ h : rs ≠ [], prev ≠ (rs[0]'(List.length_pos_of_ne_nil h)).1) →
      ((trailingRunDFA init p hp target).evalFrom (prev, ⟨prevLen % p, Nat.mod_lt _ hp⟩)
        (rs.map (fun q => List.replicate q.2 q.1)).flatten).2 =
        ⟨(((prev, prevLen) :: rs).getLast (by simp)).2 % p, Nat.mod_lt _ hp⟩ := by
  intro rs
  induction rs with
  | nil =>
    intro prev prevLen _ _ _
    simp
  | cons q rest ih =>
    intro prev prevLen hpos hadj hprev
    rcases q with ⟨b, k⟩
    obtain ⟨hk, hne, hrep, hpos_rest, hadj_rest, hprev_rest⟩ :=
      run_cons_step_data hpos hadj hprev
    simp only [List.map_cons, List.flatten_cons, DFA.evalFrom_of_append, hrep, DFA.evalFrom_cons]
    have hstep : (trailingRunDFA init p hp target).step
        (prev, ⟨prevLen % p, Nat.mod_lt _ hp⟩) b =
        (b, ⟨1 % p, Nat.mod_lt _ hp⟩) := by
      simp [trailingRunDFA, hne.symm]
    rw [hstep, trailingRunDFA_evalFrom_replicate]
    have hmod_eq : (1 % p + (k - 1)) % p = k % p := by
      rw [Nat.mod_add_mod]
      congr 1
      omega
    have hfin : (⟨(1 % p + (k - 1)) % p, Nat.mod_lt _ hp⟩ : Fin p) =
        ⟨k % p, Nat.mod_lt _ hp⟩ := Fin.ext hmod_eq
    rw [hfin]
    rw [ih b k hpos_rest hadj_rest hprev_rest]
    simp

theorem trailingRunDFA_eval_snd (init : Bool) (p : ℕ) (hp : 0 < p) (target : Fin p)
    {u : List Bool} (hu : u ≠ []) (hinit : u[0]'(List.length_pos_of_ne_nil hu) = init) :
    ((trailingRunDFA init p hp target).eval u).2 =
      ⟨((runLengthEncode u).getLast ((runLengthEncode_eq_nil_iff u).not.mpr hu)).2 % p,
        Nat.mod_lt _ hp⟩ := by
  obtain ⟨k, rs, hrle, _, hflat, hpos_rs, hadj_rs, hprev_rs⟩ :=
    runLengthEncode_unpack_nonempty hu hinit
  rw [DFA.eval]
  conv_lhs => rw [hflat]
  rw [DFA.evalFrom_of_append]
  change ((trailingRunDFA init p hp target).evalFrom
    ((trailingRunDFA init p hp target).evalFrom (init, ⟨0, hp⟩) (List.replicate k init))
    (rs.map (fun q => List.replicate q.2 q.1)).flatten).2 = _
  rw [trailingRunDFA_evalFrom_replicate]
  simp only [zero_add]
  rw [trailingRunDFA_evalFrom_runs init p hp target rs init k hpos_rs hadj_rs hprev_rs]
  congr 2
  simp [hrle]

end Case1AndCase2Automata

section Case3Transducer

/-- `2p`-state deterministic finite transducer for Case 3 of Lemma 4.2 (`main.tex` L302–347):
tracks `(lastLetter, runLength % p)` on `Bool × Fin p`, and whenever the letter changes emits
`true` if the completed run length is congruent to `r` modulo `p` and `false` otherwise. -/
def runModTransducer (init : Bool) (p : ℕ) (hp : 0 < p) (r : Fin p) :
    DFT Bool Bool (Bool × Fin p) where
  step q x :=
    if x = q.1 then (q.1, ⟨(q.2.val + 1) % p, Nat.mod_lt _ hp⟩)
    else (x, ⟨1 % p, Nat.mod_lt _ hp⟩)
  output q x :=
    if x = q.1 then none else some (decide (q.2 = r))
  start := (init, ⟨0, hp⟩)

private theorem runModTransducer_replicate (init : Bool) (p : ℕ) (hp : 0 < p) (r : Fin p)
    (b : Bool) (c : Fin p) (k : ℕ) :
    (runModTransducer init p hp r).evalFrom (b, c) (List.replicate k b) =
      (b, ⟨(c.val + k) % p, Nat.mod_lt _ hp⟩) ∧
    (runModTransducer init p hp r).transduceFrom (b, c) (List.replicate k b) = [] := by
  induction k generalizing c with
  | zero =>
    refine ⟨?_, by simp [DFT.transduceFrom_nil]⟩
    simp [Nat.mod_eq_of_lt c.isLt]
  | succ k ih =>
    rw [List.replicate_succ, DFT.evalFrom_cons, DFT.transduceFrom_cons]
    have hstep : (runModTransducer init p hp r).step (b, c) b =
        (b, ⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩) := by
      simp [runModTransducer]
    have hout : (runModTransducer init p hp r).output (b, c) b = none := by
      simp [runModTransducer]
    rw [hstep, hout]
    obtain ⟨heval, htrans⟩ := ih ⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩
    refine ⟨?_, by simp [htrans]⟩
    rw [heval]
    refine Prod.ext rfl (Fin.ext ?_)
    simp only [Nat.mod_add_mod]
    congr 1
    omega

private theorem runModTransducer_runs (init : Bool) (p : ℕ) (hp : 0 < p) (r : Fin p) :
    ∀ (rs : List (Bool × ℕ)) (prev : Bool) (prevLen : ℕ),
      (∀ q ∈ rs, 0 < q.2) →
      (∀ i (h : i + 1 < rs.length), rs[i].1 ≠ rs[i + 1].1) →
      (∀ h : rs ≠ [], prev ≠ (rs[0]'(List.length_pos_of_ne_nil h)).1) →
      (runModTransducer init p hp r).transduceFrom (prev, ⟨prevLen % p, Nat.mod_lt _ hp⟩)
        (rs.map (fun q => List.replicate q.2 q.1)).flatten =
        (((prev, prevLen) :: rs).dropLast).map (fun q => decide (q.2 % p = r.val)) := by
  intro rs
  induction rs with
  | nil =>
    intro prev prevLen _ _ _
    simp
  | cons q rest ih =>
    intro prev prevLen hpos hadj hprev
    rcases q with ⟨b, k⟩
    obtain ⟨hk, hne, hrep, hpos_rest, hadj_rest, hprev_rest⟩ :=
      run_cons_step_data hpos hadj hprev
    simp only [List.map_cons, List.flatten_cons, DFT.transduceFrom_append, hrep,
      DFT.transduceFrom_cons, DFT.evalFrom_cons]
    have hstep : (runModTransducer init p hp r).step
        (prev, ⟨prevLen % p, Nat.mod_lt _ hp⟩) b = (b, ⟨1 % p, Nat.mod_lt _ hp⟩) := by
      simp [runModTransducer, hne.symm]
    have hout : (runModTransducer init p hp r).output
        (prev, ⟨prevLen % p, Nat.mod_lt _ hp⟩) b =
        some (decide ((⟨prevLen % p, Nat.mod_lt _ hp⟩ : Fin p) = r)) := by
      simp [runModTransducer, hne.symm]
    rw [hstep, hout]
    obtain ⟨heval_rep, htrans_rep⟩ :=
      runModTransducer_replicate init p hp r b ⟨1 % p, Nat.mod_lt _ hp⟩ (k - 1)
    rw [heval_rep, htrans_rep]
    have hmod_eq : (1 % p + (k - 1)) % p = k % p := by
      rw [Nat.mod_add_mod]
      congr 1
      omega
    have hfin : (⟨(1 % p + (k - 1)) % p, Nat.mod_lt _ hp⟩ : Fin p) =
        ⟨k % p, Nat.mod_lt _ hp⟩ := Fin.ext hmod_eq
    rw [hfin]
    rw [ih b k hpos_rest hadj_rest hprev_rest]
    have hdec : decide ((⟨prevLen % p, Nat.mod_lt _ hp⟩ : Fin p) = r) =
        decide (prevLen % p = r.val) := by
      simp [Fin.ext_iff]
    simp [hdec]

/-- Exact action of `runModTransducer` on any nonempty word starting with `init`: it outputs the
indicator of `α_j ≡ r (mod p)` for every non-final run `α_j` of `u`. -/
theorem runModTransducer_transduce (init : Bool) (p : ℕ) (hp : 0 < p) (r : Fin p)
    {u : List Bool} (hu : u ≠ []) (hinit : u[0]'(List.length_pos_of_ne_nil hu) = init) :
    (runModTransducer init p hp r).transduce u =
      ((runLengthEncode u).dropLast).map (fun q => decide (q.2 % p = r.val)) := by
  obtain ⟨k, rs, hrle, _, hflat, hpos_rs, hadj_rs, hprev_rs⟩ :=
    runLengthEncode_unpack_nonempty hu hinit
  rw [DFT.transduce_eq_transduceFrom]
  conv_lhs => rw [hflat]
  rw [DFT.transduceFrom_append]
  change (runModTransducer init p hp r).transduceFrom (init, ⟨0, hp⟩) (List.replicate k init) ++
    (runModTransducer init p hp r).transduceFrom
      ((runModTransducer init p hp r).evalFrom (init, ⟨0, hp⟩) (List.replicate k init))
      (rs.map (fun q => List.replicate q.2 q.1)).flatten = _
  obtain ⟨heval_rep, htrans_rep⟩ := runModTransducer_replicate init p hp r init ⟨0, hp⟩ k
  rw [heval_rep, htrans_rep, List.nil_append]
  simp only [zero_add]
  rw [runModTransducer_runs init p hp r rs init k hpos_rs hadj_rs hprev_rs, hrle]

end Case3Transducer

section MainSparseLemma

/-- Explicit version of **Lemma 4.2** (`main.tex` `\label{lemma:sparse}`, L274–277), valid for
every `t : ℕ` by writing `max t 2` in the logarithmic factor. -/
theorem lemma_sparse_explicit :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℕ, ∀ u v : List Bool,
      u.length = n → v.length ≤ n → u ≠ v → IsSparse t u →
      (sep u v : ℝ) ≤
        C * Real.logb 2 n * ((max t 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) *
          (Real.logb 2 ((max t 2 : ℕ) : ℝ)) ^ 3 := by
  obtain ⟨Cch, hCch_pos, hchase⟩ := chase_separating_words
  let Cp : ℝ := ((32 ^ 4 + 4 : ℕ) : ℝ)
  let C : ℝ := max (4 * Cp) (32 * Cp * Cch)
  refine ⟨C, by positivity, fun n hn t u v hu hv hne hsp => ?_⟩
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) hn_ge2
  set T : ℕ := max t 2
  have hT_ge2 : 2 ≤ T := le_max_right t 2
  have hT_real : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge2
  have hlogT_ge1 : (1 : ℝ) ≤ Real.logb 2 (T : ℝ) := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) hT_real
  have hT13_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hfactor_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 (T : ℝ)) ^ 3 := by
    have : (1 : ℝ) ≤ (Real.logb 2 (T : ℝ)) ^ 3 := one_le_pow₀ hlogT_ge1
    nlinarith
  have hCp_pos : (0 : ℝ) < Cp := by positivity
  have hsmall_bound : ∀ (h : (sep u v : ℝ) ≤ 2 * Cp * Real.logb 2 n),
      (sep u v : ℝ) ≤ C * Real.logb 2 n * (T : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 (T : ℝ)) ^ 3 := by
    intro h
    have hC_ge : 2 * Cp ≤ C := by
      have : 4 * Cp ≤ C := le_max_left _ _
      linarith
    have h1 : 2 * Cp * Real.logb 2 n ≤ C * Real.logb 2 n := by nlinarith
    have h2 : C * Real.logb 2 n ≤
        C * Real.logb 2 n * ((T : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 (T : ℝ)) ^ 3) := by
      have hCn : 0 ≤ C * Real.logb 2 n := by positivity
      nlinarith
    linarith
  have hu_ne : u ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hu
    omega
  by_cases hv_nil : v = []
  · apply hsmall_bound
    have hlen_ne : u.length ≠ v.length := by rw [hv_nil, List.length_nil]; omega
    have h1 := sep_of_length_ne hn (le_of_eq hu) hv hlen_ne
    nlinarith
  by_cases hhead : u[0]'(List.length_pos_of_ne_nil hu_ne) ≠
      v[0]'(List.length_pos_of_ne_nil hv_nil)
  · apply hsmall_bound
    have h3 : sep u v ≤ 3 := by
      simpa using sep_le_of_getElem_ne (List.length_pos_of_ne_nil hu_ne)
        (List.length_pos_of_ne_nil hv_nil) hhead
    have h3r : (sep u v : ℝ) ≤ 3 := by exact_mod_cast h3
    have hCp_ge3 : (3 : ℝ) ≤ Cp := by dsimp [Cp]; norm_num
    nlinarith
  push Not at hhead
  set init := u[0]'(List.length_pos_of_ne_nil hu_ne)
  have hu_rle_ne : runLengthEncode u ≠ [] := (runLengthEncode_eq_nil_iff u).not.mpr hu_ne
  have hv_rle_ne : runLengthEncode v ≠ [] := (runLengthEncode_eq_nil_iff v).not.mpr hv_nil
  -- Case 1: different number of runs `ℓ ≠ ℓ'`
  by_cases hlen_rle : (runLengthEncode u).length ≠ (runLengthEncode v).length
  · apply hsmall_bound
    have hlu_pos : 0 < (runLengthEncode u).length := List.length_pos_of_ne_nil hu_rle_ne
    have hlv_pos : 0 < (runLengthEncode v).length := List.length_pos_of_ne_nil hv_rle_ne
    have hlu_le : (runLengthEncode u).length - 1 ≤ n := by
      have := runLengthEncode_length_le_length u
      omega
    have hlv_le : (runLengthEncode v).length - 1 ≤ n := by
      have := runLengthEncode_length_le_length v
      omega
    obtain ⟨p, hp_prime, hp_le, hmod⟩ :=
      exists_prime_mod_ne hn hlu_le hlv_le (by omega)
    have hp_pos : 0 < p := hp_prime.pos
    let target : Fin p := ⟨((runLengthEncode u).length - 1) % p, Nat.mod_lt _ hp_pos⟩
    let M := transitionCountDFA init p hp_pos target
    have hne_eval : M.eval u ≠ M.eval v := by
      intro heq
      have hsnd := congrArg Prod.snd heq
      rw [transitionCountDFA_eval_snd init p hp_pos target hu_ne rfl,
        transitionCountDFA_eval_snd init p hp_pos target hv_nil hhead.symm] at hsnd
      exact hmod (congrArg Fin.val hsnd)
    have hsep : sep u v ≤ 2 * p := by
      have hcard : Fintype.card (Bool × Fin p) = 2 * p := by
        simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      simpa [hcard] using sep_le_of_eval_ne hne_eval
    have hsepr : (sep u v : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hsep
    linarith
  push Not at hlen_rle
  -- Case 2: same number of runs, different trailing run length
  let lastU := ((runLengthEncode u).getLast hu_rle_ne).2
  let lastV := ((runLengthEncode v).getLast hv_rle_ne).2
  by_cases hlast : lastU ≠ lastV
  · apply hsmall_bound
    have hlu_le : lastU ≤ n :=
      le_trans (runLengthEncode_snd_le_length (List.getLast_mem hu_rle_ne)) (le_of_eq hu)
    have hlv_le : lastV ≤ n :=
      le_trans (runLengthEncode_snd_le_length (List.getLast_mem hv_rle_ne)) hv
    obtain ⟨p, hp_prime, hp_le, hmod⟩ := exists_prime_mod_ne hn hlu_le hlv_le hlast
    have hp_pos : 0 < p := hp_prime.pos
    let target : Fin p := ⟨lastU % p, Nat.mod_lt _ hp_pos⟩
    let M := trailingRunDFA init p hp_pos target
    have hne_eval : M.eval u ≠ M.eval v := by
      intro heq
      have hsnd := congrArg Prod.snd heq
      rw [trailingRunDFA_eval_snd init p hp_pos target hu_ne rfl,
        trailingRunDFA_eval_snd init p hp_pos target hv_nil hhead.symm] at hsnd
      exact hmod (congrArg Fin.val hsnd)
    have hsep : sep u v ≤ 2 * p := by
      have hcard : Fintype.card (Bool × Fin p) = 2 * p := by
        simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      simpa [hcard] using sep_le_of_eval_ne hne_eval
    have hsepr : (sep u v : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hsep
    linarith
  push Not at hlast
  -- Case 3: same run count, same first letter, same trailing run length; find differing `i < ℓ - 1`
  have hhead_rle : ((runLengthEncode u)[0]'(List.length_pos_of_ne_nil hu_rle_ne)).1 =
      ((runLengthEncode v)[0]'(List.length_pos_of_ne_nil hv_rle_ne)).1 := by
    rw [runLengthEncode_head_fst hu_ne, runLengthEncode_head_fst hv_nil]
    exact hhead
  have hex_i : ∃ i : ℕ, ∃ (hiu : i < (runLengthEncode u).length - 1),
      (runLengthEncode u)[i].2 ≠ ((runLengthEncode v)[i]'(by omega)).2 := by
    by_contra hall
    push Not at hall
    apply hne
    apply runLengthEncode_injective
    apply List.ext_getElem hlen_rle
    intro i hiu hiv
    apply Prod.ext
    · exact runLengthEncode_fst_eq hu_rle_ne hv_rle_ne hhead_rle hiu hiv
    · by_cases hlt : i < (runLengthEncode u).length - 1
      · exact hall i hlt
      · have hi_last : i = (runLengthEncode u).length - 1 := by omega
        have hgu : (runLengthEncode u)[i] = (runLengthEncode u).getLast hu_rle_ne := by
          rw [List.getLast_eq_getElem]
          congr 1
        have hgv : (runLengthEncode v)[i] = (runLengthEncode v).getLast hv_rle_ne := by
          rw [List.getLast_eq_getElem]
          congr 1
          omega
        rw [hgu, hgv]
        exact hlast
  obtain ⟨i, hiu, hdiff_i⟩ := hex_i
  have hiv : i < (runLengthEncode v).length - 1 := by omega
  let αi := (runLengthEncode u)[i].2
  let βi := ((runLengthEncode v)[i]'(by omega)).2
  have hα_le : αi ≤ n :=
    le_trans (runLengthEncode_snd_le_length (List.getElem_mem _)) (le_of_eq hu)
  have hβ_le : βi ≤ n :=
    le_trans (runLengthEncode_snd_le_length (List.getElem_mem _)) hv
  obtain ⟨p, hp_prime, hp_le, hmod_i⟩ := exists_prime_mod_ne hn hα_le hβ_le hdiff_i
  have hp_pos : 0 < p := hp_prime.pos
  let r : Fin p := ⟨αi % p, Nat.mod_lt _ hp_pos⟩
  let Tr := runModTransducer init p hp_pos r
  set u' := Tr.transduce u
  set v' := Tr.transduce v
  have hu'_eq : u' = ((runLengthEncode u).dropLast).map (fun q => decide (q.2 % p = r.val)) :=
    runModTransducer_transduce init p hp_pos r hu_ne rfl
  have hv'_eq : v' = ((runLengthEncode v).dropLast).map (fun q => decide (q.2 % p = r.val)) :=
    runModTransducer_transduce init p hp_pos r hv_nil hhead.symm
  have hu'_ne_v' : u' ≠ v' := by
    intro heq
    have hi_u' : i < u'.length := by
      rw [hu'_eq, List.length_map, List.length_dropLast]
      exact hiu
    have hi_v' : i < v'.length := by
      rw [hv'_eq, List.length_map, List.length_dropLast]
      exact hiv
    have hget : u'[i]'hi_u' = v'[i]'hi_v' := by simp [heq]
    have h1 : u'[i]'hi_u' = true := by
      simp only [hu'_eq, List.getElem_map, List.getElem_dropLast]
      simp [r, αi]
    have h2 : v'[i]'hi_v' = false := by
      simp only [hv'_eq, List.getElem_map, List.getElem_dropLast, decide_eq_false_iff_not]
      intro heq_mod
      exact hmod_i heq_mod.symm
    rw [h1, h2] at hget
    exact Bool.noConfusion hget
  have hrle_le : (runLengthEncode u).length ≤ 2 * t + 1 := runLengthEncode_length_le_of_sparse hsp
  have hu'_len : u'.length ≤ 2 * T := by
    rw [hu'_eq, List.length_map, List.length_dropLast]
    omega
  have hv'_len : v'.length ≤ 2 * T := by
    rw [hv'_eq, List.length_map, List.length_dropLast]
    omega
  have hsep_uv' := hchase (2 * T) (by omega) u' v' hu'_len hv'_len hu'_ne_v'
  have h2T_pow : ((2 * T : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * (T : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
    have h213 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
      have : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa using this
    nlinarith
  have h2T_log : Real.logb 2 ((2 * T : ℕ) : ℝ) ≤ 2 * Real.logb 2 (T : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num)]
    linarith
  have hsep_uv'_bound : (sep u' v' : ℝ) ≤
      16 * Cch * (T : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 (T : ℝ)) ^ 3 := by
    have hlog3 : (Real.logb 2 ((2 * T : ℕ) : ℝ)) ^ 3 ≤ 8 * (Real.logb 2 (T : ℝ)) ^ 3 := by
      have hnonneg : 0 ≤ Real.logb 2 ((2 * T : ℕ) : ℝ) := by
        rw [Real.logb]
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * T)))
          (le_of_lt hlog2_pos)
      have := pow_le_pow_left₀ hnonneg h2T_log 3
      linarith [show (2 * Real.logb 2 (T : ℝ)) ^ 3 = 8 * (Real.logb 2 (T : ℝ)) ^ 3 by ring]
    have hmul : ((2 * T : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 ((2 * T : ℕ) : ℝ)) ^ 3 ≤
        16 * (T : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 (T : ℝ)) ^ 3 := by
      have hnonneg : 0 ≤ Real.logb 2 ((2 * T : ℕ) : ℝ) := by
        rw [Real.logb]
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * T)))
          (le_of_lt hlog2_pos)
      have h1 := mul_le_mul h2T_pow hlog3 (pow_nonneg hnonneg 3) (by positivity)
      linarith
    have hCch_nonneg : 0 ≤ Cch := le_of_lt hCch_pos
    calc (sep u' v' : ℝ)
        ≤ Cch * ((2 * T : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 ((2 * T : ℕ) : ℝ)) ^ 3 :=
          hsep_uv'
      _ = Cch * (((2 * T : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 ((2 * T : ℕ) : ℝ)) ^ 3) := by
          ring
      _ ≤ Cch * (16 * (T : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 (T : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left hmul hCch_nonneg
      _ = 16 * Cch * (T : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 (T : ℝ)) ^ 3 := by ring
  have hcomp : sep u v ≤ 2 * p * sep u' v' := by
    have h1 := DFT.sep_le_transduce_mul Tr hu'_ne_v'
    have hcard : Fintype.card (Bool × Fin p) = 2 * p := by
      simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    rw [hcard, Nat.mul_comm] at h1
    exact h1
  have hcomp_real : (sep u v : ℝ) ≤ (2 * (p : ℝ)) * (sep u' v' : ℝ) := by
    exact_mod_cast hcomp
  have h2p_le : 2 * (p : ℝ) ≤ 2 * Cp * Real.logb 2 n := by linarith
  have hC_ge : 32 * Cp * Cch ≤ C := le_max_right _ _
  calc (sep u v : ℝ)
      ≤ (2 * (p : ℝ)) * (sep u' v' : ℝ) := hcomp_real
    _ ≤ (2 * Cp * Real.logb 2 n) *
          (16 * Cch * (T : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 (T : ℝ)) ^ 3) :=
        mul_le_mul h2p_le hsep_uv'_bound (by positivity) (by positivity)
    _ = (32 * Cp * Cch) *
          (Real.logb 2 n * (T : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 (T : ℝ)) ^ 3) := by ring
    _ ≤ C * (Real.logb 2 n * (T : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 (T : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_right hC_ge (by positivity)
    _ = C * Real.logb 2 n * (T : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 (T : ℝ)) ^ 3 := by ring

/-- **Lemma 4.2** (`main.tex` `\label{lemma:sparse}`, L274–277):
let `u` be a `t`-sparse binary word of length `n ≥ 2` (with `t ≥ 2`). Then for any other binary
word `v` of length at most `n`, `u` and `v` can be separated by a DFA with
`O(log₂ n · t^{1/3} · (log₂ t)^k)` states (here with `k = 3`). -/
theorem lemma_sparse :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ t : ℕ, 2 ≤ t → ∀ u v : List Bool,
      u.length = n → v.length ≤ n → u ≠ v → IsSparse t u →
      (sep u v : ℝ) ≤ C * Real.logb 2 n * (t : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 t) ^ k := by
  obtain ⟨C, hC_pos, hspec⟩ := lemma_sparse_explicit
  refine ⟨C, hC_pos, 3, fun n hn t ht u v hu hv hne hsp => ?_⟩
  have h := hspec n hn t u v hu hv hne hsp
  have hmax : max t 2 = t := max_eq_left ht
  simpa [hmax] using h

end MainSparseLemma

end Papers.arxiv_2608_28385
