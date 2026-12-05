module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuyen Van Kieu, Tan Huu Nguyen, Khanh Van
   To, "An Efficient MaxSAT-DDD Approach for Train Rescheduling via Precedence Propagation and
   Hybrid AMO Encodings", arXiv:2606.16814, https://arxiv.org/abs/2606.16814. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.ExactOne
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2606_16814.Defs
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange

/-!
# Hybrid At-Most-One (AMO) and Resource Occupation Encodings

Formalizes Section 4.3 (equations (6)–(8), `main.tex:545-581`) of Kieu, Nguyen, and To
(`arXiv:2606.16814`):
- Pairwise AMO encoding ($\binom{n}{2}$ binary clauses) built directly on
  `Cslib.Logic.PL.Clause.atMostOneOccurrences` from
  `CslibFrontier.Logics.Propositional.CNF.ExactOne`.
- Sinz (2005) sequential-counter AMO encoding (equation (8)) with $n - 1$ auxiliary prefix
  variables and $3n - 4$ binary clauses.
- Hybrid AMO policy switching at threshold $\theta = 6$, the theoretical crossing point
  where $3n - 4 < \binom{n}{2}$ ($14 < 15$ at $n = 6$).
- Multi-clique hybrid AMO projection-equivalence and total clause-count dominance.
- Occupation indicator clause encoding (equation (7)) linking ladder literals to resource
  occupation at discrete time $\tau$.

## Main definitions

* `Papers.arxiv_2606_16814.pairwiseAMO`: pairwise AMO clauses reusing
  `Cslib.Logic.PL.Clause.atMostOneOccurrences`.
* `Papers.arxiv_2606_16814.seqCounterAMO`: Sinz sequential-counter AMO clauses (eq. (8)).
* `Papers.arxiv_2606_16814.seqCounterAuxWitness`: canonical prefix-OR auxiliary witness.
* `Papers.arxiv_2606_16814.hybridAMO`: hybrid pairwise/sequential-counter AMO with
  threshold `θ`.
* `Papers.arxiv_2606_16814.multiCliquePairwiseAMO`, `multiCliqueHybridAMO`: multi-clique
  AMO families with disjoint per-clique auxiliary variables.
* `Papers.arxiv_2606_16814.occIndClause`: occupation-indicator implication clause (eq. (7)).

## Main results

* `Papers.arxiv_2606_16814.eval_pairwiseAMO_iff`, `length_pairwiseAMO`: semantics and
  exact $\binom{n}{2}$ clause count of pairwise AMO.
* `Papers.arxiv_2606_16814.length_seqCounterAMO`: exact $3n - 4$ clause count for $n \ge 2$.
* `Papers.arxiv_2606_16814.projEquiv_pairwiseAMO_seqCounterAMO`: exact projection
  equisatisfiability between pairwise AMO and Sinz's sequential counter.
* `Papers.arxiv_2606_16814.seqCounterAMO_unique_aux_of_true`: unit-propagation strength
  (a true input uniquely determines all prefix variables and forces all other inputs false).
* `Papers.arxiv_2606_16814.seqCounter_lt_pairwise_iff`: $3n - 4 < \binom{n}{2} \iff n \ge 6$
  for all $n \ge 2$, `crossing_point_six` ($14 < 15$ at $n = 6$), and `length_hybridAMO_six_eq_min`:
  threshold $\theta = 6$ achieves the exact minimum clause count $\min(\binom{n}{2}, 3n - 4)$.
* `Papers.arxiv_2606_16814.projEquiv_multiCliqueAMO` and
  `length_multiCliqueHybridAMO_six_le_pairwise`: exactness and clause-count dominance across
  arbitrary resource-capacity clique families.
* `Papers.arxiv_2606_16814.eval_occIndClause_iff` and `occEvent_iff_mem_Ico`: exact
  semantics of equation (7) and integer-time occupation intervals.
-/

public section

namespace Papers.arxiv_2606_16814

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Helper Lemma Relating `List.countP ≤ 1` to Index Pairs -/

/-- At most one position in `vs` satisfies `p` if and only if no two distinct positions
`a < b` both satisfy `p`. -/
theorem countP_le_one_iff_forall_lt (p : V → Bool) (vs : List V) :
    vs.countP p ≤ 1 ↔
      ∀ (a b : ℕ) (ha : a < vs.length) (hb : b < vs.length),
        a < b → ¬(p (vs[a]'ha) = true ∧ p (vs[b]'hb) = true) := by
  induction vs with
  | nil =>
    simp
  | cons x xs ih =>
    constructor
    · intro h a b ha hb hab
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b' =>
          rintro ⟨hx, hb'⟩
          simp only [List.getElem_cons_zero] at hx
          simp only [List.getElem_cons_succ] at hb'
          simp only [List.countP_cons, hx, ↓reduceIte] at h
          have hzero : xs.countP p = 0 := by omega
          exact List.countP_eq_zero.mp hzero _ (List.getElem_mem (by simpa using hb)) hb'
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          have hxs : xs.countP p ≤ 1 := by
            simp only [List.countP_cons] at h
            split_ifs at h <;> omega
          simpa only [List.getElem_cons_succ] using
            ih.mp hxs a' b' (by simpa using ha) (by simpa using hb) (by omega)
    · intro h
      have htail : xs.countP p ≤ 1 := by
        apply ih.mpr
        intro a b ha hb hab
        have h' := h (a + 1) (b + 1) (by simpa using ha) (by simpa using hb) (by omega)
        simpa only [List.getElem_cons_succ] using h'
      simp only [List.countP_cons]
      split_ifs with hx
      · have hzero : xs.countP p = 0 := by
          rw [List.countP_eq_zero]
          intro y hy
          obtain ⟨b', hb', rfl⟩ := List.getElem_of_mem hy
          by_contra hpy
          have hpyt : p (xs[b']'hb') = true := by simpa using hpy
          exact h 0 (b' + 1) (by simp) (by simp [hb']) (Nat.zero_lt_succ b') ⟨hx, hpyt⟩
        omega
      · exact htail

/-! ### Pairwise At-Most-One Encoding (`main.tex:551-554, 569-570`) -/

/-- Pairwise at-most-one (AMO) encoding over a list of variables `vs`, directly reusing
`Cslib.Logic.PL.Clause.atMostOneOccurrences` from `CslibFrontier` (`main.tex:569-570`). -/
def pairwiseAMO (vs : List V) : CNF V :=
  Clause.atMostOneOccurrences (vs.map (·, true))

/-- Semantics of `pairwiseAMO`: satisfied by `σ` iff at most one position in `vs` is true. -/
theorem eval_pairwiseAMO_iff (σ : V → Bool) (vs : List V) :
    (pairwiseAMO vs).eval σ = true ↔ vs.countP σ ≤ 1 := by
  unfold pairwiseAMO
  rw [Clause.eval_atMostOneOccurrences]
  rw [List.countP_map]
  have hfn : (Literal.eval σ ∘ fun v ↦ (v, true)) = σ := by
    funext v
    simp [Literal.eval]
  rw [hfn]

/-- Index-pair characterization of `pairwiseAMO` (equation (6), `main.tex:551-554`):
no two distinct positions `a < b` in `vs` are both assigned `true`. -/
theorem eval_pairwiseAMO_iff_forall_lt (σ : V → Bool) (vs : List V) :
    (pairwiseAMO vs).eval σ = true ↔
      ∀ (a b : ℕ) (ha : a < vs.length) (hb : b < vs.length),
        a < b → ¬(σ (vs[a]'ha) = true ∧ σ (vs[b]'hb) = true) := by
  rw [eval_pairwiseAMO_iff, countP_le_one_iff_forall_lt]

private theorem length_atMostOneOccurrences (c : Clause V) :
    c.atMostOneOccurrences.length = c.length.choose 2 := by
  induction c with
  | nil => simp [Clause.atMostOneOccurrences]
  | cons l c ih =>
    rw [Clause.atMostOneOccurrences, List.length_append, List.length_map, ih, List.length_cons,
      Nat.choose_succ_succ, Nat.choose_one_right]

/-- Exact clause count of pairwise AMO (`main.tex:569`): $\binom{n}{2}$ clauses. -/
theorem length_pairwiseAMO (vs : List V) :
    (pairwiseAMO vs).length = vs.length.choose 2 := by
  unfold pairwiseAMO
  rw [length_atMostOneOccurrences, List.length_map]

/-- Closed-form clause count of pairwise AMO (`main.tex:580`): $n(n-1)/2$ clauses. -/
theorem length_pairwiseAMO_eq_mul_div (vs : List V) :
    (pairwiseAMO vs).length = vs.length * (vs.length - 1) / 2 := by
  rw [length_pairwiseAMO, Nat.choose_two_right]

/-! ### Sinz (2005) Sequential-Counter AMO Encoding (`main.tex:570-579`, Eq. (8)) -/

/-- Sinz sequential-counter AMO encoding (equation (8), `main.tex:573-579`) on a variable list
`vs` of length $n$, using $n - 1$ fresh auxiliary prefix variables `Fin (vs.length - 1)`:
- $\neg x_1 \lor s_1$,
- $\neg x_j \lor s_j$, $\neg s_{j-1} \lor s_j$, $\neg x_j \lor \neg s_{j-1}$ for $1 < j < n$,
- $\neg x_n \lor \neg s_{n-1}$.
For $n \le 1$, returns the empty formula `[]`. -/
def seqCounterAMO (vs : List V) : CNF (V ⊕ Fin (vs.length - 1)) :=
  if hn : 2 ≤ vs.length then
    let cFirst : Clause (V ⊕ Fin (vs.length - 1)) :=
      [(Sum.inl (vs[0]'(by omega)), false), (Sum.inr ⟨0, by omega⟩, true)]
    let cMid : CNF (V ⊕ Fin (vs.length - 1)) :=
      (List.finRange (vs.length - 2)).flatMap fun idx ↦
        let j := idx.1 + 1
        [ [(Sum.inl (vs[j]'(by omega)), false), (Sum.inr ⟨j, by omega⟩, true)],
          [(Sum.inr ⟨idx.1, by omega⟩, false), (Sum.inr ⟨j, by omega⟩, true)],
          [(Sum.inl (vs[j]'(by omega)), false), (Sum.inr ⟨idx.1, by omega⟩, false)] ]
    let cLast : Clause (V ⊕ Fin (vs.length - 1)) :=
      [(Sum.inl (vs[vs.length - 1]'(by omega)), false),
        (Sum.inr ⟨vs.length - 2, by omega⟩, false)]
    [cFirst] ++ cMid ++ [cLast]
  else
    []

/-- Exact clause count of Sinz's sequential counter (`main.tex:580`): $3n - 4$ clauses for all
$n \ge 2$. -/
theorem length_seqCounterAMO {vs : List V} (hn : 2 ≤ vs.length) :
    (seqCounterAMO vs).length = 3 * vs.length - 4 := by
  unfold seqCounterAMO
  simp only [hn, ↓reduceDIte, List.length_append, List.length_singleton, List.length_flatMap]
  have hmap :
      ((List.finRange (vs.length - 2)).map fun idx ↦
        ([ [(Sum.inl (vs[idx.1 + 1]'(by omega)), false),
              (Sum.inr ⟨idx.1 + 1, by omega⟩, true)],
           [(Sum.inr ⟨idx.1, by omega⟩, false),
              (Sum.inr ⟨idx.1 + 1, by omega⟩, true)],
           [(Sum.inl (vs[idx.1 + 1]'(by omega)), false),
              (Sum.inr ⟨idx.1, by omega⟩, false)] ] :
            CNF (V ⊕ Fin (vs.length - 1))).length).sum =
      3 * (vs.length - 2) := by
    simp [List.map_const', List.sum_replicate, Nat.mul_comm]
  rw [hmap]
  omega

/-- Canonical prefix-OR auxiliary witness $s_k = \bigvee_{a \le k} x_{v_a}$ for the sequential
counter encoding. -/
def seqCounterAuxWitness (vs : List V) (σ : V → Bool) : Fin (vs.length - 1) → Bool :=
  fun k ↦ (vs.take (k.1 + 1)).any σ

private theorem seqCounterAuxWitness_eq_true_iff (vs : List V) (σ : V → Bool)
    (k : Fin (vs.length - 1)) :
    seqCounterAuxWitness vs σ k = true ↔
      ∃ (a : ℕ) (ha : a < vs.length), a ≤ k.1 ∧ σ (vs[a]'ha) = true := by
  unfold seqCounterAuxWitness
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hσv⟩
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hv
    have ha1 : a < k.1 + 1 := by
      rw [List.length_take] at ha
      exact lt_of_lt_of_le ha (Nat.min_le_left _ _)
    have ha2 : a < vs.length := by
      rw [List.length_take] at ha
      exact lt_of_lt_of_le ha (Nat.min_le_right _ _)
    refine ⟨a, ha2, by omega, ?_⟩
    simpa [List.getElem_take] using hσv
  · rintro ⟨a, ha, hak, hσa⟩
    have hatake : a < (vs.take (k.1 + 1)).length := by
      rw [List.length_take]
      omega
    refine ⟨(vs.take (k.1 + 1))[a]'hatake, List.getElem_mem hatake, ?_⟩
    simpa [List.getElem_take] using hσa

private theorem eval_binClause_eq_true_iff {W : Type*} (α : W → Bool) (l₁ l₂ : Literal W) :
    Clause.eval α [l₁, l₂] = true ↔ α l₁.1 = l₁.2 ∨ α l₂.1 = l₂.2 := by
  simp

/-- Extracting the five clause-group implications from a satisfying assignment of
`seqCounterAMO vs` when `2 ≤ vs.length`. -/
private theorem eval_seqCounterAMO_clauses {vs : List V} (hn : 2 ≤ vs.length)
    {σ : V → Bool} {τ : Fin (vs.length - 1) → Bool}
    (heval : (seqCounterAMO vs).eval (Sum.elim σ τ) = true) :
    (σ (vs[0]'(by omega)) = true → τ ⟨0, by omega⟩ = true) ∧
    (∀ (j : ℕ) (hj1 : 1 ≤ j) (hjn : j < vs.length - 1),
      (σ (vs[j]'(by omega)) = true → τ ⟨j, by omega⟩ = true) ∧
      (τ ⟨j - 1, by omega⟩ = true → τ ⟨j, by omega⟩ = true) ∧
      ¬(σ (vs[j]'(by omega)) = true ∧ τ ⟨j - 1, by omega⟩ = true)) ∧
    ¬(σ (vs[vs.length - 1]'(by omega)) = true ∧ τ ⟨vs.length - 2, by omega⟩ = true) := by
  unfold seqCounterAMO at heval
  simp only [hn, ↓reduceDIte, CNF.eval_append, Bool.and_eq_true, CNF.eval_cons, CNF.eval_nil,
    Bool.and_true, CNF.eval_flatMap_eq_true_iff] at heval
  obtain ⟨⟨hfirst, hmid⟩, hlast⟩ := heval
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    rw [eval_binClause_eq_true_iff] at hfirst
    rcases hfirst with h | h
    · simp [h0] at h
    · exact h
  · intro j hj1 hjn
    let idx : Fin (vs.length - 2) := ⟨j - 1, by omega⟩
    have hidx := hmid idx (List.mem_finRange idx)
    obtain ⟨hc1, hc2, hc3⟩ := hidx
    have hjeq : idx.1 + 1 = j := by simp [idx]; omega
    rw [eval_binClause_eq_true_iff] at hc1 hc2 hc3
    refine ⟨?_, ?_, ?_⟩
    · intro hj
      rcases hc1 with h | h
      · simp [hjeq, hj] at h
      · simpa [hjeq] using h
    · intro hprev
      rcases hc2 with h | h
      · simp [idx, hprev] at h
      · simpa [hjeq] using h
    · rintro ⟨hj, hprev⟩
      rcases hc3 with h | h
      · simp [hjeq, hj] at h
      · simp [idx, hprev] at h
  · rintro ⟨hlastx, hlasts⟩
    rw [eval_binClause_eq_true_iff] at hlast
    rcases hlast with h | h
    · simp [hlastx] at h
    · simp [hlasts] at h

/-- Forward prefix propagation inside Sinz's sequential counter: if `x_a = true`, then
`s_k = true` for every `k` with `a ≤ k < n - 1`. -/
private theorem seqCounterAMO_prefix_true {vs : List V} (hn : 2 ≤ vs.length)
    {σ : V → Bool} {τ : Fin (vs.length - 1) → Bool}
    (heval : (seqCounterAMO vs).eval (Sum.elim σ τ) = true)
    {a : ℕ} (ha : a < vs.length) (hσa : σ (vs[a]'ha) = true)
    {k : ℕ} (hak : a ≤ k) (hk : k < vs.length - 1) :
    τ ⟨k, hk⟩ = true := by
  obtain ⟨hfirst, hmid, _⟩ := eval_seqCounterAMO_clauses hn heval
  induction k with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact hfirst hσa
  | succ m ih =>
    by_cases ham : a ≤ m
    · exact (hmid (m + 1) (by omega) hk).2.1 (ih ham (by omega))
    · have haeq : a = m + 1 := by omega
      subst haeq
      exact (hmid (m + 1) (by omega) hk).1 hσa

/-- Backward prefix propagation inside Sinz's sequential counter: if `x_a = true`, then
`s_k = false` for every `k < a`. -/
private theorem seqCounterAMO_prefix_false {vs : List V} (hn : 2 ≤ vs.length)
    {σ : V → Bool} {τ : Fin (vs.length - 1) → Bool}
    (heval : (seqCounterAMO vs).eval (Sum.elim σ τ) = true)
    {a : ℕ} (ha : a < vs.length) (hσa : σ (vs[a]'ha) = true)
    {k : ℕ} (hka : k < a) (hk : k < vs.length - 1) :
    τ ⟨k, hk⟩ = false := by
  obtain ⟨_, hmid, hlast⟩ := eval_seqCounterAMO_clauses hn heval
  have hprev_false : ∀ (m : ℕ) (hm : m < vs.length - 1), m < a → τ ⟨m, hm⟩ = false := by
    intro m hm hma
    by_contra hne
    have hmt : τ ⟨m, hm⟩ = true := by simpa using hne
    have hprop : ∀ (d : ℕ) (hd : m + d < vs.length - 1), τ ⟨m + d, hd⟩ = true := by
      intro d
      induction d with
      | zero => intro _; simpa using hmt
      | succ d' ih =>
        intro hd
        have hstep := (hmid (m + d' + 1) (by omega) (by omega)).2.1
        have hprev' : τ ⟨m + d' + 1 - 1, by omega⟩ = true := by
          simpa using ih (by omega)
        simpa [Nat.add_assoc] using hstep hprev'
    have hpred : τ ⟨a - 1, by omega⟩ = true := by
      have hd : m + (a - 1 - m) = a - 1 := by omega
      have htmp := hprop (a - 1 - m) (by omega)
      simpa [hd] using htmp
    by_cases halast : a = vs.length - 1
    · subst halast
      have hpred' : τ ⟨vs.length - 2, by omega⟩ = true := by
        simpa [show vs.length - 1 - 1 = vs.length - 2 by omega] using hpred
      exact hlast ⟨hσa, hpred'⟩
    · exact (hmid a (by omega) (by omega)).2.2 ⟨hσa, hpred⟩
  exact hprev_false k hk hka

/-- Soundness of Sinz's sequential counter: every satisfying assignment of `seqCounterAMO vs`
assigns `true` to at most one variable position in `vs`. -/
theorem countP_le_one_of_eval_seqCounterAMO {vs : List V}
    {σ : V → Bool} {τ : Fin (vs.length - 1) → Bool}
    (heval : (seqCounterAMO vs).eval (Sum.elim σ τ) = true) :
    vs.countP σ ≤ 1 := by
  by_cases hn : 2 ≤ vs.length
  · rw [countP_le_one_iff_forall_lt]
    intro a b ha hb hab ⟨hσa, hσb⟩
    obtain ⟨_, hmid, hlast⟩ := eval_seqCounterAMO_clauses hn heval
    have hs : τ ⟨b - 1, by omega⟩ = true :=
      seqCounterAMO_prefix_true hn heval ha hσa (by omega) (by omega)
    by_cases hblast : b = vs.length - 1
    · subst hblast
      have hs' : τ ⟨vs.length - 2, by omega⟩ = true := by
        simpa [show vs.length - 1 - 1 = vs.length - 2 by omega] using hs
      exact hlast ⟨hσb, hs'⟩
    · exact (hmid b (by omega) (by omega)).2.2 ⟨hσb, hs⟩
  · exact le_trans (List.countP_le_length) (by omega)

/-- Completeness of Sinz's sequential counter: whenever at most one position in `vs` is true
under `σ`, the canonical prefix-OR witness `seqCounterAuxWitness vs σ` satisfies
`seqCounterAMO vs`. -/
theorem eval_seqCounterAMO_witness (σ : V → Bool) (vs : List V) (h : vs.countP σ ≤ 1) :
    (seqCounterAMO vs).eval (Sum.elim σ (seqCounterAuxWitness vs σ)) = true := by
  unfold seqCounterAMO
  split_ifs with hn
  · have hpair := (countP_le_one_iff_forall_lt σ vs).mp h
    rw [CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true,
      CNF.eval_cons, CNF.eval_nil, Bool.and_true, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
      CNF.eval_flatMap_eq_true_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [eval_binClause_eq_true_iff]
      by_cases h0 : σ (vs[0]'(by omega)) = true
      · right
        exact (seqCounterAuxWitness_eq_true_iff vs σ ⟨0, by omega⟩).mpr
          ⟨0, by omega, le_rfl, h0⟩
      · left
        simpa using h0
    · intro idx _
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true]
      refine ⟨?_, ?_, ?_⟩
      · rw [eval_binClause_eq_true_iff]
        by_cases hj : σ (vs[idx.1 + 1]'(by omega)) = true
        · right
          exact (seqCounterAuxWitness_eq_true_iff vs σ ⟨idx.1 + 1, by omega⟩).mpr
            ⟨idx.1 + 1, by omega, le_rfl, hj⟩
        · left
          simpa using hj
      · rw [eval_binClause_eq_true_iff]
        by_cases hprev : seqCounterAuxWitness vs σ ⟨idx.1, by omega⟩ = true
        · right
          obtain ⟨a, ha, hai, hσa⟩ :=
            (seqCounterAuxWitness_eq_true_iff vs σ ⟨idx.1, by omega⟩).mp hprev
          dsimp at hai
          exact (seqCounterAuxWitness_eq_true_iff vs σ ⟨idx.1 + 1, by omega⟩).mpr
            ⟨a, ha, Nat.le_succ_of_le hai, hσa⟩
        · left
          simpa using hprev
      · rw [eval_binClause_eq_true_iff]
        by_cases hj : σ (vs[idx.1 + 1]'(by omega)) = true
        · right
          by_contra hprev
          have hprevt : seqCounterAuxWitness vs σ ⟨idx.1, by omega⟩ = true := by
            simpa using hprev
          obtain ⟨a, ha, hai, hσa⟩ :=
            (seqCounterAuxWitness_eq_true_iff vs σ ⟨idx.1, by omega⟩).mp hprevt
          dsimp at hai
          exact hpair a (idx.1 + 1) ha (by omega) (by omega) ⟨hσa, hj⟩
        · left
          simpa using hj
    · rw [eval_binClause_eq_true_iff]
      by_cases hlast : σ (vs[vs.length - 1]'(by omega)) = true
      · right
        by_contra hprev
        have hprevt : seqCounterAuxWitness vs σ ⟨vs.length - 2, by omega⟩ = true := by
          simpa using hprev
        obtain ⟨a, ha, hai, hσa⟩ :=
          (seqCounterAuxWitness_eq_true_iff vs σ ⟨vs.length - 2, by omega⟩).mp hprevt
        dsimp at hai
        exact hpair a (vs.length - 1) ha (by omega) (by omega) ⟨hσa, hlast⟩
      · left
        simpa using hlast
  · simp

/-- Exact projection equisatisfiability between pairwise AMO and Sinz's sequential counter
(`main.tex:580`). -/
theorem projEquiv_pairwiseAMO_seqCounterAMO (vs : List V) :
    ProjEquiv (pairwiseAMO vs) (seqCounterAMO vs) := by
  rw [projEquiv_iff]
  intro σ
  rw [eval_pairwiseAMO_iff]
  constructor
  · intro h
    exact ⟨seqCounterAuxWitness vs σ, eval_seqCounterAMO_witness σ vs h⟩
  · rintro ⟨τ, hτ⟩
    exact countP_le_one_of_eval_seqCounterAMO hτ

/-- Unit-propagation / generalized arc-consistency property of Sinz's sequential counter
(`main.tex:980`): whenever input `a` is assigned `true`, all auxiliary prefix variables are
uniquely determined (`τ k = decide (a ≤ k)`) and every other input `b ≠ a` is forced `false`. -/
theorem seqCounterAMO_unique_aux_of_true {vs : List V} (hn : 2 ≤ vs.length)
    {σ : V → Bool} {τ : Fin (vs.length - 1) → Bool}
    (heval : (seqCounterAMO vs).eval (Sum.elim σ τ) = true)
    {a : ℕ} (ha : a < vs.length) (hσa : σ (vs[a]'ha) = true) :
    (∀ k : Fin (vs.length - 1), τ k = decide (a ≤ k.1)) ∧
    (∀ (b : ℕ) (hb : b < vs.length), b ≠ a → σ (vs[b]'hb) = false) := by
  refine ⟨fun k ↦ ?_, fun b hb hba ↦ ?_⟩
  · by_cases hak : a ≤ k.1
    · rw [decide_eq_true hak]
      exact seqCounterAMO_prefix_true hn heval ha hσa hak k.2
    · rw [decide_eq_false hak]
      exact seqCounterAMO_prefix_false hn heval ha hσa (by omega) k.2
  · have hpair := (countP_le_one_iff_forall_lt σ vs).mp
      (countP_le_one_of_eval_seqCounterAMO heval)
    by_contra hne
    have hσb : σ (vs[b]'hb) = true := by simpa using hne
    rcases lt_or_gt_of_ne hba with hlt | hgt
    · exact hpair b a hb ha hlt ⟨hσb, hσa⟩
    · exact hpair a b ha hb hgt ⟨hσa, hσb⟩

/-! ### Hybrid AMO Policy and the $n = 6$ Crossing-Point Theorem (`main.tex:580`) -/

/-- Hybrid AMO policy (`main.tex:580`): uses pairwise AMO when `vs.length < θ` (default
`θ = 6`), and Sinz's sequential-counter AMO when `θ ≤ vs.length`. -/
def hybridAMO (θ : ℕ) (vs : List V) : CNF (V ⊕ Fin (vs.length - 1)) :=
  if vs.length < θ then (pairwiseAMO vs).relabel Sum.inl else seqCounterAMO vs

/-- Exact projection equisatisfiability of the hybrid AMO encoding with pairwise AMO for
every threshold `θ : ℕ`. -/
theorem projEquiv_pairwiseAMO_hybridAMO (θ : ℕ) (vs : List V) :
    ProjEquiv (pairwiseAMO vs) (hybridAMO θ vs) := by
  unfold hybridAMO
  split_ifs with hlt
  · rw [projEquiv_iff]
    intro σ
    constructor
    · intro h
      refine ⟨fun _ ↦ false, ?_⟩
      simpa [CNF.eval_relabel, Function.comp_def] using h
    · rintro ⟨τ, hτ⟩
      simpa [CNF.eval_relabel, Function.comp_def] using hτ
  · exact projEquiv_pairwiseAMO_seqCounterAMO vs

/-- Theoretical crossing point (`main.tex:580`): for all clique sizes $n \ge 2$, the
sequential-counter clause count $3n - 4$ is strictly smaller than the pairwise clause count
$\binom{n}{2}$ if and only if $n \ge 6$. -/
theorem seqCounter_lt_pairwise_iff {n : ℕ} (hn : 2 ≤ n) :
    3 * n - 4 < n.choose 2 ↔ 6 ≤ n := by
  rw [Nat.choose_two_right]
  constructor
  · intro hlt
    by_contra hlt6
    have hcases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> omega
  · intro hge
    by_cases h6eq : n = 6
    · subst h6eq; decide
    · have h7 : 7 ≤ n := by omega
      have hge7 : 7 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) h7
      omega

/-- Complement of the crossing-point theorem: for $2 \le n$, pairwise uses at most as many
clauses as the sequential counter iff $n < 6$. -/
theorem pairwise_le_seqCounter_iff {n : ℕ} (hn : 2 ≤ n) :
    n.choose 2 ≤ 3 * n - 4 ↔ n < 6 := by
  have h := seqCounter_lt_pairwise_iff hn
  omega

/-- Concrete clause counts at the crossing point $n = 6$ (`main.tex:580`):
for any clique `vs` of size 6, `seqCounterAMO vs` uses $3 \cdot 6 - 4 = 14$ clauses while
`pairwiseAMO vs` uses $\binom{6}{2} = 15$ clauses. -/
theorem crossing_point_six {vs : List V} (h6 : vs.length = 6) :
    (seqCounterAMO vs).length = 14 ∧
    (pairwiseAMO vs).length = 15 ∧
    (seqCounterAMO vs).length < (pairwiseAMO vs).length := by
  rw [length_seqCounterAMO (by omega), length_pairwiseAMO, h6]
  decide

/-- Optimality of the default threshold $\theta = 6$: for every clique of size $n \ge 2$,
`hybridAMO 6` attains the exact minimum clause count $\min(\binom{n}{2}, 3n - 4)$. -/
theorem length_hybridAMO_six_eq_min {vs : List V} (hn : 2 ≤ vs.length) :
    (hybridAMO 6 vs).length = min (vs.length.choose 2) (3 * vs.length - 4) := by
  unfold hybridAMO
  split_ifs with hlt
  · rw [CNF.relabel, List.length_map, length_pairwiseAMO]
    have hle : vs.length.choose 2 ≤ 3 * vs.length - 4 :=
      (pairwise_le_seqCounter_iff hn).mpr hlt
    exact (min_eq_left hle).symm
  · rw [length_seqCounterAMO hn]
    have hlt' : 3 * vs.length - 4 < vs.length.choose 2 :=
      (seqCounter_lt_pairwise_iff hn).mpr (by omega)
    exact (min_eq_right (le_of_lt hlt')).symm

/-- `hybridAMO 6` never uses more clauses than `pairwiseAMO` for any clique size. -/
theorem length_hybridAMO_six_le_pairwise (vs : List V) :
    (hybridAMO 6 vs).length ≤ (pairwiseAMO vs).length := by
  by_cases hn : 2 ≤ vs.length
  · rw [length_hybridAMO_six_eq_min hn, length_pairwiseAMO]
    exact min_le_left _ _
  · unfold hybridAMO
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, CNF.relabel, List.length_map]

/-- `hybridAMO 6` uses strictly fewer clauses than `pairwiseAMO` whenever `6 ≤ vs.length`. -/
theorem length_hybridAMO_six_lt_pairwise {vs : List V} (hn : 6 ≤ vs.length) :
    (hybridAMO 6 vs).length < (pairwiseAMO vs).length := by
  rw [length_hybridAMO_six_eq_min (by omega), length_pairwiseAMO]
  exact lt_of_le_of_lt (min_le_right _ _) ((seqCounter_lt_pairwise_iff (by omega)).mpr hn)

/-- Linear clause-count bound for `hybridAMO 6`: at most $3n$ clauses for every clique of
size $n$ (`main.tex:980`). -/
theorem length_hybridAMO_six_le_linear (vs : List V) :
    (hybridAMO 6 vs).length ≤ 3 * vs.length := by
  by_cases hn : 2 ≤ vs.length
  · rw [length_hybridAMO_six_eq_min hn]
    exact le_trans (min_le_right _ _) (by omega)
  · unfold hybridAMO
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, CNF.relabel, List.length_map,
      length_pairwiseAMO, Nat.choose_two_right]
    have hcases : vs.length = 0 ∨ vs.length = 1 := by omega
    rcases hcases with h0 | h1
    · simp [h0]
    · simp [h1]

/-! ### Multi-Clique Hybrid AMO Encoding -/

/-- Auxiliary variable index type for a list of resource-capacity cliques: each clique `idx`
receives its own disjoint block of `(cliques[idx]).length - 1` auxiliary variables. -/
abbrev CliqueAuxVar {V : Type*} (cliques : List (List V)) : Type :=
  Σ idx : Fin cliques.length, Fin ((cliques[idx]).length - 1)

/-- Baseline pairwise AMO clauses across a list of resource-capacity cliques. -/
def multiCliquePairwiseAMO (cliques : List (List V)) : CNF V :=
  cliques.flatMap pairwiseAMO

/-- Semantics of `multiCliquePairwiseAMO`: satisfied by `σ` iff every clique in `cliques`
has at most one variable position assigned `true`. -/
theorem eval_multiCliquePairwiseAMO_iff (σ : V → Bool) (cliques : List (List V)) :
    (multiCliquePairwiseAMO cliques).eval σ = true ↔ ∀ c ∈ cliques, c.countP σ ≤ 1 := by
  unfold multiCliquePairwiseAMO
  rw [CNF.eval_flatMap_eq_true_iff]
  simp only [eval_pairwiseAMO_iff]

/-- Hybrid AMO clauses across a list of resource-capacity cliques with threshold `θ`, using
disjoint per-clique auxiliary variables `CliqueAuxVar cliques`. -/
def multiCliqueHybridAMO (θ : ℕ) (cliques : List (List V)) : CNF (V ⊕ CliqueAuxVar cliques) :=
  (List.finRange cliques.length).flatMap fun idx ↦
    (hybridAMO θ (cliques[idx])).relabel (Sum.map id fun k ↦ ⟨idx, k⟩)

/-- Exact projection equisatisfiability between multi-clique pairwise AMO and multi-clique
hybrid AMO for any threshold `θ` and any clique family (`main.tex:580`). -/
theorem projEquiv_multiCliqueAMO (θ : ℕ) (cliques : List (List V)) :
    ProjEquiv (multiCliquePairwiseAMO cliques) (multiCliqueHybridAMO θ cliques) := by
  rw [projEquiv_iff]
  intro σ
  unfold multiCliquePairwiseAMO multiCliqueHybridAMO
  simp only [CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro hpair
    have hex : ∀ idx : Fin cliques.length,
        ∃ τc : Fin ((cliques[idx]).length - 1) → Bool,
          (hybridAMO θ (cliques[idx])).eval (Sum.elim σ τc) = true := by
      intro idx
      exact ((projEquiv_iff.mp (projEquiv_pairwiseAMO_hybridAMO θ (cliques[idx]))) σ).mp
        (hpair (cliques[idx]) (List.getElem_mem idx.2))
    choose τf hτf using hex
    refine ⟨fun p ↦ τf p.1 p.2, fun idx _ ↦ ?_⟩
    rw [CNF.eval_relabel]
    have hcomp :
        (Sum.elim σ (fun p : CliqueAuxVar cliques ↦ τf p.1 p.2) ∘
          Sum.map id (fun k ↦ ⟨idx, k⟩)) = Sum.elim σ (τf idx) := by
      funext x
      cases x <;> rfl
    rw [hcomp]
    exact hτf idx
  · rintro ⟨τ, hτ⟩ c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    let idx : Fin cliques.length := ⟨i, hi⟩
    have hidx := hτ idx (List.mem_finRange idx)
    rw [CNF.eval_relabel] at hidx
    have hcomp :
        (Sum.elim σ τ ∘ Sum.map id (fun k ↦ ⟨idx, k⟩)) =
          Sum.elim σ (fun k ↦ τ ⟨idx, k⟩) := by
      funext x
      cases x <;> rfl
    rw [hcomp] at hidx
    exact ((projEquiv_iff.mp (projEquiv_pairwiseAMO_hybridAMO θ (cliques[idx]))) σ).mpr
      ⟨fun k ↦ τ ⟨idx, k⟩, hidx⟩

private theorem list_map_sum_le_sum {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

private theorem list_map_sum_lt_sum {α : Type*} (l : List α) (f g : α → ℕ)
    (hle : ∀ x ∈ l, f x ≤ g x) (hlt : ∃ x ∈ l, f x < g x) :
    (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil =>
    obtain ⟨_, hx, _⟩ := hlt
    simp at hx
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨x, hx, hfx⟩ := hlt
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact Nat.add_lt_add_of_lt_of_le hfx
        (list_map_sum_le_sum t f g fun y hy ↦ hle y (by simp [hy]))
    · exact Nat.add_lt_add_of_le_of_lt (hle a (by simp))
        (ih (fun y hy ↦ hle y (by simp [hy])) ⟨x, hxt, hfx⟩)

private theorem length_multiCliquePairwiseAMO_eq_finRange (cliques : List (List V)) :
    (multiCliquePairwiseAMO cliques).length =
      ((List.finRange cliques.length).map fun idx ↦ (pairwiseAMO (cliques[idx])).length).sum := by
  unfold multiCliquePairwiseAMO
  rw [List.length_flatMap]
  have hmap : cliques.map (fun c ↦ (pairwiseAMO c).length) =
      (List.finRange cliques.length).map (fun idx ↦ (pairwiseAMO (cliques[idx])).length) := by
    have hfr := List.map_getElem_finRange cliques
    conv_lhs => rw [← hfr]
    rw [List.map_map]
    rfl
  rw [hmap]

/-- Total clause count of `multiCliqueHybridAMO 6` never exceeds `multiCliquePairwiseAMO`. -/
theorem length_multiCliqueHybridAMO_six_le_pairwise (cliques : List (List V)) :
    (multiCliqueHybridAMO 6 cliques).length ≤ (multiCliquePairwiseAMO cliques).length := by
  rw [length_multiCliquePairwiseAMO_eq_finRange]
  unfold multiCliqueHybridAMO
  rw [List.length_flatMap]
  refine list_map_sum_le_sum (List.finRange cliques.length) _ _ fun idx _ ↦ ?_
  rw [CNF.relabel, List.length_map]
  exact length_hybridAMO_six_le_pairwise (cliques[idx])

/-- Whenever at least one resource-capacity clique has size $n \ge 6$, `multiCliqueHybridAMO 6`
uses strictly fewer clauses than `multiCliquePairwiseAMO`. -/
theorem length_multiCliqueHybridAMO_six_lt_pairwise {cliques : List (List V)}
    (hbig : ∃ c ∈ cliques, 6 ≤ c.length) :
    (multiCliqueHybridAMO 6 cliques).length < (multiCliquePairwiseAMO cliques).length := by
  rw [length_multiCliquePairwiseAMO_eq_finRange]
  unfold multiCliqueHybridAMO
  rw [List.length_flatMap]
  obtain ⟨c, hc, hlen⟩ := hbig
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  refine list_map_sum_lt_sum (List.finRange cliques.length) _ _ (fun idx _ ↦ ?_)
    ⟨⟨i, hi⟩, List.mem_finRange _, ?_⟩
  · rw [CNF.relabel, List.length_map]
    exact length_hybridAMO_six_le_pairwise (cliques[idx])
  · rw [CNF.relabel, List.length_map]
    exact length_hybridAMO_six_lt_pairwise hlen

/-! ### Occupation Indicator Clauses (`main.tex:555-568`, Eq. (7)) -/

/-- Occupation indicator clause (equation (7), `main.tex:562`):
$x_v \vee \neg e_v(\tau) \vee d^{i_v r_v}(\tau + 1)$,
encoding $\mathrm{occ}(v, \tau) \to x_v$ where
$\mathrm{occ}(v, \tau) \equiv \neg d^{i_v r_v}(\tau + 1) \wedge e_v(\tau)$. -/
def occIndClause (xVar eVar dVar : V) : Clause V :=
  [(xVar, true), (eVar, false), (dVar, true)]

/-- Exact logical equivalence of equation (7) (`main.tex:557-564`):
`occIndClause xVar eVar dVar` holds under `σ` iff
`σ dVar = false ∧ σ eVar = true → σ xVar = true`. -/
theorem eval_occIndClause_iff (σ : V → Bool) (xVar eVar dVar : V) :
    (occIndClause xVar eVar dVar).eval σ = true ↔
      ((σ dVar = false ∧ σ eVar = true) → σ xVar = true) := by
  unfold occIndClause
  simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq]
  cases hx : σ xVar <;> cases he : σ eVar <;> cases hd : σ dVar <;> decide

/-- Integer-time occupation interval characterization (`main.tex:555-557`):
under ladder literals $d^{i_v r_v}(\tau + 1) \equiv [t^{i_v r_v} \ge \tau + 1]$ and
$e_v(\tau) = d^{i_v r_v^{\mathrm{succ}}}(\tau + 1) \equiv
  [t^{i_v r_v^{\mathrm{succ}}} \ge \tau + 1]$,
the conjunction $\neg d^{i_v r_v}(\tau + 1) \wedge e_v(\tau)$ holds if and only if
$t^{i_v r_v} \le \tau < t^{i_v r_v^{\mathrm{succ}}}$. -/
theorem occEvent_iff_mem_Ico (tEntry tSucc τ : ℤ) :
    (decide (τ + 1 ≤ tEntry) = false ∧ decide (τ + 1 ≤ tSucc) = true) ↔
      (tEntry ≤ τ ∧ τ < tSucc) := by
  simp only [decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- Soundness of combining occupation indicator clauses (eq. (7)) with an AMO constraint
(eq. (6)): if every `(x, e, d)` satisfies `occIndClause` and the indicators `x` satisfy AMO,
then at most one operation in the clique has `occ = true`. -/
theorem occ_countP_le_one_of_occInd_and_amo (σ : V → Bool) (ops : List (V × V × V))
    (hind : ∀ op ∈ ops, (occIndClause op.1 op.2.1 op.2.2).eval σ = true)
    (hamo : (pairwiseAMO (ops.map Prod.fst)).eval σ = true) :
    ops.countP (fun op ↦ decide (σ op.2.2 = false ∧ σ op.2.1 = true)) ≤ 1 := by
  rw [eval_pairwiseAMO_iff, List.countP_map] at hamo
  refine le_trans ?_ hamo
  induction ops with
  | nil => simp
  | cons op rest ih =>
    have hop := (eval_occIndClause_iff σ op.1 op.2.1 op.2.2).mp (hind op (by simp))
    have hrest := ih (fun o ho ↦ hind o (by simp [ho])) (by
      simp only [List.countP_cons, Function.comp_apply] at hamo
      split_ifs at hamo <;> omega)
    simp only [List.countP_cons, Function.comp_apply]
    by_cases hocc : σ op.2.2 = false ∧ σ op.2.1 = true
    · simp only [decide_eq_true hocc, hop hocc, ↓reduceIte]
      omega
    · simp only [decide_eq_false hocc, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega

end Papers.arxiv_2606_16814
