module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kusper, "A Non-CDCL SAT Solver with
   Early Conflict Detection: The Watched-Literal-Based CSFLOC Solver", arXiv:2608.24255,
   https://arxiv.org/abs/2608.24255, DOI: https://doi.org/10.4204/EPTCS.451.15. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24255.Preliminaries
import Mathlib.Data.Nat.Bitwise

/-!
# Watched-Literal Prefix Propagation, Early Conflict Detection, and CSFLOC-WL

This module formalizes Section 4 (`sec:theory`) of Gábor Kusper, *A Non-CDCL SAT Solver with Early
Conflict Detection: The Watched-Literal-Based CSFLOC Solver* (`arXiv:2608.24255`).

## Main definitions

* `PropagationEvent`, `csflocWLStepIncrement`, `csflocWLLoop`, `csflocWL`: abstract formalization
  of Algorithm 2 (`alg:csfloc-wl`, `CSFLOC-WL(S)`) with events (a)–(d).
* `ValidPrefixPropagator`: specification of standard prefix unit propagation and sound resolution
  explanation construction assumed by Theorem 2 (`thm:wl-sound-complete`).

## Main results

* `subsuming_clause_gives_prefix_unit`: Lemma 3 (`lem:subsumption-unit`).
* `relevant_prefix_unit_gives_jump_cause`: Lemma 4 (`lem:unit-jump`).
* `early_conflict_detection`, `early_conflict_empty_unsat`, `early_conflict_not_tautology`:
  Theorem 1 (`thm:early-conflict-detection`).
* `early_jump`, `early_jump_strict_increment_of_zero_bit`: Corollary 2 (`cor:early-jump`).
* `csflocWL_sound`, `csflocWL_unsat_iff`, `csflocWL_sound_and_complete`:
  Theorem 2 (`thm:wl-sound-complete`).
-/

public section

namespace Papers.arxiv_2608_24255

open Cslib.Logic.PL

/-! ### Lemma 3 (`lem:subsumption-unit`) and Lemma 4 (`lem:unit-jump`) -/

section PrefixUnits

/-- **Lemma 3 (Subsuming clause gives a prefix unit, `lem:subsumption-unit`)**: let
$C = \mathsf{FLC}(b)$ and let $D \subseteq C$ be a non-empty clause with $i = \mathsf{last}(D)$.
Then `u = (i, counterBit n b i)` is the unique literal of `D` over $x_i$, and `D` is unit under
$\alpha_{<i}(b)$ with unit literal `u`. -/
theorem subsuming_clause_gives_prefix_unit {n b : ℕ} {D : Finset (Literal (Fin n))}
    (hD : D.Nonempty) (hsub : D ⊆ flc n b) :
    let i := lastVar D hD
    let u : Literal (Fin n) := (i, counterBit n b i)
    (∀ l ∈ D, l.1 = i → l = u) ∧ IsUnitUnder (prefixAssign n b i.val) D u := by
  intro i u
  have huniq : ∀ l ∈ D, l.1 = i → l = u := by
    rintro ⟨vl, bl⟩ hl hvi
    have hmem := mem_flc_iff.mp (hsub hl)
    have hvl : vl = i := hvi
    subst hvl
    simp only [u, Prod.mk.injEq, true_and]
    exact hmem.symm
  obtain ⟨l₀, hl₀D, hl₀i⟩ := exists_mem_fst_eq_lastVar hD
  have huD : u ∈ D := huniq l₀ hl₀D hl₀i ▸ hl₀D
  refine ⟨huniq, ⟨huD, ?_, ?_⟩⟩
  · exact litUnassignedUnder_prefixAssign_iff.mpr le_rfl
  · intro l hl
    have ⟨hlne, hlD⟩ := Finset.mem_erase.mp hl
    have hle : l.1 ≤ i := fst_le_lastVar hD hlD
    have hlt : l.1 < i := lt_of_le_of_ne hle fun heq => hlne (huniq l hlD heq)
    exact litFalseUnder_prefixAssign_iff.mpr ⟨hlt, hsub hlD⟩

/-- Variant of Lemma 3 (`lem:subsumption-unit`) stated with an explicit literal `u ∈ D` over
`lastVar D hD`. -/
theorem subsuming_clause_gives_prefix_unit_of_mem {n b : ℕ} {D : Finset (Literal (Fin n))}
    (hD : D.Nonempty) (hsub : D ⊆ flc n b) {u : Literal (Fin n)} (huD : u ∈ D)
    (hui : u.1 = lastVar D hD) :
    IsUnitUnder (prefixAssign n b (lastVar D hD).val) D u := by
  obtain ⟨huniq, hunit⟩ := subsuming_clause_gives_prefix_unit hD hsub
  have heq : u = (lastVar D hD, counterBit n b (lastVar D hD)) := huniq u huD hui
  exact heq ▸ hunit

/-- Any clause unit under $\alpha_{<i}(b)$ with unit literal `u` over $x_i$ is non-empty and has
last variable equal to `i`. -/
theorem lastVar_eq_of_isUnitUnder_prefixAssign {n b : ℕ} {D : Finset (Literal (Fin n))}
    {i : Fin n} {u : Literal (Fin n)} (hunit : IsUnitUnder (prefixAssign n b i.val) D u)
    (hui : u.1 = i) :
    ∃ hD : D.Nonempty, lastVar D hD = i := by
  have hD : D.Nonempty := ⟨u, hunit.mem⟩
  refine ⟨hD, lastVar_eq_of_mem_of_le hD hunit.mem hui ?_⟩
  intro l hl
  by_cases hlu : l = u
  · rw [hlu, hui]
  · have hfalse := hunit.rest_false l (Finset.mem_erase.mpr ⟨hlu, hl⟩)
    have hlt := (litFalseUnder_prefixAssign_iff.mp hfalse).1
    exact le_of_lt hlt

/-- **Lemma 4 (Relevant prefix unit gives a jump cause, `lem:unit-jump`)**: let `D` be a clause
entailed by `S`. Assume `D` is unit under $\alpha_{<i}(b)$ with unit literal `u` over $x_i$
(which automatically satisfies $i = \mathsf{last}(D)$). If `u ∈ flc n b`, then `D ⊆ flc n b`, and
therefore `D` is a valid counter-jump cause for `b`. -/
theorem relevant_prefix_unit_gives_jump_cause {n b : ℕ} {S : ClauseSet (Fin n)}
    {D : Finset (Literal (Fin n))} {i : Fin n} {u : Literal (Fin n)}
    (hent : Entails S D) (hunit : IsUnitUnder (prefixAssign n b i.val) D u)
    (hrel : IsRelevantLit (flc n b) u) :
    D ⊆ flc n b ∧ IsJumpCause S b D := by
  have hsub : D ⊆ flc n b := by
    intro l hl
    by_cases hlu : l = u
    · exact hlu ▸ hrel
    · have hfalse := hunit.rest_false l (Finset.mem_erase.mpr ⟨hlu, hl⟩)
      exact (litFalseUnder_prefixAssign_iff.mp hfalse).2
  exact ⟨hsub, ⟨hent, hsub⟩⟩

/-- Every clause derived by resolution from `S` that is unit under $\alpha_{<i}(b)$ with unit
literal `u` over $x_i$ is a prefix-valid cause at level `i` for `b`. -/
theorem isPrefixValid_of_derives_isUnitUnder {n b : ℕ} {S : ClauseSet (Fin n)}
    {D : Finset (Literal (Fin n))} {i : Fin n} {u : Literal (Fin n)}
    (hder : Derives S D) (hunit : IsUnitUnder (prefixAssign n b i.val) D u) (hui : u.1 = i) :
    IsPrefixValid S b i D u := by
  refine ⟨hder.entails, hui, hunit.mem, ?_, ?_, ?_⟩
  · intro hneg
    have hne : u.negate ≠ u := by
      rcases u with ⟨v, pol⟩
      cases pol <;> simp [Std.Sat.Literal.negate]
    have hfalse := hunit.rest_false u.negate (Finset.mem_erase.mpr ⟨hne, hneg⟩)
    have hlt := (litFalseUnder_prefixAssign_iff.mp hfalse).1
    have hvar : u.negate.1 = i := by
      rcases u with ⟨v, pol⟩
      exact hui
    rw [hvar] at hlt
    exact Nat.lt_irrefl _ hlt
  · intro l hl
    by_cases hlu : l = u
    · rw [hlu, hui]
    · exact le_of_lt (litFalseUnder_prefixAssign_iff.mp
        (hunit.rest_false l (Finset.mem_erase.mpr ⟨hlu, hl⟩))).1
  · intro l hl
    exact (litFalseUnder_prefixAssign_iff.mp (hunit.rest_false l hl)).2

end PrefixUnits

/-! ### Theorem 1 (`thm:early-conflict-detection`) and Corollary 2 (`cor:early-jump`) -/

section EarlyConflictDetection

/-- For opposite prefix-valid causes `P` and `N` at level `i`, the symmetric resolvent
$\mathsf{Res}_i(N, P) = (N \cup P) \setminus \{\bar{x}_i, x_i\}$ coincides with
`resolutionStep P N i`. -/
theorem early_conflict_resolvent_eq {n b : ℕ} {S : ClauseSet (Fin n)} {i : Fin n}
    {P N : Finset (Literal (Fin n))} (hOpp : OppositePrefixValid S b i P N) :
    resolvent N P i = resolutionStep P N i :=
  resolvent_eq_resolutionStep hOpp.pos.pivot_neg_notMem hOpp.neg.pivot_neg_notMem

/-- Resolution derivability of the early-conflict resolvent from derivable `P` and `N`. -/
theorem derives_early_conflict_resolvent {n b : ℕ} {S : ClauseSet (Fin n)} {i : Fin n}
    {P N : Finset (Literal (Fin n))} (hOpp : OppositePrefixValid S b i P N)
    (hP : Derives S P) (hN : Derives S N) :
    Derives S (resolvent N P i) := by
  rw [early_conflict_resolvent_eq hOpp]
  exact Derives.resolve i hP hN hOpp.pos.pivot_mem hOpp.neg.pivot_mem

/-- The resolvent of two opposite prefix-valid causes is always entailed by `S`. -/
theorem early_conflict_entails {n b : ℕ} {S : ClauseSet (Fin n)} {i : Fin n}
    {P N : Finset (Literal (Fin n))} (hOpp : OppositePrefixValid S b i P N) :
    Entails S (resolvent N P i) := by
  rw [early_conflict_resolvent_eq hOpp]
  exact entails_resolutionStep hOpp.pos.entails hOpp.neg.entails

/-- The resolvent of two opposite prefix-valid causes is always contained in $\mathsf{FLC}(b)$. -/
theorem early_conflict_subset_flc {n b : ℕ} {S : ClauseSet (Fin n)} {i : Fin n}
    {P N : Finset (Literal (Fin n))} (hOpp : OppositePrefixValid S b i P N) :
    resolvent N P i ⊆ flc n b := by
  rw [early_conflict_resolvent_eq hOpp]
  intro l hl
  rcases mem_resolutionStep.mp hl with ⟨hlP, hne⟩ | ⟨hlN, hne⟩
  · exact hOpp.pos.rest_subset_flc (Finset.mem_erase.mpr ⟨hne, hlP⟩)
  · exact hOpp.neg.rest_subset_flc (Finset.mem_erase.mpr ⟨hne, hlN⟩)

/-- Because $\mathsf{Res}_i(N, P) \subseteq \mathsf{FLC}(b)$ and $\mathsf{FLC}(b)$ is a full-length
clause, the resolvent of two opposite prefix-valid causes is never tautological. -/
theorem early_conflict_not_tautology {n b : ℕ} {S : ClauseSet (Fin n)} {i : Fin n}
    {P N : Finset (Literal (Fin n))} (hOpp : OppositePrefixValid S b i P N) :
    ¬ IsTautology (resolvent N P i) :=
  not_isTautology_of_subset_fullLength (isFullLengthClause_flc n b)
    (early_conflict_subset_flc hOpp)

/-- Empty-resolvent case of Theorem 1 (`thm:early-conflict-detection`): if
$\mathsf{Res}_i(N, P) = \emptyset$, then `S` is unsatisfiable, so the final increment $2^n - b$
skips no satisfying assignment. -/
theorem early_conflict_empty_unsat {n b : ℕ} {S : ClauseSet (Fin n)} {i : Fin n}
    {P N : Finset (Literal (Fin n))} (hOpp : OppositePrefixValid S b i P N)
    (hempty : resolvent N P i = ∅) :
    ¬ S.Satisfiable ∧ ∀ c < 2 ^ n, ¬ S.Sat (counterAssign n c) := by
  have hent : Entails S ∅ := hempty ▸ early_conflict_entails hOpp
  have hunsat : ¬ S.Satisfiable := not_satisfiable_of_entails_empty hent
  exact ⟨hunsat, (unsat_iff_forall_counterAssign_not_sat S).mp hunsat⟩

/-- **Theorem 1 (Early Conflict Detection, `thm:early-conflict-detection`)**: let `P` and `N` be
opposite prefix-valid causes at level `i` for counter value `b`, and let
$D = \mathsf{Res}_i(N, P) = (N \cup P) \setminus \{\bar{x}_i, x_i\}$. If `D` is non-empty, then
`D` is non-tautological, $S \models D$, $D \subseteq \mathsf{FLC}(b)$, $\mathsf{last}(D) < i$,
and `D` is a valid counter-jump cause for `b`. -/
theorem early_conflict_detection {n b : ℕ} {S : ClauseSet (Fin n)} {i : Fin n}
    {P N : Finset (Literal (Fin n))} (hOpp : OppositePrefixValid S b i P N)
    (hD : (resolvent N P i).Nonempty) :
    Entails S (resolvent N P i) ∧
      resolvent N P i ⊆ flc n b ∧
      ¬ IsTautology (resolvent N P i) ∧
      lastVar (resolvent N P i) hD < i ∧
      IsJumpCause S b (resolvent N P i) := by
  have hent := early_conflict_entails hOpp
  have hsub := early_conflict_subset_flc hOpp
  have hntaut := early_conflict_not_tautology hOpp
  have hlast : lastVar (resolvent N P i) hD < i := by
    rw [lastVar_lt_iff]
    intro l hl
    rw [early_conflict_resolvent_eq hOpp, mem_resolutionStep] at hl
    rcases hl with ⟨hlP, hne⟩ | ⟨hlN, hne⟩
    · exact hOpp.pos.fst_lt_of_mem_erase (Finset.mem_erase.mpr ⟨hne, hlP⟩)
    · exact hOpp.neg.fst_lt_of_mem_erase (Finset.mem_erase.mpr ⟨hne, hlN⟩)
  exact ⟨hent, hsub, hntaut, hlast, ⟨hent, hsub⟩⟩

/-- **Corollary 2 (Early jump, `cor:early-jump`)**: in the non-empty case of Theorem 1
(`thm:early-conflict-detection`), let $D = \mathsf{Res}_i(N, P)$ and $j = \mathsf{last}(D)$.
Then:
1. Jumping from `b` by `jumpIncrement n b j` makes positive progress, stays within $2^n$, and
   skips no satisfying assignment of `S`.
2. Since $j < i$, the level-$j$ block size strictly exceeds the level-$i$ block size and the
   level-$j$ increment is at least the level-$i$ increment.
3. If `j` is also strictly below the current CSFLOC start index $\mathsf{lastpos}(\mathsf{FLC}(b))$,
   then for every ordinary search level $k \ge \mathsf{lastpos}(\mathsf{FLC}(b))$, the level-$j$
   block size is strictly larger than the level-$k$ block size and the level-$j$ counter increment
   is at least the ordinary level-$k$ increment. -/
theorem early_jump {n b : ℕ} (hn : 0 < n) (hb : b < 2 ^ n) {S : ClauseSet (Fin n)} {i : Fin n}
    {P N : Finset (Literal (Fin n))} (hOpp : OppositePrefixValid S b i P N)
    (hD : (resolvent N P i).Nonempty) :
    let D := resolvent N P i
    let j := lastVar D hD
    (0 < jumpIncrement n b j ∧
      b + jumpIncrement n b j ≤ 2 ^ n ∧
      ∀ c, b ≤ c → c < b + jumpIncrement n b j → ¬ S.Sat (counterAssign n c)) ∧
    (j < i ∧ blockSize n i < blockSize n j ∧ jumpIncrement n b i ≤ jumpIncrement n b j) ∧
    (j < lastPos hn (flc n b) →
      ∀ k : Fin n, lastPos hn (flc n b) ≤ k →
        blockSize n k < blockSize n j ∧ jumpIncrement n b k ≤ jumpIncrement n b j) := by
  intro D j
  obtain ⟨_, _, _, hji, hjc⟩ := early_conflict_detection hOpp hD
  refine ⟨⟨jumpIncrement_pos n b j, ?_, ?_⟩,
    ⟨hji, blockSize_lt_of_lt hji, jumpIncrement_le_of_le (le_of_lt hji)⟩, ?_⟩
  · rw [count_add_jumpIncrement]
    exact nextBoundary_le_two_pow hb j
  · intro c hle hlt
    rw [count_add_jumpIncrement] at hlt
    exact jump_block_unsat hD hjc hle hlt
  · intro hjs k hsk
    have hjk : j < k := lt_of_lt_of_le hjs hsk
    exact ⟨blockSize_lt_of_lt hjk, jumpIncrement_le_of_le (le_of_lt hjk)⟩

/-- Sharpness refinement of Corollary 2 (`cor:early-jump`): when
$j < \mathsf{lastpos}(\mathsf{FLC}(b))$ and there is a zero bit $m$ strictly between $j$ and
$\mathsf{lastpos}(\mathsf{FLC}(b))$, the actual counter increment `jumpIncrement n b j` is
*strictly* larger than the largest ordinary CSFLOC increment
`blockSize n (lastPos hn (flc n b))`. -/
theorem early_jump_strict_increment_of_zero_bit {n b : ℕ} (hn : 0 < n) {j m : Fin n}
    (hjm : j < m) (hms : m < lastPos hn (flc n b)) (hzero : counterBit n b m = false) :
    blockSize n (lastPos hn (flc n b)) < jumpIncrement n b j := by
  set s := lastPos hn (flc n b)
  have hjs : j < s := lt_trans hjm hms
  have hle : blockSize n s ≤ jumpIncrement n b j := by
    rw [← jumpIncrement_eq_blockSize_of_lastPos_le hn le_rfl]
    exact jumpIncrement_le_of_le (le_of_lt hjs)
  apply lt_of_le_of_ne hle
  intro heq
  have hnext : b + blockSize n s = nextBoundary n b j := by
    rw [heq, count_add_jumpIncrement]
  have hdiv_lt : (b + blockSize n s) / blockSize n j = b / blockSize n j := by
    have hBs_dvd : blockSize n s ∣ b := Nat.dvd_of_mod_eq_zero
      (mod_blockSize_eq_zero_of_lastPos_le hn le_rfl)
    have hBm_pos : 0 < blockSize n m := blockSize_pos n m
    have hBs_lt_Bm : blockSize n s < blockSize n m := blockSize_lt_of_lt hms
    have hBm_dvd_Bj : blockSize n m ∣ blockSize n j := blockSize_dvd_of_le (le_of_lt hjm)
    have hmod_m : (b / blockSize n m) % 2 = 0 :=
      counterBit_eq_false_iff_div_mod.mp hzero
    have hbm_lt : b % (2 * blockSize n m) < blockSize n m := by
      have h1 := Nat.div_add_mod b (blockSize n m)
      have h2 := Nat.div_add_mod (b / blockSize n m) 2
      have h3 : b = (2 * blockSize n m) * ((b / blockSize n m) / 2) + b % blockSize n m := by
        rw [Nat.mul_comm 2 (blockSize n m), Nat.mul_assoc]
        have h2' : 2 * (b / blockSize n m / 2) = b / blockSize n m := by omega
        rw [h2']
        exact h1.symm
      have hlt_m : b % blockSize n m < blockSize n m := Nat.mod_lt b hBm_pos
      have hmod2 : b % (2 * blockSize n m) = b % blockSize n m := by
        conv_lhs => rw [h3]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    have h2m_dvd_Bj : 2 * blockSize n m ∣ blockSize n j :=
      two_mul_blockSize_dvd_of_lt hjm
    have hmod_lt : b % blockSize n j + blockSize n s < blockSize n j := by
      have hrem : (b % blockSize n j) % (2 * blockSize n m) = b % (2 * blockSize n m) :=
        Nat.mod_mod_of_dvd b h2m_dvd_Bj
      obtain ⟨k, hk⟩ := h2m_dvd_Bj
      have h2m_pos : 0 < 2 * blockSize n m := by omega
      have hq_lt : (b % blockSize n j) / (2 * blockSize n m) < k := by
        rw [Nat.div_lt_iff_lt_mul h2m_pos, Nat.mul_comm, ← hk]
        exact Nat.mod_lt b (blockSize_pos n j)
      have hsplit := Nat.div_add_mod (b % blockSize n j) (2 * blockSize n m)
      have hbound : (b % blockSize n j) / (2 * blockSize n m) + 1 ≤ k := hq_lt
      calc
        b % blockSize n j + blockSize n s
            = (2 * blockSize n m) * ((b % blockSize n j) / (2 * blockSize n m)) +
                (b % (2 * blockSize n m) + blockSize n s) := by omega
        _ < (2 * blockSize n m) * ((b % blockSize n j) / (2 * blockSize n m)) +
              (2 * blockSize n m) := by omega
        _ = (2 * blockSize n m) * ((b % blockSize n j) / (2 * blockSize n m) + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
        _ ≤ (2 * blockSize n m) * k := Nat.mul_le_mul_left _ hbound
        _ = blockSize n j := hk.symm
    have hBj_pos : 0 < blockSize n j := blockSize_pos n j
    have hsplit_j := Nat.div_add_mod b (blockSize n j)
    have hb_eq : b + blockSize n s =
        blockSize n j * (b / blockSize n j) + (b % blockSize n j + blockSize n s) := by omega
    conv_lhs => rw [hb_eq]
    rw [Nat.mul_add_div hBj_pos, Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
  have hdiv_next : (nextBoundary n b j) / blockSize n j = b / blockSize n j + 1 :=
    div_blockSize_nextBoundary n b j
  rw [hnext, hdiv_next] at hdiv_lt
  omega

end EarlyConflictDetection

/-! ### Algorithm 2 (`alg:csfloc-wl`) and Theorem 2 (`thm:wl-sound-complete`) -/

section AbstractCSFLOCWL

/-- The four propagation events of Algorithm 2 (`alg:csfloc-wl`, lines 7(a)–7(d), `main.tex`):
* `relevantUnit u D`: event (a), a relevant unit $u \in C$ with explanation clause `D`.
* `conflict D`: event (b), a propagation conflict with explanation clause `D`.
* `earlyConflict i P N`: event (c), opposite prefix-valid causes `P` and `N` at level `i` yielding
  resolvent $D = \mathsf{Res}_i(N, P)$.
* `finished`: event (d), propagation completes without any of (a)–(c). -/
inductive PropagationEvent (n : ℕ) where
  /-- Event (a): relevant unit literal `u ∈ FLC(count)` with explanation clause `D`. -/
  | relevantUnit (u : Literal (Fin n)) (D : Finset (Literal (Fin n))) : PropagationEvent n
  /-- Event (b): propagation conflict with explanation clause `D`. -/
  | conflict (D : Finset (Literal (Fin n))) : PropagationEvent n
  /-- Event (c): opposite prefix-valid causes `P` and `N` at level `i`. -/
  | earlyConflict (i : Fin n) (P N : Finset (Literal (Fin n))) : PropagationEvent n
  /-- Event (d): propagation finished without relevant unit, conflict, or early conflict. -/
  | finished : PropagationEvent n

/-- The derived cause clause `D` associated with a non-finishing event of Algorithm 2
(`alg:csfloc-wl`), or `none` for event (d). -/
@[expose] def PropagationEvent.causeClause {n : ℕ} :
    PropagationEvent n → Option (Finset (Literal (Fin n)))
  | .relevantUnit _ D => some D
  | .conflict D => some D
  | .earlyConflict i P N => some (resolvent N P i)
  | .finished => none

/-- Lines 11–18 of Algorithm 2 (`alg:csfloc-wl`): compute the counter increment from the event
returned by propagation (`none` on event (d), $2^n - \mathit{count}$ when $D = \emptyset$, and
$B - (\mathit{count} \bmod B)$ with $B = 2^{n - 1 - \mathsf{last}(D)}$ when $D \neq \emptyset$). -/
@[expose] def csflocWLStepIncrement (n count : ℕ) (ev : PropagationEvent n) : Option ℕ :=
  match ev.causeClause with
  | none => none
  | some D =>
    if hD : D.Nonempty then
      some (jumpIncrement n count (lastVar D hD))
    else
      some (2 ^ n - count)

/-- For `count < 2^n`, every `some inc` returned by `csflocWLStepIncrement` is strictly positive. -/
theorem csflocWLStepIncrement_pos {n count inc : ℕ} {ev : PropagationEvent n}
    (hlt : count < 2 ^ n) (h : csflocWLStepIncrement n count ev = some inc) : 0 < inc := by
  unfold csflocWLStepIncrement at h
  cases hc : ev.causeClause with
  | none => simp [hc] at h
  | some D =>
    simp only [hc] at h
    split_ifs at h with hD
    · cases h
      exact jumpIncrement_pos n count (lastVar D hD)
    · cases h
      omega

/-- Main loop of Algorithm 2 (`alg:csfloc-wl`, `CSFLOC-WL(S)`), parameterized by a prefix
propagator `prop : ℕ → PropagationEvent n`. Returns `some α` when event (d) occurs and `none`
when `count` reaches $2^n$. -/
def csflocWLLoop {n : ℕ} (prop : ℕ → PropagationEvent n) (count : ℕ) :
    Option (Fin n → Bool) :=
  if count < 2 ^ n then
    match csflocWLStepIncrement n count (prop count) with
    | none => some (counterAssign n count)
    | some inc =>
      if 0 < inc then csflocWLLoop prop (count + inc) else none
  else
    none
termination_by 2 ^ n - count

/-- Algorithm 2 (`alg:csfloc-wl`, `CSFLOC-WL(S)`): watched-literal-based CSFLOC solver starting at
counter value `0`. -/
def csflocWL {n : ℕ} (prop : ℕ → PropagationEvent n) : Option (Fin n → Bool) :=
  csflocWLLoop prop 0

/-- Specification of the propagation subroutine assumed in Theorem 2 (`thm:wl-sound-complete`):
standard unit propagation under the prefix assignment $\alpha(b)$ with explanation clauses built by
sound resolution steps (`Derives S D`). -/
structure ValidPrefixPropagator {n : ℕ} (S : ClauseSet (Fin n))
    (prop : ℕ → PropagationEvent n) : Prop where
  /-- Event (a): a relevant unit `u ∈ FLC(b)` with a resolution-derived explanation clause `D`
  that is unit under $\alpha_{<i}(b)$ where `i = u.1`. -/
  relevantUnit_spec : ∀ count < 2 ^ n, ∀ u D,
    prop count = .relevantUnit u D →
      IsRelevantLit (flc n count) u ∧ Derives S D ∧
        ∃ i : Fin n, u.1 = i ∧ IsUnitUnder (prefixAssign n count i.val) D u
  /-- Event (b): a propagation conflict with a resolution-derived explanation clause `D`
  containing only prefix-decision literals (`D ⊆ FLC(b)`). -/
  conflict_spec : ∀ count < 2 ^ n, ∀ D,
    prop count = .conflict D → Derives S D ∧ D ⊆ flc n count
  /-- Event (c): opposite prefix-valid causes `P` and `N` at level `i`. -/
  earlyConflict_spec : ∀ count < 2 ^ n, ∀ i P N,
    prop count = .earlyConflict i P N → OppositePrefixValid S count i P N
  /-- Event (d): propagation finishes only when `S` contains neither the empty clause nor any
  clause unit under $\alpha_{<i}(b)$ with a relevant unit literal $u \in \mathsf{FLC}(b)$. -/
  finished_spec : ∀ count < 2 ^ n,
    prop count = .finished →
      ∅ ∉ S ∧ ∀ E ∈ S, ∀ i : Fin n, ∀ u ∈ flc n count,
        ¬ IsUnitUnder (prefixAssign n count i.val) E u

/-- Every non-finishing event returned by a valid prefix propagator yields a valid counter-jump
cause `D` (entailed by `S` and contained in `flc n count`). -/
theorem ValidPrefixPropagator.causeClause_isJumpCause {n count : ℕ} {S : ClauseSet (Fin n)}
    {prop : ℕ → PropagationEvent n} (hvalid : ValidPrefixPropagator S prop)
    (hlt : count < 2 ^ n) {D : Finset (Literal (Fin n))}
    (hcause : (prop count).causeClause = some D) :
    IsJumpCause S count D := by
  cases hev : prop count with
  | relevantUnit u D' =>
    simp only [hev, PropagationEvent.causeClause, Option.some.injEq] at hcause
    subst hcause
    obtain ⟨hrel, hder, i, _, hunit⟩ := hvalid.relevantUnit_spec count hlt u D' hev
    exact (relevant_prefix_unit_gives_jump_cause hder.entails hunit hrel).2
  | conflict D' =>
    simp only [hev, PropagationEvent.causeClause, Option.some.injEq] at hcause
    subst hcause
    obtain ⟨hder, hsub⟩ := hvalid.conflict_spec count hlt D' hev
    exact ⟨hder.entails, hsub⟩
  | earlyConflict i P N =>
    simp only [hev, PropagationEvent.causeClause, Option.some.injEq] at hcause
    subst hcause
    have hOpp := hvalid.earlyConflict_spec count hlt i P N hev
    exact ⟨early_conflict_entails hOpp, early_conflict_subset_flc hOpp⟩
  | finished =>
    simp [hev, PropagationEvent.causeClause] at hcause

/-- When a valid prefix propagator returns event (d), `counterAssign n count` is a model of `S`
(following the proof of Theorem 2 via Lemma 3 and Lemma 1). -/
theorem ValidPrefixPropagator.sat_of_finished {n count : ℕ} {S : ClauseSet (Fin n)}
    {prop : ℕ → PropagationEvent n} (hvalid : ValidPrefixPropagator S prop)
    (hlt : count < 2 ^ n) (hfin : prop count = .finished) :
    S.Sat (counterAssign n count) := by
  obtain ⟨hempty, hnounit⟩ := hvalid.finished_spec count hlt hfin
  rw [← not_subsumes_flc_iff_sat]
  rintro ⟨E, hES, hEsub⟩
  by_cases hEne : E.Nonempty
  · obtain ⟨_, hunit⟩ := subsuming_clause_gives_prefix_unit hEne hEsub
    have hu_flc : (lastVar E hEne, counterBit n count (lastVar E hEne)) ∈ flc n count :=
      mem_flc_iff.mpr rfl
    exact hnounit E hES (lastVar E hEne) _ hu_flc hunit
  · rw [Finset.not_nonempty_iff_eq_empty] at hEne
    exact hempty (hEne ▸ hES)

/-- No counter increment taken by `csflocWLLoop` under a valid prefix propagator skips a satisfying
assignment. -/
private theorem csflocWLLoop_spec {n : ℕ} {S : ClauseSet (Fin n)}
    {prop : ℕ → PropagationEvent n} (hvalid : ValidPrefixPropagator S prop) (count : ℕ)
    (hskipped : ∀ c < count, ¬ S.Sat (counterAssign n c)) :
    (∀ α, csflocWLLoop prop count = some α → S.Sat α) ∧
      (csflocWLLoop prop count = none → ¬ S.Satisfiable) := by
  rw [csflocWLLoop]
  split_ifs with hlt
  · cases hinc : csflocWLStepIncrement n count (prop count) with
    | none =>
      simp only [Option.some.injEq, forall_eq', reduceCtorEq, IsEmpty.forall_iff, and_true]
      have hfin : prop count = .finished := by
        unfold csflocWLStepIncrement at hinc
        cases hev : prop count with
        | relevantUnit u D =>
          simp only [hev, PropagationEvent.causeClause] at hinc
          split_ifs at hinc
        | conflict D =>
          simp only [hev, PropagationEvent.causeClause] at hinc
          split_ifs at hinc
        | earlyConflict i P N =>
          simp only [hev, PropagationEvent.causeClause] at hinc
          split_ifs at hinc
        | finished => rfl
      exact hvalid.sat_of_finished hlt hfin
    | some inc =>
      have hinc_pos : 0 < inc := csflocWLStepIncrement_pos hlt hinc
      dsimp only
      simp only [hinc_pos, ↓reduceIte]
      have hskipped' : ∀ c < count + inc, ¬ S.Sat (counterAssign n c) := by
        intro c hc
        by_cases hcc : c < count
        · exact hskipped c hcc
        · have hle : count ≤ c := Nat.le_of_not_lt hcc
          unfold csflocWLStepIncrement at hinc
          cases hccause : (prop count).causeClause with
          | none => simp [hccause] at hinc
          | some D =>
            have hjc := hvalid.causeClause_isJumpCause hlt hccause
            simp only [hccause] at hinc
            split_ifs at hinc with hD
            · cases hinc
              have hbd : c < nextBoundary n count (lastVar D hD) := by
                rw [← count_add_jumpIncrement]
                exact hc
              exact jump_block_unsat hD hjc hle hbd
            · cases hinc
              rw [Finset.not_nonempty_iff_eq_empty] at hD
              have hunsat : ¬ S.Satisfiable :=
                not_satisfiable_of_entails_empty (hD ▸ hjc.entails)
              exact fun hsat => hunsat ⟨counterAssign n c, hsat⟩
      exact csflocWLLoop_spec hvalid (count + inc) hskipped'
  · simp only [IsEmpty.forall_iff, forall_const, true_and]
    rw [unsat_iff_forall_counterAssign_not_sat]
    intro c hc
    exact hskipped c (lt_of_lt_of_le hc (Nat.le_of_not_lt hlt))
termination_by 2 ^ n - count
decreasing_by
  omega

/-- Soundness of Algorithm 2 (`alg:csfloc-wl`, `thm:wl-sound-complete`): if `csflocWL prop` returns
`some α`, then `α` is a model of `S`. -/
theorem csflocWL_sound {n : ℕ} {S : ClauseSet (Fin n)} {prop : ℕ → PropagationEvent n}
    (hvalid : ValidPrefixPropagator S prop) {α : Fin n → Bool} (h : csflocWL prop = some α) :
    S.Sat α :=
  (csflocWLLoop_spec hvalid 0 (fun _ hc => absurd hc (Nat.not_lt_zero _))).1 α h

/-- Unsatisfiability soundness and completeness of Algorithm 2 (`alg:csfloc-wl`,
`thm:wl-sound-complete`): `csflocWL prop = none` if and only if `S` is unsatisfiable. -/
theorem csflocWL_unsat_iff {n : ℕ} {S : ClauseSet (Fin n)} {prop : ℕ → PropagationEvent n}
    (hvalid : ValidPrefixPropagator S prop) :
    csflocWL prop = none ↔ ¬ S.Satisfiable := by
  have hspec := csflocWLLoop_spec hvalid 0 (fun _ hc => absurd hc (Nat.not_lt_zero _))
  constructor
  · exact hspec.2
  · intro hunsat
    cases hres : csflocWL prop with
    | none => rfl
    | some α => exact absurd ⟨α, hspec.1 α hres⟩ hunsat

/-- **Theorem 2 (Soundness and completeness of CSFLOC-WL, `thm:wl-sound-complete`)**: under
standard unit propagation and sound resolution-based explanation clauses (`ValidPrefixPropagator`),
Algorithm 2 (`csflocWL`) terminates and is sound and complete for propositional satisfiability. -/
theorem csflocWL_sound_and_complete {n : ℕ} {S : ClauseSet (Fin n)}
    {prop : ℕ → PropagationEvent n} (hvalid : ValidPrefixPropagator S prop) :
    ((∃ α, csflocWL prop = some α) ↔ S.Satisfiable) ∧
      (∀ α, csflocWL prop = some α → S.Sat α) ∧
      (csflocWL prop = none ↔ ¬ S.Satisfiable) := by
  refine ⟨?_, fun α h => csflocWL_sound hvalid h, csflocWL_unsat_iff hvalid⟩
  cases hres : csflocWL prop with
  | none =>
    simp only [reduceCtorEq, exists_false, false_iff]
    exact (csflocWL_unsat_iff hvalid).mp hres
  | some α =>
    simp only [Option.some.injEq, exists_eq', true_iff]
    exact ⟨α, csflocWL_sound hvalid hres⟩

end AbstractCSFLOCWL

end Papers.arxiv_2608_24255
