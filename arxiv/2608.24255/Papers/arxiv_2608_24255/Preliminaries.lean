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

public import Papers.arxiv_2608_24255.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise

/-!
# CSFLOC Preliminaries and the Classical CSFLOC Algorithm

This module formalizes Section 3 (`sec:prelim`) and the variable-renaming invariance observation of
Section 5.1 (`sec:impl`) of Gábor Kusper, *A Non-CDCL SAT Solver with Early Conflict Detection: The
Watched-Literal-Based CSFLOC Solver* (`arXiv:2608.24255`).

## Main definitions

* `subsumedFullLengthClauses`: the finite set of full-length clauses subsumed by `S`.
* `csflocBucket`, `csflocFindLevel`, `csflocLoop`, `csfloc`: executable formalization of
  Algorithm 1 (`alg:csfloc`, `CSFLOC(S)`).

## Main results

* `clear_clause_rule`, `not_subsumes_iff_sat`: Lemma 1 (`lem:clear`, Clear Clause Rule).
* `full_length_coverage_sat`, `full_length_coverage_unsat`, `cnf_satisfiable_iff_subsumed_card_lt`:
  Corollary 1 (`cor:coverage`, Full-length coverage).
* `consecutive_block_property`, `consecutive_block_counter_order`, `jump_block_unsat`:
  Lemma 2 (`lem:block`, Consecutive block property) and sound block jumping.
* `csfloc_lastPos_invariant`, `csfloc_sound`, `csfloc_complete`, `csfloc_unsat_iff`:
  the last-positive-bit invariant and soundness, completeness, and termination of Algorithm 1.
* `relabel_equiv_satisfiable`: bijective variable renaming preserves satisfiability (§5.1).
-/

public section

namespace Papers.arxiv_2608_24255

open Cslib.Logic.PL

/-! ### Lemma 1: Clear Clause Rule (`lem:clear`) -/

section ClearClauseRule

/-- **Lemma 1 (Clear Clause Rule, `lem:clear`)**: let `S` be a clause set and `C` be a full-length
clause. Then `S` subsumes `C` if and only if $\overline{C}$ is not a model of `S`. -/
theorem clear_clause_rule {n : ℕ} (S : ClauseSet (Fin n)) {C : Finset (Literal (Fin n))}
    (hC : IsFullLengthClause C) :
    Subsumes S C ↔ ¬ S.Sat (flcComplement C) := by
  constructor
  · rintro ⟨D, hDS, hDC⟩ hsat
    obtain ⟨l, hlD, hval⟩ := hsat D hDS
    have hfalse := (mem_iff_eval_flcComplement_false hC l).mp (hDC hlD)
    have htrue : Literal.eval (flcComplement C) l = true :=
      (Literal.eval_eq_true_iff (flcComplement C) l).mpr hval
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  · intro hnsat
    simp only [ClauseSet.Sat] at hnsat
    push Not at hnsat
    obtain ⟨D, hDS, hDfalse⟩ := hnsat
    refine ⟨D, hDS, ?_⟩
    intro l hlD
    have hne : flcComplement C l.1 ≠ l.2 := hDfalse l hlD
    have hfalse : Literal.eval (flcComplement C) l = false := by
      rw [Literal.eval, beq_eq_false_iff_ne]
      exact hne
    exact (mem_iff_eval_flcComplement_false hC l).mpr hfalse

/-- Second equivalence of Lemma 1 (`lem:clear`): `S` does not subsume a full-length clause `C` if
and only if $\overline{C}$ is a model of `S`. -/
theorem not_subsumes_iff_sat {n : ℕ} (S : ClauseSet (Fin n)) {C : Finset (Literal (Fin n))}
    (hC : IsFullLengthClause C) :
    ¬ Subsumes S C ↔ S.Sat (flcComplement C) := by
  rw [clear_clause_rule S hC, not_not]

/-- Counter specialization of Lemma 1 (`lem:clear`): `S` subsumes $\mathsf{FLC}(b)$ if and only if
$\alpha(b)$ is not a model of `S`. -/
theorem clear_clause_rule_flc {n : ℕ} (S : ClauseSet (Fin n)) (count : ℕ) :
    Subsumes S (flc n count) ↔ ¬ S.Sat (counterAssign n count) := by
  rw [← flcComplement_flc]
  exact clear_clause_rule S (isFullLengthClause_flc n count)

/-- Counter specialization of the second equivalence of Lemma 1 (`lem:clear`). -/
theorem not_subsumes_flc_iff_sat {n : ℕ} (S : ClauseSet (Fin n)) (count : ℕ) :
    ¬ Subsumes S (flc n count) ↔ S.Sat (counterAssign n count) := by
  rw [clear_clause_rule_flc, not_not]

end ClearClauseRule

/-! ### Corollary 1: Full-Length Coverage (`cor:coverage`) -/

section FullLengthCoverage

/-- The finite set of full-length clauses over `Fin n` subsumed by `S`. -/
def subsumedFullLengthClauses {n : ℕ} (S : ClauseSet (Fin n)) :
    Finset (Finset (Literal (Fin n))) :=
  (fullLengthClauses n).filter (Subsumes S)

/-- Membership in `subsumedFullLengthClauses S`. -/
theorem mem_subsumedFullLengthClauses {n : ℕ} {S : ClauseSet (Fin n)}
    {C : Finset (Literal (Fin n))} :
    C ∈ subsumedFullLengthClauses S ↔ IsFullLengthClause C ∧ Subsumes S C := by
  simp [subsumedFullLengthClauses]

/-- **Corollary 1 (Full-length coverage, satisfiable direction, `cor:coverage`)**: a clause set `S`
over `n` variables is satisfiable if and only if it subsumes fewer than $2^n$ full-length
clauses. -/
theorem full_length_coverage_sat {n : ℕ} (S : ClauseSet (Fin n)) :
    S.Satisfiable ↔ (subsumedFullLengthClauses S).card < 2 ^ n := by
  rw [← card_fullLengthClauses n]
  have hsub : subsumedFullLengthClauses S ⊆ fullLengthClauses n := Finset.filter_subset _ _
  constructor
  · rintro ⟨α, hα⟩
    obtain ⟨C, hC, rfl⟩ := exists_flcComplement_eq α
    have hnot : C ∉ subsumedFullLengthClauses S := by
      rw [mem_subsumedFullLengthClauses]
      rintro ⟨_, hsubS⟩
      exact (clear_clause_rule S hC).mp hsubS hα
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq => hnot (heq ▸ mem_fullLengthClauses.mpr hC)⟩)
  · intro hlt
    have hne : subsumedFullLengthClauses S ≠ fullLengthClauses n := fun heq => by
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt
    obtain ⟨C, hCmem, hCnot⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    have hC : IsFullLengthClause C := mem_fullLengthClauses.mp hCmem
    have hnsub : ¬ Subsumes S C := fun hs =>
      hCnot (mem_subsumedFullLengthClauses.mpr ⟨hC, hs⟩)
    exact ⟨flcComplement C, (not_subsumes_iff_sat S hC).mp hnsub⟩

/-- **Corollary 1 (Full-length coverage, unsatisfiable direction, `cor:coverage`)**: a clause set
`S` over `n` variables is unsatisfiable iff it subsumes all $2^n$ full-length clauses. -/
theorem full_length_coverage_unsat {n : ℕ} (S : ClauseSet (Fin n)) :
    ¬ S.Satisfiable ↔ (subsumedFullLengthClauses S).card = 2 ^ n := by
  have hle : (subsumedFullLengthClauses S).card ≤ 2 ^ n := by
    rw [← card_fullLengthClauses n]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  rw [full_length_coverage_sat]
  omega

/-- Equivalent universal characterization of unsatisfiability over the counter space
$\{0, \dots, 2^n - 1\}$. -/
theorem unsat_iff_forall_flc_subsumed {n : ℕ} (S : ClauseSet (Fin n)) :
    ¬ S.Satisfiable ↔ ∀ count < 2 ^ n, Subsumes S (flc n count) := by
  constructor
  · intro hunsat count _
    rw [clear_clause_rule_flc]
    intro hsat
    exact hunsat ⟨counterAssign n count, hsat⟩
  · rintro hall ⟨α, hα⟩
    obtain ⟨count, hlt, rfl⟩ := exists_counterAssign_eq α
    exact (clear_clause_rule_flc S count).mp (hall count hlt) hα

/-- Equivalent universal characterization of unsatisfiability in terms of candidate assignments
$\alpha(b)$ for $b \in \{0, \dots, 2^n - 1\}$. -/
theorem unsat_iff_forall_counterAssign_not_sat {n : ℕ} (S : ClauseSet (Fin n)) :
    ¬ S.Satisfiable ↔ ∀ count < 2 ^ n, ¬ S.Sat (counterAssign n count) := by
  rw [unsat_iff_forall_flc_subsumed]
  constructor
  · intro h c hc
    exact (clear_clause_rule_flc S c).mp (h c hc)
  · intro h c hc
    exact (clear_clause_rule_flc S c).mpr (h c hc)

/-- Bridge to upstream `Cslib.Logic.PL.CNF.Satisfiable`: a list-based CNF formula `φ` over `Fin n`
is satisfiable iff its clause set subsumes fewer than $2^n$ full-length clauses. -/
theorem cnf_satisfiable_iff_subsumed_card_lt {n : ℕ} (φ : CNF (Fin n)) :
    φ.Satisfiable ↔ (subsumedFullLengthClauses φ.toClauseSet).card < 2 ^ n := by
  rw [← CNF.satisfiable_toClauseSet_iff, full_length_coverage_sat]

end FullLengthCoverage

/-! ### Lemma 2: Consecutive Block Property (`lem:block`) -/

section ConsecutiveBlock

/-- **Lemma 2 (Consecutive block property, `lem:block`)**: let `D` be a non-empty clause with
$i = \mathsf{last}(D)$ and $D \subseteq \mathsf{FLC}(b)$. Then every full-length clause `C` with
the same first `i + 1` literals as $\mathsf{FLC}(b)$ is also subsumed by `D`. -/
theorem consecutive_block_property {n b : ℕ} {D C : Finset (Literal (Fin n))} (hD : D.Nonempty)
    (hsub : D ⊆ flc n b)
    (hprefix : ∀ j : Fin n, j ≤ lastVar D hD → ∀ pol : Bool, (j, pol) ∈ C ↔ (j, pol) ∈ flc n b) :
    D ⊆ C := by
  intro l hl
  have hle : l.1 ≤ lastVar D hD := fst_le_lastVar hD hl
  exact (hprefix l.1 hle l.2).mpr (hsub hl)

/-- Counter-block form of Lemma 2 (`lem:block`): if `D ⊆ flc n b` is non-empty with
$i = \mathsf{last}(D)$, then `D` subsumes `flc n c` for every counter `c` in the same level-`i`
block as `b`. -/
theorem consecutive_block_same_quot {n b c : ℕ} {D : Finset (Literal (Fin n))} (hD : D.Nonempty)
    (hsub : D ⊆ flc n b) (hdiv : c / blockSize n (lastVar D hD) = b / blockSize n (lastVar D hD)) :
    D ⊆ flc n c := by
  refine consecutive_block_property hD hsub ?_
  intro j hji pol
  simp only [mem_flc_iff, counterBit_eq_of_div_blockSize_eq hdiv hji]

/-- Second statement of Lemma 2 (`lem:block`): if the suffix bits after $i = \mathsf{last}(D)$
are all zero, then `D` subsumes the current full-length clause $\mathsf{FLC}(b)$ and the next
$2^{n - 1 - i} - 1$ full-length clauses in counter order (i.e., `flc n (b + k)` for all
`k < blockSize n i`). -/
theorem consecutive_block_counter_order {n b : ℕ} {D : Finset (Literal (Fin n))} (hD : D.Nonempty)
    (hsub : D ⊆ flc n b)
    (hsuf : ∀ j : Fin n, lastVar D hD < j → counterBit n b j = false)
    {k : ℕ} (hk : k < blockSize n (lastVar D hD)) :
    D ⊆ flc n (b + k) := by
  have hmod : b % blockSize n (lastVar D hD) = 0 := mod_blockSize_eq_zero_iff.mpr hsuf
  have hB : 0 < blockSize n (lastVar D hD) := blockSize_pos n (lastVar D hD)
  have hdiv : (b + k) / blockSize n (lastVar D hD) = b / blockSize n (lastVar D hD) := by
    have hmul : b = blockSize n (lastVar D hD) * (b / blockSize n (lastVar D hD)) := by
      have h := Nat.div_add_mod b (blockSize n (lastVar D hD))
      omega
    conv_lhs => rw [hmul, Nat.mul_add_div hB, Nat.div_eq_of_lt hk, Nat.add_zero]
  exact consecutive_block_same_quot hD hsub hdiv

/-- Soundness of jumping to the next level-`lastVar D` boundary (Lemma 2 + Definition 1): if `D` is
a non-empty counter-jump cause for `b`, then no counter `c` in `[b, nextBoundary n b (lastVar D)]`
gives a model of `S`. -/
theorem jump_block_unsat {n b : ℕ} {S : ClauseSet (Fin n)} {D : Finset (Literal (Fin n))}
    (hD : D.Nonempty) (hcause : IsJumpCause S b D) {c : ℕ}
    (hle : b ≤ c) (hlt : c < nextBoundary n b (lastVar D hD)) :
    ¬ S.Sat (counterAssign n c) := by
  have hdiv := div_blockSize_eq_of_mem_jump hle hlt
  have hsub : D ⊆ flc n c := consecutive_block_same_quot hD hcause.subset_flc hdiv
  intro hsat
  obtain ⟨l, hlD, hval⟩ := hcause.entails.apply hsat
  have hfalse := (mem_flc_iff_eval_counterAssign_false l).mp (hsub hlD)
  have htrue : Literal.eval (counterAssign n c) l = true :=
    (Literal.eval_eq_true_iff (counterAssign n c) l).mpr hval
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

end ConsecutiveBlock

/-! ### Algorithm 1: Classical CSFLOC (`alg:csfloc`) -/

section ClassicalCSFLOC

/-- Line 1 of Algorithm 1 (`alg:csfloc`): the bucket $S_j = \{D \in S \mid \mathsf{last}(D) = j\}$
of non-empty clauses in `S` whose last variable is `j`. -/
def csflocBucket {n : ℕ} (S : ClauseSet (Fin n)) (j : Fin n) : ClauseSet (Fin n) :=
  S.filter fun D => ∃ hD : D.Nonempty, lastVar D hD = j

/-- Membership in `csflocBucket S j`. -/
theorem mem_csflocBucket {n : ℕ} {S : ClauseSet (Fin n)} {j : Fin n}
    {D : Finset (Literal (Fin n))} :
    D ∈ csflocBucket S j ↔ D ∈ S ∧ ∃ hD : D.Nonempty, lastVar D hD = j := by
  simp [csflocBucket]

/-- Lines 6–11 of Algorithm 1 (`alg:csfloc`): scan levels `j` from `start` to `n - 1` in increasing
order and return the smallest `j ≥ start` such that some `D ∈ csflocBucket S j` subsumes `C`, or
`none` if no such level exists. -/
def csflocFindLevel {n : ℕ} (S : ClauseSet (Fin n)) (start : Fin n)
    (C : Finset (Literal (Fin n))) : Option (Fin n) :=
  (List.finRange n).find? fun j => decide (start ≤ j ∧ ∃ D ∈ csflocBucket S j, D ⊆ C)

/-- If `csflocFindLevel S start C = some j`, then `start ≤ j`, some clause in `csflocBucket S j`
subsumes `C`, and no level strictly between `start` and `j` has a subsuming clause. -/
theorem csflocFindLevel_eq_some_spec {n : ℕ} {S : ClauseSet (Fin n)} {start j : Fin n}
    {C : Finset (Literal (Fin n))} (h : csflocFindLevel S start C = some j) :
    start ≤ j ∧ (∃ D ∈ csflocBucket S j, D ⊆ C) ∧
      ∀ k : Fin n, start ≤ k → k < j → ∀ D ∈ csflocBucket S k, ¬ D ⊆ C := by
  unfold csflocFindLevel at h
  have hmem := List.find?_some h
  simp only [decide_eq_true_eq] at hmem
  refine ⟨hmem.1, hmem.2, ?_⟩
  intro k hsk hkj D hDk hDC
  rw [List.find?_eq_some_iff_getElem] at h
  obtain ⟨_, a, ha, haj, hprev⟩ := h
  have ha_eq : a = j.val := by
    have := congrArg Fin.val haj
    simpa using this
  have hk_lt : k.val < a := by
    have : k.val < j.val := hkj
    omega
  have hfalse := hprev k.val hk_lt
  have hget : (List.finRange n)[k.val]'(by omega) = k := by
    apply Fin.ext
    simp
  rw [hget] at hfalse
  have htrue : decide (start ≤ k ∧ ∃ E ∈ csflocBucket S k, E ⊆ C) = true :=
    decide_eq_true ⟨hsk, D, hDk, hDC⟩
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- If `csflocFindLevel S start C = none`, then no clause in `csflocBucket S k` with `start ≤ k`
subsumes `C`. -/
theorem csflocFindLevel_eq_none_spec {n : ℕ} {S : ClauseSet (Fin n)} {start : Fin n}
    {C : Finset (Literal (Fin n))} (h : csflocFindLevel S start C = none) :
    ∀ k : Fin n, start ≤ k → ∀ D ∈ csflocBucket S k, ¬ D ⊆ C := by
  unfold csflocFindLevel at h
  rw [List.find?_eq_none] at h
  intro k hsk D hDk hDC
  have hkmem : k ∈ List.finRange n := List.mem_finRange k
  have hfalse := h k hkmem
  simp only [decide_eq_true_eq, not_and, not_exists] at hfalse
  exact hfalse hsk D hDk hDC

/-- Binary-carry lemma for the last-positive-bit invariant (Section 3, `main.tex`, L261):
if `count < 2^n`, `count % blockSize n j = 0`, and `count' = count + blockSize n j < 2^n`, then
`lastPos hn (flc n count') ≤ j` and `count'` agrees with `count` on all bits strictly before
`lastPos hn (flc n count')`. -/
private theorem carry_preserves_prefix_before_lastPos {n count : ℕ} (hn : 0 < n) {j : Fin n}
    (hmod : count % blockSize n j = 0) :
    let count' := count + blockSize n j
    lastPos hn (flc n count') ≤ j ∧
      ∀ m : Fin n, m < lastPos hn (flc n count') →
        counterBit n count' m = counterBit n count m := by
  intro count'
  have hmod' : count' % blockSize n j = 0 := by
    change (count + blockSize n j) % blockSize n j = 0
    rw [Nat.add_mod_right, hmod]
  have hs'_le : lastPos hn (flc n count') ≤ j := by
    rw [lastPos_le_iff]
    intro k hk
    by_contra hnot
    have hjk : j < k := lt_of_not_ge hnot
    have hbit0 := mod_blockSize_eq_zero_iff.mp hmod' k hjk
    have hbit1 := mem_flc_iff.mp hk
    rw [hbit0] at hbit1
    exact Bool.noConfusion hbit1
  refine ⟨hs'_le, ?_⟩
  intro m hm
  set s' := lastPos hn (flc n count')
  have hs'_pos : 0 < s'.val := lt_of_le_of_lt (Nat.zero_le m.val) hm
  have hs'_bit : counterBit n count' s' = true :=
    mem_flc_iff.mp (pos_mem_lastPos_of_pos hn hs'_pos)
  have hmod_s' : count' % blockSize n s' = 0 :=
    mod_blockSize_eq_zero_of_lastPos_le hn le_rfl
  let p : Fin n := ⟨s'.val - 1, by omega⟩
  have hmp : m ≤ p := Fin.mk_le_mk.mpr (by omega)
  have hBp : blockSize n p = 2 * blockSize n s' := blockSize_pred hs'_pos
  have hBs'_pos : 0 < blockSize n s' := blockSize_pos n s'
  have hBj_le : blockSize n j ≤ blockSize n s' := blockSize_le_of_le hs'_le
  have hBj_pos : 0 < blockSize n j := blockSize_pos n j
  have hcount'_mul : count' = blockSize n s' * (count' / blockSize n s') := by
    have h := Nat.div_add_mod count' (blockSize n s')
    omega
  have hodd : (count' / blockSize n s') % 2 = 1 :=
    counterBit_eq_true_iff_div_mod.mp hs'_bit
  set q := (count' / blockSize n s') / 2
  have hdiv_eq : count' / blockSize n s' = 2 * q + 1 := by
    have h := Nat.div_add_mod (count' / blockSize n s') 2
    omega
  have hcount'_repr : count' = blockSize n p * q + blockSize n s' := by
    rw [hcount'_mul, hdiv_eq, hBp, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.mul_assoc]
  have hcount_repr : count = blockSize n p * q + (blockSize n s' - blockSize n j) := by
    have : count + blockSize n j = count' := rfl
    omega
  have hBp_pos : 0 < blockSize n p := blockSize_pos n p
  have hdiv_same : count' / blockSize n p = count / blockSize n p := by
    have h1 : count' / blockSize n p = q := by
      conv_lhs => rw [hcount'_repr]
      rw [Nat.mul_add_div hBp_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have h2 : count / blockSize n p = q := by
      conv_lhs => rw [hcount_repr]
      rw [Nat.mul_add_div hBp_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [h1, h2]
  exact counterBit_eq_of_div_blockSize_eq hdiv_same hmp

/-- Main loop of Algorithm 1 (`alg:csfloc`, `CSFLOC(S)`): starting from `count`, traverses the
ordered full-length-clause space using `lastPos` and jumps by $2^{n-1-j}$ (`blockSize n j`).
Returns `some α` when a model is found and `none` when `count` reaches $2^n$. -/
def csflocLoop {n : ℕ} (hn : 0 < n) (S : ClauseSet (Fin n)) (count : ℕ) :
    Option (Fin n → Bool) :=
  if count < 2 ^ n then
    let C := flc n count
    let start := lastPos hn C
    match csflocFindLevel S start C with
    | none => some (counterAssign n count)
    | some j => csflocLoop hn S (count + blockSize n j)
  else
    none
termination_by 2 ^ n - count
decreasing_by
  have hpos := blockSize_pos n j
  omega

/-- Algorithm 1 (`alg:csfloc`, `CSFLOC(S)`): classical CSFLOC SAT decision procedure starting at
counter value `0`. -/
def csfloc {n : ℕ} (hn : 0 < n) (S : ClauseSet (Fin n)) : Option (Fin n → Bool) :=
  csflocLoop hn S 0

/-- Loop invariant for Algorithm 1 (`alg:csfloc`): no model exists below `count`, and (when
`count < 2^n`) no clause of `S` with last variable below `lastPos hn (flc n count)` subsumes
`flc n count` (the last-positive-bit observation, `main.tex`, L261). -/
def CsflocLoopInv {n : ℕ} (hn : 0 < n) (S : ClauseSet (Fin n)) (count : ℕ) : Prop :=
  (∀ c < count, ¬ S.Sat (counterAssign n c)) ∧
    (count < 2 ^ n →
      ∀ D ∈ S, ∀ hD : D.Nonempty, D ⊆ flc n count →
        lastPos hn (flc n count) ≤ lastVar D hD)

/-- Initial counter `0` satisfies the CSFLOC loop invariant. -/
theorem csflocLoopInv_zero {n : ℕ} (hn : 0 < n) (S : ClauseSet (Fin n)) :
    CsflocLoopInv hn S 0 := by
  refine ⟨fun c hc => absurd hc (Nat.not_lt_zero c), ?_⟩
  intro _ D _ hD _
  have hlp : lastPos hn (flc n 0) = ⟨0, hn⟩ := by
    apply le_antisymm
    · rw [lastPos_le_iff]
      intro i hi
      have hbit := mem_flc_iff.mp hi
      rw [counterBit_zero] at hbit
      exact Bool.noConfusion hbit
    · exact Nat.zero_le _
  rw [hlp]
  exact Nat.zero_le _

/-- **Last-positive-bit invariant (`main.tex`, L261)**: one step of Algorithm 1 preserves
`CsflocLoopInv`. -/
theorem csfloc_lastPos_invariant {n : ℕ} (hn : 0 < n) {S : ClauseSet (Fin n)} {count : ℕ}
    (hinv : CsflocLoopInv hn S count) (hlt : count < 2 ^ n) {j : Fin n}
    (hfind : csflocFindLevel S (lastPos hn (flc n count)) (flc n count) = some j) :
    CsflocLoopInv hn S (count + blockSize n j) := by
  obtain ⟨hstart_le, ⟨D, hDbucket, hDsub⟩, hmin⟩ := csflocFindLevel_eq_some_spec hfind
  obtain ⟨hDS, hDne, hDlast⟩ := mem_csflocBucket.mp hDbucket
  have hmod : count % blockSize n j = 0 := mod_blockSize_eq_zero_of_lastPos_le hn hstart_le
  have hinc : jumpIncrement n count j = blockSize n j :=
    jumpIncrement_eq_blockSize_of_lastPos_le hn hstart_le
  constructor
  · intro c hc
    by_cases hcc : c < count
    · exact hinv.1 c hcc
    · have hle : count ≤ c := Nat.le_of_not_lt hcc
      have hbd : c < nextBoundary n count (lastVar D hDne) := by
        rw [hDlast, ← count_add_jumpIncrement, hinc]
        exact hc
      exact jump_block_unsat hDne ⟨entails_of_mem hDS, hDsub⟩ hle hbd
  · intro _ E hES hEne hEsub
    obtain ⟨hs'_le, hprefix⟩ := carry_preserves_prefix_before_lastPos hn hmod
    by_contra hnot
    have hElast_lt : lastVar E hEne < lastPos hn (flc n (count + blockSize n j)) :=
      lt_of_not_ge hnot
    have hEsub_old : E ⊆ flc n count := by
      intro l hl
      have hl_new := hEsub hl
      have hl_lt : l.1 < lastPos hn (flc n (count + blockSize n j)) :=
        lt_of_le_of_lt (fst_le_lastVar hEne hl) hElast_lt
      rw [mem_flc_iff] at hl_new ⊢
      rw [← hprefix l.1 hl_lt]
      exact hl_new
    have hstart_le_E : lastPos hn (flc n count) ≤ lastVar E hEne :=
      hinv.2 hlt E hES hEne hEsub_old
    have hE_lt_j : lastVar E hEne < j := lt_of_lt_of_le hElast_lt hs'_le
    exact hmin (lastVar E hEne) hstart_le_E hE_lt_j E
      (mem_csflocBucket.mpr ⟨hES, hEne, rfl⟩) hEsub_old

/-- Correctness of `csflocLoop` from any counter satisfying `CsflocLoopInv`. -/
private theorem csflocLoop_spec {n : ℕ} (hn : 0 < n) {S : ClauseSet (Fin n)}
    (hNonempty : ∀ D ∈ S, D.Nonempty) (count : ℕ) (hinv : CsflocLoopInv hn S count) :
    (∀ α, csflocLoop hn S count = some α → S.Sat α) ∧
      (csflocLoop hn S count = none → ¬ S.Satisfiable) := by
  rw [csflocLoop]
  split_ifs with hlt
  · dsimp only
    cases hfind : csflocFindLevel S (lastPos hn (flc n count)) (flc n count) with
    | none =>
      simp only [Option.some.injEq, forall_eq', reduceCtorEq, IsEmpty.forall_iff, and_true]
      rw [← not_subsumes_flc_iff_sat]
      rintro ⟨D, hDS, hDsub⟩
      have hDne := hNonempty D hDS
      have hge := hinv.2 hlt D hDS hDne hDsub
      exact csflocFindLevel_eq_none_spec hfind (lastVar D hDne) hge D
        (mem_csflocBucket.mpr ⟨hDS, hDne, rfl⟩) hDsub
    | some j =>
      exact csflocLoop_spec hn hNonempty (count + blockSize n j)
        (csfloc_lastPos_invariant hn hinv hlt hfind)
  · simp only [IsEmpty.forall_iff, forall_const, true_and]
    rw [unsat_iff_forall_counterAssign_not_sat]
    intro c hc
    exact hinv.1 c (lt_of_lt_of_le hc (Nat.le_of_not_lt hlt))
termination_by 2 ^ n - count
decreasing_by
  have hpos := blockSize_pos n j
  omega

/-- Soundness of Algorithm 1 (`alg:csfloc`): if `csfloc hn S = some α`, then `α` is a model of
`S`. -/
theorem csfloc_sound {n : ℕ} (hn : 0 < n) {S : ClauseSet (Fin n)}
    (hNonempty : ∀ D ∈ S, D.Nonempty) {α : Fin n → Bool} (h : csfloc hn S = some α) :
    S.Sat α :=
  (csflocLoop_spec hn hNonempty 0 (csflocLoopInv_zero hn S)).1 α h

/-- Completeness for unsatisfiability of Algorithm 1 (`alg:csfloc`): `csfloc hn S = none` if and
only if `S` is unsatisfiable. -/
theorem csfloc_unsat_iff {n : ℕ} (hn : 0 < n) {S : ClauseSet (Fin n)}
    (hNonempty : ∀ D ∈ S, D.Nonempty) :
    csfloc hn S = none ↔ ¬ S.Satisfiable := by
  have hspec := csflocLoop_spec hn hNonempty 0 (csflocLoopInv_zero hn S)
  constructor
  · exact hspec.2
  · intro hunsat
    cases hres : csfloc hn S with
    | none => rfl
    | some α => exact absurd ⟨α, hspec.1 α hres⟩ hunsat

/-- Soundness and completeness of Algorithm 1 (`alg:csfloc`, `main.tex`, L263): for any set `S` of
non-empty clauses over `n > 0` variables, `csfloc hn S` returns a model if and only if `S` is
satisfiable. -/
theorem csfloc_complete {n : ℕ} (hn : 0 < n) {S : ClauseSet (Fin n)}
    (hNonempty : ∀ D ∈ S, D.Nonempty) :
    (∃ α, csfloc hn S = some α) ↔ S.Satisfiable := by
  cases hres : csfloc hn S with
  | none =>
    simp only [reduceCtorEq, exists_false, false_iff]
    exact (csfloc_unsat_iff hn hNonempty).mp hres
  | some α =>
    simp only [Option.some.injEq, exists_eq', true_iff]
    exact ⟨α, csfloc_sound hn hNonempty hres⟩

end ClassicalCSFLOC

/-! ### Variable-Renaming Invariance (Section 5.1, `main.tex`, L523) -/

section VariableRenaming

/-- Section 5.1 (`main.tex`, L523): variable-renaming strategies (such as $T$ and $U$, and their
compositions) permute the variable ordering via a bijection `e : Fin n ≃ Fin n` and preserve
satisfiability. Directly invokes upstream `Cslib.Logic.PL.ClauseSet.satisfiable_relabel`. -/
theorem relabel_equiv_satisfiable {n : ℕ} (e : Fin n ≃ Fin n) (S : ClauseSet (Fin n)) :
    (S.relabel e).Satisfiable ↔ S.Satisfiable :=
  ClauseSet.satisfiable_relabel e.injective S

end VariableRenaming

end Papers.arxiv_2608_24255
